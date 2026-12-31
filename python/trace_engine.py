"""Causal streaming trace generator and AST/runtime causality checker."""
from array import array
from fractions import Fraction as F
import json
import math
from pathlib import Path
import struct
import sys
import time
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from causal_guard import GuardError, checked


class VecPacket(NamedTuple):
    query: tuple
    key: tuple
    value: float
    gate: tuple
    beta: object


def _rne_int(n, d):
    q, r = divmod(n, d)
    r2 = 2 * r
    if r2 < d:
        return q
    if r2 > d:
        return q + 1
    return q + (q & 1)


def _rne_int_signed(n, d):
    return _rne_int(n, d) if n >= 0 else -_rne_int(-n, d)


def _decode_bf16_bits(bits):
    return struct.unpack(">f", struct.pack(">H", bits) + b"\x00\x00")[0]


def _encode_bf16_float_fast(x):
    if x == 0.0:
        return 0
    neg = x < 0.0
    a = abs(x)
    _, e_frexp = math.frexp(a)
    ulp_exp = max(-133, e_frexp - 8)
    q = round(math.ldexp(a, -ulp_exp))
    if q == 0:
        return 0x8000 if neg else 0
    rval = math.ldexp(float(q), ulp_exp)
    _, er = math.frexp(rval)
    erv = er - 1
    if erv < -126:
        bits = int(math.ldexp(rval, 133))
    else:
        bits = ((erv + 127) << 7) | (int(math.ldexp(rval, 7 - erv)) - 128)
    return bits | 0x8000 if neg else bits


def _pack_p4_pair(x, y, p, min_sub_exp):
    exp_bits = 16 - p
    mant_bits = p + 3
    bias = (1 << (exp_bits - 1)) - 1
    max_exp = (1 << exp_bits) - 2 - bias
    sub_exp = min_sub_exp - 4
    prec = p + 4
    codes = []
    for val in (x, y):
        if val == 0.0:
            codes.append(0)
            continue
        neg = val < 0.0
        a = abs(val)
        _, e_frexp = math.frexp(a)
        ulp_exp = max(sub_exp, e_frexp - prec)
        q = round(math.ldexp(a, -ulp_exp))
        if q == 0:
            codes.append(0)
            continue
        rval = math.ldexp(float(q), ulp_exp)
        _, er = math.frexp(rval)
        erv = er - 1
        if erv > max_exp:
            raise OverflowError("P4 exponent overflow")
        if erv < 1 - bias:
            code = int(math.ldexp(rval, -sub_exp))
        else:
            code = ((erv + bias) << mant_bits) | (int(math.ldexp(rval, mant_bits - erv)) - (1 << mant_bits))
        if neg:
            code |= 1 << 19
        codes.append(code)
    return ((codes[0] << 20) | codes[1]).to_bytes(5, "big")


def _unpack_p4_pair(word, p, min_sub_exp):
    exp_bits = 16 - p
    mant_bits = p + 3
    bias = (1 << (exp_bits - 1)) - 1
    sub_exp = min_sub_exp - 4
    packed40 = int.from_bytes(word, "big")
    out = []
    for code in ((packed40 >> 20) & 0xFFFFF, packed40 & 0xFFFFF):
        neg = (code >> 19) & 1
        exp_field = (code >> mant_bits) & ((1 << exp_bits) - 1)
        mant = code & ((1 << mant_bits) - 1)
        if exp_field == 0:
            v = math.ldexp(float(mant), sub_exp)
        else:
            v = math.ldexp(float((1 << mant_bits) | mant), exp_field - bias - mant_bits)
        out.append(-v if neg else v)
    return out[0], out[1]


def _make_pair_codec(causal, fmt, mode):
    if fmt == "bf16":
        p, min_sub_exp = 8, -133

        def pack_hi(x, y):
            return struct.pack(">HH", _encode_bf16_float_fast(x), _encode_bf16_float_fast(y))

        def unpack_hi(w):
            a, b = struct.unpack_from(">HH", w, 0)
            return _decode_bf16_bits(a), _decode_bf16_bits(b)
    else:
        p, min_sub_exp = 11, -24
        pack_hi = struct.Struct(">ee").pack
        unpack_hi = struct.Struct(">ee").unpack_from

    def unit(hi):
        exp = math.frexp(hi)[1] - p if hi else min_sub_exp
        return math.ldexp(1.0, max(exp, min_sub_exp) - 4)

    def encode_pair(x, y):
        if mode == "plain":
            w = pack_hi(x, y)
            return w, unpack_hi(w)
        if mode == "q4":
            w = pack_hi(x, y)
            hx, hy = unpack_hi(w)
            rx = causal.residual4(x, hx, unit(hx))
            ry = causal.residual4(y, hy, unit(hy))
            w += bytes([((rx & 15) << 4) | (ry & 15)])
            dx, dy = unpack_hi(w)
            nrx, nry = divmod(w[4], 16)
            return w, (dx + ((nrx ^ 8) - 8) * unit(dx), dy + ((nry ^ 8) - 8) * unit(dy))
        if mode == "p4":
            w = _pack_p4_pair(x, y, p, min_sub_exp)
            return w, _unpack_p4_pair(w, p, min_sub_exp)
        raise ValueError(mode)

    return encode_pair


def _make_vec_codec(causal, fmt, mode, dim):
    pair_enc = _make_pair_codec(causal, fmt, mode)
    assert dim % 2 == 0

    def encode_vec(s):
        words = bytearray()
        decoded = []
        for i in range(0, dim, 2):
            w, (dx, dy) = pair_enc(s[i], s[i + 1])
            words.extend(w)
            decoded.extend((dx, dy))
        return bytes(words), tuple(decoded)

    return encode_vec


def _encode_q4_exact_frac(fr, p, min_sub_exp, buggy=False):
    if fr == 0:
        return F(0), 0, False
    neg = fr < 0
    a = abs(fr)
    n, d = a.numerator, a.denominator
    e = n.bit_length() - d.bit_length()
    if e >= 0:
        if n < (d << e):
            e -= 1
    else:
        if (n << (-e)) < d:
            e -= 1
    ulp_pre = F(2) ** max(min_sub_exp, e + 1 - p)
    hi = _rne_int((a / ulp_pre).numerator, (a / ulp_pre).denominator) * ulp_pre
    if hi == 0:
        ulp_hi = F(2) ** min_sub_exp
    else:
        hn, hd = hi.numerator, hi.denominator
        eh = hn.bit_length() - hd.bit_length()
        if eh >= 0:
            if hn < (hd << eh):
                eh -= 1
        else:
            if (hn << (-eh)) < hd:
                eh -= 1
        ulp_hi = F(2) ** max(min_sub_exp, eh + 1 - p)
    if neg:
        hi = -hi
    s_enc = (ulp_pre / 16) if buggy else (ulp_hi / 16)
    s_dec = ulp_hi / 16
    diff = (fr - hi) / s_enc
    raw = _rne_int_signed(diff.numerator, diff.denominator)
    r = max(-8, min(7, raw))
    return hi + r * s_dec, r, (r != raw)


def _encode_p4_exact_frac(fr, p, min_sub_exp):
    if fr == 0:
        return F(0)
    neg = fr < 0
    a = abs(fr)
    n, d = a.numerator, a.denominator
    e = n.bit_length() - d.bit_length()
    if e >= 0:
        if n < (d << e):
            e -= 1
    else:
        if (n << (-e)) < d:
            e -= 1
    ulp = F(2) ** max(min_sub_exp - 4, e + 1 - (p + 4))
    q = _rne_int((a / ulp).numerator, (a / ulp).denominator) * ulp
    return -q if neg else q


def _schedule_due_flags(schedule):
    period = sum(schedule)
    due = [False] * period
    pos = 0
    for c in schedule:
        pos += c
        due[pos - 1] = True
    return due, period


def _build_vec_packets(spec):
    gates = tuple(g[0] / g[1] for g in spec["gates"])
    beta = None if spec["beta"] is None else float(spec["beta"])
    clean = tuple(
        VecPacket(tuple(map(float, row["q"])), tuple(map(float, row["k"])), float(row["v"]), gates, beta)
        for row in spec["cycle"]
    )
    return tuple(map(float, spec["initial"])), clean


def _build_2d_packets(spec, a_num, a_den):
    a = a_num / a_den
    beta = None if spec["beta"] is None else float(spec["beta"])
    clean = tuple(
        VecPacket((float(u), float(v), 0.0, 0.0), (float(k), float(l), 0.0, 0.0), float(val), (a, a, a, a), beta)
        for k, l, val, u, v in spec["cycle"]
    )
    init = (float(spec["initial"][0]), float(spec["initial"][1]), 0.0, 0.0)
    return init, clean


def _scan_2d(causal, spec, a_num, a_den, fmt, mode, width, lengths, out_buf):
    init, clean = _build_2d_packets(spec, a_num, a_den)
    pair_enc = _make_pair_codec(causal, fmt, mode)

    def write_2d(s):
        w, (dx, dy) = pair_enc(s[0], s[1])
        return w, (dx, dy, 0.0, 0.0)

    state = init
    snaps = {}
    t0 = time.process_time_ns()
    for t in range(lengths[-1]):
        p = clean[t % len(clean)]
        due = (t + 1) % width == 0
        state, readout, word = causal.advance_vec(state, p, due, causal.step_vec, write_2d)
        if due:
            out_buf.extend(word)
            out_buf.extend(struct.pack(">d", readout))
            if (t + 1) in lengths:
                out_buf.extend(struct.pack(">dd", state[0], state[1]))
                snaps[str(t + 1)] = [state[0], state[1]]
    return snaps, (time.process_time_ns() - t0) / 1e6


def _scan_4d(causal, spec, fmt, mode, schedule, lengths, out_buf, *, fault=None, diagnostic=False, count=None, peek=False):
    init, clean = _build_vec_packets(spec)
    changed = tuple(
        p._replace(
            key=(0.5, -0.5, 0.25, -0.25),
            value=p.value + 0.75,
            gate=(0.5, 0.5, 0.5, 0.5),
            query=(-1.0, 0.0, 0.5, -0.5),
        )
        for p in clean
    )
    vec_enc = _make_vec_codec(causal, fmt, mode, 4)
    due_flags, period = _schedule_due_flags(schedule)
    end = count if count is not None else lengths[-1]
    if fault is None:
        fault = end
    state = init
    rows = array("d") if diagnostic else None
    snaps = {}
    writes = 0
    t0 = time.process_time_ns()
    for t in range(end):
        j = t + (1 if peek else 0)
        seq = clean if j < fault else changed
        p = seq[j % len(seq)]
        due = due_flags[t % period]
        state, readout, word = causal.advance_vec(state, p, due, causal.step_vec, vec_enc)
        if diagnostic:
            rows.extend((*state, readout))
        elif due:
            writes += 1
            out_buf.extend(word)
            out_buf.extend(struct.pack(">d", readout))
            if (t + 1) in lengths:
                out_buf.extend(struct.pack(">dddd", *state))
                snaps[str(t + 1)] = list(state)
    cpu_ms = (time.process_time_ns() - t0) / 1e6
    return rows if diagnostic else (snaps, writes, cpu_ms)


def _run_suite_binade(plan):
    a = F(*plan["a"])
    spec = plan["suite_binade_stress"]
    out = {"decay_stays_1": {}, "saturation_midpoints": {}, "binade_carry": {}, "buggy_carry": {}}
    for fmt, p, min_sub in (("bf16", 8, -133), ("fp16", 11, -24)):
        q4_stays, p4_stays = [], []
        for c in spec["decay_lengths"]:
            x = a ** c
            xq, _, _ = _encode_q4_exact_frac(x, p, min_sub)
            xp = _encode_p4_exact_frac(x, p, min_sub)
            if xq == 1:
                q4_stays.append(c)
            if xp == 1:
                p4_stays.append(c)
        out["decay_stays_1"][fmt] = {"q4": q4_stays, "p4": p4_stays}
        u_below = F(1, 1 << p)
        s_below = u_below / 16
        x_sat = F(3, 4) + u_below / 2
        q4_sat, r_sat, c_sat = _encode_q4_exact_frac(x_sat, p, min_sub)
        p4_sat = _encode_p4_exact_frac(x_sat, p, min_sub)
        out["saturation_midpoints"][fmt] = {
            "x": str(x_sat),
            "q4_r": r_sat,
            "q4_clipped": c_sat,
            "q4_err_over_s": str(abs(x_sat - q4_sat) / s_below),
            "p4_err_over_s": str(abs(x_sat - p4_sat) / s_below),
        }
        x_carry = 1 - u_below / 16
        q4_c, r_c, c_c = _encode_q4_exact_frac(x_carry, p, min_sub)
        p4_c = _encode_p4_exact_frac(x_carry, p, min_sub)
        out["binade_carry"][fmt] = {
            "x": str(x_carry),
            "q4_r": r_c,
            "q4_clipped": c_c,
            "q4_err_over_s_below": str(abs(x_carry - q4_c) / s_below),
            "p4_err_over_s_below": str(abs(x_carry - p4_c) / s_below),
        }
        x_bug = 1 - u_below / 2
        q4_ok, r_ok, _ = _encode_q4_exact_frac(x_bug, p, min_sub, buggy=False)
        q4_bad, r_bad, _ = _encode_q4_exact_frac(x_bug, p, min_sub, buggy=True)
        out["buggy_carry"][fmt] = {
            "x": str(x_bug),
            "exact_err_over_s_below": str(abs(x_bug - q4_ok) / s_below),
            "buggy_err_over_s_below": str(abs(x_bug - q4_bad) / s_below),
            "exact_r": r_ok,
            "buggy_r": r_bad,
        }
    return out


def produce_to_dir(plan_path, causal_path, out_dir):
    plan = json.loads(Path(plan_path).read_text("ascii"))
    causal = checked(Path(causal_path).read_text("ascii"))
    out_dir = Path(out_dir)
    tdir = out_dir / "traces"
    tdir.mkdir(parents=True, exist_ok=True)
    a_num, a_den = plan["a"]
    traces = {
        "writes_2d_bf16.bin": bytearray(),
        "writes_2d_fp16_plain.bin": bytearray(),
        "writes_2d_fp16_q4.bin": bytearray(),
        "writes_2d_fp16_p4.bin": bytearray(),
        "writes_4d.bin": bytearray(),
    }
    witness = {
        "suite_q4_vs_p4_2d": [],
        "suite_binade_stress": _run_suite_binade(plan),
        "suite_vector_4d": [],
    }
    s1 = plan["suite_q4_vs_p4_2d"]
    for model_name in ("ssd", "gdn"):
        spec = s1["models"][model_name]
        for fmt in ("bf16", "fp16"):
            width = s1["formats"][fmt]["width"]
            for mode in ("plain", "q4", "p4"):
                tname = "writes_2d_bf16.bin" if fmt == "bf16" else f"writes_2d_fp16_{mode}.bin"
                tbuf = traces[tname]
                offset = len(tbuf)
                snaps, cpu_ms = _scan_2d(causal, spec, a_num, a_den, fmt, mode, width, s1["lengths"], tbuf)
                witness["suite_q4_vs_p4_2d"].append({
                    "model": model_name,
                    "format": fmt,
                    "mode": mode,
                    "width": width,
                    "bytes_per_pair": 4 if mode == "plain" else 5,
                    "trace_file": f"traces/{tname}",
                    "trace_offset": offset,
                    "trace_bytes": len(tbuf) - offset,
                    "snapshots": snaps,
                    "cpu_ms": round(cpu_ms, 3),
                })

    s3 = plan["suite_vector_4d"]
    tbuf4 = traces["writes_4d.bin"]
    for model_name in ("SSD_4D", "GLA_4D", "GDN_4D_B1", "GDN_4D_B2"):
        spec = s3["models"][model_name]
        for fmt in ("bf16", "fp16"):
            for schedule in s3["schedules"][fmt]:
                for mode in ("plain", "q4", "p4"):
                    offset = len(tbuf4)
                    snaps, writes, cpu_ms = _scan_4d(causal, spec, fmt, mode, schedule, s3["lengths"], tbuf4)
                    witness["suite_vector_4d"].append({
                        "model": model_name,
                        "format": fmt,
                        "mode": mode,
                        "schedule": schedule,
                        "bytes_per_pair": 4 if mode == "plain" else 5,
                        "bytes_per_state": 8 if mode == "plain" else 10,
                        "writes": writes,
                        "trace_file": "traces/writes_4d.bin",
                        "trace_offset": offset,
                        "trace_bytes": len(tbuf4) - offset,
                        "snapshots": snaps,
                        "cpu_ms": round(cpu_ms, 3),
                    })

    for name, buf in traces.items():
        (tdir / name).write_bytes(buf)
    (out_dir / "witness.json").write_text(json.dumps(witness, indent=2, sort_keys=True, allow_nan=False) + "\n", "ascii")
    return {
        "trace_files": {k: len(v) for k, v in sorted(traces.items())},
        "total_trace_bytes": sum(len(v) for v in traces.values()),
    }


def _compare_prefix(clean, changed, cut):
    stride = 5
    left, right = memoryview(clean).cast("B"), memoryview(changed).cast("B")
    n = cut * stride * clean.itemsize
    if len(left) != len(right) or left[:n] != right[:n]:
        raise ValueError("future-dependent prefix")
    if left[n : n + stride * clean.itemsize] == right[n : n + stride * clean.itemsize]:
        raise ValueError("inactive suffix perturbation")


def run_safety(plan_path, causal_path):
    plan = json.loads(Path(plan_path).read_text("ascii"))
    causal_src = Path(causal_path).read_text("ascii")
    causal = checked(causal_src)
    s3 = plan["suite_vector_4d"]
    rejected = []

    for label, old, new in (
        ("future query", "q0, q1, q2, q3 = p.query", "q0, q1, q2, q3 = future.query"),
        ("next token", "step_fn(state, p)", "step_fn(state, p.next)"),
        ("oracle residual", "x - hi", "x - oracle"),
        ("hidden shadow", "word = b''", "shadow = x0"),
    ):
        mut = causal_src.replace(old, new, 1)
        if mut == causal_src:
            raise ValueError("inactive AST mutation: " + label)
        try:
            checked(mut)
        except GuardError:
            rejected.append("AST: " + label)
        else:
            raise ValueError("escaped AST control: " + label)

    for model_name in ("SSD_4D", "GLA_4D", "GDN_4D_B1", "GDN_4D_B2"):
        spec = s3["models"][model_name]
        c0 = _scan_4d(causal, spec, "bf16", "q4", [64], s3["lengths"], bytearray(), fault=32, diagnostic=True, count=32, peek=True)
        c1 = _scan_4d(causal, spec, "bf16", "q4", [64], s3["lengths"], bytearray(), fault=17, diagnostic=True, count=32, peek=True)
        try:
            _compare_prefix(c0, c1, 17)
        except ValueError as exc:
            if str(exc) != "future-dependent prefix":
                raise
            rejected.append("runtime lookahead: " + model_name)
        else:
            raise ValueError("escaped lookahead: " + model_name)

    gn, gd = plan["stress_gla_overflow_gate"]
    try:
        log_prod = 20 * math.log(gn / gd)
        inv = math.exp(-log_prod)
        if not math.isfinite(inv):
            raise OverflowError("nonfinite inverse")
    except OverflowError:
        rejected.append("GLA exp(-cumsum(log g)) overflow")
    else:
        raise ValueError("escaped GLA reciprocal overflow")

    end_check = s3["lengths"][0]
    cuts = s3["suffix_cuts"]
    paths = 0
    prefix_rows = 0
    trunc_rows = 0
    for model_name in ("SSD_4D", "GLA_4D", "GDN_4D_B1", "GDN_4D_B2"):
        spec = s3["models"][model_name]
        for fmt, sched in (("bf16", [32, 96]), ("fp16", [8])):
            for mode in ("plain", "q4", "p4"):
                clean = _scan_4d(causal, spec, fmt, mode, sched, s3["lengths"], bytearray(), diagnostic=True, count=end_check)
                if len(clean) != end_check * 5 or not all(map(math.isfinite, clean)):
                    raise ArithmeticError("nonfinite clean trace")
                for cut in cuts:
                    changed = _scan_4d(causal, spec, fmt, mode, sched, s3["lengths"], bytearray(), fault=cut, diagnostic=True, count=end_check)
                    if not all(map(math.isfinite, changed)):
                        raise ArithmeticError("nonfinite perturbed trace")
                    _compare_prefix(clean, changed, cut)
                    prefix_rows += cut
                    paths += 1
                short = _scan_4d(causal, spec, fmt, mode, sched, s3["lengths"], bytearray(), diagnostic=True, count=4095)
                if memoryview(clean).cast("B")[: 4095 * 5 * clean.itemsize] != memoryview(short).cast("B"):
                    raise ValueError("truncation length leak")
                trunc_rows += 4095

    return {
        "paths_checked": paths,
        "prefix_rows_bit_identical": prefix_rows,
        "truncation_rows_bit_identical": trunc_rows,
        "max_abs_delta": 0.0,
        "controls_rejected": rejected,
    }
