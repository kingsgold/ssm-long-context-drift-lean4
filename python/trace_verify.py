"""Independent pure-stdlib verifier for recomputed 2D/4D writeback traces.

Imports ZERO candidate modules (no trace_engine, causal_guard, or causal_step).
Uses Python standard-library Decimal at 160-digit precision.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
import json
import math
from pathlib import Path
import struct

PREC = 160
TOL = Decimal("1e-140")
ENV_REL = Decimal("1e-120")
ENV_ABS = Decimal("1e-145")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def _dec_frac(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def _mat_mul(a, b):
    n = len(a)
    m = len(b[0])
    k = len(b)
    return [[sum((a[i][t] * b[t][j] for t in range(k)), Decimal(0)) for j in range(m)] for i in range(n)]


def _mat_vec(a, v):
    return [sum((a[i][j] * v[j] for j in range(len(v))), Decimal(0)) for i in range(len(a))]


def _mat_pow(a, exp):
    n = len(a)
    res = [[Decimal(1) if i == j else Decimal(0) for j in range(n)] for i in range(n)]
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = _mat_mul(res, base)
        e >>= 1
        if e:
            base = _mat_mul(base, base)
    return res


def _rne_int(n, d):
    q, r = divmod(n, d)
    r2 = 2 * r
    if r2 < d:
        return q
    if r2 > d:
        return q + 1
    return q + (q & 1)


def _rne_signed(n, d):
    return _rne_int(n, d) if n >= 0 else -_rne_int(-n, d)


def _encode_scalar_bits(val_int, denom_shift, p, min_sub_exp, mode, buggy_carry=False):
    sub16_exp = min_sub_exp - 4
    exp_bits = 16 - p
    mant_bits_p4 = p + 3
    bias = (1 << (exp_bits - 1)) - 1
    if val_int == 0:
        return ((0, 0), 0, False) if mode == "q4" else (0, 0, False)
    neg = val_int < 0
    mag = abs(val_int)
    if mode == "p4":
        drop = max(0, mag.bit_length() - denom_shift - (p + 4))
        q = _rne_int(mag, 1 << (denom_shift + drop))
        if q == 0:
            return (0, 0, False)
        sub16 = q << drop
        ev = (sub16.bit_length() - 1) + sub16_exp
        if ev < 1 - bias:
            code = sub16
        else:
            code = ((ev + bias) << mant_bits_p4) | ((sub16 >> (ev - sub16_exp - mant_bits_p4)) - (1 << mant_bits_p4))
        if neg:
            code |= 1 << 19
        return (code, -sub16 if neg else sub16, False)

    drop = max(4, mag.bit_length() - denom_shift - p)
    q_hi = _rne_int(mag, 1 << (denom_shift + drop))
    hi_sub16 = q_hi << drop
    if hi_sub16 == 0:
        ulp_shift = 4
        hi_bits = 0
    else:
        ulp_shift = max(4, hi_sub16.bit_length() - p)
        ev = (hi_sub16.bit_length() - 1) + sub16_exp
        if ev < 1 - bias:
            hi_bits = hi_sub16 >> 4
        else:
            mant_bits = p - 1
            hi_bits = ((ev + bias) << mant_bits) | ((hi_sub16 >> (ev - sub16_exp - mant_bits)) - (1 << mant_bits))
    if neg:
        hi_bits |= 0x8000
        hi_signed = -hi_sub16
    else:
        hi_signed = hi_sub16
    if mode == "plain":
        return (hi_bits, hi_signed, False)
    diff_num = val_int - (hi_signed << denom_shift)
    enc_shift = denom_shift + (drop if buggy_carry else ulp_shift) - 4
    raw = _rne_signed(diff_num, 1 << enc_shift)
    r = max(-8, min(7, raw))
    return ((hi_bits, r & 15), hi_signed + (r << (ulp_shift - 4)), raw != r)


def _pack_word_pair(c0, c1, mode):
    if mode == "plain":
        return struct.pack(">HH", c0, c1)
    if mode == "q4":
        c0 = (0, 0) if c0 == 0 else c0
        c1 = (0, 0) if c1 == 0 else c1
        return struct.pack(">HHB", c0[0], c1[0], (c0[1] << 4) | c1[1])
    if mode == "p4":
        return ((c0 << 20) | c1).to_bytes(5, "big")
    raise ValueError(mode)


def _block_matrix_2d(spec, a_frac, width):
    eye = [[F(i == j) for j in range(3)] for i in range(3)]
    beta = spec["beta"]
    bval = F(0) if beta is None else F(beta)
    gates = []
    for k, l, v, _, _ in spec["cycle"]:
        kf, lf, vf = F(k), F(l), F(v)
        c = (bval if beta is not None else F(1)) * vf
        gates.append([
            [a_frac * (1 - bval * kf * kf), -a_frac * bval * kf * lf, c * kf],
            [-a_frac * bval * lf * kf, a_frac * (1 - bval * lf * lf), c * lf],
            [F(0), F(0), F(1)],
        ])
    res = eye
    for t in range(width):
        m = gates[t % len(gates)]
        res = [[sum(m[r][j] * res[j][c] for j in range(3)) for c in range(3)] for r in range(3)]
    flat = res[0] + res[1]
    denom = max(x.denominator for x in flat)
    require(denom.bit_count() == 1 and all(denom % x.denominator == 0 for x in flat), "2d dyadic")
    dmat = [[_dec_frac(x) for x in row] for row in res]
    return [int(x * denom) for x in flat], denom.bit_length() - 1, dmat


def _block_matrix_4d(spec, width, offset=0):
    dim = 4
    eye = [[F(i == j) for j in range(dim + 1)] for i in range(dim + 1)]
    gates = [F(g[0], g[1]) for g in spec["gates"]]
    beta = spec["beta"]
    bval = F(0) if beta is None else F(beta)
    step_mats = []
    for row in spec["cycle"]:
        ks = [F(x) for x in row["k"]]
        vf = F(row["v"])
        c = (bval if beta is not None else F(1)) * vf
        m = [[F(0) for _ in range(dim + 1)] for _ in range(dim + 1)]
        for i in range(dim):
            for j in range(dim):
                delta = F(1) if i == j else F(0)
                m[i][j] = (delta - bval * ks[i] * ks[j]) * gates[j]
            m[i][dim] = c * ks[i]
        m[dim][dim] = F(1)
        step_mats.append(m)
    res = eye
    for t in range(width):
        m = step_mats[(offset + t) % len(step_mats)]
        res = [[sum(m[r][j] * res[j][c] for j in range(dim + 1)) for c in range(dim + 1)] for r in range(dim + 1)]
    flat = [res[r][c] for r in range(dim) for c in range(dim + 1)]
    denom = max(x.denominator for x in flat)
    require(denom.bit_count() == 1 and all(denom % x.denominator == 0 for x in flat), "4d dyadic")
    dmat = [[_dec_frac(x) for x in row] for row in res]
    int_mat = [[int(res[r][c] * denom) for c in range(dim)] for r in range(dim)]
    int_bias = [int(res[r][dim] * denom) for r in range(dim)]
    return int_mat, int_bias, denom.bit_length() - 1, dmat


def _verify_2d_entry(buf, entry, spec, a_frac, lengths, p, min_sub_exp, truth):
    width = entry["width"]
    mode = entry["mode"]
    coeffs, shift, _ = _block_matrix_2d(spec, a_frac, width)
    a, b, c, d, e, g = coeffs
    sub16_exp = min_sub_exp - 4
    one = 1 << (-sub16_exp)
    one_d = Decimal(one)
    x, y = [int(F(v) * one) for v in spec["initial"]]
    q0, q1 = [F(v) for v in spec["cycle"][-1][-2:]]
    wsize = 4 if mode == "plain" else 5
    pos = entry["trace_offset"]
    end_pos = pos + entry["trace_bytes"]
    clips = 0
    metrics = []
    for t in range(width, lengths[-1] + 1, width):
        nx = a * x + b * y + c * one
        ny = d * x + e * y + g * one
        cx_w, x1, cx = _encode_scalar_bits(nx, shift, p, min_sub_exp, mode)
        cy_w, y1, cy = _encode_scalar_bits(ny, shift, p, min_sub_exp, mode)
        x, y = x1, y1
        clips += int(cx) + int(cy)
        word = _pack_word_pair(cx_w, cy_w, mode)
        out = float((F(x, one) * q0) + (F(y, one) * q1))
        expected = word + struct.pack(">d", out)
        require(buf[pos : pos + wsize + 8] == expected, f"2D write mismatch {entry['model']}/{entry['format']}/{mode} t={t}")
        pos += wsize + 8
        if t in lengths:
            snap_exp = struct.pack(">dd", math.ldexp(x, sub16_exp), math.ldexp(y, sub16_exp))
            require(buf[pos : pos + 16] == snap_exp, "2D snap mismatch")
            pos += 16
            ref = truth[t]
            dx = abs(Decimal(x) / one_d - ref[0])
            dy = abs(Decimal(y) / one_d - ref[1])
            linf = float(max(dx, dy))
            rd_err = float(abs((Decimal(x) / one_d - ref[0]) * _dec_frac(q0) + (Decimal(y) / one_d - ref[1]) * _dec_frac(q1)))
            metrics.append({"L": t, "linf": linf, "readout_abs": rd_err, "clipped_components": clips, "writes": t // width})
    require(pos == end_pos, "2D trace length mismatch")
    return metrics


def _verify_4d_entry(buf, entry, spec, lengths, p, min_sub_exp, truth_by_L):
    mode = entry["mode"]
    sched = entry["schedule"]
    sub16_exp = min_sub_exp - 4
    one = 1 << (-sub16_exp)
    one_d = Decimal(one)
    state = [int(F(v) * one) for v in spec["initial"]]
    state_exact = [_dec_frac(F(v)) for v in spec["initial"]]
    d = 4
    sqrt_d = Decimal(d).sqrt()
    env_linf = Decimal(0)
    env_l2_unit = Decimal(0)
    max_linf_ratio = 0.0
    max_l2_ratio = 0.0
    rho_gate = max(Decimal(g[0]) / Decimal(g[1]) for g in spec["gates"])
    wsize = 8 if mode == "plain" else 10
    pos = entry["trace_offset"]
    end_pos = pos + entry["trace_bytes"]
    clips = 0
    writes = 0
    t = 0
    metrics = []
    qs = [[F(v) for v in row["q"]] for row in spec["cycle"]]
    blocks = []
    off = 0
    for c in sched:
        im, ib, sh, dmat = _block_matrix_4d(spec, c, off)
        denom_d = Decimal(one << sh)
        blocks.append((c, im, ib, sh, denom_d, dmat, rho_gate ** c, (off + c - 1) % len(spec["cycle"])))
        off = (off + c) % len(spec["cycle"])

    is_comm = spec["kind"] in ("ssd", "gla")
    while t < lengths[-1]:
        for c, im, ib, sh, denom_d, dmat, rho_block, q_idx in blocks:
            t += c
            writes += 1
            vec_pre = _mat_vec(dmat, state_exact + [Decimal(1)])
            state_exact = vec_pre[:d]
            encoded_words = []
            new_state = []
            eps_m = Decimal(0)
            for i in range(d):
                num = sum(im[i][j] * state[j] for j in range(d)) + ib[i] * one
                cw, dec_sub16, clp = _encode_scalar_bits(num, sh, p, min_sub_exp, mode)
                clips += int(clp)
                encoded_words.append(cw)
                new_state.append(dec_sub16)
                delta = abs(Decimal(dec_sub16) / one_d - Decimal(num) / denom_d)
                if delta > eps_m:
                    eps_m = delta
            env_linf = rho_block * env_linf + eps_m
            env_l2_unit = rho_block * env_l2_unit + eps_m
            state = new_state
            word = _pack_word_pair(encoded_words[0], encoded_words[1], mode) + _pack_word_pair(encoded_words[2], encoded_words[3], mode)
            qf = qs[q_idx]
            out_f = sum(F(state[i], one) * qf[i] for i in range(d))
            expected = word + struct.pack(">d", float(out_f))
            require(
                buf[pos : pos + wsize + 8] == expected,
                f"4D write mismatch {entry['model']}/{entry['format']}/{sched}/{mode} t={t}",
            )
            pos += wsize + 8
            err_vec = [Decimal(state[i]) / one_d - state_exact[i] for i in range(d)]
            cur_linf = max(abs(z) for z in err_vec)
            cur_l2 = sum((z * z for z in err_vec), Decimal(0)).sqrt()
            if is_comm:
                require(cur_linf <= env_linf * (Decimal(1) + ENV_REL) + ENV_ABS, f"SSD/GLA linf bound violated at t={t}")
                if env_linf > 0:
                    r = float(cur_linf / env_linf)
                    if r > max_linf_ratio:
                        max_linf_ratio = r
            else:
                gdn_bound = sqrt_d * env_l2_unit
                require(cur_l2 <= gdn_bound * (Decimal(1) + ENV_REL) + ENV_ABS, f"GDN l2 bound violated at t={t}")
                if gdn_bound > 0:
                    r2 = float(cur_l2 / gdn_bound)
                    ri = float(cur_linf / gdn_bound)
                    if r2 > max_l2_ratio:
                        max_l2_ratio = r2
                    if ri > max_linf_ratio:
                        max_linf_ratio = ri
            if t in lengths:
                snap_exp = struct.pack(">dddd", *[math.ldexp(v, sub16_exp) for v in state])
                require(buf[pos : pos + 32] == snap_exp, "4D snap mismatch")
                pos += 32
                ref = truth_by_L[t]
                require(max(abs(state_exact[i] - ref[i]) for i in range(d)) < TOL, "4D regrouped decimal oracle mismatch")
                rd_ref = sum((ref[i] * _dec_frac(qf[i]) for i in range(d)), Decimal(0))
                rd_abs = float(abs(_dec_frac(out_f) - rd_ref))
                metrics.append({
                    "L": t,
                    "writes": writes,
                    "linf": float(cur_linf),
                    "l2": float(cur_l2),
                    "readout_abs": rd_abs,
                    "clipped_components": clips,
                    "bound_linf_env": float(env_linf if is_comm else sqrt_d * env_l2_unit),
                    "state": [math.ldexp(v, sub16_exp) for v in state],
                })
    require(pos == end_pos and writes == entry["writes"], "4D trace length/writes mismatch")
    return metrics, max_linf_ratio, max_l2_ratio


def _verify_binade_stress(stress):
    extra = 8
    for fmt, p, min_sub in (("bf16", 8, -133), ("fp16", 11, -24)):
        want_q4 = list(range(1, 9)) if fmt == "bf16" else [1]
        want_p4 = list(range(1, 5)) if fmt == "bf16" else []
        require(stress["decay_stays_1"][fmt]["q4"] == want_q4, f"Q4 decay cutoff {fmt}")
        require(stress["decay_stays_1"][fmt]["p4"] == want_p4, f"P4 decay cutoff {fmt}")
        one = 1 << (4 - min_sub)
        sub16 = F(1, one)
        u_below = F(1, 1 << p)
        s_below = u_below / 16
        x_sat = F(3, 4) + u_below / 2
        _, dec_q4, clp = _encode_scalar_bits(int(x_sat * one * (1 << extra)), extra, p, min_sub, "q4")
        _, dec_p4, _ = _encode_scalar_bits(int(x_sat * one * (1 << extra)), extra, p, min_sub, "p4")
        require(clp and abs(x_sat - dec_q4 * sub16) / s_below == 1 and abs(x_sat - dec_p4 * sub16) / s_below == 0, "sat midpoint")
        require(stress["saturation_midpoints"][fmt]["q4_err_over_s"] == "1", "sat json")
        x_carry = 1 - u_below / 16
        _, dec_c, clp_c = _encode_scalar_bits(int(x_carry * one * (1 << extra)), extra, p, min_sub, "q4")
        _, dec_cp4, _ = _encode_scalar_bits(int(x_carry * one * (1 << extra)), extra, p, min_sub, "p4")
        require(not clp_c and abs(x_carry - dec_c * sub16) / s_below == 1 and abs(x_carry - dec_cp4 * sub16) / s_below == 0, "carry")
        x_bug = 1 - u_below / 2
        _, dec_ok, _ = _encode_scalar_bits(int(x_bug * one * (1 << extra)), extra, p, min_sub, "q4", buggy_carry=False)
        _, dec_bad, _ = _encode_scalar_bits(int(x_bug * one * (1 << extra)), extra, p, min_sub, "q4", buggy_carry=True)
        require(abs(x_bug - dec_ok * sub16) / s_below == 0 and abs(x_bug - dec_bad * sub16) / s_below == 8, "buggy carry 8x")


def _verify_negative_controls(trace_map, witness, plan):
    rejected = []
    e0 = next(e for e in witness["suite_q4_vs_p4_2d"] if e["model"] == "ssd" and e["format"] == "bf16" and e["mode"] == "q4")
    s1 = plan["suite_q4_vs_p4_2d"]
    a_frac = F(*plan["a"])
    _, _, dmat = _block_matrix_2d(s1["models"]["ssd"], a_frac, 64)
    init = [Decimal(1), Decimal(0), Decimal(1)]
    truth = {L: tuple(_mat_vec(_mat_pow(dmat, L // 64), init)[:2]) for L in s1["lengths"]}
    for label, off in (("bitflip high word", 1), ("bitflip residual nibble", 4), ("bitflip readout", 12)):
        bad = bytearray(trace_map[e0["trace_file"]])
        bad[e0["trace_offset"] + off] ^= 1
        try:
            _verify_2d_entry(bad, e0, s1["models"]["ssd"], a_frac, s1["lengths"], 8, -133, truth)
        except ValueError:
            rejected.append(label)
        else:
            raise ValueError("undetected " + label)

    p, min_sub, extra = 8, -133, 8
    one = 1 << (4 - min_sub)
    sub16 = F(1, one)
    u_below = F(1, 1 << p)
    s_below = u_below / 16
    x_bug = 1 - u_below / 2
    _, dec_bad, _ = _encode_scalar_bits(int(x_bug * one * (1 << extra)), extra, p, min_sub, "q4", buggy_carry=True)
    try:
        require(abs(x_bug - dec_bad * sub16) / s_below <= 1, "buggy carry violates Q4 bound (8x)")
    except ValueError:
        rejected.append("buggy Q4 carry no-reeval (8x bound violation)")
    else:
        raise ValueError("escaped buggy carry bound check")

    k = [F(1, 2)] * 4
    beta = F(5, 2)
    e = list(k)
    n0 = sum(x * x for x in e)
    for _ in range(10):
        s = sum(a * b for a, b in zip(k, e))
        e = [x - beta * s * y for x, y in zip(e, k)]
    try:
        require(sum(x * x for x in e) <= n0, "GDN beta=2.5 diverges")
    except ValueError:
        rejected.append("unstable GDN beta=2.5 L2 divergence")
    else:
        raise ValueError("escaped unstable GDN control")

    gn, gd = plan["stress_gla_overflow_gate"]
    try:
        v = math.exp(-(20 * math.log(gn / gd)))
        if not math.isfinite(v):
            raise OverflowError("nonfinite")
    except OverflowError:
        rejected.append("independent GLA exp(-cumsum(log g)) overflow")
    else:
        raise ValueError("escaped GLA overflow control")
    return rejected


def verify_generated(plan_path, generated_dir, reference_snapshots_path):
    plan = json.loads(Path(plan_path).read_text("ascii"))
    gen_dir = Path(generated_dir)
    witness = json.loads((gen_dir / "witness.json").read_text("ascii"))
    ref = json.loads(Path(reference_snapshots_path).read_text("ascii"))

    # Snapshot and trace-size parity against frozen reference metadata (ignoring timing).
    trace_map = {}
    actual_sizes = {}
    for entry in witness["suite_q4_vs_p4_2d"] + witness["suite_vector_4d"]:
        tf = entry["trace_file"]
        if tf not in trace_map:
            raw = (gen_dir / tf).read_bytes()
            trace_map[tf] = raw
            actual_sizes[Path(tf).name] = len(raw)
    require(actual_sizes == ref["trace_files"], "generated trace file sizes differ from reference")
    require(sum(actual_sizes.values()) == ref["total_trace_bytes"], "total trace bytes differ")
    require(witness["suite_binade_stress"] == ref["suite_binade_stress"], "binade stress mismatch")
    for key in ("suite_q4_vs_p4_2d", "suite_vector_4d"):
        require(len(witness[key]) == len(ref[key]), f"entry count mismatch in {key}")
        for now, want in zip(witness[key], ref[key], strict=True):
            now_clean = {k: v for k, v in now.items() if k != "cpu_ms"}
            require(now_clean == want, f"snapshot mismatch in {key}: {now_clean['model']}")

    a_frac = F(*plan["a"])
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.Emax = 999999
        ctx.Emin = -999999

        s1 = plan["suite_q4_vs_p4_2d"]
        s1_results = []
        for model_name in ("ssd", "gdn"):
            spec = s1["models"][model_name]
            init = [_dec_frac(F(z)) for z in spec["initial"]] + [Decimal(1)]
            prior_truth = {}
            for fmt in ("bf16", "fp16"):
                fspec = s1["formats"][fmt]
                _, _, dmat = _block_matrix_2d(spec, a_frac, fspec["width"])
                truth = {}
                for L in s1["lengths"]:
                    h = _mat_vec(_mat_pow(dmat, L // fspec["width"]), init)
                    truth[L] = (h[0], h[1])
                    if model_name == "ssd":
                        v = (Decimal(32767) / Decimal(32768)) ** L
                        require(abs(h[0] - v) + abs(h[1] - (Decimal(1) - v)) < TOL, "2D SSD closed form")
                    if L in prior_truth:
                        require(max(abs(h[i] - prior_truth[L][i]) for i in (0, 1)) < TOL, "2D regrouping")
                    prior_truth[L] = truth[L]
                for mode in ("plain", "q4", "p4"):
                    entry = next(e for e in witness["suite_q4_vs_p4_2d"] if e["model"] == model_name and e["format"] == fmt and e["mode"] == mode)
                    rows = _verify_2d_entry(trace_map[entry["trace_file"]], entry, spec, a_frac, s1["lengths"], fspec["p"], fspec["min_sub_exp"], truth)
                    s1_results.append({"model": model_name, "format": fmt, "mode": mode, "width": fspec["width"], "endpoints": rows})

        for fmt in ("bf16", "fp16"):
            q4e = next(r for r in s1_results if r["model"] == "ssd" and r["format"] == fmt and r["mode"] == "q4")["endpoints"][-1]
            p4e = next(r for r in s1_results if r["model"] == "ssd" and r["format"] == fmt and r["mode"] == "p4")["endpoints"][-1]
            require(p4e["clipped_components"] == 0 and p4e["linf"] * 1.9 < q4e["linf"], "P4 escapes Q4 SSD trap")

        _verify_binade_stress(witness["suite_binade_stress"])

        s3 = plan["suite_vector_4d"]
        s3_results = []
        schedule_gaps = []
        for model_name in ("SSD_4D", "GLA_4D", "GDN_4D_B1", "GDN_4D_B2"):
            spec = s3["models"][model_name]
            if spec["kind"] == "gdn":
                for row in spec["cycle"]:
                    require(sum(F(x) * F(x) for x in row["k"]) == 1, "GDN unit dyadic key")
            _, _, _, d_period = _block_matrix_4d(spec, 4, 0)
            init = [_dec_frac(F(v)) for v in spec["initial"]] + [Decimal(1)]
            truth_by_L = {}
            for L in s3["lengths"]:
                h = _mat_vec(_mat_pow(d_period, L // 4), init)
                truth_by_L[L] = h[:4]
                if spec["kind"] in ("ssd", "gla"):
                    for i in range(4):
                        gi = Decimal(spec["gates"][i][0]) / Decimal(spec["gates"][i][1])
                        vi = _dec_frac(F(spec["cycle"][i]["v"]))
                        x0 = _dec_frac(F(spec["initial"][i]))
                        g4 = gi ** 4
                        exact_i = x0 * (gi ** L) + vi * (gi ** (3 - i)) * (Decimal(1) - g4 ** (L // 4)) / (Decimal(1) - g4)
                        require(abs(truth_by_L[L][i] - exact_i) < TOL, f"{model_name} closed form ch {i}")

            by_key = {}
            for fmt, p, min_sub in (("bf16", 8, -133), ("fp16", 11, -24)):
                for sched in s3["schedules"][fmt]:
                    for mode in ("plain", "q4", "p4"):
                        entry = next(
                            e
                            for e in witness["suite_vector_4d"]
                            if e["model"] == model_name and e["format"] == fmt and e["schedule"] == sched and e["mode"] == mode
                        )
                        rows, max_linf_r, max_l2_r = _verify_4d_entry(trace_map[entry["trace_file"]], entry, spec, s3["lengths"], p, min_sub, truth_by_L)
                        s3_results.append({
                            "model": model_name,
                            "format": fmt,
                            "schedule": sched,
                            "mode": mode,
                            "writes": entry["writes"],
                            "max_linf_over_bound": max_linf_r,
                            "max_l2_over_bound": max_l2_r,
                            "endpoints": rows,
                        })
                        by_key[(fmt, tuple(sched), mode)] = rows[-1]["state"]

            for mode in ("plain", "q4", "p4"):
                s64 = by_key[("bf16", (64,), mode)]
                s32_96 = by_key[("bf16", (32, 96), mode)]
                s96_32 = by_key[("bf16", (96, 32), mode)]
                schedule_gaps.append({
                    "model": model_name,
                    "mode": mode,
                    "gap_64_vs_32_96": max(abs(a - b) for a, b in zip(s64, s32_96)),
                    "gap_32_96_vs_96_32": max(abs(a - b) for a, b in zip(s32_96, s96_32)),
                })

        # Confirm naive 1.0 * B_N exceedance on non-commutative GDN_4D_B2 P4.
        b2_bf = next(r for r in s3_results if r["model"] == "GDN_4D_B2" and r["format"] == "bf16" and r["schedule"] == [64] and r["mode"] == "p4")
        b2_fp = next(r for r in s3_results if r["model"] == "GDN_4D_B2" and r["format"] == "fp16" and r["schedule"] == [8] and r["mode"] == "p4")
        require(b2_bf["max_linf_over_bound"] * 2 > 1.06 and b2_fp["max_linf_over_bound"] * 2 > 1.07, "GDN naive bound exceedance")

        controls = _verify_negative_controls(trace_map, witness, plan)

    return {
        "decimal_prec": PREC,
        "trace_bytes": sum(len(v) for v in trace_map.values()),
        "trace_files": actual_sizes,
        "entries_2d": len(s1_results),
        "entries_4d": len(s3_results),
        "all_envelopes_satisfied": True,
        "gdn_4d_b2_naive_1x_ratio": {
            "bf16": round(b2_bf["max_linf_over_bound"] * 2, 4),
            "fp16": round(b2_fp["max_linf_over_bound"] * 2, 4),
        },
        "schedule_gaps_bf16_131072": schedule_gaps,
        "controls_rejected": controls,
    }
