"""Independent certificate checker for direct vs FP32-staged BF16 writebacks."""
import copy
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path
import re

A = F(32767, 32768)
N, L = 16384, 1048576
LAST = 126 * 128
TOP = 1 << 133


def require(ok, label):
    if not ok:
        raise ValueError(label)


@lru_cache(maxsize=256)
def power(c):
    return A ** c


def quantize(n, shift, p, minimum):
    s = max(n.bit_length() - p - shift, minimum)
    q, r = divmod(n, 1 << (shift + s))
    q += (2 * r > 1 << (shift + s)) or (2 * r == 1 << (shift + s) and q % 2 == 1)
    return q << s


def value(i):
    q, r = divmod(i, 128)
    return (256 - r) << (125 - q) if i < LAST else 128


@lru_cache(maxsize=4096)
def cast(rank, c, stage):
    x = value(rank) << 16
    z = x * power(c).numerator
    d = 15 * c
    if stage:
        z = quantize(z, d, 24, 0)
        d = 0
    return quantize(z, d, 8, 16) >> 16


def cells(table):
    require(256 * (1 - power(128)) < 1, "skipped cell")
    require(len(table) == 128, "fee dimensions")
    for i, (f, g) in enumerate(table):
        require(65 <= f <= 128 and 65 <= g <= 128, "threshold range")
        for stage, cut in enumerate((f, g)):
            for rank in (i, LAST - 128 + i):
                require(
                    cast(rank, cut - 1, stage) == value(rank)
                    and cast(rank, cut, stage) == value(rank + 1),
                    "threshold bracket",
                )
        require(g <= f and (i == 127 or f <= table[i + 1][1]), "interlace")
    require(table[-1] == [128, 128], "end barrier")
    require([(i, r) for i, r in enumerate(table) if r[0] != r[1]] == [(63, [86, 85])], "alias classification")
    for stage in (0, 1):
        require(cast(LAST, 128, stage) == value(LAST), "floor")
    return 128 * 2 * 2 * 2 + 2


def midpoint():
    discrepancies = []
    for c in range(1, 129):
        gap = 1 - power(c)
        j = 1 // (2 * gap)
        for m in (j, j + 1):
            if 129 <= m <= 256:
                target = m * power(c)
                r = round(target)
                s = round(F(round(target * 65536), 65536))
                if r != s:
                    discrepancies.append([m, c, r, s])
        require(gap > F(1, 2 * 65536), "candidate isolation")
    require(discrepancies == [[193, 85, 193, 192]], "midpoint witness")
    return discrepancies


def run_schedule(rows, cap, expected=None):
    d = s = n = l = 0
    first = None
    for width, count in rows:
        require(type(width) is type(count) is int and 1 <= width <= cap and count >= 1, "width or count")
        for u in range(count):
            prev = (d, s)
            for stage, i in enumerate(prev):
                v = cast(i, width, stage)
                if v != value(i):
                    require(i < LAST and v == value(i + 1), "illegal jump")
                    if stage:
                        s += 1
                    else:
                        d += 1
            n += 1
            l += width
            if d != s and first is None:
                first = [n, l]
            if (d, s) == prev:
                n += count - u - 1
                l += width * (count - u - 1)
                break
        require(0 <= d <= s <= LAST, "rank order")
    if expected is not None:
        require((n, l) == expected, "budget")
    return {
        "d": d,
        "s": s,
        "N": n,
        "L": l,
        "first": first,
        "gap": str(F(value(d) - value(s), TOP)),
        "ratio": str(F(value(d), value(s))),
    }


def verify_witness_data(data):
    require(data["gate"] == [32767, 32768] and data["initial"] == 1, "gate")
    checks = cells(data["fees"])
    alias = midpoint()
    require(set(data["witness"]) == {"narrow", "middle", "sharp", "short", "growth"}, "coverage")
    for name, pair in data["witness"].items():
        cap = {"narrow": 84, "middle": 85}.get(name, 128)
        actual = run_schedule(pair["runs"], cap, None if name == "short" else (N, L))
        require(actual == pair["result"], "endpoint")
        if name in ("short", "sharp"):
            require((actual["d"], actual["s"], actual["gap"]) == (127, 255, "129/512"), "sharpness")
        if name == "short":
            require(actual["N"] == 255, "minimum writes")
        if name == "growth":
            require(actual["ratio"] == str(1 << 32), "amplifier")
        if name == "middle":
            require(actual["gap"] == "1/256", "middle regime")
        if name == "narrow":
            require(actual["gap"] == "0", "small regime")
    return {"midpoint": alias, "brackets": checks, "rows": len(data["witness"])}


def read_price_code(cell_lean_path):
    raw = Path(cell_lean_path).read_text("utf-8")
    digits = re.findall(r"def priceCode : Nat :=\s*([0-9]+)", raw)
    require(len(digits) == 1, "ambiguous price code")
    return int(digits[0]).to_bytes(128, "little")


def check_frontier(data, cell_lean_path):
    prices = data["fees"]
    require(bytes(d for d, _ in prices) == read_price_code(cell_lean_path), "Lean/Python thresholds")
    edges = []
    for d in range(255):
        j = d + 1 if d < 127 else (255 if d == 127 else d + 129)
        diff = F(value(d) - value(j), TOP)
        require(diff <= F(129, 512), "frontier too wide")
        if diff == F(129, 512):
            edges.append([d, j])
        if d < 254:
            following = d + 2 if d < 126 else (255 if d == 126 else d + 130)
            require(j + 1 <= following, "advancing frontier")
        require(prices[d % 128][0] <= prices[j % 128][1], "stationary frontier")
    require(edges == [[127, 255]] and value(255) * 512 == 129 * TOP and value(LAST) > 0, "unique maximum")
    return edges


def run_negative_controls(data):
    refused = []

    def negative(label, why, damage):
        broken = copy.deepcopy(data)
        damage(broken)
        try:
            verify_witness_data(broken)
        except ValueError as exc:
            require(str(exc) == why, f"unexpected control failure for {label}: {exc}")
            refused.append(label)
        else:
            raise ValueError(f"missed fault: {label}")

    negative("revert FP32 near tie", "threshold bracket", lambda x: x["fees"][63].__setitem__(1, 86))
    negative("lower direct threshold", "threshold bracket", lambda x: x["fees"][63].__setitem__(0, 85))
    negative("over cap", "width or count", lambda x: x["witness"]["short"]["runs"][1].__setitem__(0, 129))
    negative("one extra padding token", "budget", lambda x: x["witness"]["sharp"]["runs"][0].__setitem__(1, 13442))
    negative("forged first divergence", "endpoint", lambda x: x["witness"]["sharp"]["result"]["first"].__setitem__(0, 16384))
    negative("permute same multiset", "endpoint", lambda x: x["witness"]["short"]["runs"].reverse())
    negative("ratio doubled", "endpoint", lambda x: x["witness"]["growth"]["result"].__setitem__("ratio", str(1 << 33)))
    negative("off-by-one gate", "gate", lambda x: x["gate"].__setitem__(0, 32766))
    return refused


def run_all(witness_path, cell_lean_path):
    data = json.loads(Path(witness_path).read_text("ascii"))
    info = verify_witness_data(data)
    info["frontier_equality"] = check_frontier(data, cell_lean_path)
    info["controls_rejected"] = run_negative_controls(data)
    info["endpoints"] = {k: v["result"] for k, v in data["witness"].items()}
    return info
