"""Independent midpoint brackets for direct vs FP32-staged writebacks."""
from fractions import Fraction


def require(ok, why):
    if not ok:
        raise ValueError(why)


def scan_single_step():
    """Verify all 32,768 top-binade (m, c) pairs for BF16 and FP16."""
    found = {}
    pairs_checked = 0
    for fmt, p, t in (("bf16", 8, 64), ("fp16", 11, 8)):
        h = 1 << (p - 1)
        scale = 1 << (24 - p)
        discrepancies = []
        for c in range(1, 2 * t + 1):
            den = 1 << (15 * c)
            loss = den - 32767 ** c
            for m in range(h + 1, 2 * h + 1):
                pairs_checked += 1
                gap = den - 2 * m * loss
                require(gap != 0 and 0 < m * loss < den, "outside adjacent-cell model")
                if abs(gap) * scale <= den:
                    a = m - int(gap < 0)
                    b = m - (m % 2)
                    if a != b:
                        discrepancies.append([m, c, a, b])
        found[fmt] = discrepancies
    require(found["bf16"] == [[193, 85, 193, 192]], "unexpected bf16 discrepancy")
    require(found["fp16"] == [], "unexpected fp16 discrepancy")
    require(pairs_checked == 32768, "unexpected single-step pair count")
    return {"bf16": found["bf16"], "fp16": found["fp16"], "pairs_checked": pairs_checked}


def million():
    """Exact Fraction replay of the million-token BF16 double-rounding witness."""
    schedule = [[63, 1344], [64, 14976], [85, 64]]
    require(sum(k for _, k in schedule) == 16384, "write budget mismatch")
    require(sum(k * w for w, k in schedule) == 1048576, "token length mismatch")
    a = Fraction(32767, 32768)
    x = y = 256
    first = None
    n = l = 0
    for width, count in schedule:
        gate = a ** width
        for i in range(count):
            old = (x, y)
            x = round(x * gate)
            y = round(Fraction(round(y * gate * 65536), 65536))
            require(128 <= x <= 256 and 128 <= y <= 256, "outside top binade")
            n += 1
            l += width
            if first is None and x != y:
                first = [n, l]
            if old == (x, y):
                n += count - i - 1
                l += (count - i - 1) * width
                break
    require((x, y) == (193, 192) and first == [16384, 1048576], "wrong first difference")
    for m, staged in ((193, False), (192, True)):
        gate = a ** 85
        z = round(Fraction(round(m * gate * 65536), 65536)) if staged else round(m * gate)
        require(m == z, "unstable barrier at c=85")
    return {
        "schedule": schedule,
        "states_in_256ths": [x, y],
        "first_distinct_write": first[0],
        "first_distinct_token": first[1],
        "endpoint_gap": "1/256",
        "cap": 85,
    }


def run_all():
    return {"single_step": scan_single_step(), "million_witness": million()}


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=2))
