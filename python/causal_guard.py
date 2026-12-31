"""Strict AST whitelist guard for causal 4D vector-state step & writeback."""
import ast
from types import SimpleNamespace

EXPECTED = ast.dump(ast.parse("""
def step_vec(s, p):
    x0, x1, x2, x3 = s
    g0, g1, g2, g3 = p.gate
    k0, k1, k2, k3 = p.key
    x0, x1, x2, x3 = g0 * x0, g1 * x1, g2 * x2, g3 * x3
    corr = p.value if p.beta is None else p.beta * (p.value - k0 * x0 - k1 * x1 - k2 * x2 - k3 * x3)
    return x0 + k0 * corr, x1 + k1 * corr, x2 + k2 * corr, x3 + k3 * corr

def residual4(x, hi, unit):
    return max(-8, min(7, round((x - hi) / unit)))

def advance_vec(state, p, due, step_fn, write_fn):
    s = step_fn(state, p)
    word = b''
    if due:
        word, s = write_fn(s)
    q0, q1, q2, q3 = p.query
    x0, x1, x2, x3 = s
    return s, q0 * x0 + q1 * x1 + q2 * x2 + q3 * x3, word
"""))


class GuardError(ValueError):
    pass


def checked(source):
    tree = ast.parse(source)
    if ast.dump(tree) != EXPECTED:
        raise GuardError("causal AST whitelist mismatch")
    scope = {"__builtins__": {"max": max, "min": min, "round": round}}
    exec(compile(tree, "<checked-causal-step>", "exec"), scope)
    return SimpleNamespace(
        step_vec=scope["step_vec"],
        residual4=scope["residual4"],
        advance_vec=scope["advance_vec"],
    )
