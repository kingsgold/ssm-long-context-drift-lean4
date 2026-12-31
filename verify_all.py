#!/usr/bin/env python3
"""Self-contained cold verifier for the SSM/linear-attention drift Lean 4.36.0 release."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

EMAIL_RE = re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")
ABS_PATH_RE = re.compile(
    r"(?:/[h]ome/|/[U]sers/|/[t]mp/|/[p]rivate/[t]mp/|[f]ile:///|[A-Za-z]:\\[U]sers\\)"
)
PRIVATE_IP_RE = re.compile(
    r"\b(?:10\.\d{1,3}|127\.\d{1,3}|192\.168|172\.(?:1[6-9]|2\d|3[01])|"
    r"100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7]))\.\d{1,3}\.\d{1,3}\b"
)
DISALLOWED_DIRS = {"__pycache__", ".git", ".lake", ".venv", "node_modules"}
DISALLOWED_SUFFIXES = {".bin", ".olean", ".o", ".so", ".pyc", ".pyo", ".a", ".exe", ".dll", ".dylib"}
MAX_FILE_BYTES = 2 * 1024 * 1024

LEAN_MODS = [
    "Budget",
    "Jump",
    "Whole",
    "Cross",
    "Double",
    "Cell",
    "Barrier",
    "Attain",
    "Bridge",
    "Q4Residual",
    "Q4Dynamics",
    "VectorDrift",
]
LEAN_IMPORTS = {
    "Budget": ["import Init"],
    "Jump": ["import Init"],
    "Whole": ["import Jump"],
    "Cross": ["import Budget"],
    "Double": ["import Init"],
    "Cell": ["import Init"],
    "Barrier": ["import Cell"],
    "Attain": ["import Barrier"],
    "Bridge": ["import Attain"],
    "Q4Residual": ["import Init"],
    "Q4Dynamics": ["import Q4Residual"],
    "VectorDrift": ["import Init"],
}
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN_LEAN_RE = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|run_tac|elab)\b")

EXPECTED_THEOREMS = [
    "Budget.bfWall", "Budget.fpWall", "Budget.nearest", "Budget.bf", "Budget.fp", "Budget.ranges", "Budget.exactBudget",
    "Jump.no_discount", "Whole.allCaps",
    "Cross.bfBand", "Cross.fpBand", "Cross.bfThreshold", "Cross.fpThreshold",
    "TwoRounds.side", "TwoRounds.counterexample", "TwoRounds.witness",
    "Cell.double_iff", "Cell.staged", "Cell.prices", "Cell.tariff", "Cell.interlace", "Cell.split", "Cell.noSkip", "Cell.floorHolds",
    "Barrier.stepLaw", "Barrier.invariant", "Barrier.watch", "Barrier.small", "Barrier.narrow", "Barrier.middleBound", "Barrier.antitone", "Barrier.sharpBound",
    "Attain.shortest", "Attain.spectrum", "Attain.growth",
    "Bridge.fine", "Bridge.local_interval", "Bridge.connection", "Bridge.equivTrace", "Bridge.worst", "Bridge.shortest", "Bridge.ratio",
    "Q4Residual.q4Interior_upper_bound", "Q4Residual.q4Interior_non_sat_bound", "Q4Residual.q4Interior_neg_no_sat",
    "Q4Residual.q4Interior_sat_exact_band", "Q4Residual.q4Interior_pos_sat_lower_bound", "Q4Residual.q4Carry_range_no_sat",
    "Q4Residual.q4Carry_upper_bound", "Q4Residual.q4Carry_lower_bound", "Q4Residual.q4Carry_buggy_no_reeval",
    "Q4Residual.p4_strictly_halves_worst_case",
    "Q4Dynamics.q4Stays_iff_carry_zero", "Q4Dynamics.p4Stays_iff_rne_zero", "Q4Dynamics.q4_bf16_decay_phase",
    "Q4Dynamics.q4_fp16_decay_phase", "Q4Dynamics.p4_bf16_decay_phase", "Q4Dynamics.p4_fp16_decay_phase",
    "Q4Dynamics.bf16_trap_fixed", "Q4Dynamics.bf16_exact_trap_barrier_all_N", "Q4Dynamics.q4Full_bf16_exceeds_trap",
    "Q4Dynamics.p4_bf16_escapes_trap", "Q4Dynamics.fp16_trap_fixed", "Q4Dynamics.fp16_exact_trap_barrier_all_N",
    "Q4Dynamics.p4_fp16_escapes_trap",
    "VectorDrift.cauchy_schwarz_sq", "VectorDrift.normSq_add_bound", "VectorDrift.readout_l1_linf", "VectorDrift.readout_l2_sq",
    "VectorDrift.gla_linf_contract", "VectorDrift.gla_l2_contract", "VectorDrift.gdn_energy_identity",
    "VectorDrift.gdn_l2_contract", "VectorDrift.gdn_instability_beta_gt_2", "VectorDrift.ssd_gla_multistep_linf_drift",
    "VectorDrift.gdn_multistep_l2_drift", "VectorDrift.gdn_d4_beta1_amplification", "VectorDrift.gdn_d4_beta2_amplification",
    "VectorDrift.gdn_d16_sqrt_d_amplification", "VectorDrift.chunk_recurrent_equiv", "VectorDrift.chunk_split_equiv",
    "VectorDrift.causal_prefix_invariance",
]

LEAN_NEGATIVE_CONTROLS = {
    "Fail65": "import Budget\nopen Budget\nexample : 2 * loss 256 65 < den 65 := by decide +kernel\n",
    "Fail9": "import Budget\nopen Budget\nexample : 2 * loss 2048 9 < den 9 := by decide +kernel\n",
    "Fail85": "import Double\nopen TwoRounds\nexample : staged 85 193 = direct 85 193 := by decide +kernel\n",
    "FailClause": "import Cell\nopen Cell\nexample : fee true 63 = fee false 63 := by decide +kernel\n",
    "FailLeft": "import Cell\nopen Cell\nexample : lhs 193 85 > rhs true 193 85 := by decide +kernel\n",
    "FailStrict": "import Barrier\nopen Barrier\nexample : gap 127 255 < maxGap := by decide +kernel\n",
    "FailMissing": "import Barrier\nopen Barrier\nexample : move true 63 85 = 63 := by decide +kernel\n",
    "FailDrift": "import Barrier\nopen Barrier\nexample : units 4095 = 2^31 * units 8191 := by decide +kernel\n",
    "NC_Q4Cutoff": "import Q4Dynamics\nopen Q4Dynamics\ntheorem bad : Q4Stays 8 9 := by\n  exact (q4_bf16_decay_phase 9).mpr (by decide)\n",
    "NC_Q4TightViolation": "import Q4Residual\nopen Q4Residual\ntheorem bad : 2 * Int.natAbs (8 * (10 : Int) - q4Interior (8 * (10 : Int)) 10 * 10) <= 10 := by\n  decide +kernel\n",
    "NC_Q4TrapEscape": "import Q4Dynamics\nopen Q4Dynamics\ntheorem bad : q4Full 4096 (stepNum 4096 64 3591) (32768 ^ 64) = 3592 := by\n  have h := bf16_trap_fixed.2.2.2.2\n  omega\n",
    "NC_GDNInstability": "import VectorDrift\nopen VectorDrift\ntheorem bad : normSq (gdnApply 2 5 [1, 1] [1, 1]) <= 2 * 2 * normSq [1, 1] := by\n  decide +kernel\n",
    "NC_GDNLinfContract": "import VectorDrift\nopen VectorDrift\ntheorem bad : linf (gdnApply 4 1 [1, 1, 1, 1] [2, -2, -2, -2]) <= 4 * linf [2, -2, -2, -2] := by\n  decide +kernel\n",
}


def need(cond, message):
    if not cond:
        raise ValueError(message)


def check_hygiene(root):
    file_count = 0
    max_bytes = 0
    for dirpath, dirnames, filenames in os.walk(root):
        for dname in dirnames:
            need(dname not in DISALLOWED_DIRS, f"disallowed directory: {dname}")
            need(not (Path(dirpath) / dname).is_symlink(), f"symlink directory: {dname}")
        for fname in sorted(filenames):
            fpath = Path(dirpath) / fname
            rel = fpath.relative_to(root).as_posix()
            need(not fpath.is_symlink(), f"symlink file: {rel}")
            low = fname.lower()
            need(low != "status.md" and not low.startswith("readme_for_"), f"disallowed file: {rel}")
            need(fpath.suffix.lower() not in DISALLOWED_SUFFIXES, f"disallowed suffix: {rel}")
            size = fpath.stat().st_size
            need(size <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel}")
            raw = fpath.read_bytes()
            if fpath.suffix == ".lean":
                text = raw.decode("utf-8")
            else:
                need(all(b < 128 for b in raw), f"non-ASCII byte in: {rel}")
                text = raw.decode("ascii")
            need(not EMAIL_RE.search(text), f"email pattern in: {rel}")
            need(not ABS_PATH_RE.search(text), f"absolute path pattern in: {rel}")
            need(not PRIVATE_IP_RE.search(text), f"private IP pattern in: {rel}")
            file_count += 1
            if size > max_bytes:
                max_bytes = size
    return {"files_scanned": file_count, "max_file_bytes": max_bytes, "issues": 0}


def verify_lean():
    with tempfile.TemporaryDirectory(prefix="s09_lean_") as tmp:
        dest = Path(tmp)
        lib_dir = dest / ".lake" / "build" / "lib" / "lean"
        lib_dir.mkdir(parents=True)
        src_dir = ROOT / "lean"
        for fname in ["lean-toolchain", "lakefile.toml"] + [m + ".lean" for m in LEAN_MODS]:
            shutil.copyfile(src_dir / fname, dest / fname)

        env = os.environ.copy()
        env.pop("LEAN_NUM_THREADS", None)
        env.update(
            MIMALLOC_ARENA_RESERVE="16384",
            OMP_NUM_THREADS="1",
            LEAN_THREADS="1",
            LEAN_STACK_SIZE_KB="8192",
            MALLOC_ARENA_MAX="1",
            LEAN_PATH=str(lib_dir),
        )

        ver = subprocess.run(["lean", "--version"], cwd=dest, env=env, capture_output=True, text=True, check=True)
        need("version 4.36.0" in (ver.stdout + ver.stderr), "expected Lean 4.36.0")

        axioms_by_theorem = {}
        scoped_options = []
        for mod in LEAN_MODS:
            text = (dest / f"{mod}.lean").read_text("utf-8")
            imports = re.findall(r"^import .+$", text, re.M)
            need(imports == LEAN_IMPORTS[mod], f"unexpected imports in {mod}: {imports}")
            need(not FORBIDDEN_LEAN_RE.search(text), f"forbidden Lean construct in {mod}")
            opts = re.findall(r"\bset_option\b[^\n]*", text)
            if mod == "Cell":
                need(opts == ["set_option maxRecDepth 4096 in"], f"unexpected set_option in Cell: {opts}")
                scoped_options.extend(f"{mod}: {o}" for o in opts)
            else:
                need(opts == [], f"unexpected set_option in {mod}: {opts}")

            proc = subprocess.run(
                ["lean", "-j1", "-s8192", "-M1536", "-o", str(lib_dir / f"{mod}.olean"), f"{mod}.lean"],
                cwd=dest,
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
            )
            out = proc.stdout + proc.stderr
            need(proc.returncode == 0 and "sorryAx" not in out and "warning:" not in out.lower(), f"Lean build failed for {mod}: {out[-800:]}")
            for line in out.splitlines():
                m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
                if m:
                    ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
                    need(set(ax) <= ALLOWED_AXIOMS, f"disallowed axiom in {m.group(1)}: {ax}")
                    axioms_by_theorem[m.group(1)] = sorted(ax)
                m0 = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
                if m0:
                    axioms_by_theorem[m0.group(1)] = []

        missing = [t for t in EXPECTED_THEOREMS if t not in axioms_by_theorem]
        need(not missing, f"missing theorem axiom checks: {missing}")

        for mod in LEAN_MODS:
            rep = subprocess.run(
                ["lake", "env", "leanchecker", "-v", mod],
                cwd=dest,
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
            )
            rout = rep.stdout + rep.stderr
            need(rep.returncode == 0 and f"replaying {mod}" in rout, f"leanchecker failed for {mod}: {rout[-600:]}")

        nc_rejected = []
        for name, src in LEAN_NEGATIVE_CONTROLS.items():
            nc_file = dest / f"{name}.lean"
            nc_file.write_text(src, "utf-8")
            proc = subprocess.run(
                ["lake", "env", "lean", "-j1", "-s8192", "-M1536", f"{name}.lean"],
                cwd=dest,
                env=env,
                capture_output=True,
                text=True,
                timeout=90,
            )
            need(proc.returncode == 1, f"Lean negative control accepted: {name}")
            nc_rejected.append(name)

    return {
        "lean_version": "4.36.0",
        "modules_replayed": len(LEAN_MODS),
        "modules": LEAN_MODS,
        "theorems_checked": len(EXPECTED_THEOREMS),
        "axioms_used": sorted({a for vals in axioms_by_theorem.values() for a in vals}),
        "scoped_options": scoped_options,
        "controls_rejected": nc_rejected,
    }


def verify_all():
    hygiene = check_hygiene(ROOT)
    lean = verify_lean()

    dr = runpy.run_path(str(ROOT / "python" / "double_rounding_check.py"))["run_all"]()
    staged = runpy.run_path(str(ROOT / "python" / "staged_verify.py"))["run_all"](
        ROOT / "data" / "r04_witness.json", ROOT / "lean" / "Cell.lean"
    )

    eng = runpy.run_path(str(ROOT / "python" / "trace_engine.py"))
    ver = runpy.run_path(str(ROOT / "python" / "trace_verify.py"))
    with tempfile.TemporaryDirectory(prefix="s09_traces_") as tmp:
        gen = eng["produce_to_dir"](
            ROOT / "data" / "r05_plan.json",
            ROOT / "python" / "causal_step.py",
            Path(tmp),
        )
        tver = ver["verify_generated"](
            ROOT / "data" / "r05_plan.json",
            Path(tmp),
            ROOT / "data" / "r05_reference_snapshots.json",
        )
    safety = eng["run_safety"](ROOT / "data" / "r05_plan.json", ROOT / "python" / "causal_step.py")
    need(safety["max_abs_delta"] == 0.0, "nonzero causality delta")
    need(gen["total_trace_bytes"] == tver["trace_bytes"] == 15896128, "trace byte total mismatch")

    total_controls = (
        len(lean["controls_rejected"])
        + len(staged["controls_rejected"])
        + len(tver["controls_rejected"])
        + len(safety["controls_rejected"])
    )
    need(total_controls == 36, f"expected 36 negative controls, got {total_controls}")

    return {
        "all_passed": True,
        "hygiene": hygiene,
        "lean": lean,
        "double_rounding": dr,
        "staged_bf16": {
            "midpoint": staged["midpoint"],
            "brackets": staged["brackets"],
            "rows": staged["rows"],
            "frontier_equality": staged["frontier_equality"],
            "endpoints": staged["endpoints"],
            "controls_rejected": staged["controls_rejected"],
        },
        "traces_recomputed": tver,
        "causality": safety,
        "controls_rejected_total": total_controls,
    }


def main():
    parser = argparse.ArgumentParser(description="Cold verifier for SSM/linear-attention drift release.")
    parser.add_argument("--json", type=Path, help="Optional path to write JSON report.")
    args = parser.parse_args()
    report = verify_all()
    payload = json.dumps(report, indent=2) + "\n"
    if args.json is not None:
        args.json.write_text(payload, "ascii")
    else:
        sys.stdout.write(payload)


if __name__ == "__main__":
    main()
