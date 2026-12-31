# Million-Step SSM BF16/FP16 Numerical Drift Bounds and Double-Rounding Witness (Lean 4.36.0)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/ssm-long-context-drift-lean4>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Exact reachability bounds and formalization (`r03_pi`, 5 pure-Init Lean 4.36.0 modules / 16 theorems, 0 `sorry`/0 `native_decide`) for long-context chunk-wise SSM rounding drift:
- Under a final-state drift tolerance `<= 1/2` at length `1,000,000`, minimum chunk-width upper bounds are **BF16: 128** and **FP16: 16**.
- Captures a **1/256 BF16 double-rounding divergence** witness (FP32 intermediate rounded to 16-bit vs direct rounding across 32,768 single steps observed on GPU) embedded in the million-step chunk table (`Double.lean`).

## Honest Scope & Open Boundaries

Controlled numerical rounding witness and exact chunk table analysis — not an end-to-end LLM perplexity or throughput claim.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `77` (232,778 bytes uncompressed; `32` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=20 err=0, json_checked=7 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
