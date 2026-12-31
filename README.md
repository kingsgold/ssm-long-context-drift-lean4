# Formalized Numerical Drift Bounds for SSM and Linear Attention State Writebacks (Lean 4.36.0)

Author: Zining Li (Independent Researcher)
License: MIT (see `LICENSE`)

This repository packages 12 pure-`Init` Lean 4.36.0 modules (82 audited theorems, zero Mathlib, zero `sorry`, zero `native_decide`, zero `axiom`) and pure-stdlib Python 3 verification scripts for finite-precision state writeback drift in State Space Models (SSD), Gated Linear Attention (GLA), and Gated Delta Networks (GDN).

## Verified Components

1. **Fixed Write-Budget Thresholds and Double Rounding (5 Lean modules, 16 theorems):**
   `Budget.lean`, `Jump.lean`, `Whole.lean`, `Cross.lean`, and `Double.lean`.
   At length `L = 1,048,576` with gate `a = 32767/32768`, reaching state `<= 1/2` requires minimum chunk-width cap `128` for BF16 (`N = 16,384`) and `16` for FP16 (`N = 131,072`). The single-step scan across all `32,768` top-binade `(m, c)` pairs finds one BF16 direct-vs-FP32-staged discrepancy `(193, 85)` and zero FP16 discrepancies, extending to an endpoint gap of `1/256` at `L = 1,048,576`.

2. **Three-Regime Maximum Gap Between Direct and FP32-Staged BF16 Writebacks (4 Lean modules, 26 theorems):**
   `Cell.lean`, `Barrier.lean`, `Attain.lean`, and `Bridge.lean`.
   On identical chunk schedules (`N = 16,384`, `L = 1,048,576`, `a = 32767/32768`, initial state `1`), the exact maximum absolute difference between direct BF16 and FP32-staged BF16 is:
   - `C in [64, 84]`: `0` (`narrow`)
   - `C in [85, 127]`: `1/256` (`middle`)
   - `C = 128`: `129/512` (`sharp`, also achieved in `N = 255`, `L = 29,761`)
   - Unbounded relative ratio witness (`growth`): `2^32 = 4,294,967,296` at ranks `(4095, 8191)`.
   Scoped option disclosure: `Cell.lean` uses one theorem-scoped `set_option maxRecDepth 4096 in` solely for the kernel check of `Cell.prices`. No global `set_option` appears in any module.

3. **Q4 vs P4 Residual Coding and Arbitrary-Dimension Vector Drift (3 Lean modules, 40 theorems):**
   `Q4Residual.lean`, `Q4Dynamics.lean`, and `VectorDrift.lean`.
   - Tight 4-bit residual bounds (`U_loc/16` interior, `U_loc/32` non-saturating, saturation band `(7.5s, 8s]`, carry range `{-4..0}`, `8x` violation when omitting post-carry `ulp` re-evaluation, and strict `2x` improvement for same-byte 5-byte/pair packed `P4`).
   - Exact decay stagnation cutoffs (BF16: `Q4 c <= 8` vs `P4 c <= 4`; FP16: `Q4 c <= 1` vs `P4 c = 0`) and perpetual `q4Full` saturation traps (BF16 `3591/4096`, FP16 `28679/32768`) versus `P4` escape to `15/16`.
   - Arbitrary-dimension `VectorDrift` bounds: dimension-free `l_inf` envelope for SSD/GLA, GDN energy identity and `beta ||k||_2^2 = 2` stability cliff, `sqrt(d)` multi-step envelope for non-commutative GDN (`d = 4` and `d = 16` five-step Householder witnesses), chunk-recurrent equivalence, and causal prefix invariance.

## Scope and Limitations

- All proofs and checks govern exact rational and integer-lattice arithmetic models with round-to-nearest-even (including subnormals).
- This release contains no GPU kernel latency benchmarks, no full-model training or perplexity claims, and no end-to-end hardware FMA/transcendental instruction proofs.
- On 2D GDN (`L = 1,048,576`), `P4` ties `Q4` in state `l_inf` (`0.995x` BF16, `1.000x` FP16) while cutting readout error (`1.322x`, `1.331x`). On 4D `GDN_4D_B2` (`L = 131,072`), `P4` cuts state `l_inf` by `7.84x` (BF16) and `12.50x` (FP16) versus `Q4`, and `88.21x` / `83.90x` versus `plain`.

## Pure-Source Verification (Zero Shipped Binaries)

No `.bin` trace files or `.olean` build artifacts ship in this archive. `verify_all.py` recompiles all 12 Lean modules in a temporary directory, checks all 82 theorem axiom lists against `{Classical.choice, Quot.sound, propext}`, replays every module with `lake env leanchecker -v`, regenerates all `15,896,128` trace bytes on the fly from pure-source Python, verifies every byte with an independent stdlib-only 160-digit `decimal` checker, checks `72` causal suffix-perturbation paths (`494,520` prefix rows and `98,280` truncation rows with `0.0` delta), and verifies rejection of `36/36` destructive negative controls (`13` Lean + `8` staged + `6` numeric + `9` AST/causality).

Requirements: Lean `4.36.0` (with `lake` and `leanchecker`) and Python `3.10+` (standard library only; zero third-party packages).

```bash
env -i PATH="/path/to/lean-v4.36.0/bin:/usr/bin:/bin" \
  MIMALLOC_ARENA_RESERVE=16384 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 -IB verify_all.py
```

Or run `bash reproduce_all.sh`. Keep `LEAN_NUM_THREADS` unset and pass `MIMALLOC_ARENA_RESERVE=16384` so `leanchecker` runs cleanly under `env -i`.
