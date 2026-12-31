#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if ! command -v lean >/dev/null 2>&1 && [ -n "${HOME:-}" ] && [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]; then
  export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
fi
exec env -u LEAN_NUM_THREADS MIMALLOC_ARENA_RESERVE=16384 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -IB verify_all.py "$@"
