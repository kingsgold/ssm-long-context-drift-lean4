#!/bin/sh
# Local entrypoint for light checks or one timeout-bounded remote job.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
ulimit -c 0
tool=$1
shift
case "$tool" in
    freeze|audit|cloud|unpack|sessions|confirm|kaggle|kstatus|check_proofs) ;;
    *) echo 'expected audit, freeze, cloud, unpack, sessions, confirm, kaggle, kstatus or check_proofs' >&2; exit 2 ;;
esac
exec env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 nice -n 10 \
    prlimit --as=3221225472 -- taskset -c 0 python3 -IBS "$tool.py" "$@"
