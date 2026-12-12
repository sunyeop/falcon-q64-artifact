#!/bin/bash
# Memcheck traces of the main C library (see ct.py). Run from anywhere:
#   bash benchmarks/ct/ct.sh OUTDIR [--rounds N] [--allow-dirty]
# OUTDIR must lie outside the repository.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$1; shift
exec python3 -B "$HERE/ct.py" --out "$OUT" "$@"
