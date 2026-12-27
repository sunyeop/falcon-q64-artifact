#!/usr/bin/env bash
# Backward-compatible read-only check. The pinned archive supplies the
# original extraction script. Installing a translation is deliberately
# a separate, explicit operation in extract_full.sh.
set -euo pipefail
if [[ $# -gt 1 || ${1:---check} != --check ]]; then
    echo "usage: bash scripts/extract.sh [--check]" >&2
    exit 2
fi
exec bash "$(dirname "$0")/extract_full.sh" --check
