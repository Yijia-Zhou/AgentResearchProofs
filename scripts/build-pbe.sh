#!/usr/bin/env bash
# Run from any directory with Lean and Lake on PATH.
set -euo pipefail
cd "$(dirname "$0")/../pbe/lean"
lean --version | grep -F '0b77e12952ad39077d80d8bd6b66d601f225c321'
# Fetch only the transitive dependencies of the library's Mathlib imports.
mapfile -t modules < <(awk '/^public import Mathlib[.]/{print $3}' PBE/*.lean | LC_ALL=C sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
lake build
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean Audit.lean | tee "$out"
python3 -I ../../scripts/check.py --pbe-audit "$out"
