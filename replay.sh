#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -f SHA256SUMS ]]; then
  if command -v shasum >/dev/null; then shasum -a 256 -c SHA256SUMS >/dev/null
  else sha256sum -c SHA256SUMS >/dev/null; fi
fi
if [[ -z "${LEAN_PATH:-}" ]]; then
  exec lake env bash "$0"
fi
lean --version | grep -q 'version 4.8.0,'
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$scratch:$LEAN_PATH"
for mod in Equilibrium Existence Queue Dynamic Cliff Design; do
  echo "Lean 4.8.0 | $mod"
  lean -o "$scratch/$mod.olean" "$mod.lean" > "$scratch/log" 2>&1 || { cat "$scratch/log"; exit 1; }
  cat "$scratch/log"
  if grep -Eq 'sorryAx|warning:|error:' "$scratch/log"; then exit 1; fi
done
python3 checks.py
