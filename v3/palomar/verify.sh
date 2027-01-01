#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == cache ]]; then
  lake exe cache get
fi

# Check the independent statement and solution with the pinned Lean toolchain.
lake comparator
# Run the additional kernel on exactly the declarations named in the config.
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
names=(DecimalPowers.most_steps DecimalPowers.individual)
for module in Challenge Solution; do
  lake env leanexport "$module" -- "${names[@]}" > "$out/$module.ndjson"
done
lake env con-ron --verified --jobs="${LEAN_NUM_THREADS:-8}" --compare \
  "$out/Challenge.ndjson" "$out/Solution.ndjson"
