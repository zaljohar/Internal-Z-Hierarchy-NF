#!/usr/bin/env bash
# Generate site/ from the built project.  Run after `lake build` (or scripts/verify.sh).
set -euo pipefail
cd "$(dirname "$0")/../.."
if [ ! -d scripts/proofgraph/node_modules/@viz-js/viz ]; then
  npm ci --prefix scripts/proofgraph --ignore-scripts --no-audit --no-fund
fi
node --check scripts/proofgraph/explorer.js
lake env lean --trust=0 scripts/proofgraph/Extract.lean
python3 scripts/proofgraph/generate.py --project . --rows verification/proofgraph-rows.ndjson \
  --out site --repo "${GITHUB_REPOSITORY:-}" --sha "${GITHUB_SHA:-}" | tee verification/graph-audit.log
rm verification/proofgraph-rows.ndjson
