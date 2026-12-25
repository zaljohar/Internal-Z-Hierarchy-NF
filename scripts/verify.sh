#!/usr/bin/env bash
# Rebuild from scratch, then check in parallel: a replay of all declarations in a fresh kernel,
# a second kernel, the semantic tests and the axiom audit.
set -euo pipefail
cd "$(dirname "$0")/.."
rm -rf .lake/build
lake build 2>&1 | tee verification/build.log
if grep -nE "declaration uses .?sorry|error:" verification/build.log; then exit 1; fi

replay() {
  lake env leanchecker --fresh InternalZ > verification/kernel-replay.log 2>&1
  echo "kernel replay: PASS" | tee -a verification/kernel-replay.log
}
tests() {
  lake env lean --trust=0 Tests.lean > verification/tests.log 2>&1
  echo "semantic tests: PASS" | tee -a verification/tests.log
}
audit() {
  lake env lean --trust=0 Audit.lean > verification/axioms.log 2>&1
  python3 scripts/audit.py
}
# Second kernel (nanoda, in Rust), if the toolchain ships it.
second() {
  local bin tmp names
  bin="$(lean --print-prefix)/bin"
  if [ ! -x "$bin/nanoda_bin" ] || [ ! -x "$bin/leanexport" ]; then
    echo "second kernel: not available, skipped" | tee verification/nanoda.log; return 0
  fi
  tmp=$(mktemp -d)
  names=$(sed -n 's/^#print axioms //p' Audit.lean)
  # shellcheck disable=SC2086
  lake env "$bin/leanexport" InternalZ -- $names > "$tmp/all.export"
  printf '{"export_file_path":"%s","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":2,"nat_extension":true,"string_extension":true,"pp_declars":["IZ.main","IZ.con_main","IZ.nf_interprets_hz","IZ.hzb_interprets_nf","IZ.hartogs","IZ.Dir.boffa_to_hza","IZ.Dir.zf_to_hza","IZ.Dir.Sh.inf","IZ.Dir.sh_to_hza"],"pp_to_stdout":true,"print_success_message":true}' "$tmp/all.export" > "$tmp/config.json"
  "$bin/nanoda_bin" "$tmp/config.json" > verification/nanoda.log 2>&1
  grep "with no errors" verification/nanoda.log
  rm -r "$tmp"
}
pids=()
for job in replay tests audit second; do "$job" & pids+=($!); done
ok=0
for p in "${pids[@]}"; do wait "$p" || ok=1; done
if [ "$ok" -ne 0 ]; then echo "VERIFICATION FAILED"; exit 1; fi
echo "ALL CHECKS PASS"
