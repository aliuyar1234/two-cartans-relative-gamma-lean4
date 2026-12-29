#!/usr/bin/env bash
# Run from a fresh checkout with Git, Elan and the pinned dependencies available.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

run_check() {
  printf '\n[UTC %s] running' "$(date -u '+%F %T')"
  printf ' %q' "$@"
  printf '\n'
  if [ -x /usr/bin/time ] && [ "$(uname -s)" = Linux ]; then
    /usr/bin/time -f 'elapsed=%e sec, peak RSS=%M KiB, exit=%x' "$@"
  else
    "$@"
  fi
}

manifest() {
  awk '/^<!-- BEGIN SHA256 -->$/ {active=1; next}
       /^<!-- END SHA256 -->$/ {active=0}
       active && /^[0-9a-f]+  / {print; n++}
       END {if (n != 58) exit 1}' VERIFICATION.md
}

if command -v sha256sum >/dev/null 2>&1; then
  manifest | sha256sum -c -
else
  manifest | shasum -a 256 -c -
fi
run_check lake env lean --version
run_check lake build
run_check lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
run_check lake env lean -DautoImplicit=false -DwarningAsError=true CheckType.lean
run_check lake env leanchecker --fresh --verbose Audit
printf '\n[UTC %s] all replay steps passed\n' "$(date -u '+%F %T')"
