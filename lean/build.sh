#!/bin/zsh
# Compiles every module in import order with `lean -o`, then replays all of them with leanchecker.
# Needs the Mathlib dependency: run `lake exe cache get` once first.
set -e; cd "${0:A:h}"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
O=.lake/build/lib/lean
for m in $(python3 -c '
import re
seen=[]
def col(m):
    if m in seen or m.startswith("Mathlib"): return
    for d in re.findall(r"^import ([\w.]+)",open(m.replace(".","/")+".lean").read(),re.M): col(d)
    seen.append(m)
col("Audit"); print(" ".join(seen))'); do
  f="${m//.//}.lean"; mkdir -p "$O/$(dirname $f)"; echo "Building $m"
  lean -o "$O/${f%.lean}.olean" "$f" 2>&1 | grep -v 'designed for use with the module system' || true
  [[ -s "$O/${f%.lean}.olean" ]] || { echo "FAILED $m"; exit 1; }
done
leanchecker -v Kalai geometry Five extremal Six Wider Rank Audit 2>&1 | grep -v 'designed for use'
lean Audit.lean > audit-output.txt
