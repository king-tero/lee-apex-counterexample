#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "${1:?supply the path to the extracted repository}" && pwd)
tools=$(cd "${2:?supply a build directory}" && pwd)
mkdir -p "${3:?supply a directory for outputs}"
result=$(cd "$3" && pwd)
exporter="$tools/lean4export/.lake/build/bin/lean4export"
ron="$tools/con-ron/target/release/con-ron"
nano="$tools/nanoda_lib/target/release/nanoda_bin"
cd "$root/lean"
lean --version | grep -F 'version 4.34.1'
lake build > "$result/build.log" 2>&1
tail -1 "$result/build.log"
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean > "$result/statements.txt"
cmp "$result/statements.txt" "$here/report/statements.txt"
awk '$1=="#print" && $2=="axioms" {print $3}' Checks.lean > "$result/targets.txt"
cmp "$result/targets.txt" "$here/targets.txt"
mapfile -t targets < "$result/targets.txt"
mapfile -t flags < <(sed 's/^/--constant=/' "$result/targets.txt")
lake env "$exporter" Apex -- "${targets[@]}" > "$result/r27.2.ndjson"
lake env "$exporter" Apex -- Apex.row_card > "$result/control.ndjson"
"$ron" --verified --jobs=4 --olean --search-path="$(lake env printenv LEAN_PATH)" \
    "${flags[@]}" Apex 2>&1 | tee "$result/olean.log"
cd "$result"
sha256sum --strict -c "$here/export.sha256"
python3 -B "$here/coverage.py" r27.2.ndjson targets.txt | tee coverage.log
"$ron" --verified --jobs=4 r27.2.ndjson 2>&1 | tee con-ron.log
"$nano" "$here/nanoda.json" 2>&1 | tee nanoda.log
grep -Eq '^Checked [0-9]+ declarations with no errors$' nanoda.log
python3 -B "$here/negative.py" "$ron" "$nano" "$here/nanoda.json" | tee control.log

