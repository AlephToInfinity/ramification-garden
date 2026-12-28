#!/usr/bin/env bash
# Reruns every check. Usage: ./verify.sh [OUTPUT_DIR]   (default: rerun_logs)
# Needs on PATH: lean 4.38.0-rc2 (with leanexport, leanchecker, con-leche, con-ron), Coq 8.18.0, node.
set -u
ROOT=$(cd "$(dirname "$0")" && pwd); mkdir -p "${1:-rerun_logs}"; OUT=$(cd "${1:-rerun_logs}" && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
mkdir "$W/l" "$W/r"; cp "$ROOT"/lean/*.lean "$ROOT"/negative_tests/*.lean "$ROOT"/compare/*.lean "$W/l"; cp "$ROOT"/rocq/*.v "$ROOT"/compare/*.v "$W/r"; cp "$ROOT"/compare/*.js "$W"
export LEAN_PATH=.; FAIL=0; : > "$OUT/SUMMARY.txt"
run() { # run NAME EXPECT(ok|fail) FOLDER COMMAND
  local name=$1 want=$2 cmd=$4 code verdict; cd "$W/$3"
  { echo "\$ $cmd"; bash -c "$cmd"; code=$?; echo "[exit code $code]"; } > "$OUT/$name.log" 2>&1
  code=$(tail -1 "$OUT/$name.log" | tr -dc 0-9)
  if { [ $want = ok ] && [ "$code" = 0 ]; } || { [ $want = fail ] && [ "$code" != 0 ]; }; then verdict=PASS; else verdict=FAIL; FAIL=1; fi
  printf '%-32s expected %-4s exit %-3s %s\n' "$name" $want "$code" $verdict | tee -a "$OUT/SUMMARY.txt"
}
run 00_versions          ok   l 'lean --version; coqc --version; node --version'
run 10_lean_compile      ok   l 'lean -o InfiniteRoads.olean InfiniteRoads.lean && echo compiled'
run 11_lean_axioms       ok   l 'lean Audit.lean'
run 12_lean_no_sorry     fail l 'grep -nE "sorry|admit|^axiom|native_decide|unsafe|implemented_by|debug\." InfiniteRoads.lean'
run 13_lean_export       ok   l 'leanexport InfiniteRoads > full.ndjson && wc -c full.ndjson'
run 14_leanchecker       ok   l 'leanchecker --from-export full.ndjson'
run 15_con_leche         ok   l 'con-leche --verified full.ndjson'
run 16_con_ron           ok   l 'con-ron --verified full.ndjson'
run 20_false_V1          fail l 'lean V1_open_at_most_two.lean'
run 21_false_V2          fail l 'lean V2_folded_repeat_allowed.lean'
run 22_false_V3          fail l 'lean V3_open_exactly_three.lean'
run 23_refutations       ok   l 'lean Refutations.lean'
run 30_rocq_compile      ok   r 'coqc -w -deprecated Roads.v && coqc -w -deprecated Meetings.v && coqc -w -deprecated RoadsReal.v && echo compiled'
run 31_rocq_axioms       ok   r 'coqc Audit.v'
run 32_rocq_no_admitted  fail r 'grep -nE "Admitted|admit\b|Axiom|Parameter|Conjecture|Hypothesis|Unset|Abort" Roads.v Meetings.v RoadsReal.v'
run 33_coqchk            ok   r 'coqchk -silent -o Roads Meetings RoadsReal'
run 40_tables            ok   . '(cd l && lean --run Table.lean) > lean_table.txt && (cd r && coqc Table.v) > rocq_table.txt && wc -l lean_table.txt'
run 41_same_as_the_garden ok  . 'node compare.js'
[ $FAIL = 0 ] && echo "ALL CHECKS AS EXPECTED" | tee -a "$OUT/SUMMARY.txt" || echo "SOME CHECKS DID NOT BEHAVE AS EXPECTED" | tee -a "$OUT/SUMMARY.txt"
exit $FAIL
