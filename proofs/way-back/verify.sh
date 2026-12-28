#!/usr/bin/env bash
# Reruns every NMA53 check. Usage: ./verify.sh [OUTPUT_DIR]   (default: rerun_logs)
# Needs on PATH: lean 4.38.0-rc2 (with leanexport, leanchecker, con-leche, con-ron), Coq 8.18.0, python3.
set -u
ROOT=$(cd "$(dirname "$0")" && pwd); mkdir -p "${1:-rerun_logs}"; OUT=$(cd "${1:-rerun_logs}" && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cp "$ROOT"/lean/*.lean "$ROOT"/negative_tests/*.lean "$ROOT"/rocq/*.v "$ROOT"/python/*.py "$W"; cd "$W"
export LEAN_PATH=.; FAIL=0; : > "$OUT/SUMMARY.txt"
run() { # run NAME EXPECT(ok|fail) COMMAND
  local name=$1 want=$2 cmd=$3 code verdict
  { echo "\$ $cmd"; bash -c "$cmd"; code=$?; echo "[exit code $code]"; } > "$OUT/$name.log" 2>&1
  code=$(tail -1 "$OUT/$name.log" | tr -dc 0-9)
  if { [ $want = ok ] && [ "$code" = 0 ]; } || { [ $want = fail ] && [ "$code" != 0 ]; }; then verdict=PASS; else verdict=FAIL; FAIL=1; fi
  printf '%-34s expected %-4s exit %-3s %s\n' "$name" $want "$code" $verdict | tee -a "$OUT/SUMMARY.txt"
}
run 00_versions            ok   'lean --version; coqc --version; python3 --version'
run 10_lean_starter        ok   'lean Starter_NoMathlib.lean'
run 11_lean_full_axioms    ok   'lean -o NMA53_Full.olean NMA53_Full.lean'
run 12_lean_no_sorry       fail 'grep -nE "sorry|admit|^axiom|native_decide|unsafe|implemented_by|debug\." NMA53_Full.lean'
run 13_lean_export         ok   'leanexport NMA53_Full > full.ndjson && wc -c full.ndjson'
run 14_leanchecker_WRONG_CALL fail 'leanchecker NMA53_Full'
run 15_leanchecker         ok   'leanchecker --from-export full.ndjson'
run 16_con_leche           ok   'con-leche --verified full.ndjson'
run 17_con_ron             ok   'con-ron --verified full.ndjson'
run 20_false_V1            fail 'lean V1_cross_mode_without_legality.lean'
run 21_false_V2            fail 'lean V2_door_legality_reversed.lean'
run 22_false_V3            fail 'lean V3_bet_direction_changed.lean'
run 23_refutations         ok   'lean Refutations.lean'
run 30_rocq_compile        ok   'coqc NMA53.v && coqc NMA53_Real.v && coqc NMA53_Bridge.v && echo compiled'
run 31_rocq_axioms         ok   'coqc Audit.v'
run 32_rocq_no_admitted    fail 'grep -nE "Admitted|admit\b|Axiom|Parameter|Conjecture|Hypothesis|Unset" NMA53.v NMA53_Real.v NMA53_Bridge.v'
run 33_coqchk_main         ok   'coqchk -silent -o NMA53 NMA53_Bridge'
run 34_coqchk_real         ok   'coqchk -silent -o NMA53_Real'
run 40_python_nma52_checks ok   'python3 nma52_checks.py'
run 41_python_vs_lean      ok   'lean --run CompareTable.lean > lean_table.txt && python3 compare_lean.py lean_table.txt'
run 42_python_vs_rocq      ok   'coqc CompareTable.v > rocq_table.txt && python3 compare_rocq.py rocq_table.txt'
cp lean_table.txt rocq_table.txt "$OUT" 2>/dev/null
[ $FAIL = 0 ] && echo "ALL CHECKS AS EXPECTED" | tee -a "$OUT/SUMMARY.txt" || echo "SOME CHECKS DID NOT BEHAVE AS EXPECTED" | tee -a "$OUT/SUMMARY.txt"
exit $FAIL
