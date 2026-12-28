#!/usr/bin/env bash
# Reruns every check. Needs lean 4.38.0-rc2 (with leanexport, leanchecker, con-leche, con-ron), Coq 8.18 and python3. A few minutes.
set -u; ROOT=$(cd "$(dirname "$0")" && pwd); mkdir -p "${1:-rerun_logs}"; OUT=$(cd "${1:-rerun_logs}" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cp "$ROOT"/lean/*.lean "$ROOT"/negative_tests/* "$ROOT"/compare/* "$ROOT"/rocq/*.v "$W"; cd "$W"; export LEAN_PATH=.; FAIL=0; : > "$OUT/SUMMARY.txt"
run(){ { echo "\$ $3"; timeout 1500 bash -c "$3"; c=$?; echo "[exit code $c]"; } > "$OUT/$1.log" 2>&1; c=$(tail -1 "$OUT/$1.log" | tr -dc 0-9)
 if { [ $2 = ok ] && [ $c = 0 ]; } || { [ $2 = fail ] && [ $c != 0 ] && [ $c != 124 ] && [ $c != 137 ]; }; then v=PASS; else v=FAIL; FAIL=1; fi; printf '%-28s expected %-4s exit %-3s %s\n' $1 $2 $c $v | tee -a "$OUT/SUMMARY.txt"; }
N="Cube.Law.general_spectrum Cube.Law.general_bound Cube.Law.general_realize Cube.Law.every_place_counts Cube.Law.complete_law_any_door Cube.Law.product_law Cube.Law.complete_law Cube.Law.never_five Cube.Law.never_twenty_seven Cube.Law.mersenne Cube.Law.three_iff Cube.Law.seven_iff Cube.Law.square_answer Cube.Law.cube_answer Cube.Law.four_answer Cube.Law.five_dimensions Cube.centre_is_empty"
run 00_versions ok 'lean --version; coqc --version'
run 08_base ok 'lean -o InfiniteRoads.olean InfiniteRoads.lean'
run 09_definitions ok 'lean -o SixteenDoors.olean SixteenDoors.lean'
run 10_product_law ok 'lean -o HypercubeLaw.olean HypercubeLaw.lean && echo compiled'
run 11_axioms ok 'lean AuditLaw.lean'
run 12_no_shortcuts fail 'grep -nE "sorry|admit|^axiom|native_decide|unsafe|implemented_by|debug\." HypercubeLaw.lean'
run 13_export ok "leanexport HypercubeLaw -- $N > full.ndjson && wc -c full.ndjson"
run 14_leanchecker ok 'leanchecker --from-export full.ndjson'
run 15_con_leche ok 'con-leche --verified --jobs=1 full.ndjson'
run 16_con_ron ok 'con-ron --verified full.ndjson'
run 20_false_condition fail 'lean F1_missing_condition.lean'
run 21_false_five fail 'lean F2_five_in_the_cube.lean'
run 22_false_seven fail 'lean F3_seven_in_three_dimensions.lean'
run 23_false_first_dimension fail 'lean F5_seven_too_early.lean'
run 30_same_place_rocq ok 'coqc -w -deprecated SamePlace.v'
run 31_no_shortcuts_rocq fail 'grep -nE "Admitted|admit\b|Axiom|Parameter|Conjecture|Hypothesis|Unset|Abort" SamePlace.v'
run 32_coqchk ok 'coqchk -silent -o SamePlace'
run 33_false_gap_of_one fail 'coqc -w -deprecated F4_gap_of_one.v'
run 40_same_positions ok "lean Table.lean > a.txt && coqc Table.v > b.txt && python3 -c \"import re;f=lambda n:[int(x) for x in re.findall(r'-?\\d+',open(n).read().split(':  list')[0].split(': list')[0])];a,b=f('a.txt'),f('b.txt');print(len(a),len(b));assert a==b and len(a)==2304;print('same')\""
[ $FAIL = 0 ] && echo "ALL CHECKS AS EXPECTED" | tee -a "$OUT/SUMMARY.txt" || echo "SOME CHECKS DID NOT BEHAVE AS EXPECTED" | tee -a "$OUT/SUMMARY.txt"; exit $FAIL
