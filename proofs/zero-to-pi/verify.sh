#!/usr/bin/env bash
# Reruns every check. Needs Lean 4.38.0-rc2 (with leanexport, leanchecker, con-leche, con-ron), Mathlib at the commit in MATHLIB_COMMIT.txt
# with Mathlib.Analysis.Complex.Basic, Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic, Mathlib.Analysis.SpecificLimits.Basic and Mathlib.Tactic.LinearCombination built,
# node, and Python 3 with numpy and scipy. Set LEAN_PATH to Mathlib and its packages first. Inside Mathlib: lake env printenv LEAN_PATH
# Usage: ./verify.sh [folder for the new logs]
set -u; R=$(cd "$(dirname "$0")" && pwd); export R; mkdir -p "${1:-rerun_logs}"; O=$(cd "${1:-rerun_logs}" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; F=0
cp "$R"/lean/*.lean "$R"/negative_tests/*.lean "$R"/names "$W"; cd "$W"; export LEAN_PATH="${LEAN_PATH:-}:$W" PYTHONDONTWRITEBYTECODE=1; : > "$O/SUMMARY.txt"
run(){ { echo "\$ $3"; timeout 1500 bash -c "$3"; c=$?; echo "[exit code $c]"; } > "$O/$1.log" 2>&1; c=$(tail -1 "$O/$1.log" | tr -dc 0-9)
 if { [ $2 = ok ] && [ $c = 0 ]; } || { [ $2 = fail ] && [ $c = 1 ]; }; then v=PASS; else v=FAIL; F=1; fi; printf '%-34s expected %-4s exit %-3s %s\n' $1 $2 $c $v | tee -a "$O/SUMMARY.txt"; }
run 00_version ok 'lean --version'
i=0; for f in CubeBreath BreathEnds InwardMeeting FiniteLeap; do i=$((i+1)); run 0${i}_$f ok "lean -o $f.olean $f.lean && echo compiled"; done
run 10_statements_and_axioms ok 'lean Audit.lean > a.txt; cat a.txt; ! grep "depends on axioms" a.txt | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" && [ $(grep -c "axioms" a.txt) = 20 ]'
run 11_no_shortcuts fail 'grep -nE "sorry|admit |^axiom|native_decide|unsafe|implemented_by|debug\." CubeBreath.lean BreathEnds.lean InwardMeeting.lean FiniteLeap.lean'
run 12_export ok 'lean --version >/dev/null; echo "import InwardMeeting
import FiniteLeap" > All.lean; lean -o All.olean All.lean && leanexport All -- $(cat names) > full.ndjson && wc -c full.ndjson'
run 13_leanchecker ok 'leanchecker --from-export full.ndjson'
run 14_con_leche ok 'con-leche --verified --jobs=1 full.ndjson'
run 15_con_ron ok 'con-ron --verified full.ndjson'
i=20; for t in F1_meetings_never_even_at_the_ends F2_larger_inward_room F3_room_without_the_road_rule F4_no_road_rule_at_all F5_outward_smaller_than_it_is F6_meeting_on_a_line F7_smaller_petals_overlap; do i=$((i+1)); run ${i}_$t fail "lean $t.lean"; done
i=30; for t in hinge cube_breath leap_and_meetings single_wheels four_letters; do i=$((i+1)); run ${i}_$t ok "python3 \$R/checks/$t.py"; done
[ $F = 0 ] && echo "ALL CHECKS AS EXPECTED" | tee -a "$O/SUMMARY.txt" || echo "SOMETHING DID NOT BEHAVE AS EXPECTED" | tee -a "$O/SUMMARY.txt"; exit $F
