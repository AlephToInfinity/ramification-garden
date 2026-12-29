#!/usr/bin/env bash
# Reruns every check. Needs Lean 4.38.0-rc2 (with leanexport, leanchecker, con-leche, con-ron) and Mathlib at the commit in MATHLIB_COMMIT.txt,
# with Mathlib.Analysis.SpecificLimits.Normed, Mathlib.Tactic.FieldSimp and Mathlib.Tactic.Linarith built.
# Set LEAN_PATH to Mathlib and its packages first. Inside Mathlib: lake env printenv LEAN_PATH
# Usage: ./verify.sh [folder for the new logs]
set -u; R=$(cd "$(dirname "$0")" && pwd); mkdir -p "${1:-rerun_logs}"; O=$(cd "${1:-rerun_logs}" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; F=0
cp "$R"/../general-hypercube/machine-checked/lean/{InfiniteRoads,SixteenDoors,HypercubeLaw}.lean "$R"/lean/*.lean "$R"/negative_tests/*.lean "$R"/names "$W"; cd "$W"; export LEAN_PATH="${LEAN_PATH:-}:$W"; : > "$O/SUMMARY.txt"
run(){ { echo "\$ $3"; timeout 1500 bash -c "$3"; c=$?; echo "[exit code $c]"; } > "$O/$1.log" 2>&1; c=$(tail -1 "$O/$1.log" | tr -dc 0-9)
 if { [ $2 = ok ] && [ $c = 0 ]; } || { [ $2 = fail ] && [ $c = 1 ]; }; then v=PASS; else v=FAIL; F=1; fi; printf '%-34s expected %-4s exit %-3s %s\n' $1 $2 $c $v | tee -a "$O/SUMMARY.txt"; }
c(){ echo "lean -o $1.olean $1.lean && echo compiled"; }
run 00_version ok 'lean --version'
run 01_earlier_theorem ok "$(c InfiniteRoads); $(c SixteenDoors); $(c HypercubeLaw)"
run 11_breathing ok "$(c BreathingHypercube)"
run 12_bridge ok "$(c BreathingBridge)"
run 13_room ok "$(c TheBreathingRoom)"
run 14_exact_room ok "$(c ExactRoom)"
run 20_statements_and_axioms ok 'lean Audit.lean > a.txt; cat a.txt; ! grep "depends on axioms" a.txt | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" && [ $(grep -c "axioms" a.txt) = 37 ]'
run 21_no_shortcuts fail 'grep -nE "sorry|admit |^axiom|native_decide|unsafe|implemented_by|debug\." BreathingHypercube.lean BreathingBridge.lean TheBreathingRoom.lean ExactRoom.lean'
run 22_export ok 'leanexport ExactRoom -- $(cat names) > full.ndjson && wc -c full.ndjson'
run 23_leanchecker ok 'leanchecker --from-export full.ndjson'
run 24_con_leche ok 'con-leche --verified --jobs=1 full.ndjson'
run 25_con_ron ok 'con-ron --verified full.ndjson'
i=30; for t in F1_rigid_on_a_line F2_only_the_third F3_no_meetings_up_to_three_quarters F4_starts_at_the_closed_door F5_exact_on_a_line F6_zero_size_allowed F7_bound_too_small F8_room_too_large F9_empty_for_longer F10_turning_back_allowed F11_wall_on_a_line F12_exact_past_the_end; do i=$((i+1)); run ${i}_$t fail "lean $t.lean"; done
[ $F = 0 ] && echo "ALL CHECKS AS EXPECTED" | tee -a "$O/SUMMARY.txt" || echo "SOMETHING DID NOT BEHAVE AS EXPECTED" | tee -a "$O/SUMMARY.txt"; exit $F
