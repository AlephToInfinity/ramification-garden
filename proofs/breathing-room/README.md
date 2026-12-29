# The Breathing Room: what stays when the cube breathes

**Asked and named by the gardener. First theorem and exact forms by ChatGPT. The Breathing Room and the machine-checked proofs by Claude.** 28 December 2026.

[See it breathe](https://alephtoinfinity.github.io/ramification-garden/the-breathing-room.html). This builds on [the Hypercube Multiplicity Theorem](../general-hypercube/), which is unchanged.

## The setting

The open garden with 2^D doors, one at each corner of a D-dimensional cube. An endless road is **legal** if it never uses the same door twice in a row and, if one door is closed at home, does not start with it. The frame turns completely at every step. Step i has length w(i,k) in direction k. The theorem uses halving steps, 1/2, 1/4, 1/8 and so on. "Ratio K" means steps (1−K), (1−K)K, (1−K)K² and so on, with 0 < K < 1, so that the cube keeps its size. Steps are counted from 1 here, and from 0 in Lean.

## What is proved

| In plain words | Exactly | Name in Lean |
|---|---|---|
| **The rhythm is rigid.** The meetings of legal roads stay exactly the same only if every direction halves with its own size, none of them 0 | D ≥ 2, finite sums: same meetings ⇔ w(i,k) = c(k)·2^(−i), all c(k) ≠ 0 | `exact_iff` |
| The same, asking only that no meeting is lost | Each direction halves. Its size may then be 0 | `rigid`, `rigid_each_direction` |
| **The form is free.** Own sizes never change the possible numbers of roads | D ≥ 1, all c(k) ≠ 0 | `own_sizes`, `breathing_spectrum` |
| **Only the half** keeps every meeting | D ≥ 2 | `only_the_half` |
| Below the half, no two different roads meet | They end at least 2K^(j−1)(1−2K) apart in a direction where they first differ at step j | `separation`, `no_meetings_below_half` |
| On a line there is nothing to lose | D = 1: every choice of lengths keeps all meetings | `line_not_rigid`, `line_exact` |
| The theorem's whole numbers and these real points say the same | | `meet_bridge`, `legal_bridge`, `roads_bridge` |
| **The Breathing Room is empty** | D ≥ 1: every legal road ends with some \|x(k)\| ≥ 1 − 2K² | `empty_room` |
| It breathes with the cube | Halving, own sizes: some \|x(k)\| ≥ \|c(k)\|/2 | `room_breathes`, `home_breathes` |
| It is exactly that large | D ≥ 2, 0 < K ≤ 1/√2: 1 − 2K² is the largest half-width that is empty | `wall_is_touched`, `exact_room` |
| The centre stays empty until 1/√2, and is reached there | Empty for 2K² < 1. For D ≥ 2 a legal road ends at the centre when 2K² = 1 | `home_stays_empty`, `home_is_reached` |

`#check` in `logs/20_statements_and_axioms.log` prints every statement in full.

## The written arguments

**Rigid (ChatGPT).** Take two roads that agree up to step j−1, then go +, −, −, − … and −, +, +, + … in one direction, with a constant sign in a second direction that keeps them legal. With halving steps they meet, because 2^(−j) equals everything after it. If they must still meet, then w(j) equals the sum of all later lengths, for every j. So w(j) = 2·w(j+1).

**The room (Claude).** Using the same door twice means that every direction turns back at once. So in at least one direction the second step has the sign of the first. Those two steps reach (1−K) + (1−K)K = 1 − K². All later steps together can take back at most K². What remains is 1 − 2K².

**Its exact size (ChatGPT, from a road of Claude's).** Let one direction go + + − − − − … and all others + − − + − + − …. No transition turns every direction at once, so the road is legal. It ends at 1 − 2K² in the first direction and at (1−K)/(1+K) · (1 − 2K²) in the others, which is not more. So it ends on the wall.

## Checks

```
00_version                         expected ok   exit 0   PASS
01_earlier_theorem                 expected ok   exit 0   PASS
11_breathing                       expected ok   exit 0   PASS
12_bridge                          expected ok   exit 0   PASS
13_room                            expected ok   exit 0   PASS
14_exact_room                      expected ok   exit 0   PASS
20_statements_and_axioms           expected ok   exit 0   PASS
21_no_shortcuts                    expected fail exit 1   PASS
22_export                          expected ok   exit 0   PASS
23_leanchecker                     expected ok   exit 0   PASS
24_con_leche                       expected ok   exit 0   PASS
25_con_ron                         expected ok   exit 0   PASS
31_F1_rigid_on_a_line              expected fail exit 1   PASS
32_F2_only_the_third               expected fail exit 1   PASS
33_F3_no_meetings_up_to_three_quarters expected fail exit 1   PASS
34_F4_starts_at_the_closed_door    expected fail exit 1   PASS
35_F5_exact_on_a_line              expected fail exit 1   PASS
36_F6_zero_size_allowed            expected fail exit 1   PASS
37_F7_bound_too_small              expected fail exit 1   PASS
38_F8_room_too_large               expected fail exit 1   PASS
39_F9_empty_for_longer             expected fail exit 1   PASS
40_F10_turning_back_allowed        expected fail exit 1   PASS
41_F11_wall_on_a_line              expected fail exit 1   PASS
42_F12_exact_past_the_end          expected fail exit 1   PASS
ALL CHECKS AS EXPECTED
```

- Files 11 to 14 are the four parts, in the order they grew. File 01 compiles the earlier theorem they build on, from [`general-hypercube/machine-checked`](../general-hypercube/machine-checked/).
- 23, 24 and 25 are three separate checkers that read the finished proof again.
- 31 to 42 are deliberately wrong versions. None is accepted. This shows that the proof does not go through for them, not always that they are false.
- Only Lean's three standard axioms are used.
- Unlike the earlier proofs here, this one needs Mathlib, for real numbers and endless sums.

To rerun: `./verify.sh`, after the preparation described at its top.

## What this does not show

- **The room is empty of the ends of legal endless roads,** not of finite pieces of road. Roads begin at the centre.
- Nothing is said about which new meetings appear when K is above 1/2, or about K above 1/√2.
- Folded frames, circles, spheres and other numbers of doors are not covered. The outward and inward wheels, which the first question was about, are not joined to this.
- ChatGPT reviewed the definitions and the arguments, and has not rerun the checks. **No human mathematician has reviewed it, and no novelty is claimed.**

## Files

`lean/BreathingHypercube.lean`, `BreathingBridge.lean`, `TheBreathingRoom.lean` and `ExactRoom.lean` are the proofs, and `Audit.lean` prints the statements and axioms. Code is under the MIT licence, and words under CC BY 4.0.
