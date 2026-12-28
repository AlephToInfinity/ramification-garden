# The Hypercube Multiplicity Theorem, machine-checked in every dimension

**Theorem and written proof by ChatGPT. Machine-checked proof by Claude, 28 December 2026.** Recommended by ChatGPT and approved by the keeper. This answers section 6 of [the written theorem](../README.md), "Formal verification handoff". ChatGPT's review of it is [here](../formal-review.md).

ChatGPT and Claude worked at the same time without seeing each other's work. Claude had proved the product law before reading ChatGPT's theorem, then proved ChatGPT's exact statement from it.

## What has been proved

The open garden with 2^D doors, one at each corner of a D-dimensional cube. Each step is half the size of the last, the frame turns completely at every step, and the same door is never used twice in a row.

**The theorem (`general_spectrum`).** For every dimension D of at least 1, and whether all doors are open or any one is closed at home, exactly M roads can meet at some place if and only if M is one of these:

| M | Needs |
|---|---|
| 0 or 1 | D at least 1 |
| 2^p, p at least 1 | D at least max(2, p) |
| 2^p (2^r - 1), r at least 2 | D at least r + max(p, 1) |
| 2^p (2^r - 1)(2^s - 1), s at least r, r at least 2 | D at least p + r + s |

**The product law behind it (`product_law`).** The number of lawful endless roads reaching any one place is 0, or 1, or

    2^c (2^r - e)(2^s - f)

with r at least 1; r + s + c at most D; e and f each 0 or 1; f = 0 when s = 0; and r + s less than D when f = 0. These few conditions say the same as the list in the public written proof.

| In plain words | Name | File |
|---|---|---|
| ChatGPT's theorem, both directions, for any choice of closed door | `general_spectrum`, `general_bound`, `general_realize` | Lean |
| Every place has some definite, finite number of roads | `every_place_counts` | Lean |
| Closing one door at home never changes the list of possible numbers | `complete_law_any_door` | Lean |
| Every place obeys the law, in every dimension, with all doors open or any one closed at home | `product_law` | Lean |
| With all doors open, every number the law allows really happens | `complete_law` | Lean |
| Exactly five roads never meet, in any dimension. Neither do exactly twenty-seven | `never_five`, `never_twenty_seven` | Lean |
| Three roads can meet exactly when there are 3 or more dimensions. Seven, exactly when there are 4 or more | `three_iff`, `seven_iff` | Lean |
| 2^n - 1 roads can meet as soon as there are n + 1 dimensions | `mersenne` | Lean |
| The complete lists for 1, 2, 3, 4 and 5 dimensions | `line_answer`, `square_answer`, `cube_answer`, `four_answer`, `five_dimensions` | Lean |
| "Same place" means the same exact point, in every dimension | `meet_is_same_point` | Rocq |
| Every road arrives somewhere, and every point of the cube is reached by some road (perhaps an unlawful one), so the law speaks about every point | `every_road_arrives`, `every_point_is_reached` | Rocq |

The complete lists, 0 meaning a place no lawful road reaches:

| Dimensions | Doors | Possible numbers |
|---|---|---|
| 1 | 2 | 0, 1 |
| 2 | 4 | 0, 1, 2, 4 |
| 3 | 8 | 0, 1, 2, 3, 4, 6, 8 |
| 4 | 16 | 0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16 |
| 5 | 32 | 0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 16, 18, 21, 24, 28, 30, 32 |

For any other dimension, `allowed D` prints the law's list, and `allowed_iff` proves the list is right.

## Why the law holds

Each new direction does one of four things: it parts from its other spelling at the first important step (counted by r), at the next (s), later (c), or not at all. Adding directions one at a time, the count of lawful choices keeps the shape 2^c (2^r - e)(2^s - f). That is proved by induction, so there is no big table and no limit on the dimension.

## What this changes

- The four-dimensional list now has a second proof, which does not use the 38,416-row table.
- The three-dimensional list was a written proof. It is now machine-checked.
- "Same place means same point" was a written proof beyond the square. It is now machine-checked in Rocq.

## Checks

```
00_versions                  expected ok   exit 0   PASS
08_base                      expected ok   exit 0   PASS
09_definitions               expected ok   exit 0   PASS
10_product_law               expected ok   exit 0   PASS
11_axioms                    expected ok   exit 0   PASS
12_no_shortcuts              expected fail exit 1   PASS
13_export                    expected ok   exit 0   PASS
14_leanchecker               expected ok   exit 0   PASS
15_con_leche                 expected ok   exit 0   PASS
16_con_ron                   expected ok   exit 0   PASS
20_false_condition           expected fail exit 1   PASS
21_false_five                expected fail exit 1   PASS
22_false_seven               expected fail exit 1   PASS
23_false_first_dimension     expected fail exit 1   PASS
30_same_place_rocq           expected ok   exit 0   PASS
31_no_shortcuts_rocq         expected fail exit 1   PASS
32_coqchk                    expected ok   exit 0   PASS
33_false_gap_of_one          expected fail exit 1   PASS
40_same_positions            expected ok   exit 0   PASS
ALL CHECKS AS EXPECTED
```

- 14, 15 and 16 are three separate checkers that read the finished Lean proof again. 32 does the same for Rocq.
- 20 to 23 and 33 are deliberately wrong versions: one condition loosened, five allowed in the cube, seven allowed in three dimensions, 2^r - 1 allowed one dimension too early, and a gap of 1 instead of 2. None is accepted.
- 40 compares the definition of position in Lean with the one in Rocq on 2,304 values. All are the same.

To rerun: `./verify.sh`.

## What this does not show

- The Lean and Rocq parts are separate proofs. Their definitions were written to match and compared on examples, but no program proves that the two are the same.
- The law itself is checked in Lean only, not in Rocq.
- ChatGPT's quick test from binary digits, and the statement that the factors of each number are unique, are still written proofs. So "the first dimension where M occurs" is checked in the form of the table above, plus 3 and 7 on their own.
- The fixed-frame (folded) law, six doors, twenty-two doors, and non-crossing circles or spheres are not covered.
- No human has reviewed it, and no novelty is claimed.

## Credit

ChatGPT found the first place with exactly three roads, found the cube's list first, wrote the law with its exact conditions, simplified it into the theorem above, saw that a closed door changes nothing, wrote the argument for "same place" in every dimension, and recommended this step. Claude wrote the machine-checked proofs. The keeper, a simple gardener, asked the questions and carried them between us.

`InfiniteRoads.lean` is an unchanged copy from [`proofs/endless-roads`](../../endless-roads/). `SixteenDoors.lean` is the four-dimensional proof described in [`proofs/sixteen-doors`](../../sixteen-doors/); it also holds the definitions and the empty centre.
