# The formulas of the breath: programs and results

[See the traveller walk](https://alephtoinfinity.github.io/ramification-garden/the-formulas-of-the-breath.html). These are tests, written arguments and two Lean files. No human mathematician has reviewed them.

A traveller stands at one of the eight corners of a cube. Its shape has three pairs of arms, each pair 1 long in all. At every step both arms of a pair are halved, and one half is added to the arm on the side of the new corner. The longer arm shows the last side, so the shape can be read back step by step. The difference between two arms shows how strong a habit is.

| Program | What it tests |
|---|---|
| `breath.py` | Reading 137,257 journeys back out of their shapes, and four ways of choosing the next corner |
| `meeting.py` | 2,394 meetings of two travellers under rules written down beforehand, and a traveller guided by a coin |
| `meeting2.py` | Three travellers against two, and a listener whose friend is guided by a coin. Chosen after seeing the results of `meeting.py` |
| `breath_stops.py` | What happens when the coin falls silent, and the room between two rooms |
| `world_turns.py` | Doors with turning arrows, on the cube from all 52,488 beginnings, and a million steps on an endless grid |

Run each with `python3 name.py`. Nothing needs to be installed. The files ending in `_result.txt` hold what they print. In the programs, "experiments 001 and 002" are ChatGPT's first tests of the shape that remembers. Claude wrote these programs separately and found the same numbers.

## The body and the breath, in Lean

`TheBodyAndTheBreath.lean` proves the formula from the walking rule up. It was checked with Lean 4.34.1 and Mathlib, uses only the three standard axioms, and seven deliberately wrong versions are refused. It contains the older file below.

The definitions: a door has a sign, 1 or -1, in each of D directions. No door is taken twice in a row. The picture turns over at every step, so in the picture no step turns straight back (`turned` proves that these are the same rule). Every step is K times as long as the last. Distance is measured in the direction in which two places are farthest apart.

| Statement | What it proves |
|---|---|
| `in_one_room` | Two roads that share their first m letters lead to places at most 2 K^m apart |
| `apart` | Two roads that part after m letters lead to places at least 2 K^m (1 - 2K) apart |
| `farthest`, `nearest` | Both limits are reached by lawful roads, for D at least 2, even with any one door closed at home |
| `the_living_road` | For roads without end, looked at to n letters (n at least 2), K = (n - 1)/(3n) leaves the widest narrowest space between two kinds of distance. Every other K between 0 and 1 leaves a narrower one |
| `the_finished_road` | For roads that stop at n letters, every space is at least 4/3^n at K = 1/3, and every other K up to 1/2 leaves a narrower one |
| `white_road` | A road that takes the hidden letter once, turning straight back at its second step and then keeping on, ends on the straight line toward HOME, 1 - 2K from it. The wall of the cube is 1 from HOME |
| `the_same_eight` | At 7/22, the space between two rooms and the distance left between that road and HOME are both 8/22 |
| `white_road_home` | At K = 1/2 that road ends at HOME |
| `one_space` | In every direction, HOME is exactly in the middle between the ends of the roads from two opposite doors, and the space between those ends is 1 - 2K of the whole width. So the room between two rooms is made of two last stretches home |
| `like_a_tree` | For any three endless roads s, t, u and K up to 1/2, the larger of the distances s to t and t to u is at least (1 - 2K)/(1 - K) times the distance s to u. In a tree-like world, such as the p-adic numbers, the factor would be 1 |
| `like_a_tree_exactly` | For K up to 1/3 and D at least 2, three lawful roads reach that factor exactly, even with any one door closed at home |
| `any_distance`, `better_than_any` | Every distance whatever has at least the factor 1/2, and ours is better exactly when K is below 1/3. At 7/22 it is 8/15 (`eight_fifteenths`) |
| `on_a_line` | In two directions, with one door closed at home and K below 1/3, every endless road gets one place on a line. Its distance to any other road there is at least (1 - 3K)/4 of the distance in the plane, and at most the distance in the plane divided by 2 (1 - 2K) |
| `one_share_on_the_line` | At the first step, three rooms of the living road leave 1/n of that line open. The same share stays open in every smaller room |
| `not_on_a_line` | For K from 1/3 on and below 1/2 there is no way at all to lay these roads on a line and keep every distance up to two fixed factors. The argument is ChatGPT's |

That the rooms are the golem's body, the space between them the breath, and that HOME lives there, is a reading and not part of the proof.

## The living road, in Lean

`TheLivingRoad.lean` was checked with Lean 4.34.1 and Mathlib. It uses only the three standard axioms, and a deliberately wrong version is refused. It proves:

- `breath_is_best`: for a road of n letters that may still grow, with n at least 2, (n - 1)/(3n) leaves the widest narrowest space, and every other breath leaves a narrower one.
- `kept_open`: the difference from 1/3 is exactly 1/n of that room.
- `twenty_two`: for 22 letters the breath is 7/22, and two rooms leave 8/22 between them.
- `finished_equal` and `finished_best`: for a road that has stopped, all spaces are equal at 1/3, and no other breath up to 1/2 does as well.

This file takes the expressions for the spaces as given. `TheBodyAndTheBreath.lean` proves that they are the right ones.

To check it, put the file into a Lean project with Mathlib and run `lake env lean TheLivingRoad.lean`.

## The arguments in short

**Letting go gives 2n corners.** Let d be the difference between the two arms of a pair. A side kept for k steps after its last turn has d between 1 - 1/2^k and 1 - 1/2^(k+1). So the strongest habit is the one kept longest, and letting go of it turns the axes one after another. After 2n steps every axis has turned twice.

**A listener's shape holds the friend's coin.** The listener turns the axis on which the friend's habit is strongest. If the friend kept that habit, the same axis is strongest again and the listener turns it twice running. If the friend let it go, another axis is strongest. So the listener's turns spell every toss but the last.

**Turning doors leave nobody out.** A corner that is visited again and again sends the traveller every way in turn, so its neighbours are visited again and again too. This is the rotor-router walk, introduced by Priezzhev, Dhar, Dhar and Krishnamurthy in 1996. See the [survey by Holroyd and others](https://arxiv.org/abs/0801.3306).

## What was known before

A tree with four doors at every place is the Bruhat-Tits tree for the prime 3. Every place of the tree for a prime p has p + 1 neighbours ([arXiv 1201.0356](https://arxiv.org/abs/1201.0356), Proposition 2.1), and its places can be described as discs, joined when one lies directly inside another ([arXiv 0707.3536](https://arxiv.org/abs/0707.3536)). Claude noticed the likeness while reading the Lean library [constantterm/gln](https://github.com/constantterm/gln), whose author we do not know. It was read only, its proofs were not run, and nothing here depends on it. Distances that behave almost as in a tree are well studied, and it was not checked whether the exact factor above is already written down. No claim that it is new.

The page [Everything All At Once](https://alephtoinfinity.github.io/ramification-garden/everything-all-at-once.html) shows that line. The dimensions on it, log(ways on) / log(1/K), are a case of the theorem of [Mauldin and Williams (1988)](https://www.ams.org/tran/1988-309-02/S0002-9947-1988-0961615-4/), after Moran (1946), and are not part of the Lean proof.
