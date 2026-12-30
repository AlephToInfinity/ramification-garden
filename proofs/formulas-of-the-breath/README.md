# The formulas of the breath: programs and results

[See the traveller walk](https://alephtoinfinity.github.io/ramification-garden/the-formulas-of-the-breath.html). These are tests, written arguments and one small Lean proof. No human mathematician has reviewed them.

A traveller stands at one of the eight corners of a cube. Its shape has three pairs of arms, each pair 1 long in all. At every step both arms of a pair are halved, and one half is added to the arm on the side of the new corner. The longer arm shows the last side, so the shape can be read back step by step. The difference between two arms shows how strong a habit is.

| Program | What it tests |
|---|---|
| `breath.py` | Reading 137,257 journeys back out of their shapes, and four ways of choosing the next corner |
| `meeting.py` | 2,394 meetings of two travellers under rules written down beforehand, and a traveller guided by a coin |
| `meeting2.py` | Three travellers against two, and a listener whose friend is guided by a coin. Chosen after seeing the results of `meeting.py` |
| `breath_stops.py` | What happens when the coin falls silent, and the room between two rooms |
| `world_turns.py` | Doors with turning arrows, on the cube from all 52,488 beginnings, and a million steps on an endless grid |

Run each with `python3 name.py`. Nothing needs to be installed. The files ending in `_result.txt` hold what they print. In the programs, "experiments 001 and 002" are ChatGPT's first tests of the shape that remembers. Claude wrote these programs separately and found the same numbers.

## The living road, in Lean

`TheLivingRoad.lean` was checked with Lean 4.34.1 and Mathlib. It uses only the three standard axioms, and a deliberately wrong version is refused. It proves:

- `breath_is_best`: for a road of n letters that may still grow, with n at least 2, (n - 1)/(3n) leaves the widest narrowest space, and every other breath leaves a narrower one.
- `kept_open`: the difference from 1/3 is exactly 1/n of that room.
- `twenty_two`: for 22 letters the breath is 7/22, and two rooms leave 8/22 between them.
- `finished_equal` and `finished_best`: for a road that has stopped, all spaces are equal at 1/3, and no other breath up to 1/2 does as well.

The file takes the expressions for the spaces as given. That these are the right expressions for the roads is a written argument with exact tests, and not part of the Lean proof.

To check it, put the file into a Lean project with Mathlib and run `lake env lean TheLivingRoad.lean`.

## The arguments in short

**Letting go gives 2n corners.** Let d be the difference between the two arms of a pair. A side kept for k steps after its last turn has d between 1 - 1/2^k and 1 - 1/2^(k+1). So the strongest habit is the one kept longest, and letting go of it turns the axes one after another. After 2n steps every axis has turned twice.

**A listener's shape holds the friend's coin.** The listener turns the axis on which the friend's habit is strongest. If the friend kept that habit, the same axis is strongest again and the listener turns it twice running. If the friend let it go, another axis is strongest. So the listener's turns spell every toss but the last.

**Turning doors leave nobody out.** A corner that is visited again and again sends the traveller every way in turn, so its neighbours are visited again and again too. This is the rotor-router walk, introduced by Priezzhev, Dhar, Dhar and Krishnamurthy in 1996. See the [survey by Holroyd and others](https://arxiv.org/abs/0801.3306).
