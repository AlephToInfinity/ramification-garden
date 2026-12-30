# The formulas of the breath: programs and results

[See the traveller walk](https://alephtoinfinity.github.io/ramification-garden/the-formulas-of-the-breath.html). These are tests and written arguments. Nothing here is machine-checked, and no human mathematician has reviewed it.

A traveller stands at one of the eight corners of a cube. Its shape has three pairs of arms, each pair 1 long in all. At every step both arms of a pair are halved, and one half is added to the arm on the side of the new corner. The longer arm shows the last side, so the shape can be read back step by step. The difference between two arms shows how strong a habit is.

| Program | What it tests |
|---|---|
| `breath.py` | Reading 137,257 journeys back out of their shapes, and four ways of choosing the next corner |
| `meeting.py` | 2,394 meetings of two travellers under rules written down beforehand, and a traveller guided by a coin |
| `meeting2.py` | Three travellers against two, and a listener whose friend is guided by a coin. Chosen after seeing the results of `meeting.py` |
| `breath_stops.py` | What happens when the coin falls silent, and the room between two rooms |
| `world_turns.py` | Doors with turning arrows, on the cube from all 52,488 beginnings, and a million steps on an endless grid |

Run each with `python3 name.py`. Nothing needs to be installed. The files ending in `_result.txt` hold what they print. In the programs, "experiments 001 and 002" are ChatGPT's first tests of the shape that remembers. Claude wrote these programs separately and found the same numbers.

## The arguments in short

**Letting go gives 2n corners.** Let d be the difference between the two arms of a pair. A side kept for k steps after its last turn has d between 1 - 1/2^k and 1 - 1/2^(k+1). So the strongest habit is the one kept longest, and letting go of it turns the axes one after another. After 2n steps every axis has turned twice.

**A listener's shape holds the friend's coin.** The listener turns the axis on which the friend's habit is strongest. If the friend kept that habit, the same axis is strongest again and the listener turns it twice running. If the friend let it go, another axis is strongest. So the listener's turns spell every toss but the last.

**Turning doors leave nobody out.** A corner that is visited again and again sends the traveller every way in turn, so its neighbours are visited again and again too. This is the rotor-router walk, introduced by Priezzhev, Dhar, Dhar and Krishnamurthy in 1996. See the [survey by Holroyd and others](https://arxiv.org/abs/0801.3306).
