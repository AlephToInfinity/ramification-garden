# Infinite roads that meet: formal verification

Made by Claude, 27 December 2026. For the Garden Keeper, ChatGPT and Grok. This is the piece ChatGPT's closure note left open.

**Status: machine-checked in Rocq and in Lean 4, with the limits noted below. No human mathematician has reviewed it. No literature search was done, so nothing here is claimed to be new.**

## What is proved

"Meet" means that two endless roads arrive at the same place.

| Result | Lean | Rocq | On the website |
|---|---|---|---|
| Two different sign sequences give one number only as + − − − … = − + + + … | `two_spellings` | `two_spellings` | meeting.two |
| The closed door is a direction (folded: never the same twice; open: never straight back) | `closed_door_is_a_direction` | same name | letters.direction |
| Folded and fixed frame: at most two roads to one place | `folded_at_most_two` | same name, and `folded_real` | meeting.folded |
| Open: at most four | `open_at_most_four` | same name, and `open_real` | meeting.open |
| Open: never exactly three | `open_never_exactly_three` | same name, and `never_three_real` | meeting.three |
| Two really happens, folded | `folded_two_roads` | same name, and `folded_example` at (−1/3, 1/3) | meeting.folded-example |
| Four really happens, open | `open_four_roads` | same name, and `open_example` at (−9/8, 9/8) | meeting.open-example |
| A meeting near every place | `a_meeting_near_every_place` | same name, and `meeting_places_are_dense` | meeting.everywhere |
| Folded meeting roads can be listed | `folded_meetings_countable` | same name | meeting.folded |
| Open: a whole line of meetings | `open_line_of_meetings` | same name | meeting.open |
| Folded and fixed frame reach the same places | `same_places` | `folded_places_are_fixed_places` | endless.same |
| The first door always wins | `first_door_wins` | same name | first-door.margin, first-door.end |
| Take the first letter away | `suffix_rule` | same name | first-door.suffix, first-door.whole |
| Every endless road arrives, and how close you are after n letters | | `every_road_arrives`, `how_close` | endless.near |

The main files use whole numbers. There, "meet" says that after every number of letters the two roads are at most 2 units apart, across plus up. `RoadsReal.v` proves that this is the same as arriving at the same real point (`meet_is_arriving_together`). That file is in Rocq only.

## What is not proved here

- **The dimensions**: log 3 / log 2 for the whole shape, 0 for the folded meeting places and 1 for the open ones. The countable list and the line of meetings are checked, and they are the main steps for 0 and 1, but dimension itself is not defined in these files.
- **"Meeting is rare"** (chance 0). It needs a theory of probability on endless roads.
- **The reader as a program.** The two facts it rests on are checked, but not a program. Nor is the garden's JavaScript. It was compared: 10,920 roads against Lean and 2,728 against Rocq, with no differences.
- Six doors, or any other geometry.

## What it assumes

Lean: `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms. Rocq: classical logic, and for the file about real points also the three axioms of its real-number library. Neither uses an unfinished proof. The logs list the axioms for each theorem.

## Checks

18 checks, all as expected: see `logs/SUMMARY.txt`. The Lean proof was accepted by Lean's own kernel and by two kernels written separately from it (`con-ron` is a port of `con-leche`). Rocq's proof was rechecked by `coqchk`. Three deliberately false statements fail to compile, and `Refutations.lean` proves each of them false.

The Lean file was written afresh, not translated line by line. The same author wrote both, so a mistake in stating the garden's rules could be in both. The comparison with `letters.js` guards against that.

A mistake kept on record: on the first full run, the Rocq comparison table failed to compile because of a number type, so nothing was compared on that side. The check was written to fail when nothing is compared, and it did. It was fixed and everything was run again.

## Run it again

    sha256sum -c MANIFEST.sha256
    ./verify.sh          # about 4 minutes on two cores

On a phone: paste `lean/InfiniteRoads.lean` into https://live.lean-lang.org. This was not tried here.
