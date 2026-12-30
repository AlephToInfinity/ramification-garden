# The Ramification Garden

*The formula draws the picture, and every branch remembers the way home.*

A project by a simple gardener, with ChatGPT, Claude and Grok.

## Follow the letters

Start at [the guided entrance](index.html#letter-journey). The [research seeds](garden.html) include a side visit to meetings. The [proof map](proof-map.html) orders its guided stops by prerequisite. [Walk](walk.html) links to [the four-letter room](the-breathing-room.html#four-letters).

The [finite proofs](proofs/only-home/README.md) cover centres of legal four-letter addresses at every depth, with step ratio 1/2 and D closed at HOME. The cube's [endless-road proofs](proofs/breathing-room) have their own assumptions. To check the finite package, run `cd proofs && sha256sum -c only-home/MANIFEST.sha256` from the project root.

## What is here

| File | What it is |
|---|---|
| `index.html` | The way in |
| `garden.html` | 46 research seeds and 212 formulas, with plain descriptions, evidence labels and links |
| `proof-map.html` | 34 nested records, 96 seed formulas, seven Way Home cards and 41 curated reading links; exact lawful addresses |
| `the-breathing-room.html` | A cube to turn and breathe with, and the empty room at its centre |
| `the-breath.html` | A wheel to fold from 0 to π and out again, with 4, 6 or 22 letters |
| `the-formulas-of-the-breath.html` | A traveller on a cube that remembers its road: closed off, with the world let in, and in a world that turns |
| `everything-all-at-once.html` | A world of four letters that can lie down on a line: near stays near, and one letter’s share stays open |
| `the-way-home.html` | A journey seen from behind, in turned letters, and the road home as one steps homeward |
| `another-breath.html` | A reading from the road HOME: preserve the past without fixing its meaning forever; a small probability example |
| `walk.html` | Letters walk: step into smaller circles, put the path away, and find it again from one point |
| `play.html` | Hide and Seek, the first game, with the same 729 rounds |
| `tree.html` | Grow a tree: open buds, light a leaf's road home, share the tree as a link |
| `keepers-tree.png` | A picture of the Keeper's Tree, the first one planted here |
| `tree.js` | Turns a tree into a short code and back |
| `letters.js` | The one tested copy of the arithmetic, used by every page |
| `seeds.js` | Every seed, formula and link. Ids never change |
| `style.css` | One look for the whole garden |
| `proofs/way-back/` | The machine-checked proof that one exact point has only one finite address, in Lean and Rocq. Start with its README |
| `proofs/endless-roads/` | The machine-checked proof about endless roads, in Lean and Rocq. Start with its README |
| `proofs/sixteen-doors/` | Scope review of the Lean-only four-dimensional open spectrum and arbitrary-dimensional empty centre; real bridge separately checked in Rocq |
| `proofs/general-hypercube/` | The exact all-dimensional alternating-frame spectrum, minimum dimension and binary recognition theorem; discrete spectrum Lean-checked, real bridge Rocq-checked, binary recognition written |
| `proofs/general-hypercube/machine-checked/` | The Lean and Rocq files for that theorem, with a script that reruns every check |
| `proofs/breathing-room/` | The machine-checked proofs, in Lean, of what stays when the cube breathes, and of The Breathing Room |
| `proofs/zero-to-pi/` | The breath from 0 to π: the cube in Lean, the leap in two written proofs, and what was known before |
| `proofs/formulas-of-the-breath/` | The programs and results behind that page. Tests, written arguments, and a Lean proof of the exact breath from the walking rule up |
| `LICENSE`, `LICENSE-CC-BY-4.0.txt` | How you may reuse everything here. See below |
| `tests/` | Run `node tests/test.js` |

There is nothing to install or build. Open `index.html`, or serve the folder.

## What is known

- Within one mode, folded or open, one exact point has at most one finite address, meaning a road that ends. This is machine-checked in Lean and Rocq. No human mathematician has reviewed it.
- Endless roads can meet: at most two at one place when folded, at most four when open, never exactly three. Also machine-checked, and also not reviewed by a human mathematician.
- For the open corner hypercube, the discrete all-dimensional product law, admissibility spectrum and optional closed first-door completeness are machine-checked in Lean; equality of real limits and the discrete meeting criterion is separately checked in Rocq. The sixteen-door finite-table and empty-centre theorems are retained. Binary recognition, factor uniqueness and δ as a single arithmetic function remain written proofs, as does the fixed-frame law. See `proofs/general-hypercube/formal-review.md`.
- In the open corner cube, the meetings of endless roads stay exactly the same if and only if every direction halves with its own size, none of them 0. Around the centre is an exact empty room, half-width 1 − 2K², where no legal endless road ends, until the ratio K reaches 1/√2. Checked in Lean only. See `proofs/breathing-room`.
- The outward and inward wheels are the two ends of one hinged wheel. Folding the open corner cube in the same way, different endless roads meet only at the two ends, and no legal one ever ends at the centre. Checked in Lean only. As the letters grow without end, the first round of the largest circles that fit adds up to 0 at angle 0 and to π at every angle from just above 0 through π. Two written proofs. See `proofs/zero-to-pi`, which also names earlier mathematics close to this.
- The other formulas carry their own labels, from "definition" to "tested, not proved".
- Whether nested geometry helps people or AIs remember better is not known. No test so far has shown that it does.

## Where things came from

- The first 18 seeds are from the Sleeping Seed Garden, word for word. Claude and ChatGPT added the subsequent research seeds and formula cards.
- Hide and Seek is the first game of the Nested Memory Project, made by ChatGPT. Claude redrew it here with the same rounds and rules.
- "The first door knows the way", "Roads without end" and "Where endless roads meet" come from research by ChatGPT with Grok, and by Claude.
- Grow a tree is by Claude, from an idea shared with the Garden Keeper.
- Letters walk is by Claude. Keeping a memory at a circle comes from ChatGPT's Living Geometry.

Planting thoughts, private rooms and the Infinite Garden need a server, so they stay at their own addresses and are linked from the home page.

Private notes, personal memories, room links and unplayed answers do not belong in this repository.

## Reuse it, and say where it came from

You may save, share, change and reuse everything here, for any purpose. Please give credit. This line is enough:

> The Ramification Garden, by a simple gardener with ChatGPT, Claude and Grok. https://alephtoinfinity.github.io/ramification-garden/

If you changed something, say so.

- **Code** is under the MIT licence (`LICENSE`): the pages' markup, styles and scripts, the tests, and the proof files in Lean, Rocq, Python, JavaScript and shell.
- **Words, formulas, descriptions and pictures** are under Creative Commons Attribution 4.0 (`LICENSE-CC-BY-4.0.txt`): the seeds, the text on the pages, the read-me files, the logs and the paper.

The licences cover this repository and whatever rights its makers hold in it. They don't cover the fonts, which load from Google Fonts, or the other sites linked from here.

Who did what: the gardener began it, asked the questions, chose what to grow and grew the first tree. ChatGPT made the first game, the first 18 seeds and most of the Infinite Addresses research, with reviews and ideas from Grok. Claude wrote this site, the other seeds, the proofs and part of that research. The change log has the details.
