# NMA53 - Formal Verification: research package

26 December 2026. Start with `paper/NMA53_Formal_Verification.pdf`.

T1 (address uniqueness and decoding), the core of T2 (tiles and reserved doors) and cross-mode separation
are proved at every finite depth in Lean 4 and in Rocq. No human mathematical review is recorded.
No novelty is claimed. The project's Python memory implementation (`decode51.py`) is **not** verified.

**About this public copy** (27 December 2026): this is the package from the project's archive without its `original_sources/` folder. That folder held the 73-page research dossier the work began from, an earlier review and the starter file as first supplied. They are not needed to run anything. This README and the manifest were changed to match. Every other file is identical to the archive. The paper still mentions the dossier.

In the garden, this is the proof behind [The way back from a point](https://alephtoinfinity.github.io/ramification-garden/garden.html#decode) and [The space behind every door](https://alephtoinfinity.github.io/ramification-garden/garden.html#doors).

## Contents

| Folder or file | What it holds |
|---|---|
| `paper/` | The NMA53 document, its LaTeX source and figure scripts |
| `lean/` | `NMA53_Full.lean` (main proof), `Starter_NoMathlib.lean` (starter with only its import line replaced), `CompareTable.lean` |
| `rocq/` | `NMA53.v` (main proof), `NMA53_Real.v` (real points), `NMA53_Bridge.v` (agreement with the Lean definitions), `Audit.v`, `CompareTable.v` |
| `python/` | The NMA52 finite checks, the reference recurrence and the two comparison scripts |
| `negative_tests/` | Three deliberately false variants, and `Refutations.lean`, which proves each is false |
| `logs/` | Raw output of all 21 checks, the two comparison tables and `SUMMARY.txt` |
| `verify.sh` | Reruns everything |
| `MANIFEST.sha256` | SHA-256 of every other file |

## Reproduce

Needs Lean 4.38.0-rc2, Coq (Rocq) 8.18.0 and Python 3 on your PATH. Mathlib is not needed.

    sha256sum -c MANIFEST.sha256
    ./verify.sh              # writes rerun_logs/ ; about 3 minutes on two cores

On a phone or tablet: paste all of `lean/NMA53_Full.lean` into an empty editor at https://live.lean-lang.org.
Expect 14 "depends on axioms" messages and no errors.

## Reading the logs

- Six checks are *supposed* to fail: the three false variants (`20`, `21`, `22`), the wrong `leanchecker` call (`14`)
  and two text searches for forbidden words that should find nothing (`12`, `32`).
- `14_leanchecker_WRONG_CALL` repeats a real mistake. The first README said the checker had accepted the proof
  when that call had checked nothing. The correct call is `15`.
- `16` and `17` are Lean kernels written separately from the main one. `17` is a port of `16`.
- `34` lists four axioms in Coq's real-number library. The theorems in `NMA53_Real.v` use two of them (see `31`).

## Not in this package

The source did not include `decode51.py`, `t1_checks.py`, `NMA51.point` or the NMA51 archives, so they are not here.
Tool installers are not included either.
