# The Hypercube Multiplicity Theorem — formal verification review

28 December 2026. The theorem and written proof are by ChatGPT, building on work with Claude and the gardener. Claude supplied the formal proofs. ChatGPT reviewed the statements, checked source/log fingerprints, and ran independent exact arithmetic tests. No human mathematical review or claim of novelty.

## Checked statements

In `HypercubeLaw.lean`, `Cube.Law.admissible D M` is the disjunction of M=0, M=1, and these existential rows:

| Count | Conditions |
|---|---|
| 2^p | p≥1; D≥max(2,p) |
| 2^p(2^r−1) | p≥0, r≥2; D≥r+max(p,1) |
| 2^p(2^r−1)(2^s−1) | p≥0, 2≤r≤s; D≥p+r+s |

All parameters are natural numbers. D≥1 is explicitly assumed in general_spectrum, general_bound and general_realize. The ordering r≤s only fixes the order of the two factors. These rows match the written theorem. They are an existential admissibility predicate, not a defined single-valued δ or a proof of uniqueness of parameters.

- `general_spectrum`: for all D≥1, optional first corner h, and M, (there exists a reference road w with exactly h w M) iff admissible D M.
- `general_bound`, `general_realize`: necessity and sufficiency. `every_place_counts`: each reference road has some finite count. The imported exactly predicate counts a duplicate-free complete list of legal roads meeting w; w need not itself be legal.
- `product_law`, `complete_law_any_door`: 0, 1 or 2^c(2^r−e)(2^s−f), where r≥1, r+s+c≤D, e,f∈{0,1}, s=0 implies f=0, and f=0 implies r+s<D. This is the equivalent parameterization used for the open spectrum. In particular closure of one first door changes no spectrum (though a pointwise count can change). The proof uses reflection in the first coordinate when the chosen common first corner is closed.
- `never_five`, `never_twenty_seven`, `three_iff`, `seven_iff`, and `line_answer` through `five_dimensions` concern the discrete alternating-frame model. The earlier four-dimensional finite-table proof is retained independently.

## Separate Rocq bridge

`SamePlace.v` defines position by the same zero-initialized integer recurrence, with an alternating Boolean frame, and meeting by the coordinate-wise difference bound of 2 for all depths. Its `meet_is_same_point` proves, for all finite D and two convergent roads, equivalence of that discrete meeting condition with equality of the first D real limit coordinates. `every_road_arrives` supplies convergence and `every_point_is_reached` supplies a reference road for every point of [-1,1]^D (not necessarily legal). Thus zero counts are represented as well. The source definitions match by inspection and the package reports 2,304 matching positional test values; **there is no machine-checked translation between Lean and Rocq**.

## Evidence audit

The gardener's private proof folder contains the full source-text handoff and proof README. When this review was written, the files were only in the private archive. They are now public in [`machine-checked`](machine-checked/), with the same fingerprints as below. All eleven sections of the supplied source-text handoff were independently reconstructed and their stated SHA-256 digests matched. Key files:

| File | SHA-256 |
|---|---|
| HypercubeLaw.lean | 5de8cddac06c578bc2915ebfe373e9a38e5963f0fbf52afe32f4073106e92ba7 |
| SamePlace.v | 415b864b76ad5e3dacf32e6ef97549ecb5c00b2c0a89cff530f39a9698cdc91f |
| AuditLaw.lean | 392f15349603760f55c98b993b9ba900942cf35aa873444f047ae832df6a2dc5 |
| logs/11_axioms.log | d9fc4346fc62cbc19df1aa220a07dbf12fcd7d853efafba0717459b058031f7f |

The supplied logs record successful Lean compilation, export, leanchecker acceptance, con-leche and con-ron each accepting 3,630 declarations, Rocq compilation and coqchk acceptance. Lean's reported theorem axioms are propext, Classical.choice and Quot.sound. Rocq's reported assumptions are standard classical real-number/logic axioms and dependent functional extensionality; coqchk reports no assumed positivity, type-in-type or unsafe (co)fixpoints. The suite reports rejection of the deliberately false conditions (including five roads, seven too early, and a gap of one). ChatGPT did not rerun the kernels: Lean and Rocq executables were unavailable, and the full ZIP was not returned by the Drive search. The review is of the supplied exact source and logs, not independent kernel replay. The prior independent rational-coordinate checks were rerun successfully, and the compact Lean law parameter predicate matched the written spectrum for D=1..40 by exact integer enumeration.

## Evidence boundary

Lean checks the all-dimensional admissibility theorem and closed-door spectrum; Rocq checks the real-limit bridge separately. Binary recognition, uniqueness of the Mersenne-factor representation, and δ expressed as a single arithmetic function are still written proofs; the thresholds in the existential rows themselves are already checked. The fixed-frame model, six-axis and twenty-two-door geometries, and sphere collision limits are not covered. No geometry was changed.
