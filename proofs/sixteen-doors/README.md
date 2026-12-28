# Sixteen doors and the empty centre — review
28 December 2026. Credit: the gardener chose the investigation; ChatGPT found the exactly-three cube example and cube list and proposed sixteen doors; Claude constructed the Lean proof. ChatGPT reviewed its statements and performed independent exact checks. No human review or novelty claim.

## Scope and definitions

A raw door is a vector of D signs, and a road is an infinite sequence of such vectors. In open mode the frame is + at step 0 and alternates every step. With zero initial position, pos(n+1)=2 pos(n)+frame(n) door(n); the physical prefix is pos(n)/2^n. This matches the existing corner model with K=1/2. Legal forbids equal consecutive raw doors and an optional first door; because the frame alternates, the repeat condition is equivalent to every physical coordinate flipping simultaneously. The formal definition exactly uses a duplicate-free list with membership equivalent to legality and meeting the reference road. The reference need not be lawful. exactly_unique proves independence of the enumeration.

For each coordinate, meet requires |P_n-Q_n| ≤ 2 at all depths. The signed series converges absolutely. If the two real limits are equal, each of the two tails after n steps has magnitude at most 2^(-n), so the normalized prefix difference is bounded by 2·2^(-n), equivalent to the integer condition. Conversely, the same normalized bound tends to zero, hence the limits are equal. Thus the discrete theorem has the intended geometric reading. This was a written bridge at the time of the sixteen-door proof; it has now been checked for arbitrary dimension in Rocq (see [the formal verification review](../general-hypercube/formal-review.md)). Every point of the cube [-1,1]^D has an (unrestricted) signed expansion by repeated bisection, so quantifying over unrestricted reference roads covers the cube. Points outside the cube have no roads.

## Formal status

- sixteen_doors gives an exhaustive bound for D=4, with any optional single closed first door. impossible excludes 5, 10, 11, 13, 15 and counts greater than 16.
- complete_answer proves that every listed count occurs for all first doors open: 0,1,2,3,4,6,7,8,9,12,14,16. Do not use this theorem to assert completeness for each closed-first-door choice.
- centre_is_empty and centre_pos apply at arbitrary finite dimension. For D≥1, each coordinate at zero has one of the two signed spellings +---… or -+++…. Both flip from the first digit to the second. Thus all physical signs flip and the first raw door repeats. No lawful infinite address reaches zero. This says nothing about finite HOME, other direction sets, folded turning, or the non-crossing of spheres.
- The all-dimensional open product law and three-dimensional spectrum are now machine-checked independently in Lean; the fixed-frame spectra remain written proofs. These results are not consequences of the four-dimensional checked table alone.

The supplied proof package reports successful Lean 4 checks and separate kernel rechecks, with standard axioms only. The source and archive manifest were inspected; no Lean executable was available to rerun it here. Independent exact enumeration reproduced the table of 14 direction kinds: 38,416 rows, 28,416 satisfying the earliest-pivot guard. The table gave exactly the twelve counts. The twelve explicit example coordinates were independently counted using rational residuals and periodic-state closure. This is a reproduction of the finite computation, not an independent kernel proof. Original archive and raw logs remain with the gardener; this public note is the scope review, not the full source package.

## Example points
All first doors open, unnormalized coordinates:
| Count | Point |
|---:|---|
|0|(0,0,0,0)|
|1|(1/2,1/3,1/3,1/4)|
|2|(0,1,1,1)|
|3|(1/4,1/2,1/2,1/3)|
|4|(0,0,1,1)|
|6|(0,1/2,1/2,1/3)|
|7|(1/4,1/2,1/2,1/2)|
|8|(0,0,0,1)|
|9|(1/4,1/4,1/2,1/2)|
|12|(0,0,1/2,1/2)|
|14|(0,1/2,1/2,1/2)|
|16|(0,0,0,3/4)|

The proof map intentionally distinguishes the underlying binary lemma from the general product law, now checked separately in Lean, and the independent dimension-four finite-table theorem.
