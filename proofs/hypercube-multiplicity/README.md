# The arithmetic of endless roads
## Exact hypercube multiplicity formula — reference 1.0
28 December 2026 | Ramification Garden | Beyond four doors → The arithmetic of endless roads

**Original standing (before the follow-on theorem):** written mathematical proof, exact witness checks, independent AI review of cube examples. See the status update below for subsequent Lean and Rocq results. No human mathematical review. No novelty claim. This is a separate model, not a change to the original four-door garden or a proof of non-crossing spheres.

**Follow-on theorem:** [The Hypercube Multiplicity Theorem](../general-hypercube/README.md) gives the exact minimum dimension of each possible count, a binary recognition test, and constructive witnesses for every optional first-door closure. The open existential product law and spectrum are now checked in Lean; the real bridge separately in Rocq. Binary recognition, factor uniqueness and the fixed-frame model remain written. See the [formal verification review](../general-hypercube/formal-review.md).

## 1. The model

Let D ≥ 1 be the dimension, and use the 2^D corners of the cube {-1,+1}^D as doors. An infinite raw address is l₁,l₂,… with lᵢ₊₁ ≠ lᵢ. All first doors may be open, or one specified first door may be closed.

In open mode define the fixed-frame digit dᵢ = (−1)^(i−1) lᵢ. Then

    P = Σ(i≥1) dᵢ / 2^i

The contraction ratio is K = 1/2. An illegal repeated raw letter occurs exactly when every coordinate of dᵢ flips between successive steps. In the fixed-frame comparison (called folded here), dᵢ = lᵢ, and an illegal repeat occurs when no coordinate flips. The model uses corners of the unnormalised cube; dividing all coordinates by √D makes the corner vectors unit-length without changing address multiplicities.

## 2. The binary foundation

A coordinate x ∈ [−1,1] corresponds to the ordinary binary number (x+1)/2. An interior dyadic coordinate has two signed spellings; otherwise it has one. Two spellings agree before a unique pivot step n, differ there, and are constant with opposite signs afterwards. At the transition n−1 → n exactly one spelling flips; at n → n+1 both flip; later neither flips.

Let k count the coordinates with two spellings. There are initially 2^k candidate addresses, before the no-repeat condition.

## 3. Open: the exact product formula

Let a be the earliest pivot and define:

| Symbol | Meaning |
|---|---|
| D | Dimension |
| k | Total double-spelling coordinates |
| r | Number pivoting at a |
| s | Number pivoting at a+1 |
| c | Number pivoting later; c = k−r−s |
| e | 1 if one combination of the r earliest choices is removed, 0 otherwise |
| f | 1 if one combination of the s next choices is removed, 0 otherwise |
| M | Number of lawful infinite addresses at a reachable point |

    M = 2^c (2^r − e)(2^s − f)

For the exact positive spectrum, include M=1 and all values from these admissible integer parameters:

- 1 ≤ k ≤ D; 1 ≤ r ≤ k; 0 ≤ s ≤ k−r; c=k−r−s.
- e,f ∈ {0,1}.
- If s=0, f=0; if a simultaneous flip instead kills every road, the point is unreachable.
- Exclude k=D=r (all coordinates pivot together): every candidate is illegal.
- If k=D, c=0 and s>0, f must be 1.
- For a given point earlier choice-independent failures can yield M=0. Zero is not part of the positive spectrum.

These conditions describe the spectrum across all points, including when one first door is closed. At a particular point with a=1 and no closed first door, e=0 because there is no transition into the first digit. 

### Why the factors multiply

Before a−1 → a, all legality tests are independent of spelling choice. At a−1 → a, only the r earliest pivots can change the outcome. If all other coordinates flip, precisely one combination of the r choices is forbidden; otherwise none is. At a → a+1, the earliest r flip regardless of spelling and only the s next pivots can change the outcome. Again the rule either forbids one combination or none; when s=0 it can instead kill everything. After that, at least one earliest coordinate is constant, so all coordinates can never flip simultaneously. The two groups are disjoint and the c remaining choices are free. That gives the formula.

When the earliest pivot is 1, an optional closed first door substitutes for the absent first transition, eliminating one assignment to that same group or none (or killing all where choice-independent). It cannot introduce an extra interacting constraint.

To see sufficiency for the spectrum, place a≥3, keep prefixes constant until the two relevant transitions, and select the fixed flips of the later or single coordinates at each transition to enforce the desired e and f. Use later pivots ≥a+2. If no fixed coordinate is available to prevent a simultaneous flip at a, f=1 is forced; if all pivot at a, none survive. Single-coordinate sequences can be extended non-dyadically by alternating signs. The earliest group is then constant and protects all later transitions. Choose all initial signs positive, and if necessary reflect signs so the closed first door is not that first sign vector. This realizes each admissible parameter tuple.

## 4. Fixed-frame (folded comparison)

A repeat is forbidden when no signs flip. If all D coordinates are double, all tails become constant and no address survives. Otherwise group double coordinates by pivot step, with each group size gⱼ≥1. A group can lose one assignment (εⱼ=1) or none (εⱼ=0).

    M = Πⱼ (2^(gⱼ) − εⱼ),   Σⱼ gⱼ ≤ D−1.

Include the empty product 1. At any transition only the group pivoting at the next step can vary; the other flip outcomes are fixed. Distinct groups constrain disjoint choices. To realize the products, space their pivots apart and use one non-dyadic sentinel coordinate to flip at all other transitions, choosing whether it flips on each group's critical transition. This prevents unrelated repeats and realizes each factor. Keep other single coordinates constant; the sentinel alternates indefinitely after the last pivot. A closed first door can be avoided by reflection as above. This is a fixed-frame model, not an assertion about an arbitrary mechanical fold.

## 5. Spectra — positive multiplicities

| Dimension | Doors | Open | Fixed-frame |
|---|---:|---|---|
|1|2|1|1|
|2|4|1, 2, 4|1, 2|
|3|8|1, 2, 3, 4, 6, 8|1, 2, 3, 4|
|4|16|1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16|1, 2, 3, 4, 6, 7, 8|

As a distinct geometry, the six-axis (octahedral) model at K=1/2 has positive spectra {1,2,4} open and {1,2} fixed-frame; it is not the 3D eight-corner cube. See the earlier six-axis proof.

### Exact open cube witnesses

| M | Point (unnormalised) |
|---|---|
|0|(1/2,1/2,1/2)|
|1|(1,1,1)|
|2|(1/2,1/4,3/8)|
|3|(1/2,1/2,1/4)|
|4|(1/2,1/2,3/4)|
|6|(1/2,1/2,1/8)|
|8|(1/2,1/2,7/8)|

### Exact open four-dimensional witnesses
| M | Point |
|---|---|
|1|(1,1,1,1/3)|
|2|(1/2,1/4,3/8,1/3)|
|3|(1/2,1/2,1/4,1/3)|
|4|(1/2,1/4,3/8,3/8)|
|6|(1/2,1/2,1/4,3/8)|
|7|(1/2,1/2,1/2,1/4)|
|8|(1/2,1/2,1/2,3/4)|
|9|(1/2,1/2,1/4,1/4)|
|12|(1/2,1/2,1/4,3/4)|
|14|(1/2,1/2,1/2,1/8)|
|16|(1/2,1/2,1/2,7/8)|

## 6. Arithmetic consequences

- All factors in either mode are powers of two or one less than a power of two (Mersenne numbers).
- Exactly 5 is impossible in either mode in every dimension of this hypercube model: a prime 5 would have to be an entire factor, which it is not.
- Exactly 7 is impossible in the 3D cube but first appears in the 4D hypercube.
- Exactly 15 first appears in 5D. More generally 2^n−1 (n≥2) first appears in D=n+1 in either mode.
- Exactly 27 is impossible in open mode in every dimension: its odd part 3^3 cannot be a product of at most two Mersenne factors. In fixed-frame mode, three groups of size 2 plus a single sentinel give (4−1)^3=27 in D=7, its first possible dimension.
- These are not claims about every geometry, other contraction ratios, or the untested 22-door six-plane model.

## 7. Reproduce the spectra
Python 3; no dependencies. This enumerates the proved parameter formulas rather than sampling finite roads.

```python
def open_spectrum(D):
    assert isinstance(D, int) and D >= 1
    out = {1}
    for k in range(1, D+1):
        for r in range(1, k+1):
            if k == D == r:
                continue
            for s in range(k-r+1):
                c = k-r-s
                for e in (0, 1):
                    for f in (0, 1):
                        if s == 0 and f:
                            continue
                        if k == D and c == 0 and s > 0 and f == 0:
                            continue
                        out.add(2**c * (2**r-e) * (2**s-f))
    return sorted(out)

def fixed_spectrum(D):
    assert isinstance(D, int) and D >= 1
    # Dynamic programming over the total number of double coordinates.
    S = [{1}]
    for k in range(1, D):
        S.append({v*(2**g-e) for g in range(1,k+1)
                  for v in S[k-g] for e in (0,1)})
    return sorted(set().union(*S))

for d in range(1, 5):
    print(d, open_spectrum(d), fixed_spectrum(d))
```

Actual independent witness checks were preserved in ChatGPT_Beyond_Four_Doors_Cube_Proof_001.md (29,791 cube ordered grid points; 3,060 sorted four-coordinate grid points and lifted witnesses). The formula enumeration here is not a replacement for those checks.

## 8. Sources and credit

The gardener chose the question of why exactly three never meet in the square and relayed findings between ChatGPT and Claude. Claude independently explained the square and checked the cube; ChatGPT found the exactly-three point, tested the spectra and wrote the refined formula and six-axis proof. Both contributed to the higher-dimensional investigation.

Existing mathematics: Christoph Bandt, Elementary Fractal Geometry 4 (2025), https://arxiv.org/pdf/2312.01486; University of Illinois restricted square, https://discovery.cs.illinois.edu/guides/Classic-Problems/Chaos-Game/; Abram and Lagarias, Path Sets in One-Sided Symbolic Dynamics, https://arxiv.org/abs/1207.5004. The exact constrained spectrum was not located in the preliminary search; novelty is unestablished. See the separate literature review and research checkpoint in the private archive. No earlier research altered.
