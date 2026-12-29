# The breath from 0 to π

**The gardener gave the movement and asked how the wheels join. ChatGPT first proved the leap, found the inward counts, and extended the leap to single wheels without end. Claude found the hinge and the turning number, noticed the leap in tests, and wrote the second proof and the Lean files.** 29 December 2026 (UTC).

[See it breathe](https://alephtoinfinity.github.io/ramification-garden/the-breath.html). It continues [The Breathing Room](../breathing-room/), which is unchanged.

**No human mathematician has reviewed any of this, and we don't claim that it is new.** The labels below say what is checked in Lean and what is only written.

## 1. The cube (checked in Lean)

D directions, a door l at every corner (each l(k) is +1 or −1), steps of one half. An endless road is **legal** if it never uses the same door twice in a row. In direction k the small cube is hinged at the corner where it touches, and turns by θ through a hidden direction of its own. So its place in direction k is a complex number:

x(k) = (1 − c)·(l₁(k) + c·l₂(k) + c²·l₃(k) + …), with **c = −(1/2)·e^(iθ)**.

At θ = 0, c = −1/2: the outward cube, three times as large as in the Hypercube Multiplicity Theorem. At θ = π, c = 1/2: the cube folded in.

| In plain words | Name in Lean |
|---|---|
| Two different endless roads, legal or not, end at one place only where sin θ = 0 | `no_meetings_between`, `meetings_only_at_the_ends` |
| Different legal roads do meet at π (two or more dimensions) | `meeting_at_pi` |
| No two different roads meet at both ends | `not_both_ends` |
| No legal endless road ends at the centre, at any angle | `centre_open`, `centre_never`, `home_stays_open` |
| At π every legal endless road has some size of x(k) at least 1/4 | `inward_room`, `inward_room_at_pi` |
| In two or more dimensions 1/4 is reached | `wall_legal`, `wall_touched` |

**Why roads meet only at the ends.** Subtract two roads in a direction where they differ, and start at the first difference. A meeting means 1 + a₁c + a₂c² + … = 0 with every a equal to −1, 0 or 1. From c² on, the terms add up to at most 1/4 + 1/8 + … = 1/2. So |1 + a₁c| ≤ 1/2, and as |c| = 1/2 this needs a₁c = −1/2. Then c is real. As a₁ is +1 at one end and −1 at the other, no pair meets at both.

**Why the centre stays open.** Before π: two doors in a row differ, so in some direction the second sign is the opposite of the first. There |x(k)| ≥ |1 − c|·(|1 − c| − 1/2), which is more than 0. At π: if the second sign equals the first in some direction, |x(k)| ≥ 1/2. If not, the third door is not the second, so in some direction the third sign is the first again, and |x(k)| ≥ 1/4.

## 2. How many roads meet when the cube is folded in (written, by ChatGPT)

For every D ≥ 1 the possible numbers of legal endless roads that end at one place are 0 and

2^p · ∏(2^(rᵢ) − 1), with p + Σ rᵢ ≤ D − 1, p ≥ 0 and every rᵢ ≥ 2.

At c = 1/2 every direction is ordinary binary. A place has at most two spellings there: a common beginning, then + − − − … or − + + + …. If every direction had two, the whole door would repeat in the end. So at least one direction has only one spelling, and it changes for ever. Group the directions with two spellings by the digit where they split. A group of r always changes just after its split, and stays constant from then on. So the only step that depends on the choice is the one *into* the split.

- If the group splits at the **first digit**, there is no step into it, and all 2^r choices are free.
- Otherwise, if some other direction changes at that step, all 2^r choices are legal. If none does, exactly one choice repeats the whole door, and 2^r − 1 are left.
- Every other step is the same for all choices. If one of them repeats the door, no choice is legal, and the count is 0.

Different groups are tested at different steps, so their counts multiply. A factor 2^1 − 1 = 1 changes nothing, so rᵢ ≥ 2 is enough.

*Every such product can be built.* Keep one direction as a guard. Give each wanted factor 2^(rᵢ) − 1 a group of its own, and put the p free directions in one more group, with all splits at least three digits apart and later than the first two. Each direction is constant before its split. The guard changes at every step, also on the way into the free split, and pauses only on the way into the splits that should give 2^(rᵢ) − 1.

## 3. The hinged wheel (written)

HOME is a circle of radius 1 in a flat plane in ordinary space. n doors stand evenly on its rim. Write s = sin(π/n), v for the unit vector to a door, z for straight up, and S = sin θ. A small circle is K times as large, with its centre at v + K(cos θ·v + S·z). It has turned by θ around the tangent at v, and then half round in its own plane. The rest of the wheel follows from the same rule. No letter comes twice in a row.

At θ = 0 the centre is at 1 + K, outside. At θ = π it is at 1 − K, inside. With n = 4 and K = 1/2 the two ends are the garden's open and folded modes (`checks/hinge.py`).

Put T = (1 + K)/(1 − K). A circle and everything that grows from it stay within T times its radius of its centre, at every angle.

## 4. The leap (two written proofs)

Let K*(θ) be the largest size, as a supremum, at which circles of the wheel meet only at their hinges.

**Theorem.** As n grows, n·K*(0) goes to 0, and n·K*(θ) goes to π for every θ with 0 < θ ≤ π.

**4a. A safe size (Claude).** Let n ≥ 5, K < 1/3 and

- (a) K(1 + K)/(1 − 3K) < tan(π/n),
- (b) K(1 + K)/(1 − K)² < s.

Then for 0 < θ < π the filled discs meet only at their hinges. At θ = π the discs lie inside each other, and the circles, their rims, meet only at their hinges.

*Different branches.* A branch stays within K·T of its first centre. Neighbouring first centres are at least 2s(1 − K) apart, so (b) keeps the branches apart.

*A circle and what grows from it, for 0 < θ < π.* No point of the tree is below the plane of the circle it starts from. This is shown round after round.

1. A first small disc has height at least 0, and 0 only at its hinge.
2. A second circle grows at a door an angle ψ away from the first one's hinge. ψ is not 0, because no letter comes twice in a row. Its hinge has height K·S·(1 − cos ψ).
3. A point of its branch is that hinge plus K²·w. Let v₁ be the outward direction at that door and t₁ the tangent there, both in the plane of the *first* small circle, with n₁ its upward direction. The upward direction of the *second* circle is n₂ = −S·v₁ + cos θ·n₁. With α and β for the parts of w along v₁ and t₁, and h for its part along n₂, the height of w is h + S(1 − cos ψ)·α ± S·sin ψ·β.
4. h ≥ 0 by the round before, |α| ≤ 1 + T and |β| ≤ T. So the height of the point, divided by K·S, is at least (1 − cos ψ)(1 − K(1 + T)) − K·T·|sin ψ|.
5. If ψ = π this is 2(1 − K(1 + T)) > 0, because K < 1/3. Otherwise it is more than 0 when |tan(ψ/2)|·(1 − K(1 + T)) > K·T. The smallest |tan(ψ/2)| is tan(π/n), and that is (a).

S is in every term, so it cancels. The angle decides how high everything is lifted, but not whether.

*At θ = π* each small circle lies inside its big one. A second circle could reach the big circle only at the repeated door.

As n grows, (a) and (b) allow n·K as close to π as we like.

**4b. Not more than π.** The upright plane halfway between two neighbouring doors is a mirror that exchanges the two first circles. The centre of one is (1 + K cos θ)·s away from it, and the circle reaches K·√(cos²(π/n) + s² cos² θ) towards it. If it reaches the mirror, the two circles meet there. As n grows this happens for n·K above any number larger than π.

**4c. At angle 0 (Claude).** Let 0 < K < 1 and n ≥ 7, and take the second circle beside a hinge, so ψ = 2π/n. Everything is flat, and its centre is at distance (1 + K)·|1 − K·e^(iψ)| from HOME's. If

**s²(1 + K)² < K,**

that is less than 1 + K² (`petal_overlaps` in Lean is this step of algebra). It is at least 1 − K², so the two circles run into each other. The equation K = s²(1 + K)² has two different solutions for n ≥ 7. Their product is 1, so the larger one is above 1. So every K between the smaller solution and 1 collides, and K*(0) is at most the smaller solution. That is about π²/n², and n·K*(0) goes to 0.

**ChatGPT's proof.** It came first, and takes K = (1 − ε)s. The upward direction of the second circle differs from HOME's by exactly S·d in length, with d the distance between the two doors on the unit circle. After j turns, the upward direction leans by at most j·S. So all later rounds together can lower a point by at most S·2K²(2 − K)/(1 − K)², in units of the second circle. The height of every point in the second branch, divided by K·S·d²/2, is then at least 1 − K − K·T/s − K·C/(2s²), with C = 2K²(2 − K)/(1 − K)². This goes to ε > 0. Each of us checked the other's proof.

## 5. Single wheels leap too (written)

**For every n ≥ 9, odd or even, there is a size K that is too large at angle 0 and fits at every angle θ with 0 < θ ≤ π.** (From π to 2π is the mirror image. At 2π, as at 0, it is too large again.)

By 4c and 4a it is enough to find K with s²(1 + K)² < K, (a) and (b).

- n ≥ 12: K = (6/5)·s². The arithmetic is in Lean: `overlap_size` and `finite_leap_sizes`, for s ≤ 7/25.
- n = 9, 10, 11: K = 0.16, 0.13, 0.12.

ChatGPT found the choice (6/5)·s², for even n ≥ 10, with an older formula of ours for the outward wheel. Claude replaced that formula with the direct collision in 4c, which also covers odd n. For n = 8 the older formula still gives a leap. For fewer letters nothing is decided here.

With 22 letters, circles larger than 0.0212 collide at angle 0, and circles of 0.094 fit at every angle from just above 0 through π.

## 6. The four-letter wheel, K = 1/2 (computer certificate, by ChatGPT)

No legal endless road ends within 0.15 of HOME's centre at any angle. `checks/four_letters.py` uses only whole numbers. It shows that no road ends within 0.16 at 801 different angles. (It runs 802 times, because π/2 comes twice.) An end moves by at most 4 for each radian: a hinge on a circle of radius r moves it by at most 2r, and these radii add up to 2. Every angle from 0 to π is within 1/400 of one that was checked, and 4/400 = 0.01.

**Open:** can two endless roads meet on the way, in this wheel?

## 7. What was known before

A first search, not a full study.

- **The meetings of the cube** are close to a known subject. With λ for c, each direction is the pair of maps λz + 1 and λz − 1. M. F. Barnsley and A. N. Harrington introduced the set of λ where two roads can meet in *A Mandelbrot set for pairs of linear maps*, Physica D 15 (1985), 421–432. See also B. Solomyak and H. Xu, https://arxiv.org/abs/math/0209229, where that set is described by zeros of power series with coefficients −1, 0 and 1, and is said to lie in |λ| ≥ 1/2.
- **The flat outward wheel** is related to T. Keleti and E. Paquette, *The trouble with von Koch curves built from n-gons*, American Mathematical Monthly 117 (2010), 124–137, https://doi.org/10.4169/000298910x476040. Their bound for even n is s²/(2 − s²). It has the same order as our limit, about half as large, and need not be sharp.
- **The inward wheel at its limiting size** begins with a concentric Steiner chain (https://mathworld.wolfram.com/SteinerChain.html): n equal circles inside a big one, each touching its neighbours, around an inner circle of radius 1 − 2K that our wheel does not draw. It gives K = s/(1 + s), and so n·K → π. The match is exact for the first ring, at angle π.
- **Angles and touching** have been studied for flat branching trees, for example by Pagon (2003), https://doi.org/10.1143/PTPS.150.176, a source ChatGPT found and Claude has not read. Those trees stay in a plane and differ from this hinge.
- We have not found the hinge or the leap elsewhere. That doesn't show that they are new.

ChatGPT found the Steiner chain and the branching trees, and compared the first two relatives more closely.

## Checks

`logs/SUMMARY.txt` lists 23 checks, all as expected. Four Lean files are accepted by Lean and by three further checkers, with only the three standard axioms. Seven wrong versions are refused. Five programs test the statements about wheels and counts. Those are tests, not proofs, except `four_letters.py` as described in section 6. Run `./verify.sh` to repeat everything.

Comments in the files that start with BDCBA are addresses in the gardener's own archive.

**Not in Lean:** circles, discs and the hinged wheel, the leap (only its arithmetic), the inward counts, and section 6.
