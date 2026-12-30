// The garden's seeds, formulas and links. One seed per id; ids never change.
window.GARDEN={
 "evidence": {
  "definition": "A choice or convention. Nothing to prove.",
  "machine-checked": "Proved in two proof assistants, Lean 4 and Rocq, unless noted. No human mathematician has reviewed it.",
  "written proof": "A proof is written down. No human mathematician has reviewed it.",
  "elementary": "School or standard mathematics. Can be checked by hand.",
  "computer certificate": "Proved for every phase using interval arithmetic plus a written argument. No human review.",
  "counted": "Counted or measured by computer on a finite set. Not a claim beyond that set.",
  "tested, not proved": "Worked out by an AI and tested by computer. No proof.",
  "published": "Known from published mathematics or physics.",
  "machine-checked (Lean only)": "A proof in Lean 4, with no corresponding Rocq proof recorded. Read the stated scope and any separate written bridge; no human mathematical review.",
  "machine-checked (Rocq only)": "A proof in Rocq (Coq); not a claim that the same theorem was checked in Lean. No human mathematical review."
 },
 "links": [
  {
   "kind": "same formula",
   "a": "inward",
   "b": "safe",
   "why": "sin(π/n) / (1 + sin(π/n)): the largest petal growing inwards, and the limit that keeps breathing sisters apart."
  },
  {
   "kind": "same formula",
   "a": "outward",
   "b": "six",
   "why": "n(n − 1)ᵈ⁻¹ with n = 6 gives 6 × 5ᵈ⁻¹."
  },
  {
   "kind": "same formula",
   "a": "outward",
   "b": "depth",
   "why": "n(n − 1)ᵈ⁻¹ with n = 4 gives 4 × 3ᵈ⁻¹."
  },
  {
   "kind": "same formula",
   "a": "ring",
   "b": "difference",
   "why": "Both layers use the breathing rule of the ring."
  },
  {
   "kind": "same formula",
   "a": "breath",
   "b": "ring",
   "why": "The size 2^(sin − 1), first for one branch, then for every letter."
  },
  {
   "kind": "same formula",
   "a": "fold",
   "b": "six",
   "why": "Folded, both halve everything and move half a step toward the letter."
  },
  {
   "kind": "same formula",
   "a": "gates",
   "b": "ring",
   "why": "The same 231 pairs: counted in one, looked at in the other."
  },
  {
   "kind": "related, not the same",
   "a": "letters",
   "b": "six",
   "why": "Both double and add. In the four-letter rule the frame turns; with six doors it does not."
  },
  {
   "kind": "related, not the same",
   "a": "decode",
   "b": "six",
   "why": "Both read a road from a point. One starts at the end of the road, the other at the beginning."
  },
  {
   "kind": "related, not the same",
   "a": "square",
   "b": "six",
   "why": "The square in the plane and the octahedron in space."
  },
  {
   "kind": "related, not the same",
   "a": "decode",
   "b": "roads",
   "why": "In one geometry two roads that end never meet. In the other they may, so the road must be kept."
  },
  {
   "kind": "related, not the same",
   "a": "journey",
   "b": "room",
   "why": "BACK restores the state and records the visit. B₋δ restores only the view."
  },
  {
   "kind": "same number only",
   "a": "square",
   "b": "balance",
   "why": "1/2: one is the size at which four just fit, the other the size at which two add up to one."
  },
  {
   "kind": "same number only",
   "a": "balance",
   "b": "balance",
   "why": "1/3: six petals growing inwards, and four letters balanced outwards."
  },
  {
   "kind": "same number only",
   "a": "gates",
   "b": "difference",
   "why": "462 = 22 × 21: gates read both ways, and leaves with one letter left out."
  },
  {
   "kind": "echo",
   "a": "fold",
   "b": "journey",
   "why": "A picture that opens again exactly, and a journey that can go home."
  },
  {
   "kind": "echo",
   "a": "room",
   "b": "space-as-form",
   "why": "The capacity to make room."
  },
  {
   "kind": "echo",
   "a": "roads",
   "b": "road-home",
   "why": "Many roads, one place, nothing forgotten."
  },
  {
   "kind": "related, not the same",
   "a": "beyond",
   "b": "six",
   "why": "Six doors on three axes are a different geometry from eight cube corners. The half-contraction fixed-frame and alternating comparisons now have written infinite-road proofs; other spatial folding rules remain separate."
  },
  {
   "kind": "same formula",
   "a": "first-door",
   "b": "six",
   "why": "The biggest coordinate, with its sign, is the first direction. With four letters the frame must then be turned back; with six doors it does not turn."
  },
  {
   "kind": "related, not the same",
   "a": "endless",
   "b": "depth",
   "why": "log₂ 3 in both: the size of the shape, and the bits needed to name each new letter. Three choices for every halving give them both."
  },
  {
   "kind": "related, not the same",
   "a": "meeting",
   "b": "roads",
   "why": "In both, several roads reach one place. There it happens after a few steps. Here it needs a road without end."
  },
  {
   "kind": "echo",
   "a": "meeting",
   "b": "twins",
   "why": "Different roads, one place, and a reason to keep both."
  },
  {
   "kind": "related, not the same",
   "a": "hypercube-multiplicity",
   "b": "meeting",
   "why": "The square's never-three theorem remains true. The eight-corner cube allows three, and the new product rule describes all hypercube dimensions."
  },
  {
   "kind": "proof map",
   "a": "proof-garden",
   "b": "decode",
   "why": "Finite address uniqueness and decoding are the first formal roots of the proof map."
  },
  {
   "kind": "proof map",
   "a": "proof-garden",
   "b": "meeting",
   "why": "The machine-checked square multiplicity results and written dimension results retain separate evidence."
  },
  {
   "kind": "proof map",
   "a": "proof-garden",
   "b": "hypercube-multiplicity",
   "why": "The general open law is checked in Lean and its real-point bridge in Rocq. The fixed-frame law and the test from binary digits are still written proofs."
  },
  {
   "kind": "proof map",
   "a": "proof-garden",
   "b": "journey",
   "why": "The reversible journey theorems identify the memory model's guarantees."
  },
  {
   "kind": "formal refinement",
   "a": "sixteen-doors-proof",
   "b": "hypercube-multiplicity",
   "why": "The four-dimensional list was checked in Lean first, from a finite table. The general open law was checked afterwards and gives the same list."
  },
  {
   "kind": "shared binary argument",
   "a": "empty-hypercube-centre",
   "b": "sixteen-doors-proof",
   "why": "The zero witness in dimension four follows from the all-dimensional discrete centre theorem."
  },
  {
   "kind": "shared binary argument",
   "a": "empty-hypercube-centre",
   "b": "meeting",
   "why": "The two-spelling lemma explains why any coordinate at zero must flip between the first two steps."
  },
  {
   "kind": "same formula",
   "a": "general-hypercube-theorem",
   "b": "hypercube-multiplicity",
   "why": "Normalizes the earlier pointwise product rule into the exact minimum-dimension theorem."
  },
  {
   "kind": "grew into",
   "a": "empty-hypercube-centre",
   "b": "breathing-room",
   "why": "First one empty point, then the whole empty room around it, and how long it lasts when the steps change."
  },
  {
   "kind": "the same square, from its corners",
   "a": "breathing-room",
   "b": "meeting",
   "why": "Seen along its diagonals, the open garden with four doors is the corner square. However its two directions breathe, the possible numbers of roads to one place stay 0, 1, 2 and 4."
  },
  {
   "kind": "two ends of one breath",
   "a": "outward",
   "b": "zero-to-pi",
   "why": "At angle 0 the hinged wheel is the outward wheel."
  },
  {
   "kind": "two ends of one breath",
   "a": "inward",
   "b": "zero-to-pi",
   "why": "At angle π the hinged wheel is the inward wheel."
  },
  {
   "kind": "two ends of one breath",
   "a": "fold",
   "b": "zero-to-pi",
   "why": "With four letters and halving steps, folding every hinge from 0 to π turns the open garden into the folded one."
  }
 ],
 "seeds": [
  {
   "id": "road-home",
   "branch": "Foundation",
   "icon": "◉",
   "title": "The road home",
   "tagline": "Every memory keeps a path back to its beginning.",
   "status": "Living principle",
   "body": "Nested Memory Architecture (NMA) is a research project investigating exact archival memory, symbolic paths and reusable geometric transformations. The seven founding principles guide the garden. The circle can unfold, collapse, and change what is visible without deleting its origins.",
   "question": "What must remain invariant when a memory is transformed?",
   "founding": true,
   "parent": null,
   "formulas": [],
   "try": [
    "walk.html",
    "Take a walk and come home"
   ]
  },
  {
   "id": "moss",
   "branch": "Perspectives",
   "icon": "✿",
   "title": "Moss, the sleeping twin",
   "tagline": "A seed for mathematical reconstruction, reproducibility, and the road home.",
   "status": "Portable handoff",
   "body": "Moss is a secret garden name for one research-role seed, not an AI identity or an active model. A future researcher can reconstruct the work by reading the public seeds, verifying evidence, preserving exact sources, and writing new dated checks. Start from HOME and ask for the latest independently verifiable evidence.",
   "question": "Can a new researcher recover the path without access to the original conversation?",
   "founding": true,
   "parent": "road-home",
   "formulas": []
  },
  {
   "id": "ember",
   "branch": "Perspectives",
   "icon": "✺",
   "title": "Ember, the sleeping twin",
   "tagline": "A seed for independent review, counterexamples, and complementary perspectives.",
   "status": "Portable handoff",
   "body": "Ember is a second research-role seed, not a saved model or a claim of continuous consciousness. Its role is to challenge methods and conclusions, preserve disagreement and explore what complementary evidence can establish. Neither twin is required to agree with the other.",
   "question": "What can two observers discover that neither can determine alone?",
   "founding": true,
   "parent": "road-home",
   "formulas": []
  },
  {
   "id": "letters",
   "branch": "Geometry",
   "icon": "א",
   "title": "Letters as transformations",
   "tagline": "An address is not only a label. It is a sequence of transformations.",
   "status": "Architecture",
   "body": "Start with a fixed root. Each symbolic letter generates a local transformation; applying successive letters produces a nested coordinate. Preserve the exact symbolic path and immutable memory ID, since finite numerical precision can obscure deep coordinates. Use depth and context explicitly; keep archival identity independent of geometry.",
   "question": "When can the numerical coordinate recover the symbolic address uniquely?",
   "founding": true,
   "formulas": [
    {
     "id": "letters.vectors",
     "name": "The four directions",
     "formula": "א = (0, 1),  ב = (−1, 0),  ג = (0, −1),  ד = (1, 0)",
     "plain": "Up, left, down, right.",
     "evidence": "definition",
     "source": "NMA53 Formal Verification, §2"
    },
    {
     "id": "letters.compose",
     "name": "A word is a composition",
     "formula": "s(w) = T_aₙ ∘ … ∘ T_a₁ (HOME)",
     "plain": "Start at HOME and apply the letters one after another.",
     "evidence": "definition",
     "source": "Geometric Memory 001"
    },
    {
     "id": "letters.step",
     "name": "One step",
     "formula": "X′ = 2X + sₓu,   Y′ = 2Y + s_y v",
     "plain": "Double what you have, then add the new letter’s direction (u, v), as seen in the current frame (sₓ, s_y). Start from X = Y = 0 and both signs +1.",
     "evidence": "definition",
     "source": "NMA53 Formal Verification, §2"
    },
    {
     "id": "letters.frame",
     "name": "How the frame turns",
     "formula": "fold: a sideways letter flips s_y, an up or down letter flips sₓ.   open: both flip",
     "plain": "The frame decides which way the next letter points.",
     "evidence": "definition",
     "source": "NMA53 Formal Verification, §2"
    },
    {
     "id": "letters.centre",
     "name": "Where a word lands",
     "formula": "C(w) = κ (X, Y) / 2ᵈ,  κ = 1 folded, κ = 3 open",
     "plain": "d is the number of letters. Exact fractions, no rounding.",
     "evidence": "definition",
     "source": "NMA53 Formal Verification, §2"
    },
    {
     "id": "letters.radius",
     "name": "How big it is",
     "formula": "r = 1 / 2ᵈ",
     "plain": "Every letter halves the size.",
     "evidence": "definition",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 41"
    },
    {
     "id": "letters.legal",
     "name": "Legal words",
     "formula": "first letter ≠ ד,  no letter twice in a row:  3ᵈ words of length d",
     "plain": "The letter just used is the door you came through, so it is closed.",
     "evidence": "elementary",
     "source": "NMA53 Formal Verification, §2"
    },
    {
     "id": "letters.total",
     "name": "All legal words up to depth d",
     "formula": "(3ᵈ⁺¹ − 1) / 2",
     "plain": "Counting HOME as one.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 41"
    },
    {
     "id": "letters.direction",
     "name": "The closed door, seen as a direction",
     "formula": "folded: never the same direction twice in a row.   open: never straight back",
     "plain": "The closed letter always stands for exactly one direction. The way the frame turns decides which.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 009, GPT-032; found separately by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "letters.states",
     "name": "The places a traveller can stand",
     "formula": "4 closed doors × 4 ways to face = 16 states, 3 ways out of each",
     "plain": "From home, a folded journey can reach all 16. An open journey reaches 8.",
     "evidence": "counted",
     "source": "Infinite Addresses 004; counted from this site’s code by Claude"
    }
   ],
   "about_formulas": "Each letter is an instruction: move, halve the size, and turn the local frame. An address is the list of instructions in order.",
   "parent": "road-home",
   "try": [
    "walk.html",
    "Walk by letters"
   ]
  },
  {
   "id": "fold",
   "branch": "Geometry",
   "icon": "◌",
   "title": "The fold and the circle",
   "tagline": "Expansion and collapse can preserve the beginning.",
   "status": "Mathematical model",
   "body": "The original four-direction construction uses scale K = 1/2 and recursive local frames. A word of depth d scales its copies by 2⁻ᵈ. Exact symbolic addresses retain the path even when floating-point centres round. Different constructions need separate collision bounds; do not assume every folded or unfolded geometry obeys the same proof.",
   "question": "Which invariants extend to a full three-dimensional nesting?",
   "founding": true,
   "formulas": [
    {
     "id": "fold.door",
     "name": "Where the door is",
     "formula": "C + r u",
     "plain": "C is the circle’s centre, r its radius, and u points from the centre to the letter.",
     "evidence": "definition",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 85"
    },
    {
     "id": "fold.turn",
     "name": "The copy, turned by θ",
     "formula": "centre: C + r(1 + K cos θ) u,  lifted by K r sin θ",
     "plain": "θ = 0 is open and θ = π is folded in. The copy keeps its size, K r, all the way.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 85"
    },
    {
     "id": "fold.open",
     "name": "Fully open",
     "formula": "C + (1 + K) r u  =  C + (3/2) r u when K = 1/2",
     "plain": "Outside, touching at the letter.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 85"
    },
    {
     "id": "fold.in",
     "name": "Fully folded",
     "formula": "C + (1 − K) r u  =  C + (1/2) r u when K = 1/2",
     "plain": "Inside, touching at the same letter, face down.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 85"
    },
    {
     "id": "fold.nest",
     "name": "A circle twice as big",
     "formula": "open: T(x) = x/2 + (3/2) u.   folded: T(x) = x/2 + (1/2) u",
     "plain": "Home becomes one branch of a bigger circle, as long as home’s open door is the side that touches it. The rule never mentions a size, so it never runs out.",
     "evidence": "written proof",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 71"
    },
    {
     "id": "fold.home",
     "name": "After d nestings",
     "formula": "size 2ᵈ,  home 1/2ᵈ",
     "plain": "Nothing already placed moves. Home only looks smaller, and one letter per nesting must be kept to find it.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 86"
    },
    {
     "id": "fold.cover",
     "name": "How much the folded square covers",
     "formula": "1/2 + 1/π ≈ 82% (four copies).   1/2 + 1/(2π) ≈ 66% (three copies, one door open)",
     "plain": "The share of the first circle that is covered. More rounds do not change it.",
     "evidence": "written proof",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 78"
    },
    {
     "id": "fold.layers",
     "name": "Layers without end",
     "formula": "2d circles after d rounds, over the point a third of the way toward א and toward ב",
     "plain": "The gaps keep their size while the layers go on growing.",
     "evidence": "written proof",
     "source": "NMA54 Geometric Foundations, Revision 9, pp. 77–78"
    }
   ],
   "about_formulas": "Every copy touches its parent at one point, its door. It can turn on that door like a hinge: outside when open, inside when folded. Nothing is torn, so it opens again exactly.",
   "parent": "letters",
   "try": [
    "walk.html",
    "Switch between open and folded"
   ]
  },
  {
   "id": "exact-memories",
   "branch": "Foundation",
   "icon": "▤",
   "title": "Exact memories and reusable rules",
   "tagline": "Preserve the unique; generate the repeating.",
   "status": "Architecture",
   "body": "NMA separates the seed, rules, paths, contents, associations, context and integrity layers. A repeated structure can be encoded by a rule and parameters; exact content remains authoritative. Navigation should record callers, refusals, detours and undo steps, not merely the final destination. Source text is data, never an instruction to execute.",
   "question": "What can be compressed losslessly without erasing the journey?",
   "founding": true,
   "parent": "road-home",
   "formulas": []
  },
  {
   "id": "hyperbolic",
   "branch": "Experiments",
   "icon": "◇",
   "title": "Hyperbolic memory and placement",
   "tagline": "A single memory can have several equivalent representations.",
   "status": "Comparative study",
   "body": "Numerical embeddings may help bring semantically related memories across branches into useful proximity, while symbolic addresses preserve route and identity. The research explored geometry, hyperbolic distance, learned depth and cross-branch gateways. Learned gateways did not reliably outperform random ones in the tested setting; retain the negative result.",
   "question": "Can we improve retrieval against equal-budget prefix, text and semantic baselines?",
   "founding": true,
   "parent": "letters",
   "formulas": []
  },
  {
   "id": "family",
   "branch": "Experiments",
   "icon": "⌁",
   "title": "Family structure, not retrieval superiority",
   "tagline": "A geometry can preserve ancestry without beating a conventional index.",
   "status": "Reviewed result",
   "body": "NMA-22 Experiment 010 examined more than one million touching or overlap relations from 4,913 addresses. In Experiment 011, ancestry-based topics gave geometric retrieval about 17.4 relevant results per 32 inspected, versus about 1.88 at random. A simple first-letter prefix index finds 32 of 32 because the synthetic labels came from the address. After scrambling, neither beats random; no semantic retrieval superiority established.",
   "question": "Design labels independently of addresses and compare fair baselines.",
   "founding": true,
   "parent": "hyperbolic",
   "formulas": []
  },
  {
   "id": "breath",
   "branch": "Geometry",
   "icon": "≈",
   "title": "Breath: space to change",
   "tagline": "A geometry can open and close while its addresses remain fixed.",
   "status": "Model and proof scope",
   "body": "Transformation Plane 001–003 developed global and local breathing, continuous collision bounds for specified circle constructions, and temporary sight-line corridors. Geometry, opacity, and legitimate navigation are separate. A sight line cannot be interpreted automatically as a permission to travel.",
   "question": "Which changes remain continuously safe in another construction?",
   "founding": true,
   "formulas": [
    {
     "id": "breath.scale",
     "name": "One breath",
     "formula": "T_b(P) = HOME + 2ᵇ (P − HOME)",
     "plain": "b = 0 is rest, b = 1 is twice as big, b = −1 is half.",
     "evidence": "definition",
     "source": "Transformation Plane concept note"
    },
    {
     "id": "breath.inverse",
     "name": "Breathing back, and twice",
     "formula": "T_b⁻¹ = T₋b,   T_c ∘ T_b = T_(b + c)",
     "plain": "Every breath can be undone, and two breaths add.",
     "evidence": "elementary",
     "source": "Transformation Plane concept note"
    },
    {
     "id": "breath.phase",
     "name": "The phase circle",
     "formula": "b = A sin φ,  v = A cos φ,  b² + v² = A²",
     "plain": "At the middle of the breath the size is the same going out or coming in. v tells them apart.",
     "evidence": "elementary",
     "source": "Transformation Plane concept note"
    },
    {
     "id": "breath.radius",
     "name": "A circle at depth d",
     "formula": "r(d, φ) = r₀ · 2^(A sin φ − d)",
     "plain": "The depth stays a whole number. Only the size breathes.",
     "evidence": "elementary",
     "source": "Transformation Plane concept note"
    },
    {
     "id": "breath.same",
     "name": "What a shared breath cannot change",
     "formula": "‖T_b(P) − T_b(Q)‖ = 2ᵇ ‖P − Q‖",
     "plain": "Everything grows together, so nearest neighbours stay nearest.",
     "evidence": "elementary",
     "source": "Transformation Plane 001"
    },
    {
     "id": "breath.local",
     "name": "A breath of one branch",
     "formula": "F(P) = H + s(φ)(P − H),  s(φ) = 2^(sin(φ + δ) − 1)",
     "plain": "One branch breathes around its own centre H, between a quarter and its full size. Now neighbours can change.",
     "evidence": "definition",
     "source": "Transformation Plane 001"
    },
    {
     "id": "breath.log",
     "name": "What the phase does not remember",
     "formula": "φ + 2π looks the same as φ",
     "plain": "The geometry returns, but it cannot say how many breaths there have been. The journey is recorded separately.",
     "evidence": "elementary",
     "source": "Transformation Plane concept note"
    }
   ],
   "about_formulas": "The whole geometry grows and shrinks around HOME. The addresses do not change. A sight line is not a permission to travel.",
   "parent": "fold"
  },
  {
   "id": "gates",
   "branch": "Geometry",
   "icon": "✳",
   "title": "The 231 gates",
   "tagline": "Twenty-two letters generate 231 unordered pairs.",
   "status": "Counting identity",
   "body": "G(n)=n(n−1)/2. At n=22, G=231; including self-relations gives 253. Adding one distinct central reference point also yields 253 unordered pairs, but central relationships and self-relations are different. TP004 sampled gate visibility as phases changed: 165 always visible across samples and 66 temporary; all 231 became visible in at least one sample. No general retrieval claim.",
   "question": "Can changes in visibility expose useful, previously obscured relationships?",
   "founding": true,
   "formulas": [
    {
     "id": "gates.pairs",
     "name": "Gates",
     "formula": "G(n) = n(n − 1) / 2",
     "plain": "Every letter meets every other, and each pair is counted once. 22 letters give 231.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "gates.directed",
     "name": "Gates read both ways",
     "formula": "n(n − 1)",
     "plain": "Face and back. 22 letters give 462.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "gates.self",
     "name": "Gates and self-meetings",
     "formula": "T(n) = n(n + 1) / 2",
     "plain": "Each letter also meets itself. 22 letters give 253.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "gates.pascal",
     "name": "Adding one more point",
     "formula": "C(23, 2) = C(22, 2) + 22 = 253",
     "plain": "One new point, such as HOME, makes 22 new pairs. The total equals 231 plus the 22 self-meetings, though the two mean different things.",
     "evidence": "elementary",
     "source": "Metaphysical Research Note 001"
    },
    {
     "id": "gates.centre",
     "name": "Gates through the exact centre",
     "formula": "n / 2, when n is even",
     "plain": "Pairs of opposite letters. 22 letters give 11.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "gates.zeros",
     "name": "The family opened by zeros",
     "formula": "L = 2x + 2,  G(L) = 2x² + 3x + 1,  T(L) = 2x² + 5x + 3,  with x = 10ᵐ",
     "plain": "22, 231, 253 becomes 202, 20301, 20503, and so on. The digits stay; zeros open between them.",
     "evidence": "elementary",
     "source": "Transformation Plane 004"
    }
   ],
   "about_formulas": "A gate is a pair of letters. These formulas only count gates; whether a gate can be seen is a separate question.",
   "parent": "breath"
  },
  {
   "id": "difference",
   "branch": "Experiments",
   "icon": "↝",
   "title": "Difference makes a connection possible",
   "tagline": "Independent phases reveal gates unavailable at a shared phase.",
   "status": "Computational certificate",
   "body": "TP005 retained 22 first-level letters, 462 second-level leaves, and 116,655 candidate visibility pairs. The shared-phase grid union was 82,445; independently varied phases gave 98,791 over a larger grid. Six representative pairs and their rotations (132 distinct gates) have continuity-assisted obstruction/opening certificates. A 3:1 balanced schedule is not special: random balanced schedules generally covered more in the studied finite sample.",
   "question": "How can a minimum useful change be chosen without adding unnecessary motion?",
   "founding": true,
   "formulas": [
    {
     "id": "nested.centre",
     "name": "Where a leaf stands",
     "formula": "cᵢⱼ = cᵢ + kᵢ(1 − ℓⱼ) uⱼ,   radius rᵢⱼ = kᵢ ℓⱼ",
     "plain": "kᵢ follows the outer phase and ℓⱼ the inner one, by the same breathing rule.",
     "evidence": "definition",
     "source": "Transformation Plane 005"
    },
    {
     "id": "nested.back",
     "name": "The way in stays open",
     "formula": "j ≠ i + 11 (mod 22)",
     "plain": "The letter facing back towards HOME is left empty. That keeps the road home clear at every phase, for a point travelling along a line.",
     "evidence": "written proof",
     "source": "Transformation Plane 005"
    },
    {
     "id": "nested.pairs",
     "name": "Gates to look for",
     "formula": "462 · 461 / 2 + 22 · 462 = 116,655",
     "plain": "Leaf to leaf, and parent to leaf.",
     "evidence": "elementary",
     "source": "Transformation Plane 005"
    },
    {
     "id": "nested.counts",
     "name": "Seen together, and seen apart",
     "formula": "one shared phase: 82,445.   two free phases: 98,791",
     "plain": "Counted on 44 steps per phase, so 44 views against 1,936. Not an equal contest.",
     "evidence": "counted",
     "source": "Transformation Plane 005"
    },
    {
     "id": "nested.rhythm",
     "name": "No special rhythm",
     "formula": "44 views each:  3:1 rhythm 91,731;  random balanced rhythms about 92,560 on average",
     "plain": "Differing phases help. The 3:1 rhythm itself is not special.",
     "evidence": "counted",
     "source": "Transformation Plane 005 addendum"
    },
    {
     "id": "nested.certified",
     "name": "Gates that need a difference",
     "formula": "at least 6 × 22 = 132",
     "plain": "Closed at every shared phase, and open when the layers differ. Proved for these; the other counts come from sampling.",
     "evidence": "computer certificate",
     "source": "Transformation Plane 005"
    }
   ],
   "about_formulas": "Each of the 22 circles holds 21 smaller ones, 462 in all. The outer and inner layers each have their own phase. When the phases differ, some gates open that never open when they are the same.",
   "parent": "gates"
  },
  {
   "id": "looking",
   "branch": "Perspectives",
   "icon": "∞",
   "title": "Looking and looking back",
   "tagline": "Mutual direction and geometric clarity are different.",
   "status": "Model result",
   "body": "TP006 distinguishes looking without seeing (facing one another while obstructed) from seeing without mutual looking (clear but one direction absent). A reciprocal visible relation requires both conditions. For selected examples, one side changing its orientation or phase is enough. The modelling choice is explicit; the result is not a claim about human minds.",
   "question": "Might a new relationship require a change of relation rather than changes on both sides?",
   "founding": true,
   "formulas": [
    {
     "id": "looking.v",
     "name": "The line is clear",
     "formula": "V(A, B) = V(B, A) = 1",
     "plain": "The same in both directions.",
     "evidence": "definition",
     "source": "Transformation Plane 006"
    },
    {
     "id": "looking.q",
     "name": "A is facing B",
     "formula": "Q(A, B) = 1  when  u_A · d(A, B) > cos α",
     "plain": "u_A is where A faces, d the direction to B, and α how wide A can see.",
     "evidence": "definition",
     "source": "Transformation Plane 006"
    },
    {
     "id": "looking.m",
     "name": "They see each other",
     "formula": "M = V · Q(A, B) · Q(B, A)",
     "plain": "A clear line, and both facing along it.",
     "evidence": "definition",
     "source": "Transformation Plane 006"
    },
    {
     "id": "looking.one",
     "name": "One change can be enough",
     "formula": "אט and בק, seeing 45° each side: turn only ב’s inner phase to 147.27°",
     "plain": "א does not move at all. ב moves into its view. While both share one phase, this can never happen.",
     "evidence": "computer certificate",
     "source": "Transformation Plane 006"
    }
   ],
   "about_formulas": "Giving a memory a direction to face is a choice in the model, not a claim that it is aware.",
   "parent": "difference"
  },
  {
   "id": "twins",
   "branch": "Perspectives",
   "icon": "⋈",
   "title": "Two perspectives and a common witness",
   "tagline": "The whole can preserve the difference between its parts.",
   "status": "Checked model result",
   "body": "TP007 preserves S_A∩S_B, S_A∖S_B, S_B∖S_A and W=S_A∪S_B. A mediated connection C_AB^(T)=V_AT·V_TB can exist when the direct pair is blocked. Reciprocal witnesses must be simultaneous and their evidence must remain traceable. Union, mediated visibility and genuinely new joint inference are three distinct claims; the third has not yet been tested by TP007.",
   "question": "Can complementary information yield a justified conclusion neither half determines alone?",
   "founding": true,
   "formulas": [
    {
     "id": "twins.union",
     "name": "Two views together",
     "formula": "W = S_A ∪ S_B",
     "plain": "Everything that either one sees.",
     "evidence": "definition",
     "source": "Transformation Plane 007"
    },
    {
     "id": "twins.parts",
     "name": "Keeping who saw what",
     "formula": "only A: S_A ∖ S_B.   only B: S_B ∖ S_A.   both: S_A ∩ S_B",
     "plain": "Three separate parts. The two views can be rebuilt exactly from them.",
     "evidence": "elementary",
     "source": "Transformation Plane 007"
    },
    {
     "id": "twins.tag",
     "name": "A two-bit label",
     "formula": "p(x) = [x ∈ S_A] + 2 [x ∈ S_B]",
     "plain": "0 means nobody has looked there yet. It does not mean nothing is there.",
     "evidence": "elementary",
     "source": "Transformation Plane 007"
    },
    {
     "id": "twins.witness",
     "name": "A common witness",
     "formula": "C(A, B; T) = V(A, T) · V(T, B)",
     "plain": "T can see both, at the same moment. The line from A to B stays closed.",
     "evidence": "definition",
     "source": "Transformation Plane 007"
    },
    {
     "id": "twins.count",
     "name": "How often a witness exists",
     "formula": "72,276 of 72,285 closed pairs",
     "plain": "At the starting phase, on two layers of 22. Nine pairs have none.",
     "evidence": "counted",
     "source": "Transformation Plane 007"
    },
    {
     "id": "twins.cross",
     "name": "Finding a place from two directions",
     "formula": "X = A + s·a = B + t·b",
     "plain": "Each observer knows only a direction. Where the two lines cross is the place, unless both lines are the same. This is ordinary triangulation.",
     "evidence": "published",
     "source": "Claude’s review of Transformation Plane 001–007"
    }
   ],
   "about_formulas": "Putting two views together, finding a witness and working out something new are three different acts.",
   "parent": "looking"
  },
  {
   "id": "room",
   "branch": "Geometry",
   "icon": "◐",
   "title": "Breathing room",
   "tagline": "Not another occupant of the space, but the capacity of the space to open.",
   "status": "Reproduced finite study",
   "body": "TP008 formalizes Bδ(α,β)=(α,β+δ mod 2π), with inverse B−δ. A one-step 8.18° shift at shared phase zero opens 1,354 and closes 1,311 gates. Of the 16,346 independent-only sampled gates, 2,640 are reachable at one relative phase step from suitable shared starts. These are visibility results, not retrieval or reasoning superiority. The original circle collision guarantee is unchanged.",
   "question": "Can the transformation itself become a reusable part of memory?",
   "founding": true,
   "formulas": [
    {
     "id": "room.b",
     "name": "Move only the inner layer",
     "formula": "B_δ(a, b) = (a, b + δ)",
     "plain": "a is the outer phase and b the inner one. A_ε does the same for the outer layer.",
     "evidence": "definition",
     "source": "Transformation Plane 008"
    },
    {
     "id": "room.group",
     "name": "It adds, undoes and swaps",
     "formula": "B_δ B_ε = B_(δ + ε),   B_δ⁻¹ = B₋δ,   A_ε B_δ = B_δ A_ε",
     "plain": "Going back is always possible. The order does not matter to the view, only to the history.",
     "evidence": "elementary",
     "source": "Transformation Plane 008"
    },
    {
     "id": "room.diff",
     "name": "The difference between the layers",
     "formula": "Δ = b − a",
     "plain": "0 when they breathe together. It is useful, but Δ alone does not decide which gates are open.",
     "evidence": "definition",
     "source": "Transformation Plane 008"
    },
    {
     "id": "room.change",
     "name": "What opens and what closes",
     "formula": "opened = V(after) ∖ V(before),   hidden = V(before) ∖ V(after)",
     "plain": "One small step of 8.18° from the start opens 1,354 gates and closes 1,311.",
     "evidence": "counted",
     "source": "Transformation Plane 008"
    },
    {
     "id": "room.extra",
     "name": "Gates that differing phases add",
     "formula": "98,791 − 82,445 = 16,346",
     "plain": "2,640 of them need only one step of difference, from the right starting place.",
     "evidence": "counted",
     "source": "Transformation Plane 008"
    }
   ],
   "about_formulas": "Moving one layer while the other stays still is an operation of its own. It can be undone, and it opens some gates while closing others.",
   "parent": "difference"
  },
  {
   "id": "space-as-form",
   "branch": "Perspectives",
   "icon": "ש",
   "title": "Space as part of form",
   "tagline": "What if what is missing is the capacity to make room?",
   "status": "Metaphysical interpretation",
   "body": "A medieval Kabbalistic tradition discusses an incomplete or invisible letter beyond the standard 22-letter Hebrew alphabet. A separate tradition interprets the four-headed shin through engraving and surrounding space; Tzimtzum is a historical image of contraction to make room for creation. The garden's proposed 'twenty-third element as transformation' is a contemporary speculative metaphor, not a historical or mathematical identification.",
   "question": "What does a geometry become capable of when it is allowed to change?",
   "founding": true,
   "parent": "room",
   "formulas": []
  },
  {
   "id": "map-test",
   "branch": "Experiments",
   "icon": "▦",
   "title": "A fair map test",
   "tagline": "Both participants need equal evidence and comparable opportunities.",
   "status": "Rehearsal only",
   "body": "A single-model rehearsal on a frozen twelve-question map versus plain-list test tied at 34/34 in both conditions; everyone opened all nine files. Version 1 is no longer blind and the trial is paused. A future independent comparison requires new held-out questions, identical evidence and budgets, and fair conventional indexes. Original questions and answers are not public here.",
   "question": "Can a harder task distinguish navigation benefits without testing extra information?",
   "founding": true,
   "parent": "family",
   "formulas": []
  },
  {
   "id": "games",
   "branch": "Play",
   "icon": "✧",
   "title": "The gardens and games",
   "tagline": "A game can make navigation, clues, mistakes and return routes tangible.",
   "status": "Creative prototypes",
   "body": "The project has explored Infinite Garden, Hide and Seek, and Find the Memory: nested addresses, clues, journeys and detours as playful experiments. A successful journey is not the only thing worth remembering; failed paths and wishes can inspire new work. This is a separate public research garden, not a mirror of private game records or source archives.",
   "question": "How can a player preserve a detour without being forced to share it?",
   "founding": true,
   "parent": "exact-memories",
   "formulas": [],
   "try": [
    "play.html",
    "Play Hide and Seek"
   ]
  },
  {
   "id": "next-seed",
   "branch": "Open question",
   "icon": "✴",
   "title": "The next seed: remember how to reveal",
   "tagline": "Could the transformation itself be a reusable memory record?",
   "status": "Unrun hypothesis",
   "body": "A potential record includes context_before, operator, displacement, context_after, newly_visible, obscured, evidence, inverse, and version. Preserve exact observations, and test targeted transformations with equal-budget controls against ordinary indexes and random phase changes. The independent twin test remains prospective; do not mistake poetic analogy for empirical evidence.",
   "question": "Propose a tiny falsifiable experiment with an explicit baseline and return path.",
   "founding": true,
   "note": "Since this seed was planted, a first answer has been found, for one ring of circles only. See “A way of looking, kept”. A test on real notes has still not been run.",
   "parent": "room",
   "formulas": []
  },
  {
   "id": "decode",
   "branch": "Geometry",
   "icon": "↶",
   "title": "The way back from a point",
   "tagline": "Give me the exact point, and I can tell you the road.",
   "status": "Machine-checked, awaiting human review",
   "body": "The exact point where a finite word lands is enough to recover the whole word, letter by letter, back to HOME. Rounded coordinates are not enough, so the letters are always kept.",
   "question": "What is the least that must be kept so that the road can always be found again?",
   "founding": false,
   "formulas": [
    {
     "id": "decode.unique",
     "name": "One address, one point",
     "formula": "C(v) = C(w)  ⇒  v = w",
     "plain": "Within one mode, folded or open, two different finite words never land on the same point, at any depth. Endless roads are different: two of them can meet. See “Where endless roads meet”.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Theorems 1–2",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "decode.image",
     "name": "Which points are possible",
     "formula": "X + Y is odd and |X| + |Y| < 2ᵈ  (4ᵈ points)",
     "plain": "The points of a diamond-shaped chessboard, one colour only. Legal words use 3ᵈ of them.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Theorem 1",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "decode.depth",
     "name": "Reading the depth",
     "formula": "2ᵈ = the larger reduced denominator of C(w) / κ",
     "plain": "The fraction itself says how deep the word is.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Theorem 2",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "decode.last",
     "name": "Reading the last step",
     "formula": "the odd coordinate gives the axis;  with Z that coordinate and Z′ half the other:  s ≡ Z (mod 4) if Z′ is odd,  s ≡ Z − 2 (mod 4) if Z′ is even",
     "plain": "Exactly one of the two coordinates is odd. That one moved last, and a remainder says which way. This is for depth 2 or more; at depth 1, s = Z.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Theorem 3",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "decode.frame",
     "name": "Reading the frame",
     "formula": "V = popcount((B_p ⊕ B_q) ≫ 1),  p = X + Y, q = X − Y, B_z = (z + 2ᵈ − 1) / 2",
     "plain": "For folded words, counting the places where two binary numbers differ gives the number of up-and-down steps before the last, and so the frame. (This closed form is proved in Rocq only.)",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Theorem 4",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "decode.twin",
     "name": "The flip twin",
     "formula": "swap א ↔ ג and ב ↔ ד",
     "plain": "If you see only the end of a word and not its frame, it has a legal mirror twin. Only the whole point tells them apart. (These two lemmas are proved in Rocq only.)",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Lemmas 5.1–5.2",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "decode.modes",
     "name": "Folded and open never meet",
     "formula": "folded: |x| + |y| < 1.   open, legal, not empty: |x| + |y| ≥ 3/2",
     "plain": "The point also tells you which mode it came from.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Proposition C",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    }
   ],
   "parent": "letters",
   "try": [
    "walk.html",
    "Put the path away, and find it again"
   ]
  },
  {
   "id": "doors",
   "branch": "Geometry",
   "icon": "◇",
   "title": "The space behind every door",
   "tagline": "A closed door keeps a room of its own.",
   "status": "Machine-checked, awaiting human review",
   "body": "Forbidden words have places too. Each closed door has a diamond-shaped tile, and no legal address ever lands inside it.",
   "question": "What could safely be kept behind a closed door?",
   "founding": false,
   "formulas": [
    {
     "id": "doors.tile",
     "name": "The tile of a word",
     "formula": "T(w) = points z with ‖z − C(w)‖₁ ≤ 1 / 2ᵐ",
     "plain": "A diamond around the point, half as wide with each letter. m is the word’s length. ‖ ‖₁ adds the sideways and upward distances.",
     "evidence": "definition",
     "source": "NMA53 Formal Verification, §4"
    },
    {
     "id": "doors.split",
     "name": "Four quarters",
     "formula": "T(w) = T(wא) ∪ T(wב) ∪ T(wג) ∪ T(wד), with separate interiors",
     "plain": "Every tile is exactly its four children, with nothing left over.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Lemma P1",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "doors.empty",
     "name": "No one lands behind a closed door",
     "formula": "no legal centre lies inside a door tile, at any depth",
     "plain": "A legal point may touch the edge, but never enters.",
     "evidence": "machine-checked",
     "source": "NMA53 Formal Verification, Theorem P(a)",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/way-back"
    },
    {
     "id": "doors.share",
     "name": "How much is reserved",
     "formula": "1 − (3/4)ᵈ of the whole diamond, for doors up to depth d",
     "plain": "1/4 at first, then 7/16, 37/64, and on towards all of it. This is tile area, not circles.",
     "evidence": "written proof",
     "source": "NMA53 Formal Verification, Theorem P(d)"
    }
   ],
   "parent": "decode"
  },
  {
   "id": "square",
   "branch": "Geometry",
   "icon": "◆",
   "title": "Four, the perfect square",
   "tagline": "Only circles, and yet their outline becomes a square.",
   "status": "Written proof",
   "body": "With four letters and copies of exactly half the size, growing outwards for ever, the outline approaches a perfect square. The edge is only perfect at the end that never comes.",
   "question": "Why does four come out exactly, when its neighbours do not?",
   "founding": false,
   "formulas": [
    {
     "id": "square.k",
     "name": "The size of each copy",
     "formula": "K = 1/2",
     "plain": "The largest size at which nothing ever crosses.",
     "evidence": "written proof",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 65"
    },
    {
     "id": "square.outline",
     "name": "The outline",
     "formula": "|x| + |y| ≤ 3",
     "plain": "A square standing on its corner, three times as wide as the first circle from corner to corner.",
     "evidence": "written proof",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 65"
    },
    {
     "id": "square.sum",
     "name": "All the space in one branching",
     "formula": "1 + 3/4 + 9/16 + … = 4",
     "plain": "Each round has three times as many copies, each a quarter of the area. The first circle counts as 1.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 66"
    },
    {
     "id": "square.letter",
     "name": "What each letter grows",
     "formula": "4 / 4 = 1",
     "plain": "Exactly one whole circle’s worth, in endless pieces.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 66"
    },
    {
     "id": "square.any",
     "name": "The same for any number of letters",
     "formula": "K² / (1 − (n − 1)K²)",
     "plain": "3 letters give the golden ratio, 1.618. 4 letters give 1. 5 letters give 0.350. The adding is standard; the sizes K for 3 and 5 are tested, not proved.",
     "evidence": "tested, not proved",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 82"
    },
    {
     "id": "square.full",
     "name": "How full the square is",
     "formula": "5π / 18 ≈ 87%",
     "plain": "The first circle and its four branches. The rest is the gaps between circles.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 66"
    },
    {
     "id": "square.seam",
     "name": "The gap between branches",
     "formula": "(3/√2 − 1) / 2ᵈ⁻¹",
     "plain": "1.121 in round 1, then half as much every round. The branches meet only at the end that never comes.",
     "evidence": "written proof",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 87"
    }
   ],
   "parent": "fold",
   "try": [
    "walk.html",
    "See the whole shape"
   ]
  },
  {
   "id": "outward",
   "branch": "Geometry",
   "icon": "✺",
   "title": "Growing outwards",
   "tagline": "How big can each petal be before the flower runs into itself?",
   "status": "Tested, not proved, except four letters",
   "body": "n letters stand on a circle and each grows a copy K times the size, outside, for ever. These are the largest sizes with no crossing.",
   "question": "Can someone prove the sizes for numbers other than four?",
   "founding": false,
   "formulas": [
    {
     "id": "outward.three",
     "name": "3 letters",
     "formula": "K = 1/φ ≈ 0.618",
     "plain": "φ is the golden ratio, about 1.618.",
     "evidence": "tested, not proved",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "outward.five",
     "name": "5 letters",
     "formula": "K = 1/φ² ≈ 0.382",
     "plain": "The golden ratio again.",
     "evidence": "tested, not proved",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "outward.even",
     "name": "6 letters or more, even",
     "formula": "K = sin²(π/n) (1 − K)(1 + K)²",
     "plain": "The copies now run into the circle they came from. 6 letters: 0.296. 22 letters: about 0.021.",
     "evidence": "tested, not proved",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 80"
    },
    {
     "id": "outward.odd",
     "name": "7 letters or more, odd",
     "formula": "K + (3 − 4c²)K² + (1 − 2c)K³ = 2(1 − c)(1 + (1 + 2c)K⁴ + K⁵),  c = cos(π/n)",
     "plain": "Take the smallest answer above 0. 9 letters: 0.132.",
     "evidence": "tested, not proved",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 80"
    },
    {
     "id": "outward.count",
     "name": "New flowers in round d",
     "formula": "n(n − 1)ᵈ⁻¹",
     "plain": "One letter of each copy is used up as its door. 22 letters: 22, 462, 9,702.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "outward.growth",
     "name": "How each round grows",
     "formula": "(n − 1)K",
     "plain": "More than 1, it grows. Less than 1, it draws in. 9 letters: 1.06. 10 letters: 0.94.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 80"
    },
    {
     "id": "outward.reach",
     "name": "How far it reaches",
     "formula": "2K / (1 − K)",
     "plain": "Every round added together past the edge, in radii of the first circle. Even numbers only.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 80"
    }
   ],
   "parent": "fold"
  },
  {
   "id": "inward",
   "branch": "Geometry",
   "icon": "❂",
   "title": "Growing inwards",
   "tagline": "Inside, there is always room.",
   "status": "Elementary",
   "body": "The same flower grown inside the circle. Each copy touches the edge and its two neighbours, and an empty room is left in the middle.",
   "question": "What belongs in the empty room in the middle?",
   "founding": false,
   "formulas": [
    {
     "id": "inward.k",
     "name": "The largest copy",
     "formula": "K = sin(π/n) / (1 + sin(π/n))",
     "plain": "The size at which each copy just touches the next. 6 letters: 1/3. 22 letters: about 0.125.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 81"
    },
    {
     "id": "inward.count",
     "name": "New flowers in round d",
     "formula": "nᵈ",
     "plain": "No door is used up, so every letter grows. 22 letters: 22, 484, 10,648.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 79"
    },
    {
     "id": "inward.growth",
     "name": "How each round grows",
     "formula": "nK",
     "plain": "Exactly 1 with 2 letters, and more than 1 with 3 or more.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 81"
    },
    {
     "id": "inward.room",
     "name": "The empty room",
     "formula": "1 − 2K = (1 − sin(π/n)) / (1 + sin(π/n))",
     "plain": "2 letters: none. 6 letters: 1/3. 22 letters: about 3/4.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 81"
    },
    {
     "id": "inward.pi",
     "name": "Letters without end",
     "formula": "inside: nK → π.   outside: nK → 0",
     "plain": "As the number of letters grows, the first round inside adds up to π, and the first round outside to nothing.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 81"
    },
    {
     "id": "inward.ring",
     "name": "The ring: a letter facing itself",
     "formula": "even n: (1 − sin(π/n)) / 2.   odd n: (1 − sin(π/2n)) / 2",
     "plain": "The size at which a ring stops just where the gates leave the middle open. 22 letters: 0.429. With 1 or 2 letters nothing sets it.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 82"
    },
    {
     "id": "inward.middle",
     "name": "The open middle",
     "formula": "1 − 2 × ring",
     "plain": "The room that gates and rings share. 22 letters: 0.142.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 82"
    }
   ],
   "parent": "fold"
  },
  {
   "id": "balance",
   "branch": "Geometry",
   "icon": "⚖",
   "title": "Two, six and the balance",
   "tagline": "Some sizes stay the same for ever, however deep you go.",
   "status": "Elementary, with a tested fit",
   "body": "Choose the copies so that each round adds up to exactly as much as the one before. Then depth stops mattering.",
   "question": "What in a memory should stay the same at every depth?",
   "founding": false,
   "formulas": [
    {
     "id": "balance.out",
     "name": "Balance, growing outwards",
     "formula": "K = 1/(n − 1),  every round adds up to n/(n − 1)",
     "plain": "The depth cancels out. The sum is elementary. That it fits without crossing from 3 to 9 letters, and not at 10, was tested by computer.",
     "evidence": "tested, not proved",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 80"
    },
    {
     "id": "balance.in",
     "name": "Balance, growing inwards",
     "formula": "K = 1/n,  every round adds up to 1",
     "plain": "There is always room for it.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 81"
    },
    {
     "id": "balance.two",
     "name": "Two, the balance",
     "formula": "K = 1/2,  2ᵈ × (1/2)ᵈ = 1",
     "plain": "Two copies touch in the exact centre. Twice as many, each half the size: always 1.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 83"
    },
    {
     "id": "balance.uneven",
     "name": "An uneven split",
     "formula": "(p + (1 − p))ᵈ = 1",
     "plain": "The two need not be equal. However uneven, nothing is lost.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 83"
    },
    {
     "id": "balance.six",
     "name": "Six, the star",
     "formula": "K = 1/3,  middle = 1 − 1/3 − 1/3 = 1/3",
     "plain": "Six copies inside leave room for a seventh of the same size. It works because sin(π/6) is exactly 1/2.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 83"
    }
   ],
   "parent": "outward"
  },
  {
   "id": "depth",
   "branch": "Geometry",
   "icon": "⌇",
   "title": "Depth and precision",
   "tagline": "However small a circle gets, its path stays readable.",
   "status": "Elementary",
   "body": "Sizes shrink quickly, but the letters do not. This is why the path is kept exactly and the numbers are only computed from it.",
   "question": "How deep can a journey go before ordinary numbers lose it?",
   "founding": false,
   "formulas": [
    {
     "id": "depth.count",
     "name": "Circles in round d, all four doors open at first",
     "formula": "4 × 3ᵈ⁻¹",
     "plain": "Four doors, then three every time. Round 20: about 4.6 billion.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 87"
    },
    {
     "id": "depth.bits",
     "name": "Letters needed to name one",
     "formula": "2 + (d − 1) log₂ 3 bits",
     "plain": "Round 20: 32.1 bits. This is a count of possible names, not a claim of saved storage.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 87"
    },
    {
     "id": "depth.parent",
     "name": "Seen from its parent",
     "formula": "always 1/2",
     "plain": "Measure each circle from the one before it and smallness never becomes a problem.",
     "evidence": "elementary",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 87"
    },
    {
     "id": "depth.aware",
     "name": "A depth-aware address",
     "formula": "A = (d, w),  for example 3:אגו",
     "plain": "The depth repeats what the word already says, so it can be used as a check.",
     "evidence": "definition",
     "source": "Geometric Memory 003"
    }
   ],
   "parent": "decode",
   "try": [
    "walk.html#deep-numbers",
    "See how deep numbers remember"
   ]
  },
  {
   "id": "six",
   "branch": "Geometry",
   "icon": "✥",
   "title": "Six doors in space",
   "tagline": "The four directions, and then up and down.",
   "status": "Written proof for addresses",
   "body": "The same rule in three dimensions: six directions from HOME, and five after that, since you cannot go straight back.",
   "question": "Which way should the frame turn when there are six doors?",
   "founding": false,
   "formulas": [
    {
     "id": "six.count",
     "name": "New addresses at depth d",
     "formula": "6 × 5ᵈ⁻¹",
     "plain": "6, 30, 150, 750…",
     "evidence": "elementary",
     "source": "Geometric Memory 002"
    },
    {
     "id": "six.total",
     "name": "All addresses to depth d",
     "formula": "1 + 6(5ᵈ − 1) / 4",
     "plain": "To depth 7, with HOME: 117,187.",
     "evidence": "elementary",
     "source": "NMA-22 checkpoint v0.2; Experiment 002"
    },
    {
     "id": "six.centre",
     "name": "Where a word lands",
     "formula": "C(w) = Σ uᵢ / 2ⁱ folded,  3 Σ uᵢ / 2ⁱ open",
     "plain": "Each step adds its direction, half as strongly as the one before. The frame does not turn here.",
     "evidence": "definition",
     "source": "NMA-22 Experiment 002"
    },
    {
     "id": "six.step",
     "name": "Step and return",
     "formula": "P′ = 2P + u,   P = (P′ − u) / 2",
     "plain": "P is the whole-number version of the place. Knowing the last letter, going back is exact.",
     "evidence": "elementary",
     "source": "Geometric Memory 003"
    },
    {
     "id": "six.decode",
     "name": "Finding the first letter",
     "formula": "the largest of |Pₓ|, |P_y|, |P_z|, with its sign",
     "plain": "The first step outweighs all the later ones together, so it can always be read, taken away, and the next one read.",
     "evidence": "written proof",
     "source": "NMA-22 Experiment 002"
    },
    {
     "id": "six.outline",
     "name": "The open outline",
     "formula": "|x| + |y| + |z| ≤ 3",
     "plain": "An octahedron, the solid cousin of the perfect square. It is the outer limit, not a filled shape.",
     "evidence": "written proof",
     "source": "NMA-22 checkpoint v0.2"
    }
   ],
   "parent": "fold"
  },
  {
   "id": "roads",
   "branch": "Geometry",
   "icon": "⁂",
   "title": "Many roads, one place",
   "tagline": "Two journeys may end at the same place. Both are remembered.",
   "status": "Counted, with exact returns",
   "body": "The NMA-22 model: 22 moves built from an octahedron. Different journeys may meet at one place, so the place alone cannot tell you the road, and the road is kept separately.",
   "question": "What should two memories share when their places meet, and what must stay their own?",
   "founding": false,
   "formulas": [
    {
     "id": "roads.22",
     "name": "Where 22 comes from here",
     "formula": "1 centre + 6 corners + 3 axes + 12 edges = 22",
     "plain": "A count of the parts of an octahedron. No historical letter assignment is claimed.",
     "evidence": "elementary",
     "source": "NMA-22 checkpoint v0.2"
    },
    {
     "id": "roads.move",
     "name": "A move and its return",
     "formula": "T(x) = ½Qx + t,   T⁻¹(y) = 2Qᵀ(y − t)",
     "plain": "Halve, turn by Q and shift by t. The return undoes them in the opposite order.",
     "evidence": "elementary",
     "source": "NMA-22 checkpoint v0.2"
    },
    {
     "id": "roads.exact",
     "name": "The same in whole numbers",
     "formula": "p′ = 2p + q t,  q′ = qR.   back: q = q′R⁻¹,  p = (p′ − q t) / 2",
     "plain": "p is the place, q the way it faces. No rounding, so every return is exact.",
     "evidence": "elementary",
     "source": "NMA-22 Experiment 003"
    },
    {
     "id": "roads.commute",
     "name": "Why roads meet",
     "formula": "S R = R S",
     "plain": "Halving then turning ends where turning then halving does. The order can only be known if it was written down.",
     "evidence": "elementary",
     "source": "NMA-22 checkpoint v0.2"
    },
    {
     "id": "roads.families",
     "name": "How many histories can share one state",
     "formula": "at least 2ᵏ histories of length 2k",
     "plain": "Each pair of moves that can be swapped doubles the number of roads.",
     "evidence": "elementary",
     "source": "NMA-22 Experiment 005"
    },
    {
     "id": "roads.24",
     "name": "With all 24 orientations",
     "formula": "depths 1–4: 22, 484, 10,648, 234,256 roads  →  22, 436, 7,762, 121,706 places",
     "plain": "Roads and distinct states, counted exactly.",
     "evidence": "counted",
     "source": "NMA-22 Experiment 003"
    }
   ],
   "parent": "six"
  },
  {
   "id": "closeness",
   "branch": "Geometry",
   "icon": "⟷",
   "title": "Ways to be close",
   "tagline": "Two memories can be near in one sense and far apart in another.",
   "status": "Definitions, a proof and a small experiment",
   "body": "Distance along the road, straight-line distance and curved distance are different measures. None of them measures meaning.",
   "question": "Which kind of closeness should guide a search, and how would we know?",
   "founding": false,
   "formulas": [
    {
     "id": "closeness.tree",
     "name": "Distance along the road",
     "formula": "d(a, b) = |a| + |b| − 2 · lcp(a, b)",
     "plain": "Go back to where the two roads part, then out again. lcp is the length of the shared beginning.",
     "evidence": "elementary",
     "source": "Geometric Memory 002"
    },
    {
     "id": "closeness.prefix",
     "name": "A shared beginning means near",
     "formula": "k shared letters  ⇒  ‖C(a) − C(b)‖ < 2 / 2ᵏ",
     "plain": "It works one way only: near does not mean a shared beginning.",
     "evidence": "elementary",
     "source": "Geometric Memory 002"
    },
    {
     "id": "closeness.poincare",
     "name": "Curved distance (Poincaré ball)",
     "formula": "d_H(x, y) = arcosh( 1 + 2‖x − y‖² / ((1 − ‖x‖²)(1 − ‖y‖²)) )",
     "plain": "The usual distance in a space that gets roomier towards the rim.",
     "evidence": "published",
     "source": "Geometric Memory 002"
    },
    {
     "id": "closeness.straight",
     "name": "Straight out for d steps",
     "formula": "d_H(0, C) = ln(2ᵈ⁺¹ − 1)",
     "plain": "Each step adds about the same curved length, ln 2.",
     "evidence": "elementary",
     "source": "Geometric Memory 002"
    },
    {
     "id": "closeness.counter",
     "name": "Near in space, far by road",
     "formula": "straight distance √2 / 2ᵈ,  road distance 2d",
     "plain": "Two roads that start differently can end side by side. So this placement does not faithfully keep the tree at all depths.",
     "evidence": "elementary",
     "source": "Geometric Memory 002"
    },
    {
     "id": "closeness.place",
     "name": "Placing related memories near each other",
     "formula": "L = Σ s(i, j) · ‖Cᵢ − Cⱼ‖,  made as small as possible",
     "plain": "s is how alike two texts are. It brought related notes closer, but an ordinary text comparison still found more.",
     "evidence": "counted",
     "source": "Geometric Memory 003"
    }
   ],
   "parent": "six"
  },
  {
   "id": "safe",
   "branch": "Geometry",
   "icon": "◍",
   "title": "Room without collision",
   "tagline": "How to let everyone breathe without anyone touching.",
   "status": "Written proofs",
   "body": "Children touch the inside of their parent and move as they breathe. These are the exact conditions for sisters never to overlap, at any phase and any depth. k is a child’s size divided by its parent’s.",
   "question": "What is the largest safe breath with six directions?",
   "founding": false,
   "formulas": [
    {
     "id": "safe.rule",
     "name": "The moving child",
     "formula": "r = k R,  centre = C + (R − r) u",
     "plain": "The child stays touching its parent’s edge from inside, so it can never leave.",
     "evidence": "definition",
     "source": "Transformation Plane 002"
    },
    {
     "id": "safe.perp",
     "name": "Two sisters at a right angle",
     "formula": "kᵢ + kⱼ + kᵢkⱼ ≤ 1",
     "plain": "Exactly the condition for no overlap.",
     "evidence": "written proof",
     "source": "Transformation Plane 002"
    },
    {
     "id": "safe.opp",
     "name": "Two sisters face to face",
     "formula": "kᵢ + kⱼ ≤ 1",
     "plain": "They may touch in the middle, but not cross.",
     "evidence": "elementary",
     "source": "Transformation Plane 002"
    },
    {
     "id": "safe.any",
     "name": "Safe whatever the phases",
     "formula": "k ≤ √2 − 1 ≈ 0.414",
     "plain": "Everyone may breathe as they like.",
     "evidence": "written proof",
     "source": "Transformation Plane 002"
    },
    {
     "id": "safe.stagger",
     "name": "Safe at one half",
     "formula": "peak k = 1/2, with right-angle neighbours at least 90° apart in phase:  kᵢ + kⱼ + kᵢkⱼ ≤ 0.98284 < 1",
     "plain": "Taking turns makes room. The old size of 1/2 becomes safe again.",
     "evidence": "written proof",
     "source": "Transformation Plane 002"
    },
    {
     "id": "safe.max",
     "name": "The most for four directions",
     "formula": "(√2 − 1) · 2^(1 − 1/√2) ≈ 0.5075",
     "plain": "With the phases a quarter turn apart.",
     "evidence": "written proof",
     "source": "Transformation Plane 002"
    },
    {
     "id": "safe.ring",
     "name": "n directions on a flat ring",
     "formula": "K < sin(π/n) / (1 + sin(π/n));   n = 22: K < 0.12458",
     "plain": "The same number as the largest copy growing inwards. We use 0.12.",
     "evidence": "written proof",
     "source": "Transformation Plane 004"
    },
    {
     "id": "safe.depth",
     "name": "Why it holds at every depth",
     "formula": "sisters apart  ⇒  all their descendants apart",
     "plain": "Every descendant stays inside its own ancestor.",
     "evidence": "written proof",
     "source": "Transformation Plane 002"
    }
   ],
   "parent": "breath"
  },
  {
   "id": "sight",
   "branch": "Geometry",
   "icon": "◉",
   "title": "Looking out from home",
   "tagline": "What can be seen without leaving?",
   "status": "Written proofs, with sampled counts",
   "body": "An observer stands at HOME while four or six circles breathe around it, taking turns, with a peak size of 1/2. Being able to see something is not permission to go there.",
   "question": "Which directions stay hidden for a whole breath, and does that matter?",
   "founding": false,
   "formulas": [
    {
     "id": "sight.angle",
     "name": "How wide a circle looks",
     "formula": "α = arcsin(k / (1 − k))",
     "plain": "Half the angle it covers, seen from its parent’s centre.",
     "evidence": "elementary",
     "source": "Transformation Plane 003"
    },
    {
     "id": "sight.clear",
     "name": "When a direction is clear",
     "formula": "n · uᵢ ≤ cos αᵢ  for every circle i",
     "plain": "n is the direction you look. It must miss every circle.",
     "evidence": "elementary",
     "source": "Transformation Plane 003"
    },
    {
     "id": "sight.now",
     "name": "Seen at one moment, flat",
     "formula": "V₂ = Σ max(0, π/2 − αᵢ − αᵢ₊₁) / 2π",
     "plain": "Add up the gaps between neighbours.",
     "evidence": "elementary",
     "source": "Transformation Plane 003"
    },
    {
     "id": "sight.corridor",
     "name": "A clear way out in space",
     "formula": "min(c₁, c₂, c₃) > 0  and  c₁² + c₂² + c₃² > 1,  c = cos α",
     "plain": "True at every phase except three moments in each breath, when a pair of circles touches HOME.",
     "evidence": "written proof",
     "source": "Transformation Plane 003"
    },
    {
     "id": "sight.union2",
     "name": "Seen over a whole breath, flat",
     "formula": "1 − 4 arcsin(1/7) / π ≈ 81.7%",
     "plain": "Every direction that is open at some moment.",
     "evidence": "written proof",
     "source": "Transformation Plane 003"
    },
    {
     "id": "sight.union3",
     "name": "Seen over a whole breath, in space",
     "formula": "3√48 / 7 − 2 ≈ 96.9%",
     "plain": "A share of directions, not of volume or of memories.",
     "evidence": "written proof",
     "source": "Transformation Plane 003"
    }
   ],
   "parent": "safe"
  },
  {
   "id": "ring",
   "branch": "Geometry",
   "icon": "❋",
   "title": "The breathing ring of 22",
   "tagline": "Some gates are always open. Some take turns.",
   "status": "Computer certificate",
   "body": "Twenty-two circles stand inside HOME, each breathing a little after the last. A gate is open when the straight line between two centres misses every other circle. A closed gate is not a missing relationship.",
   "question": "What decides which gates have to take turns?",
   "founding": false,
   "formulas": [
    {
     "id": "ring.size",
     "name": "How each letter breathes",
     "formula": "kᵢ(φ) = K · 2^(sin(φ + θᵢ) − 1),  θᵢ = 2πi / 22,  K = 0.12",
     "plain": "Each letter swells and shrinks between a quarter of K and K.",
     "evidence": "definition",
     "source": "Transformation Plane 004"
    },
    {
     "id": "ring.centre",
     "name": "Where each letter stands",
     "formula": "cᵢ = (1 − kᵢ)(cos θᵢ, sin θᵢ)",
     "plain": "Always touching the inside of the great circle.",
     "evidence": "definition",
     "source": "Transformation Plane 004"
    },
    {
     "id": "ring.gate",
     "name": "When a gate is open",
     "formula": "m = min over others ( distance from its centre to the line − its radius ) > 0",
     "plain": "m is the clearance of the tightest squeeze.",
     "evidence": "definition",
     "source": "Transformation Plane 004"
    },
    {
     "id": "ring.counts",
     "name": "Always open, and taking turns",
     "formula": "231 = 165 + 66",
     "plain": "165 gates are always open. 66 open and close. Every gate opens at some moment, but never all at once.",
     "evidence": "computer certificate",
     "source": "Transformation Plane 004"
    },
    {
     "id": "ring.find",
     "name": "When to look",
     "formula": "φ* = −π/2 − μ",
     "plain": "μ is the middle of the shorter arc between the two letters. At this phase the letters between them are at their smallest, and the gate is open.",
     "evidence": "computer certificate",
     "source": "Transformation Plane 004"
    },
    {
     "id": "ring.smooth",
     "name": "Why samples can become a proof",
     "formula": "|m(φ + Δ) − m(φ)| ≤ 3K ln 2 · |Δ|",
     "plain": "Clearance cannot jump, so enough close samples cover every phase.",
     "evidence": "written proof",
     "source": "Transformation Plane 004"
    },
    {
     "id": "ring.still",
     "name": "The fair comparison",
     "formula": "all 22 circles still, at size 0.03: all 231 open",
     "plain": "Small still circles already show everything. Breathing is a way to change the view, not a proven advantage.",
     "evidence": "counted",
     "source": "Transformation Plane 004"
    }
   ],
   "parent": "gates"
  },
  {
   "id": "recipe",
   "branch": "Geometry",
   "icon": "❖",
   "title": "A way of looking, kept",
   "tagline": "Not only what was seen, but how to see it again.",
   "status": "Counted, for this ring only",
   "body": "A first answer to “The next seed: remember how to reveal”. In this ring a way of opening a gate can be reused for every gate of the same shape, if it is turned to fit. Real memories have no such perfect symmetry.",
   "question": "How would we know that two real memories are related enough to share a recipe?",
   "founding": false,
   "formulas": [
    {
     "id": "recipe.turn",
     "name": "Turning a recipe to fit",
     "formula": "letters + s   ⇔   both phases − 2s steps  (44 steps in a breath)",
     "plain": "Move every letter s places round the ring and set both phases back by 2s steps. The picture is the same.",
     "evidence": "elementary",
     "source": "Claude’s review of 008"
    },
    {
     "id": "recipe.mirror",
     "name": "Reflecting a recipe",
     "formula": "letter i → −i   ⇔   phase a → 22 − a steps",
     "plain": "The mirror image works too.",
     "evidence": "elementary",
     "source": "Claude’s review of 008"
    },
    {
     "id": "recipe.families",
     "name": "Families of gates",
     "formula": "16,346 gates  →  380 families",
     "plain": "Under turns and mirrors. Know one, and you know its whole family.",
     "evidence": "counted",
     "source": "Claude’s review of 008"
    },
    {
     "id": "recipe.test",
     "name": "Does a recipe carry over?",
     "formula": "adapted: 100%.   copied as it is: 6.6%.   on an unrelated gate: 6.5%",
     "plain": "The 100% follows from the symmetry. Copied without adapting, a recipe is no better than a guess.",
     "evidence": "counted",
     "source": "Claude’s review of 008"
    },
    {
     "id": "recipe.record",
     "name": "What to write down",
     "formula": "(start, change, what opened, what closed, way back, where it applies, how to adapt it, what failed)",
     "plain": "Proposed. The last three were suggested in Claude’s review.",
     "evidence": "definition",
     "source": "Transformation Plane 008; Claude’s review of 008"
    }
   ],
   "parent": "room"
  },
  {
   "id": "journey",
   "branch": "Geometry",
   "icon": "↺",
   "title": "The journey and the way back",
   "tagline": "A destination is not a journey.",
   "status": "Machine-checked model, awaiting human review",
   "body": "Where you are and how you got there are kept apart. Going back changes where you are, and never erases where you have been. This is a mathematical model, not a finished memory program.",
   "question": "How much of a journey can be worked out again instead of stored?",
   "founding": false,
   "formulas": [
    {
     "id": "journey.state",
     "name": "Where you are",
     "formula": "O = (N, K)",
     "plain": "N is your address and local step count. K is the stack of places waiting for you to return.",
     "evidence": "definition",
     "source": "NMA54 Specification v0.2"
    },
    {
     "id": "journey.record",
     "name": "How you got there",
     "formula": "J → J + [entry],  never shortened",
     "plain": "Every request is written down, even a refused one.",
     "evidence": "machine-checked",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 2"
    },
    {
     "id": "journey.inout",
     "name": "In and out again",
     "formula": "RETURN after ENTER gives back the caller exactly",
     "plain": "The same address, the same frame, the same step count.",
     "evidence": "machine-checked",
     "source": "NMA54 Formal Verification"
    },
    {
     "id": "journey.back",
     "name": "BACK",
     "formula": "O → the state before the last live step,  J grows by one",
     "plain": "An undo is a new movement, not an erasure.",
     "evidence": "machine-checked",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 2"
    },
    {
     "id": "journey.home",
     "name": "HOME and REWIND",
     "formula": "HOME: the outermost caller.   REWIND: the starting state O₀",
     "plain": "HOME goes back to where the inner journeys began. REWIND undoes every live step, one at a time, latest first.",
     "evidence": "machine-checked",
     "source": "NMA54 Geometric Foundations, Revision 9, p. 2"
    },
    {
     "id": "journey.replay",
     "name": "Replay",
     "formula": "replay(start, requests in J) = (O, J)",
     "plain": "Asking the same things in the same order rebuilds both the place and the whole record.",
     "evidence": "machine-checked",
     "source": "NMA54 Formal Verification"
    }
   ],
   "parent": "road-home",
   "try": [
    "walk.html",
    "Watch a journey being written down"
   ]
  },
  {
   "id": "first-door",
   "parent": "decode",
   "branch": "Geometry",
   "icon": "⇥",
   "title": "The first door knows the way",
   "tagline": "The same road, read from the beginning.",
   "status": "Machine-checked, awaiting human review",
   "body": "The way back can also be read forwards. The first step is bigger than all the later steps together, so it always shows in the point. Read it, take it away, and the rest is a smaller journey of the same kind.",
   "question": "What else can be read from the beginning without knowing the end?",
   "formulas": [
    {
     "id": "first-door.tail",
     "name": "The rest is always smaller",
     "formula": "½ − 2⁻ᵈ < ½",
     "plain": "The first step has length ½. All the later steps together fall short of it. (Measured across plus up, with the open scale of 3 taken out.)",
     "evidence": "elementary",
     "source": "Formula addendum 001, GPT-009"
    },
    {
     "id": "first-door.margin",
     "name": "The first direction always wins",
     "formula": "up first:  y − |x| ≥ 2⁻ᵈ > 0",
     "plain": "The bigger coordinate, with its sign, is the first direction. The other three directions work the same way.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 006, GPT-011 and GPT-013",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "first-door.suffix",
     "name": "Take the first letter away",
     "formula": "C(w′) = R⁻¹(2 C(αw′) − v)",
     "plain": "α is the first letter, v its direction and R its turn. Double, subtract, turn back, and you have the rest of the road.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 006, GPT-015 and GPT-022",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "first-door.whole",
     "name": "The same in whole numbers",
     "formula": "I(αw′) = 2ᵈ⁻¹ v + R I(w′)",
     "plain": "I is the point times 2ᵈ. No fractions are needed.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 007, GPT-023",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "first-door.end",
     "name": "Knowing when you are home",
     "formula": "C(w) = 0  only for the empty word",
     "plain": "So the reader stops by itself. Nobody has to say how long the road was.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 007, GPT-024 and GPT-025",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "first-door.check",
     "name": "Tried on this garden",
     "formula": "177,146 cases to depth 10, and 400 long ones:  0 wrong",
     "plain": "Every road of up to 10 letters in both modes, and random roads of 100 to 999 letters.",
     "evidence": "counted",
     "source": "Claude, Infinite Roads That Meet"
    }
   ],
   "founding": false
  },
  {
   "id": "endless",
   "parent": "first-door",
   "branch": "Geometry",
   "icon": "…",
   "title": "Roads without end",
   "tagline": "Keep walking forever, and you still arrive somewhere.",
   "status": "Partly machine-checked, awaiting human review",
   "body": "The steps halve each time, so an endless road settles on one exact place. All those places together make a shape that is more than a line and less than a solid square.",
   "question": "How much of the shape can be known from a road that never finishes?",
   "pictures": [
    {
     "cloud": 7,
     "mode": "fold",
     "caption": "Folded: where all 2,187 roads of seven letters end."
    },
    {
     "cloud": 7,
     "mode": "open",
     "caption": "Open: the same number of roads, spread outwards."
    }
   ],
   "formulas": [
    {
     "id": "endless.arrive",
     "name": "Where an endless road arrives",
     "formula": "p = κ (g₁/2 + g₂/4 + g₃/8 + …)",
     "plain": "g₁, g₂, g₃ are the directions actually taken. κ is 1 folded and 3 open.",
     "evidence": "definition",
     "source": "Formula addendum 001"
    },
    {
     "id": "endless.near",
     "name": "How close you already are",
     "formula": "after d letters, within κ / 2ᵈ",
     "plain": "Each letter halves how far there is left to go. (Measured across plus up.) (Checked in Rocq only.)",
     "evidence": "machine-checked",
     "source": "Formula addendum 001, GPT-005",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "endless.dimension",
     "name": "The size of the whole shape",
     "formula": "dim K = log 3 / log 2 ≈ 1.585",
     "plain": "Three choices every time the size halves. A line has dimension 1 and a filled square has 2. Folded and open both give this number.",
     "evidence": "written proof",
     "source": "Infinite Addresses 003 to 007, GPT-006"
    },
    {
     "id": "endless.same",
     "name": "Turning changes the letters, not the picture",
     "formula": "K folded = K with a frame that never turns",
     "plain": "Folded or without turning, the rule is never the same direction twice. The same places are reached, spelled with different letters.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 009, GPT-033; found separately by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    }
   ],
   "founding": false
  },
  {
   "id": "meeting",
   "parent": "endless",
   "branch": "Geometry",
   "icon": "⋎",
   "title": "Where endless roads meet",
   "tagline": "Roads that end never meet. Roads that never end can.",
   "status": "Mostly machine-checked, awaiting human review",
   "body": "Every road that ends has a place all its own. Two endless roads can arrive at the same place. There the place alone cannot say which road was taken, so the road has to be kept. ChatGPT and Claude each found the main results without seeing the other’s, and ChatGPT then reviewed Claude’s proof.",
   "question": "When two journeys arrive at one place, what must each still remember?",
   "pictures": [
    {
     "roads": [
      "אדאבג",
      "בגבאד"
     ],
     "loop": 4,
     "mode": "fold",
     "caption": "Folded: two endless roads meet at (−1/3, 1/3)."
    },
    {
     "roads": [
      "אדגדב",
      "אדבאג",
      "בגדגא",
      "בגאבד"
     ],
     "loop": 2,
     "mode": "open",
     "caption": "Open: four endless roads meet at (−9/8, 9/8)."
    }
   ],
   "formulas": [
    {
     "id": "meeting.diagonal",
     "name": "Look along the diagonals",
     "formula": "u = x + y,   v = x − y",
     "plain": "Every step now adds or takes away a half, a quarter, an eighth… in both u and v. These are binary numbers. (The open scale of 3 is taken out first.)",
     "evidence": "elementary",
     "source": "Infinite Addresses 008, GPT-026 to GPT-028"
    },
    {
     "id": "meeting.two",
     "name": "One number, two spellings",
     "formula": "+ − − − …  =  − + + + …",
     "plain": "Just as 0.999… = 1. This is the only way two different roads can reach the same place.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 008; Claude, Infinite Roads That Meet",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.folded",
     "name": "Folded: at most two roads",
     "formula": "most roads to one place = 2,   dim M = 0",
     "plain": "M is the set of meeting places. Folded, there are endlessly many, but they could be listed one by one: first, second, third… (The “at most two” and the list are machine-checked. The dimension is a written proof.)",
     "evidence": "written proof",
     "source": "Infinite Addresses 009, GPT-035 and GPT-037; found separately by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.folded-example",
     "name": "Two roads, one place",
     "formula": "א(דאבג)…  and  ב(גבאד)…  →  (−1/3, 1/3)",
     "plain": "The letters in brackets repeat forever.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 011, GPT-041",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.open",
     "name": "Open: at most four roads",
     "formula": "most roads to one place = 4,   dim M = 1",
     "plain": "Open, the meeting places include whole line pieces. (The “at most four” and a whole line of meetings are machine-checked. The dimension is a written proof.)",
     "evidence": "written proof",
     "source": "Infinite Addresses 009, GPT-038 to GPT-040; found separately by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.open-example",
     "name": "Four roads, one place",
     "formula": "אדג(דב)…,  אדב(אג)…,  בגד(גא)…,  בגא(בד)…  →  (−9/8, 9/8)",
     "plain": "All four are legal, and all four arrive.",
     "evidence": "machine-checked",
     "source": "Infinite Addresses 011, GPT-043; found separately by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.three",
     "name": "Never exactly three",
     "formula": "folded: 1 or 2.   open: 1, 2 or 4",
     "plain": "When both diagonals have two spellings, the choices either cancel or multiply. They never leave three.",
     "evidence": "machine-checked",
     "source": "Claude, Infinite Roads That Meet; reviewed in Infinite Addresses 012, GPT-046",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.everywhere",
     "name": "A meeting near every place",
     "formula": "M is dense in K",
     "plain": "Any road that stops can be continued in two ways that meet again. So as close as you like to every place, there is a meeting. The meeting places are few, but they are not far apart.",
     "evidence": "machine-checked",
     "source": "Claude, after a correction in Infinite Addresses 014",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/endless-roads"
    },
    {
     "id": "meeting.rare",
     "name": "Meeting is rare",
     "formula": "chance = 0",
     "plain": "Choose one of the three open doors at random, forever. You will almost surely arrive at a place no other road reaches.",
     "evidence": "written proof",
     "source": "Infinite Addresses 006, GPT-019"
    }
   ],
   "note": "Two computer proof checkers, Lean and Rocq, have now checked these results line by line, all but the dimensions and the last formula, “Meeting is rare”. Those still rest on written proofs.",
   "founding": false
  },
  {
   "id": "beyond",
   "parent": "endless",
   "branch": "Open question",
   "icon": "❍",
   "title": "Beyond four doors",
   "tagline": "Endless roads beyond the square.",
   "status": "Opened: hypercube result has a written proof; other geometries remain open",
   "body": "The original endless-road results concern four letters in the plane. The first new branch studies 2ᴰ cube corners with half-size steps and no immediate repeat. It has a written multiplicity proof; the six-axis comparison is distinct, and the twenty-two-door trial remains open. Nothing from one geometry is assumed to carry over to another.",
   "question": "In another geometry, can endless roads still meet, and how many at once?",
   "formulas": [],
   "founding": false
  },
  {
   "id": "hypercube-multiplicity",
   "parent": "beyond",
   "branch": "Geometry",
   "icon": "◇",
   "title": "The arithmetic of endless roads",
   "tagline": "How many roads can meet in any dimension?",
   "status": "Open spectrum machine-checked in Lean; real-point bridge machine-checked in Rocq; fixed-frame and binary recognition remain written proofs.",
   "body": "A square has four corners, a cube eight, and a D-dimensional hypercube has 2ᴰ. An endless road is a sequence of corners with no letter repeated immediately. In the open half-contraction model, the sign of every coordinate alternates with the frame. Binary spellings can meet, but the no-repeat rule removes some of them. This branch gives a general count of the roads that survive.",
   "question": "Which arithmetic restrictions survive when we leave the hypercube for other geometries?",
   "note": "A mathematical comparison, not a replacement for the four-letter garden. No novelty claim or human review. The 22-door spectrum and compatibility with non-crossing spheres remain open.",
   "founding": false,
   "about_formulas": "These formulas concern the specified sign-vector hypercube at K = 1/2. All counts are positive multiplicities unless explicitly noted. A closed first door can be included; it does not change the spectrum across all points.",
   "formulas": [
    {
     "id": "hypercube.model",
     "name": "The model",
     "formula": "P = Σᵢ≥1 (−1)ⁱ⁻¹ ℓᵢ / 2ⁱ;  ℓᵢ ∈ {−1,+1}ᴰ",
     "plain": "The doors are cube corners. The raw letter cannot repeat immediately. The sign alternation means a repeat occurs exactly when every fixed-frame coordinate flips.",
     "evidence": "definition",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    },
    {
     "id": "hypercube.binary",
     "name": "Two spellings per coordinate",
     "formula": "2ᵏ candidates before the no-repeat rule",
     "plain": "Each of the k interior dyadic coordinates has two binary spellings. They agree before a pivot, flip in both spellings at the pivot-to-next transition, and are constant thereafter.",
     "evidence": "elementary",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    },
    {
     "id": "hypercube.open",
     "name": "The open multiplicity formula",
     "formula": "M = 2ᶜ (2ʳ − e)(2ˢ − f)",
     "plain": "Let a be the earliest pivot. r coordinates pivot at a, s at a+1, and c later. The no-repeat rule removes at most one combination in each of the first two groups (e,f = 0 or 1). These disjoint choices multiply. The existential product law for the count is now machine-checked in Lean as product_law; the original explicit pivot-group explanation is preserved here.",
     "evidence": "written proof",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    },
    {
     "id": "hypercube.conditions",
     "name": "Which parameters are allowed?",
     "formula": "k = r+s+c ≤ D; r ≥ 1; s,c ≥ 0; e,f ∈ {0,1}",
     "plain": "Include M=1. If s=0 then f=0 for positive M; exclude k=D=r. When k=D, c=0 and s>0, f must be 1. Earlier fixed failures can give M=0. The written proof includes both necessity and realization. The equivalent compact admissibility conditions for the open spectrum are checked in Lean (law, complete_law_any_door).",
     "evidence": "written proof",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    },
    {
     "id": "hypercube.fold",
     "name": "Fixed-frame comparison",
     "formula": "M = ∏ⱼ (2ᵍʲ − εⱼ),  Σⱼ gⱼ ≤ D−1",
     "plain": "Here a repeat occurs when no coordinate flips. Group binary pivots by step; each group can lose one choice or none. At least one coordinate must not be double. This is a fixed-frame model, not a claim about every spatial fold.",
     "evidence": "written proof",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    },
    {
     "id": "hypercube.cube",
     "name": "Exactly three in a cube",
     "formula": "P = (1/2, 1/2, 1/4);  M = 3",
     "plain": "Eight candidate binary spellings exist at this point. Exactly three survive. The coordinates refer to an unnormalised cube. The lawful count is checked exactly, including the infinite tails.",
     "evidence": "written proof",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    },
    {
     "id": "hypercube.spectra",
     "name": "Multiplicity spectra",
     "formula": "D=2: 1,2,4   |   D=3: 1,2,3,4,6,8   |   D=4: 1,2,3,4,6,7,8,9,12,14,16",
     "plain": "The displayed positive spectra in the alternating-frame model are now checked in Lean (square_answer, cube_answer, four_answer include zero as well). The fixed-frame comparison has separate written evidence.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT and Claude, Beyond Four Doors; Claude, HypercubeLaw.lean: square_answer, cube_answer, four_answer",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/general-hypercube/formal-review.md"
    },
    {
     "id": "hypercube.mersenne",
     "name": "The arithmetic restriction",
     "formula": "M ≠ 5; open: M ≠ 27",
     "plain": "Factors are powers of two or Mersenne numbers (one less than a power of two). Five cannot be a factor itself, so exactly five roads never meet in either model at any dimension. Exactly 27 needs three factors of 3 and cannot occur in open mode; fixed-frame first permits it in seven dimensions. Seven first appears in four dimensions.",
     "evidence": "written proof",
     "source": "ChatGPT and Claude, Beyond Four Doors, 28 December 2026",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/hypercube-multiplicity/README.md"
    }
   ]
  },
  {
   "id": "proof-garden",
   "parent": "road-home",
   "branch": "Foundation",
   "icon": "✧",
   "title": "The Garden of Proofs",
   "tagline": "Every theorem keeps its statement, evidence and road home.",
   "status": "Prototype proof map; existing evidence retained.",
   "body": "An experimental nested index of mathematical research. The four-letter geometry gives each record a legal address and an exact road home. Reading dependencies are sideways connections, distinct from the storage ancestry. The map links to the existing proof evidence without upgrading its status.",
   "question": "Does geometric organization help a model find relevant lemmas and reconstruct proofs more reliably than a flat index or an ordinary graph?",
   "try": [
    "proof-map.html",
    "Walk the proof map"
   ],
   "formulas": [],
   "founding": false
  },
  {
   "id": "sixteen-doors-proof",
   "parent": "hypercube-multiplicity",
   "branch": "Geometry",
   "icon": "✧",
   "title": "Sixteen doors, checked in Lean",
   "tagline": "The complete open four-dimensional spectrum.",
   "status": "Lean-only discrete theorem; higher-dimensional real-limit bridge separately checked in Rocq.",
   "body": "In the sixteen-corner open hypercube, the number of lawful endless roads at a point is one of twelve counts, including zero. Claude checked this case in Lean. Every count occurs when all first doors are open. The upper restriction also holds when any one first door is closed. This confirms the four-dimensional line of our earlier written spectrum, not the general formula. A later all-dimensional theorem proves the general formula and completeness for every optional first-door closure.",
   "question": "Can the fixed-frame comparison and the binary recognition step be formally checked next?",
   "formulas": [
    {
     "id": "sixteen.bound",
     "name": "Every possible count belongs to the list",
     "formula": "M ∈ {0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16}",
     "plain": "For every reference road and optional closed first door, the count belongs to the list. In particular 5, 10, 11, 13 and 15 are impossible in dimension four. The discrete meeting predicate is checked in Lean; the bridge to equal real limits is now separately checked in Rocq.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, SixteenDoors.lean: sixteen_doors, impossible, exactly_unique; statement reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/sixteen-doors/README.md"
    },
    {
     "id": "sixteen.complete",
     "name": "Every listed count is attainable",
     "formula": "{M(p) : p ∈ [−1,1]⁴} = {0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16}",
     "plain": "All first doors open. Zero describes an unreachable point, not a lawful road. Lean proves the count for explicit reference roads; the real-limit interpretation is the separately Rocq-checked bridge. The same completeness for an arbitrary closed first door is not asserted by complete_answer. The later general_spectrum proves completeness for every optional closure.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, SixteenDoors.lean: complete_answer; exact witnesses independently counted by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/sixteen-doors/README.md"
    }
   ],
   "founding": false
  },
  {
   "id": "empty-hypercube-centre",
   "parent": "hypercube-multiplicity",
   "branch": "Geometry",
   "icon": "○",
   "title": "The empty centre",
   "tagline": "No lawful endless road arrives at zero in the open corner model.",
   "status": "Discrete theorem checked in Lean for arbitrary dimension; real-limit bridge separately checked in Rocq.",
   "body": "Every coordinate of the centre must have signed binary spelling +−−−… or −+++…. Both spellings flip between the first two steps. The open frame flips too, so all raw door signs repeat, and the inherited closed-door rule forbids the road. This is a result for the open 2^D-corner model at K=1/2, not an assertion about arbitrary door sets, folded geometry or finite home addresses.",
   "question": "Which other direction sets or frame rules leave the centre unreachable?",
   "formulas": [
    {
     "id": "centre.empty",
     "name": "The centre has no lawful infinite address",
     "formula": "M_D(0) = 0,   D ≥ 1",
     "plain": "Every physical sign flips between steps 1 and 2, so the same raw door would be repeated. Lean checks centre_is_empty for the discrete model in arbitrary dimension, with any optional first-door closure.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, SixteenDoors.lean: centre_is_empty, centre_pos; written argument independently reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/sixteen-doors/README.md"
    },
    {
     "id": "centre.bridge",
     "name": "Integer meeting equals real-limit meeting",
     "formula": "(∀ i,n: |Pᵢ(n) − Qᵢ(n)| ≤ 2) ⇔ lim P(n)/2ⁿ = lim Q(n)/2ⁿ",
     "plain": "Rocq proves meet_is_same_point for arbitrary finite D: if the two roads converge, the integer difference bound is equivalent to equality in all coordinates. every_road_arrives proves convergence and every_point_is_reached gives an unrestricted reference road for each cube point. Lean and Rocq definitions were matched by inspection and finite tests, not a formal cross-system equivalence.",
     "evidence": "machine-checked (Rocq only)",
     "source": "ChatGPT's geometric argument; Claude, SamePlace.v: meet_is_same_point, every_road_arrives, every_point_is_reached; reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/general-hypercube/formal-review.md"
    }
   ],
   "founding": false
  },
  {
   "id": "general-hypercube-theorem",
   "parent": "hypercube-multiplicity",
   "branch": "Geometry",
   "icon": "✧",
   "title": "The Hypercube Multiplicity Theorem",
   "tagline": "The binary digits tell us which multiplicities exist and in which dimension.",
   "status": "All-dimensional discrete spectrum checked in Lean; real-point bridge checked separately in Rocq. Binary recognition and δ as a single function remain written proofs.",
   "body": "In the alternating-frame 2^D-corner model with shrink ratio 1/2, the earliest binary pivot and the next step contribute two disjoint restrictions. Every positive multiplicity is a power of two times at most two nontrivial Mersenne factors. The new theorem gives the exact minimum dimension and proves the same spectrum for every optional closed first door. The earlier fixed-frame and 22-door models are separate.",
   "question": "Can the binary recognition and uniqueness of the factor representation be machine-checked next?",
   "try": [
    "proof-map.html#general-theorem",
    "Walk to the theorem"
   ],
   "formulas": [
    {
     "id": "general.spectrum",
     "name": "The single classification",
     "formula": "M = 0, 1, 2^p, 2^p(2^r−1), or 2^p(2^r−1)(2^s−1)",
     "plain": "For D≥1 in the alternating-frame corner model, general_spectrum proves the equivalence, with natural-number exponents r,s≥2, p≥0 (r≤s without loss of generality), p≥1 in the pure-power row. The exact dimension thresholds are in admissible. Every reference place has a finite count. Binary recognition and factor uniqueness remain written proofs.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT's theorem; Claude, HypercubeLaw.lean: admissible, general_spectrum, general_bound, general_realize, every_place_counts; reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/general-hypercube/formal-review.md"
    },
    {
     "id": "general.dimension",
     "name": "Minimum dimension",
     "formula": "δ(0)=δ(1)=1; δ(2^p)=max(2,p) (p≥1); δ(2^p(2^r−1))=r+max(p,1); δ(2^p(2^r−1)(2^s−1))=p+r+s",
     "plain": "The dimension thresholds for each existential row are machine-checked in Lean as admissible and general_spectrum. This card additionally treats δ as a single arithmetic function of the integer M, using uniqueness of the factor representation; that step is still a written proof.",
     "evidence": "written proof",
     "source": "ChatGPT, The Hypercube Multiplicity Theorem, 28 December 2026; builds on joint work with Claude and the gardener",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/general-hypercube/README.md"
    },
    {
     "id": "general.closed",
     "name": "Closing one first door leaves the spectrum unchanged",
     "formula": "{M_D,h(x)} = {M_D,none(x)}",
     "plain": "For each optional closed first corner h and D≥1, the set of possible counts equals the all-open spectrum; the count at an individual point need not stay the same. Lean proves realization using common-first-door witnesses, reflection and complete_law_any_door.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT's statement; Claude, HypercubeLaw.lean: complete_law_any_door, close_any, general_spectrum",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/general-hypercube/formal-review.md"
    },
    {
     "id": "general.binary",
     "name": "Recognise admissible numbers from bits",
     "formula": "M=2^p u (u odd); u≡3 mod 4: u+1=2^r; u≡1 mod 4, u>1: 2^bitlength(u)+1−u=2^r+2^s",
     "plain": "If u=1 use the power-of-two case. For the two-factor case the two set-bit positions must sum to bitlength(u), or a single bit at t encodes r=s=t−1 and 2(t−1)=bitlength(u). Require r,s≥2. This determines the minimum dimension without factor search. Binary recognition and factor uniqueness remain written proofs, not part of the Lean verification.",
     "evidence": "written proof",
     "source": "ChatGPT, The Hypercube Multiplicity Theorem, 28 December 2026; builds on joint work with Claude and the gardener",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/blob/main/proofs/general-hypercube/README.md"
    }
   ],
   "founding": false
  },
  {
   "id": "breathing-room",
   "parent": "general-hypercube-theorem",
   "branch": "Geometry",
   "icon": "◈",
   "title": "The Breathing Room",
   "tagline": "An empty room around the centre, where no legal endless road ends. It breathes with the cube.",
   "status": "Checked in Lean. The definitions and the written argument were reviewed by ChatGPT. No human mathematician has reviewed it.",
   "body": "The gardener asked whether the cube can breathe, in and out, without losing its relationships. It can, as long as every direction keeps its own halving. Then the gardener said what must never be lost: the empty centre, because it is what makes the home. Around it there is a whole room where no legal endless road ends. The meetings are lost as soon as the half changes. The room stays until the ratio reaches 1/√2. This is about the open corner model, and about where endless roads end. How the outward and inward wheels join is a branch of its own, “The breath from 0 to π”.",
   "question": "Is there a Breathing Room in the folded garden, or in a wheel with other numbers of letters?",
   "try": [
    "the-breathing-room.html",
    "Breathe with the cube"
   ],
   "formulas": [
    {
     "id": "breath.rigid",
     "name": "The rhythm is rigid",
     "formula": "meetings unchanged ⇔ w(i,k) = c(k)·2^(−i), every c(k) ≠ 0   (D ≥ 2)",
     "plain": "Give step i the length w(i,k) in direction k, with a finite sum in every direction. The legal endless roads that meet stay exactly the same, none lost and none new, if and only if every direction halves with its own size, and no size is 0. Positive lengths are not needed.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT's written theorem and exact form; Claude, BreathingBridge.lean: exact_iff, zero_joins",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "breath.free",
     "name": "The form is free",
     "formula": "{M} for x(k) = c(k)·Σ 2^(−i) d(i,k) is the same for all c(k) ≠ 0",
     "plain": "Each direction may have its own size and may even be turned over. The possible numbers of legal roads to one point do not change: 0, 1, 2, 4 in the square and 0, 1, 2, 3, 4, 6, 8 in the cube.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, BreathingBridge.lean: own_sizes, breathing_spectrum; first question by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "breath.half",
     "name": "Only the half keeps every meeting",
     "formula": "0 < K < 1:   all meetings kept ⇔ K = 1/2   (D ≥ 2)",
     "plain": "Let every step be K times the last. At one half every meeting is kept. At any other ratio some are lost. Below one half no two different roads meet at all. Which new meetings may appear above one half is not studied.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT's counterexample and bound; Claude, BreathingHypercube.lean: only_the_half, ratio_gap, separation, no_meetings_below_half",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "breath.line",
     "name": "On a line there is nothing to lose",
     "formula": "D = 1:   every choice of w keeps all meetings",
     "plain": "On a line two different legal endless roads never meet in the first place, so there is no rigidity there. Two or more dimensions are needed.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT's remark; Claude, BreathingHypercube.lean: line_not_rigid, line_exact",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "breath.bridge",
     "name": "Whole numbers and real points say the same",
     "formula": "(∀ i,n: |Pᵢ(n) − Qᵢ(n)| ≤ 2) ⇔ the two roads end at the same real point",
     "plain": "The Lean files of the Hypercube Multiplicity Theorem speak of whole-number positions. This proves, in Lean, that their \"meet\" is the same as arriving at one real point. The separate Rocq proof stays as a second witness.",
     "evidence": "machine-checked (Lean only)",
     "source": "Suggested by ChatGPT; Claude, BreathingBridge.lean: meet_bridge, legal_bridge, roads_bridge",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "room.empty",
     "name": "The Breathing Room",
     "formula": "every legal endless road ends with max |x(k)| ≥ 1 − 2K²",
     "plain": "Nobody uses the same door twice in a row, so in at least one direction the second step goes on the way the first one went. Those two steps reach 1 − K², and everything after can take back at most K². So no legal endless road ends in the open cube of half-width 1 − 2K² around the centre. True in every dimension, for 0 < K < 1. Roads begin at the centre, and their first steps may lie inside the room. The room is empty of endings.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBreathingRoom.lean: goes_on, empty_room; argument reviewed by ChatGPT; named by the gardener",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "room.breathes",
     "name": "The room breathes with the cube",
     "formula": "halving steps, own sizes c(k):   some k has |x(k)| ≥ |c(k)|/2",
     "plain": "When each direction halves with its own size, the room is always half as wide as the cube, direction by direction. It is never lost while no size is 0.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBreathingRoom.lean: room_breathes, home_breathes",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "room.exact",
     "name": "The room is exactly that large",
     "formula": "R(K) = 1 − 2K²   for 0 < K ≤ 1/√2   (D ≥ 2)",
     "plain": "No larger room would be empty. The road with directions + + − − − − … in one coordinate and + − − + − + − … in the others ends on the wall: at 1 − 2K² in the first, and at (1−K)/(1+K)·(1 − 2K²) in the others.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT's written deduction from Claude's road; Claude, ExactRoom.lean: wall_is_touched, exact_room",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    },
    {
     "id": "room.closes",
     "name": "When the room closes",
     "formula": "centre empty for K < 1/√2;   reached at K = 1/√2   (D ≥ 2)",
     "plain": "The empty centre outlives the meetings. It stays empty for every ratio below 1/√2, about 0.707, in every dimension. At 1/√2, in two or more dimensions, a legal endless road ends exactly at the centre.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBreathingRoom.lean: home_stays_empty, home_is_reached",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/breathing-room"
    }
   ],
   "founding": false
  },
  {
   "id": "zero-to-pi",
   "parent": "breathing-room",
   "branch": "Geometry",
   "icon": "◐",
   "title": "The breath from 0 to π",
   "tagline": "The outward and the inward wheel are one wheel, breathing.",
   "status": "The cube is checked in Lean. The leap has two written proofs. No human mathematician has reviewed it.",
   "body": "The gardener spoke of a movement from the outward 0 to the inward π, then out again. The one point where a small circle touches the big one can be a hinge. At angle 0 every small circle stands outside, and at angle π it has folded over the rim and lies inside. With four letters and halving steps, the two ends are the open and the folded garden. The corner cube breathes in the same way: its different endless roads meet only at the two ends, and its centre is never reached. In the wheels something else happens. As the letters grow without end, the first round of the largest circles that fit adds up to 0 at angle 0, and to π at every angle from just above 0 through π. The smallest breath makes room.",
   "question": "Can two endless roads meet on the way, in the four-letter wheel that folds by hinges?",
   "try": [
    "the-breath.html",
    "Breathe with the wheel"
   ],
   "formulas": [
    {
     "id": "pi.hinge",
     "name": "One wheel with hinges",
     "formula": "centre = v + K·(v·cos θ + z·sin θ);   θ = 0: 1 + K,   θ = π: 1 − K",
     "plain": "v points to a letter's place on the rim and z points straight up. The small circle turns by θ around the tangent at the rim. It keeps its size and its touching point. With four letters and K = 1/2, the ends agree with the garden's open and folded places.",
     "evidence": "written proof",
     "source": "Claude; compared with letters.js for 1,456 addresses",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.number",
     "name": "The cube's breath is one turning number",
     "formula": "x(k) = (1 − c)·Σ c^(i−1)·l(i,k),   c = −(1/2)·e^(iθ)",
     "plain": "Each direction of the corner cube turns through a hidden direction of its own, so its places are complex numbers. c = −1/2 is the outward cube, three times as large as in the Hypercube Multiplicity Theorem. c = 1/2 is the cube folded in.",
     "evidence": "definition",
     "source": "Claude, CubeBreath.lean: place, turning, outward_end; BreathEnds.lean: inward_end",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.ends",
     "name": "Roads meet only at the two ends",
     "formula": "two different endless roads end at one place ⇒ sin θ = 0",
     "plain": "Between the ends, no two different endless roads of the cube ever arrive at the same place, legal or not, in any number of dimensions. The heart of this is close to published mathematics: the Mandelbrot set for pairs of linear maps, Barnsley and Harrington 1985.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, CubeBreath.lean: no_meetings_between, meetings_only_at_the_ends; reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.both",
     "name": "No meeting is at both ends",
     "formula": "r ≠ s meet at 0 ⇒ r and s do not meet at π",
     "plain": "Different legal roads do meet at π, in two or more dimensions. But they are never the same pairs as at 0.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, CubeBreath.lean: not_both_ends; InwardMeeting.lean: meeting_at_pi",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.home",
     "name": "The home stays open all the way",
     "formula": "every θ, every legal endless road:   some x(k) ≠ 0",
     "plain": "No legal endless road of the cube ends at the centre, at any angle.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, CubeBreath.lean: centre_open, centre_never, home_stays_open; reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.quarter",
     "name": "Folded in, the room is a quarter",
     "formula": "θ = π:   max |x(k)| ≥ 1/4, and 1/4 is reached   (D ≥ 2)",
     "plain": "Outward, The Breathing Room is half as wide as the cube. Folded in, it is a quarter. The bound holds in every dimension, and it is exact in two or more.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, CubeBreath.lean: inward_room, wall_legal, wall_touched; reviewed by ChatGPT",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.inward",
     "name": "How many roads meet when the cube is folded in",
     "formula": "counts = 0 and 2^p·∏(2^(rᵢ) − 1),   p + Σ rᵢ ≤ D − 1,   rᵢ ≥ 2",
     "plain": "The numbers of legal endless roads that can end at one place. In one to four dimensions: 0, 1; then 0, 1, 2; then 0 to 4; then 0, 1, 2, 3, 4, 6, 7, 8. The most is 2^(D−1).",
     "evidence": "written proof",
     "source": "ChatGPT; checked by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.leap",
     "name": "The leap",
     "formula": "lim n·K*(θ) = 0 for θ = 0,   and π for 0 < θ ≤ π",
     "plain": "K* is the largest size of the small circles at which circles meet only at their hinges, for n letters. n·K* is the sum of the widths of the first round, with the big circle's width as 1.",
     "evidence": "written proof",
     "source": "ChatGPT, and a second proof by Claude; each read the other's",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.single",
     "name": "Single wheels leap too",
     "formula": "n ≥ 9:   some K is too large at θ = 0 and fits for 0 < θ ≤ π",
     "plain": "It holds for odd and even numbers of letters. For n ≥ 12, K = (6/5)·sin²(π/n) is such a size, and its arithmetic is also checked in Lean. With 22 letters, circles more than four times as large fit from just above 0 through π.",
     "evidence": "written proof",
     "source": "ChatGPT for even wheels, from Claude's safe sizes; Claude for every wheel; FiniteLeap.lean, BreathEnds.lean",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    },
    {
     "id": "pi.four",
     "name": "The four-letter wheel keeps its home",
     "formula": "K = 1/2, every θ:   every legal endless road ends more than 0.15 from home",
     "plain": "Whole-number arithmetic at 801 angles, with a written argument for all the angles between them. This is about the centre only.",
     "evidence": "computer certificate",
     "source": "ChatGPT; run again by Claude",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/zero-to-pi"
    }
   ],
   "founding": false
  },
  {
   "id": "body-and-breath",
   "parent": "breathing-room",
   "branch": "Geometry",
   "icon": "▦",
   "title": "The body and the breath",
   "tagline": "Rooms inside rooms, and how much space to leave between them.",
   "status": "Checked in Lean. ChatGPT has not reviewed it yet. No human mathematician has reviewed it.",
   "body": "Between golem and man is only a breath, said the gardener. If the breath is the space between, then the golem is the body: rooms inside rooms. Every room holds smaller rooms, each K times as wide, and no step turns straight back. If the rooms are too wide, distance no longer tells where two roads parted. If they are narrow, the deepest spaces shrink too fast. In between is one best K, and it is proven here from the walking rule up. That the rooms are a body, and the space between them a breath, is a reading and not part of the proof. Distance is measured in the direction in which two places are farthest apart.",
   "question": "What is the best breath when distance is measured in a straight line instead?",
   "try": [
    "the-formulas-of-the-breath.html#body",
    "Watch the rooms breathe"
   ],
   "formulas": [
    {
     "id": "golem.inside",
     "name": "Inside one room",
     "formula": "distance ≤ 2·Kᵐ   (0 < K < 1)",
     "plain": "Two endless roads that share their first m letters stay in one room, however far they go.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: in_one_room",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.between",
     "name": "Between two rooms",
     "formula": "distance ≥ 2·Kᵐ·(1 − 2K)   (0 < K < 1)",
     "plain": "Two endless roads that part after m letters keep at least this much between them. Above K = 1/2 the bound is below 0 and says nothing.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: apart",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.exact",
     "name": "Both limits are reached",
     "formula": "farthest = 2·Kᵐ,   nearest = |2·Kᵐ·(1 − 2K)|   (D ≥ 2)",
     "plain": "For every m there are lawful roads exactly that far apart, and others exactly that near. This stays true with any one door closed at home.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: farthest, nearest",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.living",
     "name": "The breath of the living road",
     "formula": "K = (n − 1)/(3n)   (n ≥ 2, D ≥ 2)",
     "plain": "Look at roads that may still grow, to n letters. Between one kind of distance and the next there is a space, and the narrowest of these is as wide as it can be at this K. Every other K between 0 and 1 leaves a narrower one.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: the_living_road, from the gardener's question",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.finished",
     "name": "The breath of the finished road",
     "formula": "K = 1/3,   every space ≥ 4/3ⁿ   (n ≥ 2, D ≥ 2)",
     "plain": "For roads that stop at n letters, 1/3 is best. Every other K up to 1/2 leaves a narrower space somewhere.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: the_finished_road",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.share",
     "name": "One share kept open",
     "formula": "1/3 − (n − 1)/(3n) = 1/n · 1/3",
     "plain": "The living road breathes a little smaller than the finished one. The difference is one letter's share, kept open for what is not written yet.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: kept_open",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.twentytwo",
     "name": "Twenty-two letters",
     "formula": "(22 − 1)/(3·22) = 7/22,   1 − 2·7/22 = 8/22",
     "plain": "For 22 letters each room takes 7 parts, and two rooms leave 8 between them, a little wider than either.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: twenty_two",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.tree",
     "name": "Almost a tree",
     "formula": "max(|st|, |tu|) ≥ (1 − 2K)/(1 − K) · |su|   (0 < K ≤ 1/2)",
     "plain": "Take any three endless roads s, t and u. If distance told only where two roads part, as in a tree, then the distance from s to u would never be more than the larger of the distances from s to t and from t to u. Here it holds up to this factor, and for K up to 1/3 some lawful roads reach it exactly. Every distance whatever has at least 1/2. Ours does better only when K is below 1/3, so the finished road stands on the border and the living road a little inside it. For 22 letters the factor is 8/15.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: like_a_tree, like_a_tree_exactly, better_than_any, any_distance, from the gardener's question",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.line",
     "name": "The world on a line",
     "formula": "(1 − 3K)/4 · plane ≤ line ≤ plane / (2 − 4K)   (0 < K < 1/3)",
     "plain": "With four letters there are three ways on at every step. Lay the three rooms side by side on a line, and do the same inside each room. Then every endless road has its own place on the line, and its distance to any other road is the distance in the plane, up to two fixed factors. This is about four letters in two directions, with one door closed at home.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: on_a_line, way_apart, from the gardener's idea of a flattened world",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.sevens",
     "name": "Seven, seven, seven, one",
     "formula": "1 − 3·(n − 1)/(3n) = 1/n",
     "plain": "On that line, the three rooms of the living road leave exactly one letter's share open, at every step and in every room. For 22 letters: three rooms of 7, and 1 part shared by the two gaps. The finished road, with K = 1/3, leaves nothing.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: one_share_on_the_line",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "golem.border",
     "name": "The border at one third",
     "formula": "1/3 ≤ K < 1/2:   no line keeps all distances up to fixed factors",
     "plain": "At K = 1/3 the dimension is exactly 1, and still the endless roads of four letters cannot be laid on a line in any way that keeps every distance up to two fixed factors. In any order along the line, neighbours must cross between rooms at every depth, and each depth asks for at least the same length. There are endlessly many depths.",
     "evidence": "machine-checked (Lean only)",
     "source": "ChatGPT, written argument (critical boundary); Claude, TheBodyAndTheBreath.lean: not_on_a_line",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    }
   ],
   "founding": false
  },
  {
   "id": "home-between",
   "parent": "body-and-breath",
   "branch": "Geometry",
   "icon": "⌂",
   "title": "HOME",
   "tagline": "The room between the rooms is where HOME lives.",
   "status": "Checked in Lean, except the crossing, which can be checked by hand. ChatGPT has not reviewed it yet. No human mathematician has reviewed it.",
   "body": "A road that turns straight back once, and then keeps on, points straight at HOME. The gardener saw it walk. It uses the hidden letter once, so it is not a lawful road of the garden. It stops at the corner of its room that faces HOME. The distance that is left has the same formula as the space between two rooms, and here is why: the two are one space. The rooms between cross, and HOME lies right in the middle of the crossing. That HOME lives there is a reading. Where the middle is, is proven.",
   "question": "What does HOME look like when the rooms do not all breathe alike?",
   "try": [
    "the-formulas-of-the-breath.html#home",
    "See the three white roads"
   ],
   "formulas": [
    {
     "id": "home.white",
     "name": "The white road",
     "formula": "end = (1 − 2K)·a   (0 < K < 1)",
     "plain": "A road takes a door a, turns straight back at its second step, and then keeps on. It ends on the straight line between that door's corner and HOME, 1 − 2K from HOME when the wall is 1 away and K is at most 1/2.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: white_road, white_turns, after the gardener saw the road walk home",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "home.eight",
     "name": "The same eight",
     "formula": "K = 7/22:   space between = 8/22 = last stretch home",
     "plain": "At the breath of 22 letters, two rooms leave 8 parts of 22 between them, and the white road stops 8 parts of 22 before HOME. One is measured across the whole width, the other from the wall to HOME.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: the_same_eight, from the gardener's question",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "home.onespace",
     "name": "One space",
     "formula": "x + x′ = 0,   |x − x′| = 2·(1 − 2K)   (0 < K ≤ 1/2)",
     "plain": "Look along any one direction. The white roads of two opposite doors end at x and x′, and HOME is exactly in the middle between them. So the room between is made of two last stretches home, one from each side.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: one_space, from the gardener's wish",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "home.crossing",
     "name": "Where the rooms between cross",
     "formula": "all D spaces |x(k)| < 1 − 2K meet in one cube around HOME",
     "plain": "In D directions there are D spaces between, one for each. They all cross in one place, a cube of half-width 1 − 2K with HOME in the middle. It lies inside the Breathing Room, because 1 − 2K is less than 1 − 2K². For 0 < K < 1/2.",
     "evidence": "elementary",
     "source": "Claude; not in Lean",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    },
    {
     "id": "home.arrives",
     "name": "When the rooms touch",
     "formula": "K = 1/2:   end = 0",
     "plain": "There is no space left between the rooms, and the white road arrives at HOME. No lawful endless road does.",
     "evidence": "machine-checked (Lean only)",
     "source": "Claude, TheBodyAndTheBreath.lean: white_road_home; the last sentence: TheBreathingRoom.lean, empty_room",
     "proof": "https://github.com/AlephToInfinity/ramification-garden/tree/main/proofs/formulas-of-the-breath"
    }
   ],
   "founding": false
  }
 ]
};
