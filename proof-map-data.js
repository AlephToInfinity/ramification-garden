// Stable proof-map IDs and legal addresses. Dependencies are curated mathematical reading prerequisites, not extracted kernel edges.
window.PROOF_NODES=[
  {
    "id": "proof-home",
    "address": "",
    "title": "The Garden of Proofs",
    "formulas": [],
    "requires": [],
    "note": "Choose a door. Every proof has a permanent identity and a lawful address. The coloured sideways roads lead to mathematical prerequisites, not to the storage parent."
  },
  {
    "id": "finite",
    "address": "א",
    "title": "Finite geometry",
    "formulas": [],
    "requires": [],
    "note": "The rules for roads that end."
  },
  {
    "id": "rules",
    "address": "אב",
    "title": "Letters, frames and exact centres",
    "formulas": [
      "letters.vectors",
      "letters.compose",
      "letters.step",
      "letters.frame",
      "letters.centre",
      "letters.radius",
      "letters.legal",
      "letters.total",
      "letters.states"
    ],
    "requires": [],
    "note": "The starting definitions and elementary counts."
  },
  {
    "id": "unique",
    "address": "אג",
    "title": "Finite uniqueness and decoding",
    "formulas": [
      "decode.unique",
      "decode.image",
      "decode.depth",
      "decode.last",
      "decode.frame",
      "decode.twin",
      "decode.modes"
    ],
    "requires": [
      "rules"
    ],
    "note": "NMA53. The uniqueness claim is within one mode; nonempty legal open centres and folded centres are also separated. Some specific frame and twin lemmas are Rocq-only."
  },
  {
    "id": "tiles",
    "address": "אד",
    "title": "Tiles and closed doors",
    "formulas": [
      "doors.tile",
      "doors.split",
      "doors.empty",
      "doors.share"
    ],
    "requires": [
      "rules",
      "unique"
    ],
    "note": "NMA53. Area fraction is a written proof, not the same as circle coverage."
  },
  {
    "id": "infinite",
    "address": "ב",
    "title": "Infinite geometry",
    "formulas": [],
    "requires": [],
    "note": "When roads never end, their limits may coincide."
  },
  {
    "id": "limit",
    "address": "בא",
    "title": "Limits and the first door",
    "formulas": [
      "first-door.tail",
      "first-door.margin",
      "first-door.suffix",
      "first-door.whole",
      "first-door.end",
      "first-door.check",
      "endless.arrive",
      "endless.near",
      "endless.dimension",
      "endless.same"
    ],
    "requires": [
      "rules"
    ],
    "note": "Arrival and distance are proved in Rocq only; dimension remains a written proof."
  },
  {
    "id": "square",
    "address": "בג",
    "title": "Where two-dimensional roads meet",
    "formulas": [],
    "requires": [
      "limit"
    ],
    "note": "The square's binary reduction, legal directions and multiplicities."
  },
  {
    "id": "binary",
    "address": "בגא",
    "title": "Two spellings and the closed direction",
    "formulas": [
      "meeting.diagonal",
      "meeting.two",
      "letters.direction"
    ],
    "requires": [
      "rules",
      "limit"
    ],
    "note": "The public proof names two_spellings and closed_door_is_a_direction. Equality of real limits is linked to the discrete meeting predicate in Rocq."
  },
  {
    "id": "never-three",
    "address": "בגב",
    "title": "Never exactly three",
    "formulas": [
      "meeting.three",
      "meeting.folded",
      "meeting.open",
      "meeting.folded-example",
      "meeting.open-example"
    ],
    "requires": [
      "binary"
    ],
    "note": "Lean and Rocq check the multiplicity bounds and never-three result; the dimensions on the same formula cards are written proofs. The public README identifies open_never_exactly_three and never_three_real (Rocq)."
  },
  {
    "id": "density",
    "address": "בגד",
    "title": "Density and rarity of meetings",
    "formulas": [
      "meeting.everywhere",
      "meeting.rare"
    ],
    "requires": [
      "binary",
      "never-three"
    ],
    "note": "Density is machine-checked; probability-zero is a written proof."
  },
  {
    "id": "hypercube",
    "address": "בד",
    "title": "Beyond four doors",
    "formulas": [],
    "requires": [
      "binary"
    ],
    "note": "Independent K=1/2 corner model. General open spectrum and discrete empty centre checked in Lean; higher-dimensional real-limit bridge checked in Rocq separately. Fixed-frame and binary recognition remain written."
  },
  {
    "id": "cube-model",
    "address": "בדא",
    "title": "Hypercube model and binary pivots",
    "formulas": [
      "hypercube.model",
      "hypercube.binary"
    ],
    "requires": [
      "binary"
    ],
    "note": "Each of D coordinates has one or two signed binary expansions."
  },
  {
    "id": "products",
    "address": "בדב",
    "title": "The general product law",
    "formulas": [
      "hypercube.open",
      "hypercube.conditions",
      "hypercube.fold"
    ],
    "requires": [
      "cube-model"
    ],
    "note": "Original written pointwise product law; the equivalent existential count law and exact allowed open spectrum are now machine-checked in Lean. The fixed-frame product remains written."
  },
  {
    "id": "spectra",
    "address": "בדג",
    "title": "Exact spectra and forbidden counts",
    "formulas": [
      "hypercube.cube",
      "hypercube.spectra",
      "hypercube.mersenne"
    ],
    "requires": [
      "products"
    ],
    "note": "Open spectra in dimensions 2, 3 and 4 are machine-checked in Lean; fixed-frame lists and mixed-model claims remain written. The new general theorem also checks every positive dimension."
  },
  {
    "id": "memory",
    "address": "ג",
    "title": "Reversible memory",
    "formulas": [],
    "requires": [
      "unique"
    ],
    "note": "Reversible navigation, as described in the public garden."
  },
  {
    "id": "state",
    "address": "גא",
    "title": "State and recorded requests",
    "formulas": [
      "journey.state",
      "journey.record"
    ],
    "requires": [
      "rules",
      "unique"
    ],
    "note": "State and record statements from the garden's existing journey seed."
  },
  {
    "id": "reverse",
    "address": "גב",
    "title": "Enter, return and rewind",
    "formulas": [
      "journey.inout",
      "journey.back",
      "journey.home"
    ],
    "requires": [
      "state"
    ],
    "note": "The garden's navigation statements, including the road home."
  },
  {
    "id": "replay",
    "address": "גד",
    "title": "Replay and transfer",
    "formulas": [
      "journey.replay"
    ],
    "requires": [
      "state",
      "reverse"
    ],
    "note": "The garden's existing replay statement; see its original evidence label."
  },
  {
    "id": "empty-centre",
    "address": "בדבא",
    "title": "The empty centre",
    "formulas": [
      "centre.empty",
      "centre.bridge"
    ],
    "requires": [
      "cube-model"
    ],
    "note": "Lean proves the discrete empty-centre theorem for arbitrary dimension. Rocq separately checks the higher-dimensional real-limit bridge. No formal cross-system equivalence, sphere or finite-address claim."
  },
  {
    "id": "sixteen-formal",
    "address": "בדגב",
    "title": "Sixteen doors: formal spectrum",
    "formulas": [
      "sixteen.bound",
      "sixteen.complete"
    ],
    "requires": [
      "cube-model",
      "empty-centre"
    ],
    "note": "Lean-only discrete finite-table result: optional closure bound, completeness all-open. The later general theorem checks completeness for any closure; the real bridge is separately checked in Rocq."
  },
  {
    "id": "general-theorem",
    "address": "בדבג",
    "title": "The Hypercube Multiplicity Theorem",
    "formulas": [
      "general.spectrum",
      "general.dimension",
      "general.closed",
      "general.binary"
    ],
    "requires": [
      "products"
    ],
    "note": "Lean: general_spectrum, general_bound and general_realize for every D≥1 and optional closed first corner. Rocq: separate real-point bridge. Binary recognition and δ as a single function remain written."
  },
  {
    "id": "breathing-room",
    "address": "בדבגא",
    "title": "The Breathing Room",
    "formulas": [
      "breath.rigid",
      "breath.free",
      "breath.half",
      "breath.line",
      "breath.bridge",
      "room.empty",
      "room.breathes",
      "room.exact",
      "room.closes"
    ],
    "requires": [
      "general-theorem",
      "empty-centre"
    ],
    "note": "Lean: which changes of the step lengths keep every meeting (exact_iff), and the exact empty room of half-width 1 − 2K² around the centre (exact_room), for the open corner model. Empty of the ends of legal endless roads, not of finite road segments. How the outward and inward wheels join is one door further in."
  },
  {
    "id": "zero-to-pi",
    "address": "בדבגאב",
    "title": "The breath from 0 to π",
    "formulas": [
      "pi.hinge",
      "pi.number",
      "pi.ends",
      "pi.both",
      "pi.home",
      "pi.quarter",
      "pi.inward",
      "pi.leap",
      "pi.single",
      "pi.four"
    ],
    "requires": [
      "breathing-room",
      "empty-centre"
    ],
    "note": "Lean, for the open corner model with steps of one half: meetings only where sin θ = 0, none at both ends, the centre never reached, and the inward room of exactly 1/4. Written: the hinged wheels, the leap and the inward counts. Not in Lean: any statement about circles or discs."
  },
  {
    "id": "way-home",
    "address": "גבא",
    "title": "The Way Home",
    "requires": [
      "rules"
    ],
    "formulas": [],
    "note": "Every address carries the possibility of its return. Read inward, it tells us where to go. Read from behind, it tells us how to come home."
  },
  {
    "id": "mirror",
    "address": "גבאב",
    "title": "The Mirror",
    "requires": [
      "rules"
    ],
    "formulas": [],
    "note": "A letter cancels its twin. The journey ABCCBD folds first to ABBD, then to AD.",
    "argument": {
      "status": "Established mathematics",
      "formula": "cc → ∅",
      "proof": "Read from left to right. If the next letter matches the last letter of the current address, remove that last letter. Otherwise append the new letter. Acting twice with the same letter restores the address, so deleting any adjacent pair leaves the final result unchanged. Every deletion shortens the word. Any fully reduced result therefore equals the one the rule gives. This is the normal form in the universal Coxeter group. The Garden separately closes D at the root."
    }
  },
  {
    "id": "road-home",
    "address": "גבאבא",
    "title": "The Road Home",
    "requires": [
      "mirror"
    ],
    "formulas": [],
    "note": "From AD, take D and then A. Retracing the entire journey ABCCBD would take DBCCBA.",
    "argument": {
      "status": "Written proof",
      "formula": "fold(w · reverse(w)) = ∅",
      "proof": "For a folded address w, each successive letter of its reverse cancels the last remaining letter. After |w| steps we reach the root. A step changes the length by one, so no shorter walk along these doors can reach it. A homeward step goes to the parent. NMA54’s HOME closes open contexts and may end elsewhere."
    }
  },
  {
    "id": "two-geometries",
    "address": "גבאג",
    "title": "Two Geometries",
    "requires": [
      "road-home",
      "cube-model"
    ],
    "formulas": [],
    "note": "BDCBA and BCBA share a beginning of one letter and an ending of three. Their roads home start with ABC.",
    "argument": {
      "status": "Written proof",
      "formula": "suffix length(u, v) = prefix length(reverse(u), reverse(v))",
      "proof": "Reversal takes each matching final letter to a matching initial letter and preserves the rule against adjacent repeats. Allow every first door on the reverse side, including D. With F_c(z) = (1 − K)c − Kz for corners c with entries ±1, each shared letter scales distances by K. A shared run of d letters puts both points in a room of width 2Kᵈ. This describes routes, without assuming similarity of subject."
    }
  },
  {
    "id": "cursor-breath",
    "address": "גבאד",
    "title": "The Breath",
    "requires": [
      "road-home",
      "cube-model"
    ],
    "formulas": [],
    "note": "A step homeward moves one letter across the line. BDC|BA becomes BD|CBA. Read each side away from the line.",
    "argument": {
      "status": "Algebraically verified",
      "formula": "(y, x) → (F_c⁻¹(y), F_c(x))",
      "proof": "Let y encode the reversed left part and x the right part. For 0 < K < 1 set F_c(z) = (1 − K)c − Kz. Removing c applies F_c⁻¹(z) = ((1 − K)c − z)/K. Prepending it applies F_c. Moving inward applies F_c on the left and its inverse on the right. Substitution restores both points. Keep the word and cursor so the crossing letter is known. Each direction needs a letter on its departing side."
    }
  },
  {
    "id": "width-product",
    "address": "גבאדא",
    "title": "The Conservation Law",
    "requires": [
      "cursor-breath"
    ],
    "formulas": [],
    "note": "One room opens as the other closes. Their widths, measured relative to the whole, have a constant product.",
    "argument": {
      "status": "Algebraically verified",
      "formula": "Kᵐ × Kᴺ⁻ᵐ = Kᴺ",
      "proof": "In a fixed word of N letters, the cursor leaves m letters to its left and N − m to its right. A homeward step divides the left width by K and multiplies the right by K. The factors cancel. At either end one width is 1 and the other is Kᴺ. This invariant concerns scale. Recovering the journey still requires the history."
    }
  },
  {
    "id": "drawing-remembers",
    "address": "גבאגא",
    "title": "The Drawing Remembers",
    "requires": [
      "two-geometries"
    ],
    "formulas": [],
    "note": "For a finite word and 0 < K ≤ 1/2, exact corner coordinates give back every letter.",
    "argument": {
      "status": "Independently reviewed written proof",
      "formula": "cᵢ F_c(z)ᵢ ≥ 1 − 2K + Kⁿ > 0",
      "proof": "Start the empty word at zero. Each application of F_c bounds every absolute coordinate by 1 − K plus K times the previous bound. After n − 1 letters this gives 1 − Kⁿ⁻¹. Subtract K times that bound from 1 − K to get the displayed inequality. Read the signs, remove the corner with F_c⁻¹ and repeat until zero. At half the margin is 2⁻ⁿ. Rounded pixels can lose it."
    }
  },
  {
    "id": "distance-remembers",
    "address": "גבאגב",
    "title": "Distance Remembers",
    "requires": [
      "two-geometries"
    ],
    "formulas": [],
    "note": "For distinct finite addresses, the largest absolute coordinate difference reveals the shared length when 0 < K ≤ 1/3. Reverse both words to read endings.",
    "argument": {
      "status": "Written proof and computational checks",
      "formula": "2Kᵈ⁺¹ ≤ distance < 2Kᵈ",
      "proof": "Remove the d common letters, dividing distance by Kᵈ. Two different next corners separate by at least 2(1 − 2K) ≥ 2K on a differing axis. If one word ends, a single remaining letter has norm 1 − K. For two or more, the first two corners differ on some axis, so the alternating signs reinforce there. Even after the tail, the norm is at least 1 − 2K² ≥ 2K. Finite points lie strictly inside the cube, giving the strict upper bound. These bands do not overlap. Use K < 1/3 for endless roads. Exact checks covered all 363 nonempty Garden addresses through five letters plus the root, on both sides at 33/100 and 1/3."
    }
  },
  {
    "id": "body-and-breath",
    "address": "בדבגאג",
    "title": "The body and the breath",
    "formulas": [
      "golem.inside",
      "golem.between",
      "golem.exact",
      "golem.living",
      "golem.finished",
      "golem.share",
      "golem.twentytwo",
      "golem.tree",
      "golem.line",
      "golem.sevens",
      "golem.border"
    ],
    "requires": [
      "breathing-room"
    ],
    "note": "Lean, for the open corner model: how near and how far two roads can be that part after m letters, and the ratio K that keeps those distances most clearly apart, for roads that may still grow and for roads that have stopped. Two or more directions, with any one door closed at home."
  },
  {
    "id": "home-between",
    "address": "בדבגאגא",
    "title": "HOME",
    "formulas": [
      "home.white",
      "home.eight",
      "home.onespace",
      "home.crossing",
      "home.arrives"
    ],
    "requires": [
      "body-and-breath",
      "breathing-room"
    ],
    "note": "Lean: a road that turns straight back once stops 1 − 2K before HOME, and HOME is exactly in the middle of the space between the rooms. That road uses the hidden letter, so it is not a lawful road of the garden. The crossing of all the spaces is a short argument by hand."
  }
];
