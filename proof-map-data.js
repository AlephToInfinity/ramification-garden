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
  }
];
