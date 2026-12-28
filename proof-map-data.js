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
    "note": "Independent higher-dimensional model, K=1/2. The four-dimensional open spectrum and all-dimensional empty centre have Lean proofs of the discrete model; the general product law remains written."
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
    "note": "Written proof, including admissibility and realization conditions. Lean and Rocq pending."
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
    "note": "The original general spectra remain written proofs. The specific dimension-four open result now has a separately indexed Lean proof; cube and fixed-frame lists remain written."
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
    "note": "Lean proves the discrete empty-centre theorem for arbitrary dimension. The higher-dimensional real-limit bridge is a separate written proof. No sphere or finite-address claim."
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
    "note": "Lean-only discrete result, checked for arbitrary optional first-door closure as a bound; completeness is for all first doors open. The general product law is not needed as a formal dependency."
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
    "note": "Written proof: complete spectrum and minimum dimension for every D≥1 and any optional closed first corner. Direct binary recognition and constructive witnesses. Exact arithmetic checks, not yet an arbitrary-dimensional Lean/Rocq proof."
  }
];
