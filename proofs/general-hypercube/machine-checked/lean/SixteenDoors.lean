/- Four dimensions, sixteen doors: how many endless roads can reach one place?
   Claude, 28 December 2026. Lean 4 only, no Mathlib. Uses `Signs`, `U`, `same`, `shape`, `two_spellings`, `no_third` from InfiniteRoads.lean. -/
import InfiniteRoads
namespace Cube
open Garden

/-- A door is a corner of the d-dimensional cube: a sign (true is +1, false is -1) in every direction. -/
abbrev Door (d : Nat) := Fin d → Bool
abbrev Road (d : Nat) := Nat → Door d
/-- Open garden: the frame turns completely at every step. -/
def frame : Nat → Bool | 0 => true | n+1 => !frame n
/-- Where the road is after n steps, in direction i, in whole numbers (each step halves the scale). -/
def pos {d} (w : Road d) (i : Fin d) : Nat → Int | 0 => 0 | n+1 => 2 * pos w i n + sg (frame n) * sg (w n i)
/-- Two endless roads arrive at the same place (the same condition as `meet` in InfiniteRoads.lean, in every direction). -/
def meet {d} (p q : Road d) : Prop := ∀ i n, -2 ≤ pos p i n - pos q i n ∧ pos p i n - pos q i n ≤ 2
/-- Never the same door twice in a row; and, if a door `h` is closed at home, never that door first. -/
def legal {d} (h : Option (Door d)) (w : Road d) : Prop := (∀ e, h = some e → w 0 ≠ e) ∧ ∀ n, w (n+1) ≠ w n
/-- Exactly k lawful roads reach the place where w arrives: a complete list of them, without repeats, has length k. -/
def exactly {d} (h : Option (Door d)) (w : Road d) (k : Nat) : Prop :=
  ∃ L : List (Road d), L.Nodup ∧ (∀ p, p ∈ L ↔ legal h p ∧ meet w p) ∧ L.length = k

/-! ## directions really taken -/
def dir {d} (w : Road d) (i : Fin d) : Signs := fun n => (w n i == frame n)
def mk {d} (a : Fin d → Signs) : Road d := fun n i => (a i n == frame n)
theorem dir_mk {d} (a : Fin d → Signs) (i) : dir (mk a) i = a i := by
  funext n; simp only [dir, mk]; cases a i n <;> cases frame n <;> rfl
theorem mk_dir {d} (w : Road d) : mk (dir w) = w := by
  funext n i; simp only [dir, mk]; cases w n i <;> cases frame n <;> rfl
theorem pos_dir {d} (w : Road d) (i n) : pos w i n = U (dir w i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pos, U, ih, dir]; cases w n i <;> cases frame n <;> simp [sg]
theorem meet_dir {d} (p q : Road d) : meet p q ↔ ∀ i, same (dir p i) (dir q i) := by
  simp only [meet, same, pos_dir]

def lawful {d} (h : Option (Door d)) (c : Fin d → Signs) : Prop :=
  (∀ e, h = some e → ¬ ∀ i, c i 0 = e i) ∧ ∀ n, ¬ ∀ i, c i (n+1) ≠ c i n
theorem legal_dir {d} (h : Option (Door d)) (w : Road d) : legal h w ↔ lawful h (dir w) := by
  have h0 : ∀ e : Door d, w 0 = e ↔ ∀ i, dir w i 0 = e i := by
    intro e; constructor
    · intro r i; simp only [dir, frame, r]; cases e i <;> rfl
    · intro r; funext i; have := r i; simp only [dir, frame] at this; rw [← this]; cases w 0 i <;> rfl
  have h1 : ∀ n, w (n+1) = w n ↔ ∀ i, dir w i (n+1) ≠ dir w i n := by
    intro n; constructor
    · intro r i; simp only [dir, frame, r]; cases w n i <;> cases frame n <;> decide
    · intro r; funext i; have := r i; simp only [dir, frame] at this
      revert this; cases w (n+1) i <;> cases w n i <;> cases frame n <;> decide
  simp only [legal, lawful, ne_eq, h0, h1]

/-! ## the very centre is empty, in every number of dimensions -/
/-- One road to the very centre: + - - - ... in every direction (it breaks the rule, but it shows where the centre is). -/
def centre (d) : Road d := mk fun _ n => decide (n = 0)
theorem centre_pos {d} (i : Fin d) (n) : pos (centre d) i (n+1) = 1 := by
  rw [pos_dir, centre, dir_mk]
  induction n with
  | zero => rfl
  | succ n ih => rw [U, ih]; rfl
theorem centre_is_empty {d} (p : Road d) (h) : legal h p → ¬ meet (centre d) p := by
  intro L M
  refine ((legal_dir h p).1 L).2 0 fun i => ?_
  have S := (meet_dir _ _).1 M i; rw [centre, dir_mk] at S
  obtain e | ⟨j, P, Q, R⟩ := two_spellings S
  · rw [← e]; decide
  · have j0 : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h; exact h
      have := (R (j+1) (by omega)).1; have q : (decide (j = 0)) = false := by simp; omega
      simp only [q] at Q; simp at this; rw [← this] at Q; exact absurd rfl Q
    subst j0
    have := (R 1 (by omega)).2; rw [this]; exact Q

/-! ## the finite heart -/
/-- One direction, seen at the two steps that matter. `d`: it has two spellings. x, y: does it take part in the first or second possible repeat,
    with the first (F) or second (T) spelling? -/
structure Kind where (d xF xT yF yT : Bool) deriving DecidableEq
def Kind.x (k : Kind) (b : Bool) := bif b then k.xT else k.xF
def Kind.y (k : Kind) (b : Bool) := bif b then k.yT else k.yF
def Kind.valid (k : Kind) : Bool := bif k.d then (k.xF == k.xT) || (k.yF && k.yT) else (k.xF == k.xT) && (k.yF == k.yT)
def Kind.first (k : Kind) : Bool := k.d && k.yF && k.yT
abbrev Choice := Bool × Bool × Bool × Bool
def at' (s : Choice) (i : Fin 4) : Bool := match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2.1 | 3 => s.2.2.2
def bb : List Bool := [false, true]
def choices : List Choice := bb.flatMap fun a => bb.flatMap fun b => bb.flatMap fun c => bb.map fun d => (a, b, c, d)
theorem all_choices : ∀ s : Choice, s ∈ choices := by intro ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem choices_nodup : choices.Nodup := by decide
def imp (a b : Bool) := !a || b
def good (k0 k1 k2 k3 : Kind) (s : Choice) : Bool :=
  (imp s.1 k0.d && imp s.2.1 k1.d && imp s.2.2.1 k2.d && imp s.2.2.2 k3.d) &&
  !(k0.x s.1 && k1.x s.2.1 && k2.x s.2.2.1 && k3.x s.2.2.2) && !(k0.y s.1 && k1.y s.2.1 && k2.y s.2.2.1 && k3.y s.2.2.2)
def spectrum : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16]
def kinds : List Kind := (bb.flatMap fun d => bb.flatMap fun a => bb.flatMap fun b => bb.flatMap fun c => bb.map fun e => Kind.mk d a b c e).filter Kind.valid
theorem mem_kinds : ∀ k : Kind, k.valid = true → k ∈ kinds := by
  intro ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
def row (k0 k1 : Kind) : Bool := kinds.all fun k2 => kinds.all fun k3 =>
  !(k0.first || k1.first || k2.first || k3.first) || spectrum.contains (choices.filter (good k0 k1 k2 k3)).length
def rows (k0 : Kind) : Bool := kinds.all fun k1 => row k0 k1
/-! The table is checked in 14 parts, one for each kind of first direction. -/
theorem table1 : rows ⟨false, false, false, false, false⟩ = true := by decide +kernel
theorem table2 : rows ⟨false, false, false, true, true⟩ = true := by decide +kernel
theorem table3 : rows ⟨false, true, true, false, false⟩ = true := by decide +kernel
theorem table4 : rows ⟨false, true, true, true, true⟩ = true := by decide +kernel
theorem table5 : rows ⟨true, false, false, false, false⟩ = true := by decide +kernel
theorem table6 : rows ⟨true, false, false, false, true⟩ = true := by decide +kernel
theorem table7 : rows ⟨true, false, false, true, false⟩ = true := by decide +kernel
theorem table8 : rows ⟨true, false, false, true, true⟩ = true := by decide +kernel
theorem table9 : rows ⟨true, false, true, true, true⟩ = true := by decide +kernel
theorem table10 : rows ⟨true, true, false, true, true⟩ = true := by decide +kernel
theorem table11 : rows ⟨true, true, true, false, false⟩ = true := by decide +kernel
theorem table12 : rows ⟨true, true, true, false, true⟩ = true := by decide +kernel
theorem table13 : rows ⟨true, true, true, true, false⟩ = true := by decide +kernel
theorem table14 : rows ⟨true, true, true, true, true⟩ = true := by decide +kernel
theorem kinds_eq : kinds = [⟨false, false, false, false, false⟩, ⟨false, false, false, true, true⟩, ⟨false, true, true, false, false⟩, ⟨false, true, true, true, true⟩, ⟨true, false, false, false, false⟩, ⟨true, false, false, false, true⟩, ⟨true, false, false, true, false⟩, ⟨true, false, false, true, true⟩, ⟨true, false, true, true, true⟩, ⟨true, true, false, true, true⟩, ⟨true, true, true, false, false⟩, ⟨true, true, true, false, true⟩, ⟨true, true, true, true, false⟩, ⟨true, true, true, true, true⟩] := by decide
theorem table_true : ∀ k0, k0 ∈ kinds → rows k0 = true := by
  rw [kinds_eq]; intro k0 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table1
  · exact table2
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
  · exact table9
  · exact table10
  · exact table11
  · exact table12
  · exact table13
  · exact table14
theorem heart (k0 k1 k2 k3 : Kind) (h0 : k0.valid = true) (h1 : k1.valid = true) (h2 : k2.valid = true) (h3 : k3.valid = true)
    (f : (k0.first || k1.first || k2.first || k3.first) = true) : (choices.filter (good k0 k1 k2 k3)).length ∈ spectrum := by
  have T := table_true k0 (mem_kinds _ h0)
  simp only [rows, row, List.all_eq_true] at T
  have := T k1 (mem_kinds _ h1) k2 (mem_kinds _ h2) k3 (mem_kinds _ h3)
  rw [f] at this; simpa using this

/-! ## from endless roads to the finite heart -/
/-- What is known about one direction: one spelling only (d = false), or two spellings a, b that part at step j. -/
def Info (a b : Signs) (d : Bool) (j : Nat) : Prop := (d = false ∧ b = a ∧ ∀ c, same a c → c = a) ∨ (d = true ∧ shape a b j)
theorem info (a : Signs) : ∃ b d j, Info a b d j := by
  by_cases e : ∃ b j, shape a b j
  · obtain ⟨b, j, s⟩ := e; exact ⟨b, true, j, .inr ⟨rfl, s⟩⟩
  · refine ⟨a, false, 0, .inl ⟨rfl, rfl, fun c s => ?_⟩⟩
    obtain f | ⟨j, s⟩ := two_spellings s
    · exact f.symm
    · exact absurd ⟨c, j, s⟩ e
/-- the spelling chosen in one direction -/
def cs (a b : Signs) (s : Bool) : Signs := bif s then b else a

def xval {d} (h : Option (Door d)) (A : Nat) (i : Fin d) (c : Signs) : Bool :=
  match A with
  | 0 => match h with | none => false | some e => c 0 == e i
  | m+1 => c (m+1) != c m
def yval (A : Nat) (c : Signs) : Bool := c (A+1) != c A
def kindOf {d} (h : Option (Door d)) (A : Nat) (i : Fin d) (a b : Signs) (t : Bool) : Kind :=
  ⟨t, xval h A i a, xval h A i b, yval A a, yval A b⟩
theorem kind_x {d} (h : Option (Door d)) (A i a b t s) : (kindOf h A i a b t).x s = xval h A i (cs a b s) := by cases s <;> rfl
theorem kind_y {d} (h : Option (Door d)) (A i a b t s) : (kindOf h A i a b t).y s = yval A (cs a b s) := by cases s <;> rfl

theorem kind_d {d} (h : Option (Door d)) (A i a b t) : (kindOf h A i a b t).d = t := rfl

theorem flips_at {a b j} (S : shape a b j) : yval j a = true ∧ yval j b = true := by
  obtain ⟨_, Q, R⟩ := S; have := R (j+1) (by omega)
  simp only [yval, this.1, this.2]; revert Q; cases a j <;> cases b j <;> decide
theorem kind_valid {d} (h : Option (Door d)) {A i a b t j} (I : Info a b t j) (l : t = true → A ≤ j) : (kindOf h A i a b t).valid = true := by
  rcases I with ⟨rfl, rfl, _⟩ | ⟨rfl, S⟩
  · simp [Kind.valid, kindOf]
  · have l := l rfl
    rcases Nat.lt_or_eq_of_le l with l | rfl
    · have e : xval h A i a = xval h A i b := by
        cases A with
        | zero => simp only [xval]; rw [S.1 0 l]
        | succ m => simp only [xval]; rw [S.1 (m+1) l, S.1 m (by omega)]
      simp [Kind.valid, kindOf, e]
    · simp [Kind.valid, kindOf, flips_at S]

theorem cs_early {a b t j s A k} (I : Info a b t j) (l : t = true → A ≤ j) (q : s = true → t = true) (hk : k < A) : cs a b s k = a k := by
  cases s with
  | false => rfl
  | true =>
    obtain ⟨u, _⟩ | ⟨_, S⟩ := I
    · rw [q rfl] at u; cases u
    · exact (S.1 k (by have := l (q rfl); omega)).symm
theorem cs_late {a b j s n} (S : shape a b j) (l : j < n) : cs a b s (n+1) = cs a b s n := by
  have h1 := S.2.2 n l; have h2 := S.2.2 (n+1) (by omega)
  cases s
  · exact h2.1.trans h1.1.symm
  · exact h2.2.trans h1.2.symm

/-- Everything known about a place with at least one two-spelling direction, the earliest parting at step A. -/
structure Setup (a b : Fin 4 → Signs) (t : Fin 4 → Bool) (j : Fin 4 → Nat) (A : Nat) : Prop where
  I : ∀ i, Info (a i) (b i) (t i) (j i)
  l : ∀ i, t i = true → A ≤ j i
  z : ∃ i, t i = true ∧ j i = A
abbrev pickS (a b : Fin 4 → Signs) (s : Choice) : Fin 4 → Signs := fun i => cs (a i) (b i) (at' s i)
def canon (t : Fin 4 → Bool) (s : Choice) : Prop := ∀ i, at' s i = true → t i = true
/-- the part of the rule that no choice of spelling can change -/
def before (h : Option (Door 4)) (a : Fin 4 → Signs) (A : Nat) : Prop :=
  (0 < A → ∀ e, h = some e → ¬ ∀ i, a i 0 = e i) ∧ ∀ n, n + 1 < A → ¬ ∀ i, a i (n+1) ≠ a i n

theorem all4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · intro ⟨h0, h1, h2, h3⟩ i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3

theorem lawful_iff {a b t j A} (S : Setup a b t j A) (h : Option (Door 4)) {s} (q : canon t s) :
    lawful h (pickS a b s) ↔ before h a A ∧ ¬ (∀ i, xval h A i (pickS a b s i) = true) ∧ ¬ (∀ i, yval A (pickS a b s i) = true) := by
  have E : ∀ i k, k < A → pickS a b s i k = a i k := fun i k hk => cs_early (S.I i) (S.l i) (q i) hk
  have Y : (∀ i, yval A (pickS a b s i) = true) ↔ ∀ i, pickS a b s i (A+1) ≠ pickS a b s i A := by simp only [yval, bne_iff_ne]
  constructor
  · intro ⟨H, L⟩
    refine ⟨⟨fun hA e he c => H e he fun i => (E i 0 hA).trans (c i), fun n hn c => L n fun i => ?_⟩, ?_, fun c => L A (Y.1 c)⟩
    · rw [E i _ hn, E i n (by omega)]; exact c i
    · intro c
      cases A with
      | zero =>
        cases h with
        | none => exact absurd (c 0) (by simp [xval])
        | some e => exact H e rfl fun i => by have := c i; simpa [xval] using this
      | succ m => exact L m fun i => by have := c i; simpa [xval] using this
  · intro ⟨⟨H, L⟩, X, Z⟩
    refine ⟨fun e he c => ?_, fun n c => ?_⟩
    · cases A with
      | zero => subst he; exact X fun i => by simpa [xval] using c i
      | succ m => exact H (by omega) e he fun i => (E i 0 (by omega)).symm.trans (c i)
    · rcases Nat.lt_trichotomy n A with l | rfl | l
      · by_cases l' : n + 1 < A
        · exact L n l' fun i => by rw [← E i _ l', ← E i n l]; exact c i
        · obtain rfl : A = n + 1 := by omega
          exact X fun i => by simpa [xval] using c i
      · exact Z (Y.2 c)
      · obtain ⟨i, ti, ji⟩ := S.z
        obtain ⟨u, _⟩ | ⟨_, sh⟩ := S.I i
        · rw [ti] at u; cases u
        · exact c i (cs_late sh (by omega))

theorem good_iff {a b : Fin 4 → Signs} {t A} (h : Option (Door 4)) (s : Choice) :
    let K := fun i => kindOf h A i (a i) (b i) (t i)
    good (K 0) (K 1) (K 2) (K 3) s = true ↔
      canon t s ∧ ¬ (∀ i, xval h A i (pickS a b s i) = true) ∧ ¬ (∀ i, yval A (pickS a b s i) = true) := by
  intro K
  have im : ∀ p q, imp p q = true ↔ (p = true → q = true) := by decide
  have nt : ∀ p : Bool, (!p) = true ↔ ¬ p = true := by decide
  simp only [good, Bool.and_eq_true, im, nt, canon, all4, K, kind_x, kind_y, kind_d, pickS, at', and_assoc]

theorem exactly_iff {a b t j A} (S : Setup a b t j A) (h : Option (Door 4)) (B : before h a A) :
    let K := fun i => kindOf h A i (a i) (b i) (t i)
    exactly h (mk a) (choices.filter (good (K 0) (K 1) (K 2) (K 3))).length := by
  intro K
  refine ⟨(choices.filter (good (K 0) (K 1) (K 2) (K 3))).map fun s => mk (pickS a b s), ?_, ?_, by simp⟩
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ choices_nodup)
    intro s s' m m' ne e
    have c := ((good_iff h s).1 (List.mem_filter.1 m).2).1
    have c' := ((good_iff h s').1 (List.mem_filter.1 m').2).1
    have D : ∀ i, at' s i = at' s' i := by
      intro i
      have r : pickS a b s i = pickS a b s' i := by rw [← dir_mk (pickS a b s) i, e, dir_mk]
      have w : t i = true → a i ≠ b i := by
        intro ti q
        obtain ⟨u, _⟩ | ⟨_, sh⟩ := S.I i
        · rw [ti] at u; cases u
        · exact sh.2.1 (by rw [q])
      have ci := c i; have ci' := c' i; revert r ci ci'; simp only [pickS]
      cases at' s i <;> cases at' s' i <;> intro r ci ci'
      · rfl
      · exact absurd r (w (ci' rfl))
      · exact absurd r.symm (w (ci rfl))
      · rfl
    apply ne; have := all4.1 D; obtain ⟨s0, s1, s2, s3⟩ := s; obtain ⟨u0, u1, u2, u3⟩ := s'
    simp only [at'] at this; obtain ⟨rfl, rfl, rfl, rfl⟩ := this; rfl
  · intro p
    rw [List.mem_map, legal_dir, meet_dir]
    constructor
    · rintro ⟨s, m, rfl⟩
      obtain ⟨c, x, y⟩ := (good_iff h s).1 (List.mem_filter.1 m).2
      have e : dir (mk (pickS a b s)) = pickS a b s := funext (dir_mk _)
      rw [e]; refine ⟨(lawful_iff S h c).2 ⟨B, x, y⟩, fun i => ?_⟩
      rw [dir_mk]; have ci := c i; revert ci; simp only [pickS]
      cases at' s i <;> intro ci
      · exact same_refl _
      · obtain ⟨u, _⟩ | ⟨_, sh⟩ := S.I i
        · rw [ci rfl] at u; cases u
        · exact shape_same sh
    · intro ⟨L, M⟩
      have ch : ∀ i, ∃ v, (v = true → t i = true) ∧ cs (a i) (b i) v = dir p i := by
        intro i; have Mi := M i; rw [dir_mk] at Mi
        by_cases e : a i = dir p i
        · exact ⟨false, (fun h => nomatch h), e⟩
        · obtain ⟨_, _, u⟩ | ⟨ti, sh⟩ := S.I i
          · exact absurd (u _ Mi).symm e
          · exact ⟨true, fun _ => ti, no_third (shape_same sh) Mi (fun q => sh.2.1 (congrFun q _)) e⟩
      obtain ⟨v, V⟩ := Classical.axiomOfChoice ch
      have av : ∀ i, at' (v 0, v 1, v 2, v 3) i = v i := all4.2 ⟨rfl, rfl, rfl, rfl⟩
      have e : pickS a b (v 0, v 1, v 2, v 3) = dir p := funext fun i => by simp only [pickS, av]; exact (V i).2
      have c : canon t (v 0, v 1, v 2, v 3) := fun i q => (V i).1 (by rw [← av i]; exact q)
      have g := (lawful_iff S h c).1 (by rw [e]; exact L)
      exact ⟨_, List.mem_filter.2 ⟨all_choices _, (good_iff h _).2 ⟨c, g.2⟩⟩, by rw [e, mk_dir]⟩

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m, l, q⟩ := e; exact ih m l q
    · exact ⟨n, hn, fun m q => Nat.le_of_not_lt fun l => e ⟨m, l, q⟩⟩

/-- MAIN THEOREM. Whatever the place, and whether or not one door is closed at home, the number of lawful endless roads that reach it
    is 0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14 or 16. -/
theorem sixteen_doors (h : Option (Door 4)) (w : Road 4) : ∃ k, k ∈ spectrum ∧ exactly h w k := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice fun i => info (dir w i)
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice hb
  obtain ⟨j, I⟩ := Classical.axiomOfChoice ht
  have ew := mk_dir w
  by_cases D : ∃ i, t i = true
  · have ⟨A, ⟨i0, ti, ji⟩, mn⟩ := least (P := fun n => ∃ i, t i = true ∧ j i = n) (D.elim fun i q => ⟨j i, i, q, rfl⟩)
    have S : Setup (dir w) b t j A := ⟨I, fun i q => mn _ ⟨i, q, rfl⟩, i0, ti, ji⟩
    by_cases B : before h (dir w) A
    · have X := exactly_iff S h B; rw [ew] at X
      refine ⟨_, ?_, X⟩
      have V := fun i => kind_valid h (i := i) (I i) (S.l i)
      refine heart _ _ _ _ (V 0) (V 1) (V 2) (V 3) ?_
      have F : (kindOf h A i0 (dir w i0) (b i0) (t i0)).first = true := by
        obtain ⟨u, _⟩ | ⟨_, sh⟩ := I i0
        · rw [ti] at u; cases u
        · rw [ji] at sh; simp [Kind.first, kindOf, ti, flips_at sh]
      revert F; match i0 with | 0 | 1 | 2 | 3 => intro F; simp [F]
    · refine ⟨0, by decide, [], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨L, M⟩ => (B ?_).elim⟩, rfl⟩
      -- every road to this place shares the early part, which already breaks the rule
      have M := (meet_dir w p).1 M; have L := (legal_dir h p).1 L
      have E : ∀ i k, k < A → dir p i k = dir w i k := by
        intro i k hk
        obtain ⟨_, _, u⟩ | ⟨q, sh⟩ := I i
        · rw [u _ (M i)]
        · by_cases e : dir w i = dir p i
          · rw [e]
          · rw [← no_third (shape_same sh) (M i) (fun q => sh.2.1 (by rw [q])) e]; exact (sh.1 k (by have := S.l i q; omega)).symm
      exact ⟨fun hA e he c => L.1 e he fun i => (E i 0 hA).trans (c i), fun n hn c => L.2 n fun i => by rw [E i _ hn, E i n (by omega)]; exact c i⟩
  · have O : ∀ p, meet w p → p = w := by
      intro p M; have M := (meet_dir w p).1 M
      have : dir p = dir w := funext fun i => by
        obtain ⟨_, _, u⟩ | ⟨q, _⟩ := I i
        · exact u _ (M i)
        · exact absurd ⟨i, q⟩ D
      rw [← mk_dir p, this, ew]
    by_cases L : legal h w
    · refine ⟨1, by decide, [w], by simp, fun p => ?_, rfl⟩
      rw [List.mem_singleton]
      exact ⟨fun e => by rw [e]; exact ⟨L, (meet_dir w w).2 fun i => same_refl _⟩, fun ⟨_, M⟩ => O p M⟩
    · exact ⟨0, by decide, [], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨l, M⟩ => (L (O p M ▸ l)).elim⟩, rfl⟩

/-- The number is well defined: a place cannot have two different counts. -/
theorem exactly_unique {d} {h : Option (Door d)} {w k k'} (E : exactly h w k) (E' : exactly h w k') : k = k' := by
  obtain ⟨L, N, C, rfl⟩ := E; obtain ⟨L', N', C', rfl⟩ := E'
  have sub : ∀ {l l' : List (Road d)}, l.Nodup → (∀ p, p ∈ l → p ∈ l') → l.length ≤ l'.length := by
    intro l; induction l with
    | nil => intro l' _ _; exact Nat.zero_le _
    | cons x l ih =>
      intro l' n s
      obtain ⟨u, v, rfl⟩ := List.append_of_mem (s x (by simp))
      have := ih (l' := u ++ v) (List.nodup_cons.1 n).2 fun p m => by
        have q := s p (by simp [m]); have ne : p ≠ x := fun e => (List.nodup_cons.1 n).1 (e ▸ m)
        simp only [List.mem_append, List.mem_cons, ne, false_or] at q ⊢; exact q
      simp only [List.length_append, List.length_cons] at *; omega
  exact Nat.le_antisymm (sub N fun p m => (C' p).2 ((C p).1 m)) (sub N' fun p m => (C p).2 ((C' p).1 m))

/-- Never 5, 10, 11, 13 or 15. -/
theorem impossible (h : Option (Door 4)) (w : Road 4) {k} (E : exactly h w k) : k ≠ 5 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 13 ∧ k ≠ 15 ∧ k ≤ 16 := by
  obtain ⟨k', m, E'⟩ := sixteen_doors h w; obtain rfl := exactly_unique E E'
  revert m; simp only [spectrum, List.mem_cons, List.not_mem_nil, or_false]; omega

/-! ## every number in the list really occurs -/
theorem single_one : Info (fun _ => true) (fun _ => true) false 0 := by
  refine .inl ⟨rfl, rfl, fun c s => ?_⟩
  obtain f | ⟨j, _, Q, R⟩ := two_spellings s
  · exact f.symm
  · exact absurd (R (j+1) (by omega)).1 Q
def alt (n : Nat) : Bool := n % 2 == 0
theorem single_third : Info alt alt false 0 := by
  refine .inl ⟨rfl, rfl, fun c s => ?_⟩
  obtain f | ⟨j, _, _, R⟩ := two_spellings s
  · exact f.symm
  · have h := (R (j+1) (by omega)).1.trans (R (j+2) (by omega)).1.symm
    simp only [alt] at h; exfalso
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · rw [show (j+1) % 2 = 1 by omega, show (j+2) % 2 = 0 by omega] at h; exact absurd h (by decide)
    · rw [show (j+1) % 2 = 0 by omega, show (j+2) % 2 = 1 by omega] at h; exact absurd h (by decide)
/-- the two spellings l + - - - ... and l - + + + ... -/
def up (l : List Bool) (n : Nat) : Bool := if n < l.length then l.getD n true else decide (n = l.length)
def dn (l : List Bool) (n : Nat) : Bool := if n < l.length then l.getD n true else !decide (n = l.length)
theorem two (l : List Bool) : Info (up l) (dn l) true l.length := by
  refine .inr ⟨rfl, fun k h => by simp [up, dn, h], by simp [up, dn], fun k h => ?_⟩
  have a : ¬ k < l.length := by omega
  have b : ¬ k = l.length := by omega
  simp [up, dn, a, b]

/-- a coordinate of a place: 1 = +++..., 1/3 = +-+-..., or a number with two spellings -/
inductive Coord | one | third | two (l : List Bool)
def Coord.a : Coord → Signs | one => fun _ => true | third => alt | two l => up l
def Coord.b : Coord → Signs | one => fun _ => true | third => alt | two l => dn l
def Coord.t : Coord → Bool | two _ => true | _ => false
def Coord.j : Coord → Nat | two l => l.length | _ => 0
theorem Coord.info : ∀ c : Coord, Info c.a c.b c.t c.j | one => single_one | third => single_third | .two l => Cube.two l
def zero : Coord := .two []                       -- 0   = +---... = -+++...
def half : Coord := .two [true]                   -- 1/2 = ++---.. = +-+++..
def quarter : Coord := .two [true, false]         -- 1/4 = +-+--.. = +--++..
def threeQuarters : Coord := .two [true, true]    -- 3/4 = +++--.. = ++-++..
def place (c : Fin 4 → Coord) : Road 4 := mk fun i => (c i).a
def four (p q r s : Coord) : Fin 4 → Coord := fun i => match i with | 0 => p | 1 => q | 2 => r | 3 => s
def countAt (c : Fin 4 → Coord) (A : Nat) : Nat :=
  let K := fun i => kindOf (none : Option (Door 4)) A i (c i).a (c i).b (c i).t
  (choices.filter (good (K 0) (K 1) (K 2) (K 3))).length
theorem occurs (c : Fin 4 → Coord) (A k : Nat) (hA : A ≤ 1) (l : ∀ i, (c i).t = true → A ≤ (c i).j) (z : ∃ i, (c i).t = true ∧ (c i).j = A)
    (e : countAt c A = k) : exactly none (place c) k := by
  rw [← e]
  exact exactly_iff ⟨fun i => (c i).info, l, z⟩ none ⟨(fun _ _ h => nomatch h), fun n h => by omega⟩

theorem one_road       : exactly none (place (four half .third .third quarter)) 1 := occurs _ 1 _ (by decide) (by decide) (by decide) (by decide)
theorem two_roads      : exactly none (place (four zero .one .one .one)) 2 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem three_roads    : exactly none (place (four quarter half half .third)) 3 := occurs _ 1 _ (by decide) (by decide) (by decide) (by decide)
theorem four_roads     : exactly none (place (four zero zero .one .one)) 4 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem six_roads      : exactly none (place (four zero half half .third)) 6 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem seven_roads    : exactly none (place (four quarter half half half)) 7 := occurs _ 1 _ (by decide) (by decide) (by decide) (by decide)
theorem eight_roads    : exactly none (place (four zero zero zero .one)) 8 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem nine_roads     : exactly none (place (four quarter quarter half half)) 9 := occurs _ 1 _ (by decide) (by decide) (by decide) (by decide)
theorem twelve_roads   : exactly none (place (four zero zero half half)) 12 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem fourteen_roads : exactly none (place (four zero half half half)) 14 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem sixteen_roads  : exactly none (place (four zero zero zero threeQuarters)) 16 := occurs _ 0 _ (by decide) (by decide) (by decide) (by decide)
theorem centre_zero (h : Option (Door 4)) : exactly h (centre 4) 0 :=
  ⟨[], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨L, M⟩ => (centre_is_empty p h L M).elim⟩, rfl⟩

/-- THE WHOLE ANSWER, all doors open at home: k roads can meet exactly when k is in the list. -/
theorem complete_answer (k : Nat) : (∃ w : Road 4, exactly none w k) ↔ k ∈ spectrum := by
  constructor
  · intro ⟨w, E⟩; obtain ⟨k', m, E'⟩ := sixteen_doors none w; exact exactly_unique E E' ▸ m
  · intro m
    simp only [spectrum, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, centre_zero none⟩
    · exact ⟨_, one_road⟩
    · exact ⟨_, two_roads⟩
    · exact ⟨_, three_roads⟩
    · exact ⟨_, four_roads⟩
    · exact ⟨_, six_roads⟩
    · exact ⟨_, seven_roads⟩
    · exact ⟨_, eight_roads⟩
    · exact ⟨_, nine_roads⟩
    · exact ⟨_, twelve_roads⟩
    · exact ⟨_, fourteen_roads⟩
    · exact ⟨_, sixteen_roads⟩
end Cube
