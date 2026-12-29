/- Infinite roads that meet: four letters, folded / open / fixed frame.
   Claude, 27 December 2026. Lean 4 only, no Mathlib. Whole numbers; the real-number statements are in RoadsReal.v (Rocq). -/
namespace Garden

inductive Letter | A | B | C | D deriving DecidableEq   -- aleph, bet, gimel, dalet
inductive Mode | fold | opn | fixed deriving DecidableEq
open Letter Mode

/-- a sign: true is +1, false is -1 -/
def sg (b : Bool) : Int := if b then 1 else -1
def vx : Letter → Int | A => 0 | B => -1 | C => 0 | D => 1
def vy : Letter → Int | A => 1 | B => 0 | C => -1 | D => 0
/-- the frame: the signs (sx, sy) -/
abbrev Frame := Bool × Bool
def turn : Mode → Letter → Frame → Frame
  | fixed, _, s => s
  | opn, _, s => (!s.1, !s.2)
  | fold, A, s => (!s.1, s.2) | fold, C, s => (!s.1, s.2)
  | fold, B, s => (s.1, !s.2) | fold, D, s => (s.1, !s.2)
abbrev Road := Nat → Letter
def fr (m : Mode) (w : Road) : Nat → Frame | 0 => (true, true) | n+1 => turn m (w n) (fr m w n)
def X (m : Mode) (w : Road) : Nat → Int | 0 => 0 | n+1 => 2 * X m w n + sg (fr m w n).1 * vx (w n)
def Y (m : Mode) (w : Road) : Nat → Int | 0 => 0 | n+1 => 2 * Y m w n + sg (fr m w n).2 * vy (w n)
def legal (w : Road) : Prop := w 0 ≠ D ∧ ∀ n, w (n+1) ≠ w n
/-- two endless roads arrive at the same place -/
def meet (m : Mode) (p q : Road) : Prop := ∀ n, (X m p n - X m q n).natAbs + (Y m p n - Y m q n).natAbs ≤ 2

/-! signs of u = x + y and v = x - y -/
abbrev Signs := Nat → Bool
def U (a : Signs) : Nat → Int | 0 => 0 | n+1 => 2 * U a n + sg (a n)
def same (a b : Signs) : Prop := ∀ n, -2 ≤ U a n - U b n ∧ U a n - U b n ≤ 2
def shape (a b : Signs) (j : Nat) : Prop := (∀ k, k < j → a k = b k) ∧ a j ≠ b j ∧ ∀ k, j < k → a k = b j ∧ b k = a j

theorem same_refl (a : Signs) : same a a := fun n => by omega
theorem same_symm {a b} (h : same a b) : same b a := fun n => by have := h n; omega
theorem U_agree {a b : Signs} {n} (h : ∀ k, k < n → a k = b k) : U a n = U b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [U]; rw [ih (fun k l => h k (by omega)), h n (by omega)]

theorem first_diff {a b : Signs} (h : a ≠ b) : ∃ j, (∀ k, k < j → a k = b k) ∧ a j ≠ b j := by
  have ⟨n, hn⟩ : ∃ n, a n ≠ b n := Classical.byContradiction fun H => h (funext fun n => Classical.byContradiction fun e => H ⟨n, e⟩)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ k, k < n ∧ a k ≠ b k
    · obtain ⟨k, l, q⟩ := e; exact ih k l q
    · exact ⟨n, fun k l => Classical.byContradiction fun q => e ⟨k, l, q⟩, hn⟩

theorem stuck {a b} (h : same a b) {j} (e : U a j = U b j) (d : a j ≠ b j) (i : Nat) :
    U a (j+1+i) - U b (j+1+i) = 2 * sg (a j) ∧ a (j+1+i) = b j ∧ b (j+1+i) = a j := by
  have key : ∀ k, U a k - U b k = 2 * sg (a j) → U a (k+1) - U b (k+1) = 2 * sg (a j) ∧ a k = b j ∧ b k = a j := by
    intro k hk
    have := h (k+1)
    simp only [U] at this ⊢
    cases h1 : a j <;> cases h2 : b j <;> cases h3 : a k <;> cases h4 : b k <;> simp_all [sg] <;> omega
  have z : U a (j+1) - U b (j+1) = 2 * sg (a j) := by
    simp only [U]; cases h1 : a j <;> cases h2 : b j <;> simp_all [sg] <;> omega
  induction i with
  | zero => exact ⟨z, (key _ z).2⟩
  | succ i ih => exact ⟨(key _ ih.1).1, (key _ (key _ ih.1).1).2⟩

/-- A number has at most two spellings: + - - - ... = - + + + ... -/
theorem two_spellings {a b} (h : same a b) : a = b ∨ ∃ j, shape a b j := by
  by_cases e : a = b
  · exact .inl e
  · obtain ⟨j, p, q⟩ := first_diff e
    refine .inr ⟨j, p, q, fun k l => ?_⟩
    have := (stuck h (U_agree p) q (k - (j+1))).2
    rwa [show j + 1 + (k - (j+1)) = k by omega] at this

theorem shape_same {a b j} (h : shape a b j) : same a b := by
  obtain ⟨p, q, r⟩ := h
  have K : ∀ i, U a (j+1+i) - U b (j+1+i) = 2 * sg (a j) := by
    intro i
    induction i with
    | zero => simp only [U]; rw [U_agree p]; cases h1 : a j <;> cases h2 : b j <;> simp_all [sg] <;> omega
    | succ i ih =>
      rw [show j+1+(i+1) = (j+1+i)+1 by omega]; simp only [U]; rw [(r (j+1+i) (by omega)).1, (r (j+1+i) (by omega)).2]
      cases h1 : a j <;> cases h2 : b j <;> simp_all [sg] <;> omega
  intro n
  by_cases l : n ≤ j
  · rw [U_agree (fun k lk => p k (by omega))]; omega
  · have := K (n - (j+1)); rw [show j+1+(n-(j+1)) = n by omega] at this; rw [this]; cases a j <;> simp [sg]

theorem no_third {a b c} (h1 : same a b) (h2 : same a c) (n1 : a ≠ b) (n2 : a ≠ c) : b = c := by
  obtain e | ⟨j, p, q, r⟩ := two_spellings h1
  · exact absurd e n1
  obtain e | ⟨k, p', q', r'⟩ := two_spellings h2
  · exact absurd e n2
  have jk : j = k := by
    rcases Nat.lt_trichotomy j k with l | e | l
    · exfalso; have := r k l; have := r' (k+1) (by omega); have := r (k+1) (by omega); simp_all
    · exact e
    · exfalso; have := r' j l; have := r (j+1) (by omega); have := r' (j+1) (by omega); simp_all
  subst jk
  funext n
  rcases Nat.lt_trichotomy n j with l | e | l
  · rw [← p n l, ← p' n l]
  · subst e; cases h1 : a n <;> cases h2 : b n <;> cases h3 : c n <;> simp_all
  · rw [(r n l).2, (r' n l).2]

theorem same_trans {a b c} (h1 : same a b) (h2 : same a c) : same b c := by
  by_cases e : a = b
  · exact e ▸ h2
  by_cases f : a = c
  · exact f ▸ same_symm h1
  · exact no_third h1 h2 e f ▸ same_refl b

/-! letters and directions, one to one in every frame -/
def da (s : Frame) (l : Letter) : Bool := decide (0 < sg s.1 * vx l + sg s.2 * vy l)
def db (s : Frame) (l : Letter) : Bool := decide (0 < sg s.1 * vx l - sg s.2 * vy l)
def sa (m : Mode) (w : Road) : Signs := fun n => da (fr m w n) (w n)
def sb (m : Mode) (w : Road) : Signs := fun n => db (fr m w n) (w n)

theorem sg_dir (s : Frame) (l : Letter) : sg (da s l) = sg s.1 * vx l + sg s.2 * vy l ∧ sg (db s l) = sg s.1 * vx l - sg s.2 * vy l := by
  obtain ⟨x, y⟩ := s; cases x <;> cases y <;> cases l <;> decide
theorem U_XY (m w n) : U (sa m w) n = X m w n + Y m w n ∧ U (sb m w) n = X m w n - Y m w n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have := sg_dir (fr m w n) (w n)
    simp only [U, X, Y, sa, sb] at *; omega
theorem meet_signs {m p q} : meet m p q ↔ same (sa m p) (sa m q) ∧ same (sb m p) (sb m q) := by
  constructor
  · intro h; constructor <;> intro n <;> have := h n <;> have := U_XY m p n <;> have := U_XY m q n <;> omega
  · intro ⟨h, k⟩ n; have := h n; have := k n; have := U_XY m p n; have := U_XY m q n; omega

def ok : Mode → Bool → Bool → Bool → Bool → Prop
  | opn, a, b, a', b' => ¬(a' ≠ a ∧ b' ≠ b)
  | _, a, b, a', b' => ¬(a' = a ∧ b' = b)
instance (m a b a' b') : Decidable (ok m a b a' b') := by cases m <;> unfold ok <;> infer_instance
def lawful (m : Mode) (a b : Signs) : Prop := ¬(a 0 = true ∧ b 0 = true) ∧ ∀ n, ok m (a n) (b n) (a (n+1)) (b (n+1))

theorem door (m : Mode) (s : Frame) (k l : Letter) : l ≠ k ↔ ok m (da s k) (db s k) (da (turn m k s) l) (db (turn m k s) l) := by
  obtain ⟨x, y⟩ := s; cases m <;> cases x <;> cases y <;> cases k <;> cases l <;> decide
/-- The closed door, seen as a direction. -/
theorem closed_door_is_a_direction (m w) : legal w ↔ lawful m (sa m w) (sb m w) := by
  have h0 : ∀ l, l ≠ D ↔ ¬(da (true, true) l = true ∧ db (true, true) l = true) := by intro l; cases l <;> decide
  constructor
  · intro ⟨h, k⟩; exact ⟨(h0 _).1 h, fun n => (door m (fr m w n) (w n) (w (n+1))).1 (k n)⟩
  · intro ⟨h, k⟩; exact ⟨(h0 _).2 h, fun n => (door m (fr m w n) (w n) (w (n+1))).2 (k n)⟩

theorem dir_inj {s k l} (h : da s k = da s l) (h' : db s k = db s l) : k = l := by
  revert h h'; obtain ⟨x, y⟩ := s; cases x <;> cases y <;> cases k <;> cases l <;> decide
theorem signs_agree {m p q n} (h : ∀ k, k < n → sa m p k = sa m q k ∧ sb m p k = sb m q k) : ∀ k, k < n → p k = q k := by
  have Q : ∀ k, k ≤ n → fr m p k = fr m q k ∧ (k < n → p k = q k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun l => dir_inj (h 0 l).1 (h 0 l).2⟩
    | succ k ih =>
      intro l; obtain ⟨i, j⟩ := ih (by omega)
      have e : fr m p (k+1) = fr m q (k+1) := by simp only [fr]; rw [i, j (by omega)]
      refine ⟨e, fun l' => ?_⟩
      have := h _ l'; simp only [sa, sb] at this; rw [← e] at this; exact dir_inj this.1 this.2
  exact fun k l => (Q k (by omega)).2 l
theorem signs_inj {m p q} (h : sa m p = sa m q) (h' : sb m p = sb m q) : p = q :=
  funext fun n => signs_agree (n := n+1) (fun k _ => ⟨congrFun h k, congrFun h' k⟩) n (by omega)
theorem differ_signs (m) {p q} (h : p ≠ q) : sa m p ≠ sa m q ∨ sb m p ≠ sb m q := by
  by_cases e : sa m p = sa m q
  · exact .inr fun f => h (signs_inj e f)
  · exact .inl e

/-- the letter that goes in a given direction -/
def pick (s : Frame) (a b : Bool) : Letter :=
  if da s A = a ∧ db s A = b then A else if da s B = a ∧ db s B = b then B else if da s C = a ∧ db s C = b then C else D
theorem pick_ok (s a b) : da s (pick s a b) = a ∧ db s (pick s a b) = b := by
  obtain ⟨x, y⟩ := s; cases x <;> cases y <;> cases a <;> cases b <;> decide
def st (m : Mode) (a b : Signs) : Nat → Frame | 0 => (true, true) | n+1 => turn m (pick (st m a b n) (a n) (b n)) (st m a b n)
def spell (m : Mode) (a b : Signs) : Road := fun n => pick (st m a b n) (a n) (b n)
theorem spell_fr (m a b n) : fr m (spell m a b) n = st m a b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fr, st]; rw [ih]; rfl
theorem spell_sa (m a b) : sa m (spell m a b) = a := funext fun n => by simp only [sa]; rw [spell_fr]; exact (pick_ok _ _ _).1
theorem spell_sb (m a b) : sb m (spell m a b) = b := funext fun n => by simp only [sb]; rw [spell_fr]; exact (pick_ok _ _ _).2
theorem spell_legal {m a b} (h : lawful m a b) : legal (spell m a b) := by
  rw [closed_door_is_a_direction m, spell_sa, spell_sb]; exact h
theorem spell_back (m w) : spell m (sa m w) (sb m w) = w := signs_inj (spell_sa _ _ _) (spell_sb _ _ _)
theorem meet_spell {m a b a' b'} (h : same a a') (k : same b b') : meet m (spell m a b) (spell m a' b') := by
  rw [meet_signs, spell_sa, spell_sb, spell_sa, spell_sb]; exact ⟨h, k⟩

/-! folded and fixed frame: at most two roads to one place -/
def settled (a : Signs) : Prop := ∃ N, ∀ n, N ≤ n → a (n+1) = a n
theorem settled_of {a b} (h : same a b) (d : a ≠ b) : settled a := by
  obtain e | ⟨j, _, _, r⟩ := two_spellings h
  · exact absurd e d
  · exact ⟨j+1, fun n l => by rw [(r (n+1) (by omega)).1, (r n (by omega)).1]⟩
theorem not_both {m a b} (M : m ≠ opn) (h : lawful m a b) (ha : settled a) (hb : settled b) : False := by
  obtain ⟨N, p⟩ := ha; obtain ⟨K, q⟩ := hb
  have := h.2 (N+K); have := p (N+K) (by omega); have := q (N+K) (by omega)
  cases m <;> simp_all [ok]

theorem folded_at_most_two {m p q r} (M : m ≠ opn) (Lp : legal p) (hq : meet m p q) (hr : meet m p r) (dq : p ≠ q) (dr : p ≠ r) : q = r := by
  have L := (closed_door_is_a_direction m p).1 Lp
  obtain ⟨aq, bq⟩ := meet_signs.1 hq; obtain ⟨ar, br⟩ := meet_signs.1 hr
  have V : ∀ {c d}, same (sa m p) c → same (sb m p) d → sa m p ≠ c → sb m p ≠ d → False :=
    fun h k h' k' => not_both M L (settled_of h h') (settled_of k k')
  by_cases e1 : sa m p = sa m q <;> by_cases e2 : sb m p = sb m q
  · exact absurd (signs_inj e1 e2) dq
  · by_cases f1 : sa m p = sa m r
    · by_cases f2 : sb m p = sb m r
      · exact absurd (signs_inj f1 f2) dr
      · exact signs_inj (e1.symm.trans f1) (no_third bq br e2 f2)
    · exact (V ar bq f1 e2).elim
  · by_cases f2 : sb m p = sb m r
    · by_cases f1 : sa m p = sa m r
      · exact absurd (signs_inj f1 f2) dr
      · exact signs_inj (no_third aq ar e1 f1) (e2.symm.trans f2)
    · exact (V aq br e1 f2).elim
  · exact (V aq bq e1 e2).elim

/-! open: at most four, and never exactly three -/
theorem pigeons : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool, (a1 = true ∧ b1 = true) ∨ (a2 = true ∧ b2 = true) ∨ (a3 = true ∧ b3 = true) ∨ (a4 = true ∧ b4 = true) ∨
    (a1 = a2 ∧ b1 = b2) ∨ (a1 = a3 ∧ b1 = b3) ∨ (a1 = a4 ∧ b1 = b4) ∨ (a2 = a3 ∧ b2 = b3) ∨ (a2 = a4 ∧ b2 = b4) ∨ (a3 = a4 ∧ b3 = b4) := by decide

open Classical in
theorem open_at_most_four {p q r s t} (hq : meet opn p q) (hr : meet opn p r) (hs : meet opn p s) (ht : meet opn p t) :
    p = q ∨ p = r ∨ p = s ∨ p = t ∨ q = r ∨ q = s ∨ q = t ∨ r = s ∨ r = t ∨ s = t := by
  obtain ⟨aq, bq⟩ := meet_signs.1 hq; obtain ⟨ar, br⟩ := meet_signs.1 hr
  obtain ⟨as, bs⟩ := meet_signs.1 hs; obtain ⟨at', bt⟩ := meet_signs.1 ht
  -- each road is told apart by two yes/no questions: same u-signs as p? same v-signs as p?
  have G : ∀ {w z : Road}, same (sa opn p) (sa opn w) → same (sa opn p) (sa opn z) → same (sb opn p) (sb opn w) → same (sb opn p) (sb opn z) →
      ((sa opn p = sa opn w) ↔ (sa opn p = sa opn z)) → ((sb opn p = sb opn w) ↔ (sb opn p = sb opn z)) → w = z := by
    intro w z h1 h2 k1 k2 i j
    apply signs_inj (m := opn)
    · by_cases e : sa opn p = sa opn w
      · exact e.symm.trans (i.1 e)
      · exact no_third h1 h2 e (fun f => e (i.2 f))
    · by_cases e : sb opn p = sb opn w
      · exact e.symm.trans (j.1 e)
      · exact no_third k1 k2 e (fun f => e (j.2 f))
  have p0 := same_refl (sa opn p); have p1 := same_refl (sb opn p)
  have T := pigeons (decide (sa opn p = sa opn q)) (decide (sb opn p = sb opn q)) (decide (sa opn p = sa opn r)) (decide (sb opn p = sb opn r))
    (decide (sa opn p = sa opn s)) (decide (sb opn p = sb opn s)) (decide (sa opn p = sa opn t)) (decide (sb opn p = sb opn t))
  simp only [decide_eq_true_iff, decide_eq_decide] at T
  have O : ∀ {c d : Signs}, c = d → ((c = c) ↔ (c = d)) := fun h => ⟨fun _ => h, fun _ => rfl⟩
  rcases T with h | h | h | h | h | h | h | h | h | h
  · exact .inl (G p0 aq p1 bq (O h.1) (O h.2))
  · exact .inr (.inl (G p0 ar p1 br (O h.1) (O h.2)))
  · exact .inr (.inr (.inl (G p0 as p1 bs (O h.1) (O h.2))))
  · exact .inr (.inr (.inr (.inl (G p0 at' p1 bt (O h.1) (O h.2)))))
  · exact .inr (.inr (.inr (.inr (.inl (G aq ar bq br h.1 h.2)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (G aq as bq bs h.1 h.2))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (G aq at' bq bt h.1 h.2)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (G ar as br bs h.1 h.2))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (G ar at' br bt h.1 h.2)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (G as at' bs bt h.1 h.2)))))))))

/-- If three of the four pairs of spellings are lawful, so is the fourth. -/
theorem fourth_pair {a a' b b' j k} (h : shape a a' j) (h' : shape b b' k) (l1 : lawful opn a b) (l2 : lawful opn a' b) (l3 : lawful opn a b') :
    lawful opn a' b' := by
  obtain ⟨p, q, r⟩ := h; obtain ⟨p', q', r'⟩ := h'
  have nj : j ≠ k := by
    intro e; subst e
    have := l1.2 j; have := r (j+1) (by omega); have := r' (j+1) (by omega)
    simp only [ok] at *; simp_all
    cases h1 : a j <;> cases h2 : a' j <;> cases h3 : b j <;> cases h4 : b' j <;> simp_all
  constructor
  · intro ⟨e, f⟩
    have : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h; exact h
      exact (l3.1 ⟨(p 0 h).trans e, f⟩).elim
    have : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h; exact h
      exact (l2.1 ⟨e, (p' 0 h).trans f⟩).elim
    omega
  · intro n
    simp only [ok]; intro ⟨e, f⟩
    have L1 := l1.2 n; have L2 := l2.2 n; have L3 := l3.2 n; simp only [ok] at L1 L2 L3
    have E1 : b (n+1) = b n := Classical.byContradiction fun g => L2 ⟨e, g⟩
    have E2 : a (n+1) = a n := Classical.byContradiction fun g => L3 ⟨g, f⟩
    -- a change that only one spelling makes can only happen on the way into the place where they part
    have only : ∀ {c c' : Signs} {i}, shape c c' i → c (n+1) = c n → c' (n+1) ≠ c' n → n + 1 = i := by
      intro c c' i ⟨P, Q, R⟩ h1 h2
      rcases Nat.lt_trichotomy (n+1) i with l | e | l
      · exact (h2 (by rw [← P (n+1) l, ← P n (by omega)]; exact h1)).elim
      · exact e
      · by_cases ni : n = i
        · subst ni; exact (Q (h1.symm.trans (R (n+1) (by omega)).1)).elim
        · exact (h2 (by rw [(R (n+1) (by omega)).2, (R n (by omega)).2])).elim
    exact nj ((only ⟨p, q, r⟩ E2 e).symm.trans (only ⟨p', q', r'⟩ E1 f))

theorem meet_symm {m p q} (h : meet m p q) : meet m q p := meet_signs.2 ⟨same_symm (meet_signs.1 h).1, same_symm (meet_signs.1 h).2⟩
theorem meet_trans {m p q r} (h : meet m p q) (k : meet m p r) : meet m q r :=
  meet_signs.2 ⟨same_trans (meet_signs.1 h).1 (meet_signs.1 k).1, same_trans (meet_signs.1 h).2 (meet_signs.1 k).2⟩

theorem corner {p q r} (Lp : legal p) (Lq : legal q) (Lr : legal r) (hq : meet opn p q) (hr : meet opn p r)
    (ea : sa opn p = sa opn q) (nb : sb opn p ≠ sb opn q) (eb : sb opn p = sb opn r) (na : sa opn p ≠ sa opn r) :
    ∃ s, legal s ∧ meet opn p s ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r := by
  have l1 := (closed_door_is_a_direction opn p).1 Lp
  have l2 := (closed_door_is_a_direction opn r).1 Lr; rw [← eb] at l2
  have l3 := (closed_door_is_a_direction opn q).1 Lq; rw [← ea] at l3
  obtain e | ⟨j, hj⟩ := two_spellings (meet_signs.1 hr).1; exact absurd e na
  obtain e | ⟨k, hk⟩ := two_spellings (meet_signs.1 hq).2; exact absurd e nb
  refine ⟨spell opn (sa opn r) (sb opn q), spell_legal (fourth_pair hj hk l1 l2 l3), ?_, ?_, ?_, ?_⟩
  · rw [meet_signs, spell_sa, spell_sb]; exact ⟨(meet_signs.1 hr).1, (meet_signs.1 hq).2⟩
  · intro e; have := congrArg (sa opn) e; rw [spell_sa] at this; exact na this.symm
  · intro e; have := congrArg (sa opn) e; rw [spell_sa] at this; exact na (ea.trans this.symm)
  · intro e; have := congrArg (sb opn) e; rw [spell_sb] at this; exact nb (eb.trans this.symm)

/-- Three different roads at one place always have a fourth companion. -/
theorem open_never_exactly_three {p q r} (Lp : legal p) (Lq : legal q) (Lr : legal r) (hq : meet opn p q) (hr : meet opn p r)
    (dq : p ≠ q) (dr : p ≠ r) (dqr : q ≠ r) : ∃ s, legal s ∧ meet opn p s ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r := by
  obtain ⟨aq, bq⟩ := meet_signs.1 hq; obtain ⟨ar, br⟩ := meet_signs.1 hr
  have hqr := meet_trans hq hr
  by_cases a1 : sa opn p = sa opn q <;> by_cases b1 : sb opn p = sb opn q
  · exact absurd (signs_inj a1 b1) dq
  · by_cases a2 : sa opn p = sa opn r <;> by_cases b2 : sb opn p = sb opn r
    · exact absurd (signs_inj a2 b2) dr
    · exact absurd (signs_inj (a1.symm.trans a2) (no_third bq br b1 b2)) dqr
    · exact corner Lp Lq Lr hq hr a1 b1 b2 a2
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := corner Lq Lp Lr (meet_symm hq) hqr a1.symm (Ne.symm b1) (no_third bq br b1 b2) (fun e => a2 (a1.trans e))
      exact ⟨s, h1, meet_trans (meet_symm hq) h2, h4, h3, h5⟩
  · by_cases a2 : sa opn p = sa opn r <;> by_cases b2 : sb opn p = sb opn r
    · exact absurd (signs_inj a2 b2) dr
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := corner Lp Lr Lq hr hq a2 b2 b1 a1
      exact ⟨s, h1, h2, h3, h5, h4⟩
    · exact absurd (signs_inj (no_third aq ar a1 a2) (b1.symm.trans b2)) dqr
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := corner Lq Lr Lp hqr (meet_symm hq) (no_third aq ar a1 a2) (fun e => b2 (b1.trans e)) b1.symm (Ne.symm a1)
      exact ⟨s, h1, meet_trans (meet_symm hq) h2, h5, h3, h4⟩
  · by_cases a2 : sa opn p = sa opn r <;> by_cases b2 : sb opn p = sb opn r
    · exact absurd (signs_inj a2 b2) dr
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := corner Lr Lp Lq (meet_symm hr) (meet_symm hqr) a2.symm (Ne.symm b2) (no_third br bq b2 b1) (fun e => a1 (a2.trans e))
      exact ⟨s, h1, meet_trans (meet_symm hr) h2, h4, h5, h3⟩
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := corner Lr Lq Lp (meet_symm hqr) (meet_symm hr) (no_third ar aq a2 a1) (fun e => b1 (b2.trans e)) b2.symm (Ne.symm a2)
      exact ⟨s, h1, meet_trans (meet_symm hr) h2, h5, h4, h3⟩
    · exact absurd (signs_inj (no_third aq ar a1 a2) (no_third bq br b1 b2)) dqr

/-! ## A meeting near every place -/
def contA (a : Signs) (N : Nat) (c : Bool) : Signs := fun k => if k < N then a k else if k = N then c else !c
def contB (m : Mode) (b : Signs) (N : Nat) : Signs := fun k => if k < N then b k else
  match m with | opn => b (N-1) | _ => if (k - N) % 2 = 0 then !(b (N-1)) else b (N-1)

theorem cont_shape (a N) : shape (contA a N true) (contA a N false) N := by
  refine ⟨fun k l => by simp [contA, l], by simp [contA], fun k l => ?_⟩
  have h1 : ¬ k < N := by omega
  have h2 : ¬ k = N := by omega
  simp [contA, h1, h2]

theorem cont_lawful {m a b N c} (l : 1 ≤ N) (h : lawful m a b) : lawful m (contA a N c) (contB m b N) := by
  obtain ⟨p, q⟩ := h
  refine ⟨by simpa [contA, contB, show 0 < N by omega] using p, fun n => ?_⟩
  have Q := q n
  rcases Nat.lt_trichotomy (n+1) N with h | h | h
  · simpa [contA, contB, h, show n < N by omega] using Q
  · subst h
    cases m <;> cases hb : b n <;> simp [contA, contB, ok, hb]
  · have h1 : ¬ n + 1 < N := by omega
    have h2 : ¬ n < N := by omega
    have h3 : (n + 1 - N) % 2 = 0 ↔ ¬ (n - N) % 2 = 0 := by omega
    by_cases e : (n - N) % 2 = 0
    · have h4 : ¬ (n + 1 - N) % 2 = 0 := fun f => h3.1 f e
      cases m <;> cases hb : b (N-1) <;> simp [contB, ok, h1, h2, e, h4, hb]
    · have h4 : (n + 1 - N) % 2 = 0 := h3.2 e
      cases m <;> cases hb : b (N-1) <;> simp [contB, ok, h1, h2, e, h4, hb]

/-- DENSITY. Any beginning of any legal road can be continued in two different ways that meet. -/
theorem a_meeting_near_every_place (m : Mode) (w : Road) (N : Nat) (h : legal w) :
    ∃ p q, legal p ∧ legal q ∧ p ≠ q ∧ meet m p q ∧ ∀ k, k < N → p k = w k ∧ q k = w k := by
  have L := (closed_door_is_a_direction m w).1 h
  have G : ∀ c k, k < N → spell m (contA (sa m w) (N+1) c) (contB m (sb m w) (N+1)) k = w k := fun c =>
    signs_agree (m := m) fun k l => by rw [spell_sa, spell_sb]; simp [contA, contB, show k < N + 1 by omega]
  refine ⟨spell m (contA (sa m w) (N+1) true) (contB m (sb m w) (N+1)), spell m (contA (sa m w) (N+1) false) (contB m (sb m w) (N+1)),
    spell_legal (cont_lawful (by omega) L), spell_legal (cont_lawful (by omega) L), ?_,
    meet_spell (shape_same (cont_shape _ _)) (same_refl _), fun k l => ⟨G _ k l, G _ k l⟩⟩
  intro e; have := congrArg (sa m) e; rw [spell_sa, spell_sa] at this
  exact (cont_shape (sa m w) (N+1)).2.1 (congrFun this _)

/-! ## Open: a whole line of meeting places -/
def uP : Signs := fun k => decide (k = 0)          -- + - - - ...
def uN : Signs := fun k => !decide (k = 0)         -- - + + + ...
theorem same_u : same uP uN := shape_same (j := 0) ⟨fun _ l => by omega, by decide, fun k l => by simp [uP, uN]; omega⟩

/-- u = 0, and v may be anything that starts with two minus signs. -/
theorem open_line_of_meetings (b : Signs) (b0 : b 0 = false) (b1 : b 1 = false) :
    legal (spell opn uP b) ∧ legal (spell opn uN b) ∧ spell opn uP b ≠ spell opn uN b ∧ meet opn (spell opn uP b) (spell opn uN b) ∧
    ∀ n, X opn (spell opn uP b) n - Y opn (spell opn uP b) n = U b n := by
  have LP : lawful opn uP b := ⟨by simp [b0], fun n => by cases n <;> simp [ok, uP, b0, b1]⟩
  have LN : lawful opn uN b := ⟨by simp [b0], fun n => by cases n <;> simp [ok, uN, b0, b1]⟩
  refine ⟨spell_legal LP, spell_legal LN, ?_, meet_spell same_u (same_refl _), fun n => ?_⟩
  · intro e; have := congrArg (sa opn) e; rw [spell_sa, spell_sa] at this; exact absurd (congrFun this 0) (by decide)
  · have := (U_XY opn (spell opn uP b) n).2; rw [spell_sb] at this; exact this.symm

/-! ## The examples on the website -/
def alt : Signs := fun k => decide (1 ≤ k ∧ k % 2 = 0)   -- - - + - + ...
def vP : Signs := fun k => decide (k = 2)                  -- - - + - - ...
def vN : Signs := fun k => decide (3 ≤ k)                  -- - - - + + ...
theorem same_v : same vP vN := shape_same (j := 2) ⟨fun k l => by simp [vP, vN]; omega, by decide, fun k l => by simp [vP, vN]; omega⟩

/-- first `start`, then `rep` forever -/
def loop (start rep : List Letter) : Road := fun n => if n < start.length then start.getD n A else rep.getD ((n - start.length) % rep.length) A
def f1 := loop [A] [D,A,B,C]
def f2 := loop [B] [C,B,A,D]
def o1 := loop [A,D,C] [D,B]
def o2 := loop [A,D,B] [A,C]
def o3 := loop [B,C,D] [C,A]
def o4 := loop [B,C,A] [B,D]

theorem loop_signs {m : Mode} {w : Road} {a b : Signs} (s r : Nat) (hr : 0 < r) (hw : ∀ n, s ≤ n → w (n+r) = w n) (hf : fr m w (s+r) = fr m w s)
    (ha : ∀ n, s ≤ n → a (n+r) = a n ∧ b (n+r) = b n) (h0 : ∀ n, n < s + r → sa m w n = a n ∧ sb m w n = b n) : sa m w = a ∧ sb m w = b := by
  have F : ∀ i, fr m w (s+i+r) = fr m w (s+i) := by
    intro i
    induction i with
    | zero => exact hf
    | succ i ih => rw [show s+(i+1)+r = (s+i+r)+1 by omega, show s+(i+1) = (s+i)+1 by omega]; simp only [fr]; rw [ih, hw _ (by omega)]
  have G : ∀ n, sa m w n = a n ∧ sb m w n = b n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases l : n < s + r
      · exact h0 n l
      · have := ih (n-r) (by omega)
        have e := F (n-r-s); rw [show s+(n-r-s)+r = n by omega, show s+(n-r-s) = n-r by omega] at e
        have g := hw (n-r) (by omega); have k := ha (n-r) (by omega)
        rw [show n-r+r = n by omega] at g k
        rw [k.1, k.2, ← this.1, ← this.2]; simp only [sa, sb]; rw [e, g]; exact ⟨rfl, rfl⟩
  exact ⟨funext fun n => (G n).1, funext fun n => (G n).2⟩

theorem loop_period (s r : List Letter) (n) (l : s.length ≤ n) : loop s r (n + r.length) = loop s r n := by
  simp only [loop]; rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + r.length - s.length = (n - s.length) + r.length by omega, Nat.add_mod_right]

theorem f1_signs : sa fold f1 = uP ∧ sb fold f1 = alt := loop_signs 1 4 (by decide) (loop_period [A] [D,A,B,C]) (by decide) (fun n l => ⟨decide_eq_decide.2 (by omega), decide_eq_decide.2 (by omega)⟩) (by decide)
theorem f2_signs : sa fold f2 = uN ∧ sb fold f2 = alt := loop_signs 1 4 (by decide) (loop_period [B] [C,B,A,D]) (by decide) (fun n l => ⟨congrArg not (decide_eq_decide.2 (by omega)), decide_eq_decide.2 (by omega)⟩) (by decide)
theorem o1_signs : sa opn o1 = uP ∧ sb opn o1 = vP := loop_signs 3 2 (by decide) (loop_period [A,D,C] [D,B]) (by decide) (fun n l => by simp [uP, vP]; omega) (by decide)
theorem o2_signs : sa opn o2 = uP ∧ sb opn o2 = vN := loop_signs 3 2 (by decide) (loop_period [A,D,B] [A,C]) (by decide) (fun n l => by simp [uP, vN]; omega) (by decide)
theorem o3_signs : sa opn o3 = uN ∧ sb opn o3 = vP := loop_signs 3 2 (by decide) (loop_period [B,C,D] [C,A]) (by decide) (fun n l => by simp [uN, vP]; omega) (by decide)
theorem o4_signs : sa opn o4 = uN ∧ sb opn o4 = vN := loop_signs 3 2 (by decide) (loop_period [B,C,A] [B,D]) (by decide) (fun n l => by simp [uN, vN]; omega) (by decide)

theorem lawful_fold (a : Signs) (h : a = uP ∨ a = uN) : lawful fold a alt := by
  refine ⟨by simp [alt], fun n => ?_⟩
  rcases h with h | h <;> subst h <;> simp only [ok] <;> intro ⟨e, f⟩ <;> cases n <;> simp [uP, uN, alt] at e f <;> omega

theorem folded_two_roads : legal f1 ∧ legal f2 ∧ f1 ≠ f2 ∧ meet fold f1 f2 := by
  refine ⟨?_, ?_, fun e => absurd (congrFun e 0) (by decide), ?_⟩
  · rw [closed_door_is_a_direction fold, f1_signs.1, f1_signs.2]; exact lawful_fold _ (.inl rfl)
  · rw [closed_door_is_a_direction fold, f2_signs.1, f2_signs.2]; exact lawful_fold _ (.inr rfl)
  · rw [meet_signs, f1_signs.1, f1_signs.2, f2_signs.1, f2_signs.2]; exact ⟨same_u, same_refl _⟩

theorem open_four_roads : (legal o1 ∧ legal o2 ∧ legal o3 ∧ legal o4) ∧ (meet opn o1 o2 ∧ meet opn o1 o3 ∧ meet opn o1 o4) ∧
    (o1 ≠ o2 ∧ o1 ≠ o3 ∧ o1 ≠ o4 ∧ o2 ≠ o3 ∧ o2 ≠ o4 ∧ o3 ≠ o4) := by
  have ne : ∀ {p q : Road} (n), p n ≠ q n → p ≠ q := fun n h e => h (congrFun e n)
  have LP : ∀ v, v = vP ∨ v = vN → ∀ u, u = uP ∨ u = uN → lawful opn u v := by
    intro v hv u hu
    refine ⟨by rcases hv with h | h <;> subst h <;> simp [vP, vN], fun n => ?_⟩
    rcases n with _ | _ | n <;> rcases hv with h | h <;> subst h <;> rcases hu with h | h <;> subst h <;> simp [ok, uP, uN, vP, vN]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ne 2 (by decide), ne 0 (by decide), ne 0 (by decide), ne 0 (by decide), ne 0 (by decide), ne 2 (by decide)⟩
  · rw [closed_door_is_a_direction opn, o1_signs.1, o1_signs.2]; exact LP _ (.inl rfl) _ (.inl rfl)
  · rw [closed_door_is_a_direction opn, o2_signs.1, o2_signs.2]; exact LP _ (.inr rfl) _ (.inl rfl)
  · rw [closed_door_is_a_direction opn, o3_signs.1, o3_signs.2]; exact LP _ (.inl rfl) _ (.inr rfl)
  · rw [closed_door_is_a_direction opn, o4_signs.1, o4_signs.2]; exact LP _ (.inr rfl) _ (.inr rfl)
  · rw [meet_signs, o1_signs.1, o1_signs.2, o2_signs.1, o2_signs.2]; exact ⟨same_refl _, same_v⟩
  · rw [meet_signs, o1_signs.1, o1_signs.2, o3_signs.1, o3_signs.2]; exact ⟨same_u, same_refl _⟩
  · rw [meet_signs, o1_signs.1, o1_signs.2, o4_signs.1, o4_signs.2]; exact ⟨same_u, same_v⟩

/-! ## Folded: the meeting roads can be listed one by one -/
def nxt (t : Bool) (d : Bool × Bool) : Bool × Bool := if t then (d.1, !d.2) else (!d.1, d.2)
def ext (t : Bool) (l : List (Bool × Bool)) : Nat → Bool × Bool
  | 0 => l.getD 0 (false, false)
  | n+1 => if n + 1 < l.length then l.getD (n+1) (false, false) else nxt t (ext t l n)
def listed (m : Mode) (c : List (Bool × Bool) × Bool) : Road := spell m (fun n => (ext c.2 c.1 n).1) (fun n => (ext c.2 c.1 n).2)

theorem ok_ne {m a b a' b'} (M : m ≠ opn) (h : ok m a b a' b') : ¬(a' = a ∧ b' = b) := by
  cases m <;> first | exact absurd rfl M | exact h
theorem flip {x y : Bool} (h : x ≠ y) : x = !y := by cases x <;> cases y <;> simp_all

/-- Every folded road that meets another is on a list indexed by finite data. -/
theorem folded_meetings_countable {m} (M : m ≠ opn) {p : Road} (Lp : legal p) (h : ∃ q, p ≠ q ∧ meet m p q) : ∃ c, p = listed m c := by
  obtain ⟨q, d, hq⟩ := h
  have L := ((closed_door_is_a_direction m p).1 Lp).2
  obtain ⟨aq, bq⟩ := meet_signs.1 hq
  have T : ∃ t N, ∀ n, N ≤ n → (sa m p (n+1), sb m p (n+1)) = nxt t (sa m p n, sb m p n) := by
    rcases differ_signs m d with e | e
    · obtain ⟨N, H⟩ := settled_of aq e
      refine ⟨true, N, fun n l => ?_⟩
      exact Prod.ext (H n l) (flip fun f => ok_ne M (L n) ⟨H n l, f⟩)
    · obtain ⟨N, H⟩ := settled_of bq e
      refine ⟨false, N, fun n l => ?_⟩
      exact Prod.ext (flip fun f => ok_ne M (L n) ⟨f, H n l⟩) (H n l)
  obtain ⟨t, N, T⟩ := T
  let l := (List.range (N+1)).map fun n => (sa m p n, sb m p n)
  have hl : l.length = N + 1 := by simp [l]
  have hg : ∀ n, n < N + 1 → l.getD n (false, false) = (sa m p n, sb m p n) := by intro n h; simp [l, List.getD, h]
  have G : ∀ n, ext t l n = (sa m p n, sb m p n) := by
    intro n
    induction n with
    | zero => exact hg 0 (by omega)
    | succ n ih =>
      simp only [ext]
      by_cases h : n + 1 < l.length
      · rw [ite_eq_left h]; exact hg _ (by omega)
      · rw [ite_eq_right h, ih]; exact (T n (by omega)).symm
  refine ⟨(l, t), signs_inj (m := m) ?_ ?_⟩
  · rw [listed, spell_sa]; funext n; simp only []; rw [G]
  · rw [listed, spell_sb]; funext n; simp only []; rw [G]

/-! ## Turning changes the letters, not the places -/
theorem same_places {m m'} (M : m ≠ opn) (M' : m' ≠ opn) {w : Road} (h : legal w) :
    ∃ w', legal w' ∧ ∀ n, X m' w' n = X m w n ∧ Y m' w' n = Y m w n := by
  have L := (closed_door_is_a_direction m w).1 h
  have L' : lawful m' (sa m w) (sb m w) := by cases m <;> cases m' <;> first | exact absurd rfl M | exact absurd rfl M' | exact L
  refine ⟨spell m' (sa m w) (sb m w), spell_legal L', fun n => ?_⟩
  have e := U_XY m w n; have f := U_XY m' (spell m' (sa m w) (sb m w)) n
  rw [spell_sa, spell_sb] at f; omega

/-! ## The first door knows the way -/
theorem U_first (a : Signs) (n : Nat) : 2^n * sg (a 0) - 2^n + 1 ≤ U a (n+1) ∧ U a (n+1) ≤ 2^n * sg (a 0) + 2^n - 1 := by
  induction n with
  | zero => simp only [U]; cases a 0 <;> simp [sg]
  | succ n ih => rw [U, Int.pow_succ]; revert ih; generalize (2:Int)^n = c; generalize a 0 = z; generalize a (n+1) = y; generalize U a (n+1) = t; cases z <;> cases y <;> simp [sg] <;> omega
/-- After any number of letters the first direction still wins, by at least one unit. -/
theorem first_door_wins (m : Mode) (w : Road) (n : Nat) (h : legal w) :
    match w 0 with
    | A => (X m w (n+1)).natAbs + 1 ≤ Y m w (n+1)
    | B => (Y m w (n+1)).natAbs + 1 ≤ - X m w (n+1)
    | C => (X m w (n+1)).natAbs + 1 ≤ - Y m w (n+1)
    | D => False := by
  have e := U_XY m w (n+1); have p := U_first (sa m w) n; have q := U_first (sb m w) n
  have a0 : sa m w 0 = da (true, true) (w 0) := rfl
  have b0 : sb m w 0 = db (true, true) (w 0) := rfl
  have h0 := h.1
  rw [a0] at p; rw [b0] at q; generalize (2:Int)^n = c at *
  cases hw : w 0 <;> rw [hw] at p q h0 <;> simp [da, db, sg, vx, vy] at p q h0 ⊢ <;> omega

/-- Take the first letter away: what is left is a smaller journey, seen through the first turn. -/
theorem suffix_rule (m : Mode) (w : Road) (n : Nat) :
    X m w (n+1) = 2^n * vx (w 0) + sg (turn m (w 0) (true, true)).1 * X m (fun k => w (k+1)) n ∧
    Y m w (n+1) = 2^n * vy (w 0) + sg (turn m (w 0) (true, true)).2 * Y m (fun k => w (k+1)) n := by
  have G : ∀ n, sg (fr m w (n+1)).1 = sg (turn m (w 0) (true, true)).1 * sg (fr m (fun k => w (k+1)) n).1 ∧
      sg (fr m w (n+1)).2 = sg (turn m (w 0) (true, true)).2 * sg (fr m (fun k => w (k+1)) n).2 := by
    intro n
    induction n with
    | zero => exact ⟨(Int.mul_one _).symm, (Int.mul_one _).symm⟩
    | succ n ih =>
      rw [fr, show fr m (fun k => w (k+1)) (n+1) = turn m (w (n+1)) (fr m (fun k => w (k+1)) n) from rfl]
      revert ih; generalize fr m w (n+1) = s; generalize fr m (fun k => w (k+1)) n = t; generalize turn m (w 0) (true, true) = r
      obtain ⟨s1, s2⟩ := s; obtain ⟨t1, t2⟩ := t; obtain ⟨r1, r2⟩ := r
      cases m <;> cases w (n+1) <;> revert s1 s2 t1 t2 r1 r2 <;> decide
  induction n with
  | zero => simp [X, Y, fr, sg]
  | succ n ih =>
    have e1 : X m w (n+1+1) = 2 * X m w (n+1) + sg (fr m w (n+1)).1 * vx (w (n+1)) := rfl
    have e2 : Y m w (n+1+1) = 2 * Y m w (n+1) + sg (fr m w (n+1)).2 * vy (w (n+1)) := rfl
    have e3 : X m (fun k => w (k+1)) (n+1) = 2 * X m (fun k => w (k+1)) n + sg (fr m (fun k => w (k+1)) n).1 * vx (w (n+1)) := rfl
    have e4 : Y m (fun k => w (k+1)) (n+1) = 2 * Y m (fun k => w (k+1)) n + sg (fr m (fun k => w (k+1)) n).2 * vy (w (n+1)) := rfl
    have g := G n
    rw [e1, e2, e3, e4, ih.1, ih.2, g.1, g.2, Int.pow_succ]
    constructor <;> grind

end Garden
