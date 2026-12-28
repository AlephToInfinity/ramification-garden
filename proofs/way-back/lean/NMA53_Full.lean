-- Standalone: needs Lean 4 only, not Mathlib. Checked with Lean v4.38.0-rc2.
notation "ℤ" => Int
notation "ℚ" => Rat

/- NMA53 starter proof. Digits use true = +1 and false = -1.
   Digits are ordered from last movement to first movement. -/
namespace NMA53

inductive Letter where
  | aleph | bet | gimel | dalet
  deriving DecidableEq, Repr
inductive Mode where
  | fold | openMode
  deriving DecidableEq
abbrev Frame := Bool × Bool
abbrev Digits := List (Bool × Bool)

def flip (b : Bool) (x : Bool) : Bool := if b then x else !x

def signs (f : Frame) (c : Letter) : Bool × Bool :=
  match c with
  | .aleph => (f.2, !f.2)
  | .bet => (!f.1, !f.1)
  | .gimel => (!f.2, f.2)
  | .dalet => (f.1, f.1)

def nextFrame (m : Mode) (f : Frame) (c : Letter) : Frame :=
  match m with
  | .openMode => (!f.1, !f.2)
  | .fold => match c with
    | .aleph | .gimel => (!f.1, f.2)
    | .bet | .dalet => (f.1, !f.2)

def wordDigits (m : Mode) (f : Frame) : List Letter → Digits
  | [] => []
  | c :: cs => wordDigits m (nextFrame m f c) cs ++ [signs f c]

def digit (b : Bool) : ℤ := if b then 1 else -1

def signedValue : List Bool → ℤ
  | [] => 0
  | b :: bs => digit b + 2 * signedValue bs

def p (ds : Digits) : ℤ := signedValue (ds.map Prod.fst)
def q (ds : Digits) : ℤ := signedValue (ds.map Prod.snd)

def centre (m : Mode) (f : Frame) (w : List Letter) : ℚ × ℚ :=
  let ds := wordDigits m f w
  let k : ℚ := match m with | .fold => 1 | .openMode => 3
  let den : ℚ := 2 ^ (w.length + 1)
  (k * (p ds + q ds) / den, k * (p ds - q ds) / den)

-- First core lemma: the signed binary encoding is injective at fixed length.
theorem signedValue_injective_fixed (a b : List Bool)
    (hl : a.length = b.length) (hv : signedValue a = signedValue b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hl
      have he : x = y := by
        -- Opposite low digits differ by 2, not 1. The tail parity
        -- distinguishes them at positive tail length.
        cases xs with
        | nil =>
          have hy : ys = [] := by
            cases ys with
            | nil => rfl
            | cons v vs => simp at ht
          subst ys
          cases x <;> cases y <;> simp_all [signedValue, digit]
        | cons u us =>
          cases ys with
          | nil => simp at ht
          | cons v vs =>
            cases x <;> cases y <;> cases u <;> cases v <;>
              simp [signedValue, digit] at hv ⊢ <;> omega
      subst y
      have htail : signedValue xs = signedValue ys := by
        simp only [signedValue] at hv
        omega
      exact congrArg (List.cons x) (ih ys ht htail)

-- The frame permutes the four sign pairs, for every incoming frame.
theorem signs_injective (f : Frame) (a b : Letter)
    (h : signs f a = signs f b) : a = b := by
  rcases f with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all [signs]

/-! ## Part 2 (added by Claude): legality and frames -/

abbrev Word := List Letter
def start : Frame := (true, true)

/-- No letter equals the one before it; the initial reserved door is Dalet. -/
def Chain (prev : Letter) : Word → Prop
  | [] => True
  | c :: cs => c ≠ prev ∧ Chain c cs
def Legal (w : Word) : Prop := Chain .dalet w

instance decChain : (a : Letter) → (w : Word) → Decidable (Chain a w)
  | _, [] => .isTrue trivial
  | a, c :: cs => by
      have := decChain c cs
      unfold Chain; infer_instance
instance (w : Word) : Decidable (Legal w) := decChain _ w

/-- The frame in force after reading `w`. -/
def frameAfter (m : Mode) (f : Frame) (w : Word) : Frame := w.foldl (nextFrame m) f

theorem frameAfter_snoc (m f w c) :
    frameAfter m f (w ++ [c]) = nextFrame m (frameAfter m f w) c := by
  simp [frameAfter]

theorem wordDigits_append (m : Mode) (v w : Word) (f : Frame) :
    wordDigits m f (v ++ w) = wordDigits m (frameAfter m f v) w ++ wordDigits m f v := by
  induction v generalizing f with
  | nil => simp [wordDigits, frameAfter]
  | cons c cs ih => simp [wordDigits, ih, frameAfter]

theorem wordDigits_snoc (m f w c) :
    wordDigits m f (w ++ [c]) = signs (frameAfter m f w) c :: wordDigits m f w := by
  simp [wordDigits_append, wordDigits]

theorem wordDigits_length (m : Mode) (w : Word) (f : Frame) :
    (wordDigits m f w).length = w.length := by
  induction w generalizing f with
  | nil => rfl
  | cons c cs ih => simp [wordDigits, ih]

/-! ## T1 at a fixed depth -/

theorem wordDigits_injective (m : Mode) (v w : Word) (f : Frame)
    (h : wordDigits m f v = wordDigits m f w) : v = w := by
  induction v generalizing w f with
  | nil =>
    have := congrArg List.length h
    rw [wordDigits_length, wordDigits_length] at this
    exact (List.eq_nil_of_length_eq_zero this.symm).symm
  | cons a v ih =>
    cases w with
    | nil =>
      have := congrArg List.length h
      simp [wordDigits] at this
    | cons b w =>
      simp only [wordDigits] at h
      have ⟨h1, h2⟩ := List.append_inj' h rfl
      have e : a = b := signs_injective f a b (by simpa using h2)
      subst e
      rw [ih w _ h1]

theorem digits_injective (a b : Digits) (hl : a.length = b.length)
    (hp : p a = p b) (hq : q a = q b) : a = b := by
  have h1 := signedValue_injective_fixed _ _ (by simpa using hl) hp
  have h2 := signedValue_injective_fixed _ _ (by simpa using hl) hq
  clear hp hq
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [ih ys hl h1.2 h2.2, Prod.ext h1.1 h2.1]

/-- T1 at fixed depth, for integer coordinates p = X + Y and q = X - Y. -/
theorem T1_fixed_depth (m : Mode) (f : Frame) (v w : Word) (hl : v.length = w.length)
    (hp : p (wordDigits m f v) = p (wordDigits m f w))
    (hq : q (wordDigits m f v) = q (wordDigits m f w)) : v = w :=
  wordDigits_injective m v w f
    (digits_injective _ _ (by simp [wordDigits_length, hl]) hp hq)

/-! ## The image: exactly the odd pairs below 2^d -/

theorem signedValue_odd (b : Bool) (l : List Bool) : signedValue (b :: l) % 2 = 1 := by
  cases b <;> simp [signedValue, digit] <;> omega

theorem signedValue_bound (l : List Bool) :
    -(2 ^ l.length : ℤ) < signedValue l ∧ signedValue l < 2 ^ l.length := by
  induction l with
  | nil => simp [signedValue]
  | cons b l ih =>
    simp only [signedValue, List.length_cons, Int.pow_succ]
    cases b <;> simp only [digit] <;> simp <;> omega

/-- Binary digits of B, lowest first: the constructive inverse of `signedValue`. -/
def bits : Nat → ℤ → List Bool
  | 0, _ => []
  | n + 1, B => decide (B % 2 = 1) :: bits n (B / 2)

theorem bits_length (n : Nat) (B : ℤ) : (bits n B).length = n := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih => simp [bits, ih]

theorem two_pow_pos (n : Nat) : (0 : ℤ) < 2 ^ n := Int.pow_pos (by decide)

theorem signedValue_bits (n : Nat) (B : ℤ) (h0 : 0 ≤ B) (h1 : B < 2 ^ n) :
    signedValue (bits n B) = 2 * B - (2 ^ n - 1) := by
  induction n generalizing B with
  | zero => simp [bits, signedValue] at *; omega
  | succ n ih =>
    rw [Int.pow_succ] at h1 ⊢
    have := ih (B / 2) (by omega) (by omega)
    simp only [bits, signedValue, this, digit]
    by_cases h : B % 2 = 1 <;> simp [h] <;> omega

theorem signedValue_surjective (n : Nat) (z : ℤ) (ho : z % 2 = 1)
    (h0 : -(2 ^ (n+1) : ℤ) < z) (h1 : z < 2 ^ (n+1)) :
    signedValue (bits (n+1) ((z + 2 ^ (n+1) - 1) / 2)) = z := by
  have := two_pow_pos n
  rw [Int.pow_succ] at *
  rw [signedValue_bits _ _ (by omega) (by rw [Int.pow_succ]; omega), Int.pow_succ]; omega

theorem bits_signedValue (l : List Bool) :
    bits l.length ((signedValue l + 2 ^ l.length - 1) / 2) = l := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h := signedValue_bound (b :: l)
    exact signedValue_injective_fixed _ _ (bits_length _ _)
      (signedValue_surjective l.length _ (signedValue_odd b l) h.1 h.2)

/-- The letter moved, given the incoming frame and the sign pair. -/
def unsign (f : Frame) (s : Bool × Bool) : Letter :=
  if signs f .aleph = s then .aleph else if signs f .bet = s then .bet
  else if signs f .gimel = s then .gimel else .dalet

theorem signs_unsign (f : Frame) (s : Bool × Bool) : signs f (unsign f s) = s := by
  rcases f with ⟨x, y⟩; rcases s with ⟨a, b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> rfl
theorem unsign_signs (f : Frame) (c : Letter) : unsign f (signs f c) = c :=
  signs_injective f _ _ (signs_unsign f _)

/-- Rebuild the word from its digits (last movement first). -/
def fromDigits (m : Mode) (f : Frame) : Digits → Word
  | [] => []
  | s :: ds => fromDigits m f ds ++ [unsign (frameAfter m f (fromDigits m f ds)) s]

theorem wordDigits_fromDigits (m : Mode) (f : Frame) (ds : Digits) :
    wordDigits m f (fromDigits m f ds) = ds := by
  induction ds with
  | nil => rfl
  | cons s ds ih => rw [fromDigits, wordDigits_snoc, signs_unsign, ih]
theorem fromDigits_wordDigits (m : Mode) (f : Frame) (w : Word) :
    fromDigits m f (wordDigits m f w) = w :=
  wordDigits_injective m _ _ f (wordDigits_fromDigits m f _)

theorem zip_maps (ds : Digits) : (ds.map Prod.fst).zip (ds.map Prod.snd) = ds := by
  induction ds with
  | nil => rfl
  | cons s ds ih => simp [ih]

theorem p_odd (m f) (w : Word) (h : w ≠ []) : p (wordDigits m f w) % 2 = 1 := by
  have hl := wordDigits_length m w f
  cases hd : wordDigits m f w with
  | nil => rw [hd] at hl; exact absurd (List.eq_nil_of_length_eq_zero hl.symm) h
  | cons s ds => exact signedValue_odd _ _
theorem q_odd (m f) (w : Word) (h : w ≠ []) : q (wordDigits m f w) % 2 = 1 := by
  have hl := wordDigits_length m w f
  cases hd : wordDigits m f w with
  | nil => rw [hd] at hl; exact absurd (List.eq_nil_of_length_eq_zero hl.symm) h
  | cons s ds => exact signedValue_odd _ _
theorem p_bound (m f) (w : Word) :
    -(2 ^ w.length : ℤ) < p (wordDigits m f w) ∧ p (wordDigits m f w) < 2 ^ w.length := by
  have := signedValue_bound ((wordDigits m f w).map Prod.fst)
  simpa [p, wordDigits_length] using this
theorem q_bound (m f) (w : Word) :
    -(2 ^ w.length : ℤ) < q (wordDigits m f w) ∧ q (wordDigits m f w) < 2 ^ w.length := by
  have := signedValue_bound ((wordDigits m f w).map Prod.snd)
  simpa [q, wordDigits_length] using this

/-- For d ≥ 1 the reachable (p, q) are exactly the pairs of odd integers with |p|, |q| < 2^d. -/
theorem T1_image (m : Mode) (f : Frame) (d : Nat) (a b : ℤ) :
    (∃ w : Word, w.length = d + 1 ∧ p (wordDigits m f w) = a ∧ q (wordDigits m f w) = b) ↔
    (a % 2 = 1 ∧ b % 2 = 1 ∧ (-(2 ^ (d+1) : ℤ) < a ∧ a < 2 ^ (d+1)) ∧
      (-(2 ^ (d+1) : ℤ) < b ∧ b < 2 ^ (d+1))) := by
  constructor
  · rintro ⟨w, hl, rfl, rfl⟩
    have hn : w ≠ [] := by intro h; simp [h] at hl
    rw [← hl]
    exact ⟨p_odd m f w hn, q_odd m f w hn, p_bound m f w, q_bound m f w⟩
  · rintro ⟨oa, ob, ha, hb⟩
    let A := bits (d+1) ((a + 2 ^ (d+1) - 1) / 2)
    let B := bits (d+1) ((b + 2 ^ (d+1) - 1) / 2)
    have hA : A.length = d + 1 := bits_length _ _
    have hB : B.length = d + 1 := bits_length _ _
    refine ⟨fromDigits m f (A.zip B), ?_, ?_, ?_⟩
    · rw [← wordDigits_length m _ f, wordDigits_fromDigits]; simp [hA, hB]
    · rw [wordDigits_fromDigits, p, List.map_fst_zip (by omega)]
      exact signedValue_surjective d a oa ha.1 ha.2
    · rw [wordDigits_fromDigits, q, List.map_snd_zip (by omega)]
      exact signedValue_surjective d b ob hb.1 hb.2

/-! ## T1 across all depths, for exact rational centres -/

def scale (m : Mode) : ℚ := match m with | .fold => 1 | .openMode => 3
theorem scale_pos (m : Mode) : 0 < scale m := by cases m <;> decide +kernel

theorem ratPow_pos (n : Nat) : (0 : ℚ) < 2 ^ n := Rat.pow_pos (by decide +kernel)

/-- x + y = κ p / 2^d for the starter's `centre`. -/
theorem centre_add (m f) (w : Word) :
    (centre m f w).1 + (centre m f w).2 = scale m * p (wordDigits m f w) / 2 ^ w.length := by
  have h := ratPow_pos w.length
  cases m <;> simp only [centre, scale, Rat.pow_succ] <;> grind
/-- x - y = κ q / 2^d. -/
theorem centre_sub (m f) (w : Word) :
    (centre m f w).1 - (centre m f w).2 = scale m * q (wordDigits m f w) / 2 ^ w.length := by
  have h := ratPow_pos w.length
  cases m <;> simp only [centre, scale, Rat.pow_succ] <;> grind

/-- Clear denominators in an equality of dyadic rationals. -/
theorem cross_mul (a b : ℤ) (i j : Nat) (h : (a : ℚ) / 2 ^ i = (b : ℚ) / 2 ^ j) :
    a * 2 ^ j = b * 2 ^ i := by
  have hi := ratPow_pos i
  have hj := ratPow_pos j
  have e : (a : ℚ) * 2 ^ j = b * 2 ^ i := by grind
  have c : ∀ n : Nat, ((2 ^ n : ℤ) : ℚ) = 2 ^ n := fun n => by rw [Rat.intCast_pow]; rfl
  rw [← c, ← c, ← Rat.intCast_mul, ← Rat.intCast_mul] at e
  exact Rat.intCast_inj.mp e

theorem centre_eq_p (m f g) (v w : Word) (h : centre m f v = centre m g w) :
    p (wordDigits m f v) * 2 ^ w.length = p (wordDigits m g w) * 2 ^ v.length := by
  have e := centre_add m f v
  rw [h, centre_add] at e
  have hs := scale_pos m
  have hi := ratPow_pos v.length
  have hj := ratPow_pos w.length
  exact cross_mul _ _ _ _ (by grind)
theorem centre_eq_q (m f g) (v w : Word) (h : centre m f v = centre m g w) :
    q (wordDigits m f v) * 2 ^ w.length = q (wordDigits m g w) * 2 ^ v.length := by
  have e := centre_sub m f v
  rw [h, centre_sub] at e
  have hs := scale_pos m
  have hi := ratPow_pos v.length
  have hj := ratPow_pos w.length
  exact cross_mul _ _ _ _ (by grind)

theorem depth_le (m f g) (v w : Word) (h : centre m f v = centre m g w) :
    w.length ≤ v.length := by
  apply Nat.le_of_not_lt
  intro hlt
  have e := centre_eq_p m f g v w h
  have hn : w ≠ [] := by intro h0; simp [h0] at hlt
  have ho := p_odd m g w hn
  obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 + v.length := ⟨w.length - v.length - 1, by omega⟩
  rw [hk, Int.pow_add, Int.pow_succ, ← Int.mul_assoc] at e
  have e2 := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (two_pow_pos v.length)) e
  rw [← e2, ← Int.mul_assoc] at ho
  omega

/-- **T1.** In a fixed mode with a fixed initial frame, two finite words of any lengths
    with the same exact centre are the same word. Legality is not needed. -/
theorem T1 (m : Mode) (f : Frame) (v w : Word) (h : centre m f v = centre m f w) : v = w := by
  have hl : v.length = w.length :=
    Nat.le_antisymm (depth_le m f f w v h.symm) (depth_le m f f v w h)
  have hp := centre_eq_p m f f v w h
  have hq := centre_eq_q m f f v w h
  rw [hl] at hp hq
  have h0 := Int.ne_of_gt (two_pow_pos w.length)
  exact T1_fixed_depth m f v w hl (Int.eq_of_mul_eq_mul_right h0 hp)
    (Int.eq_of_mul_eq_mul_right h0 hq)

/-- Orientation recovery: the complete centre determines the frame. -/
theorem frame_from_centre (m : Mode) (f : Frame) (v w : Word)
    (h : centre m f v = centre m f w) : frameAfter m f v = frameAfter m f w := by
  rw [T1 m f v w h]

/-! ## Reversible decoding -/

/-- Decode an exact centre: read the depth from a reduced denominator, the signs from binary
    digits, rebuild the letters, then check legality and the centre itself. -/
def decode (m : Mode) (z : ℚ × ℚ) : Option Word :=
  let u := (z.1 + z.2) / scale m
  let v := (z.1 - z.2) / scale m
  let n := Nat.log2 u.den
  let w := fromDigits m start
    ((bits n ((u.num + 2 ^ n - 1) / 2)).zip (bits n ((v.num + 2 ^ n - 1) / 2)))
  if Legal w ∧ centre m start w = z then some w else none

theorem decode_sound (m : Mode) (z : ℚ × ℚ) (w : Word) (h : decode m z = some w) :
    Legal w ∧ centre m start w = z := by
  simp only [decode] at h
  split at h
  · cases h; assumption
  · contradiction

theorem reduced (a : ℤ) (n : Nat) (h : n = 0 ∨ a % 2 = 1) :
    ((a : ℚ) / 2 ^ n).num = a ∧ ((a : ℚ) / 2 ^ n).den = 2 ^ n := by
  have cop : Nat.Coprime a.natAbs (2 ^ n) := by
    rcases h with rfl | h
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      have : a.natAbs % 2 = 1 := by omega
      simp [this]
  have e : (a : ℚ) / 2 ^ n = ⟨a, 2 ^ n, Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n), cop⟩ := by
    rw [Rat.mk_eq_divInt, Rat.divInt_eq_div]
    congr 1
    rw [Int.natCast_pow, Rat.intCast_pow]; rfl
  rw [e]; exact ⟨rfl, rfl⟩

/-- **Reversible decoding.** Every legal word is recovered from its exact centre. -/
theorem decode_centre (m : Mode) (w : Word) (hw : Legal w) :
    decode m (centre m start w) = some w := by
  have hs := scale_pos m
  have hu : ((centre m start w).1 + (centre m start w).2) / scale m
      = (p (wordDigits m start w) : ℚ) / 2 ^ w.length := by
    rw [centre_add]; have := ratPow_pos w.length; grind
  have hv : ((centre m start w).1 - (centre m start w).2) / scale m
      = (q (wordDigits m start w) : ℚ) / 2 ^ w.length := by
    rw [centre_sub]; have := ratPow_pos w.length; grind
  have cond : ∀ x : ℤ, (w ≠ [] → x % 2 = 1) → w.length = 0 ∨ x % 2 = 1 := by
    intro x hx
    cases w with
    | nil => exact .inl rfl
    | cons c cs => exact .inr (hx (by simp))
  have ⟨pn, pd⟩ := reduced _ _ (cond _ (p_odd m start w))
  have ⟨qn, _⟩ := reduced _ _ (cond _ (q_odd m start w))
  have hP : bits w.length ((p (wordDigits m start w) + 2 ^ w.length - 1) / 2)
      = (wordDigits m start w).map Prod.fst := by
    have := bits_signedValue ((wordDigits m start w).map Prod.fst)
    simpa [wordDigits_length, p] using this
  have hQ : bits w.length ((q (wordDigits m start w) + 2 ^ w.length - 1) / 2)
      = (wordDigits m start w).map Prod.snd := by
    have := bits_signedValue ((wordDigits m start w).map Prod.snd)
    simpa [wordDigits_length, q] using this
  simp only [decode, hu, hv, pn, pd, qn, Nat.log2_two_pow, hP, hQ, zip_maps,
    fromDigits_wordDigits]
  simp [hw]

/-! ## T2: diamond tiles -/

/-- Half-width κ / 2^d. -/
def halfWidth (m : Mode) (w : Word) : ℚ := scale m / 2 ^ w.length
/-- The closed diamond |x - cx| + |y - cy| ≤ κ / 2^d, and its interior. -/
def Tile (m : Mode) (w : Word) (z : ℚ × ℚ) : Prop :=
  (z.1 - (centre m start w).1).abs + (z.2 - (centre m start w).2).abs ≤ halfWidth m w
def Inside (m : Mode) (w : Word) (z : ℚ × ℚ) : Prop :=
  (z.1 - (centre m start w).1).abs + (z.2 - (centre m start w).2).abs < halfWidth m w

/-- Tile centre in the coordinates x + y and x - y. -/
def cu (m : Mode) (w : Word) : ℚ := (centre m start w).1 + (centre m start w).2
def cv (m : Mode) (w : Word) : ℚ := (centre m start w).1 - (centre m start w).2

theorem abs_cases (a : ℚ) : (0 ≤ a ∧ a.abs = a) ∨ (a ≤ 0 ∧ a.abs = -a) := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact .inl ⟨h, Rat.abs_of_nonneg h⟩
  · exact .inr ⟨h, Rat.abs_of_nonpos h⟩

theorem tile_iff (m w z) : Tile m w z ↔
    (-halfWidth m w ≤ z.1 + z.2 - cu m w ∧ z.1 + z.2 - cu m w ≤ halfWidth m w) ∧
    (-halfWidth m w ≤ z.1 - z.2 - cv m w ∧ z.1 - z.2 - cv m w ≤ halfWidth m w) := by
  unfold Tile cu cv
  rcases abs_cases (z.1 - (centre m start w).1) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases abs_cases (z.2 - (centre m start w).2) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rw [e1, e2] <;> constructor <;> intro h <;> grind
theorem inside_iff (m w z) : Inside m w z ↔
    (-halfWidth m w < z.1 + z.2 - cu m w ∧ z.1 + z.2 - cu m w < halfWidth m w) ∧
    (-halfWidth m w < z.1 - z.2 - cv m w ∧ z.1 - z.2 - cv m w < halfWidth m w) := by
  unfold Inside cu cv
  rcases abs_cases (z.1 - (centre m start w).1) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases abs_cases (z.2 - (centre m start w).2) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rw [e1, e2] <;> constructor <;> intro h <;> grind

theorem halfWidth_pos (m w) : 0 < halfWidth m w := by
  have := scale_pos m
  have := ratPow_pos w.length
  unfold halfWidth
  exact (Rat.lt_div_iff this).mpr (by grind)
theorem halfWidth_snoc (m w c) : halfWidth m w = 2 * halfWidth m (w ++ [c]) := by
  have := ratPow_pos w.length
  simp only [halfWidth, List.length_append, List.length_singleton, Rat.pow_succ]; grind

def rsign (b : Bool) : ℚ := if b then 1 else -1
theorem digit_cast (b : Bool) : ((digit b : ℤ) : ℚ) = rsign b := by cases b <;> rfl

/-- A child centre is offset by one child half-width along each diagonal coordinate. -/
theorem cu_snoc (m w c) : cu m (w ++ [c]) =
    cu m w + halfWidth m (w ++ [c]) * rsign (signs (frameAfter m start w) c).1 := by
  have h := ratPow_pos w.length
  simp only [cu, centre_add, halfWidth, wordDigits_snoc, p, List.map_cons, signedValue,
    List.length_append, List.length_singleton, Rat.pow_succ, Rat.intCast_add, Rat.intCast_mul,
    digit_cast, Rat.intCast_ofNat]
  grind
theorem cv_snoc (m w c) : cv m (w ++ [c]) =
    cv m w + halfWidth m (w ++ [c]) * rsign (signs (frameAfter m start w) c).2 := by
  have h := ratPow_pos w.length
  simp only [cv, centre_sub, halfWidth, wordDigits_snoc, q, List.map_cons, signedValue,
    List.length_append, List.length_singleton, Rat.pow_succ, Rat.intCast_add, Rat.intCast_mul,
    digit_cast, Rat.intCast_ofNat]
  grind

/-- The four child tiles cover the parent. -/
theorem T2_cover (m : Mode) (w : Word) (z : ℚ × ℚ) (h : Tile m w z) :
    ∃ c, Tile m (w ++ [c]) z := by
  rw [tile_iff] at h
  let f := frameAfter m start w
  let s : Bool × Bool := (decide (0 ≤ z.1 + z.2 - cu m w), decide (0 ≤ z.1 - z.2 - cv m w))
  refine ⟨unsign f s, ?_⟩
  rw [tile_iff, cu_snoc, cv_snoc, signs_unsign]
  have hh := halfWidth_snoc m w (unsign f s)
  generalize halfWidth m (w ++ [unsign f s]) = r at *
  by_cases h1 : 0 ≤ z.1 + z.2 - cu m w <;> by_cases h2 : 0 ≤ z.1 - z.2 - cv m w <;>
    simp only [s, h1, h2, decide_true, decide_false, rsign] <;> simp <;> grind

/-- Interiors of different child tiles are disjoint. -/
theorem T2_disjoint (m : Mode) (w : Word) (a b : Letter) (z : ℚ × ℚ)
    (ha : Inside m (w ++ [a]) z) (hb : Inside m (w ++ [b]) z) : a = b := by
  apply signs_injective (frameAfter m start w)
  rw [inside_iff, cu_snoc, cv_snoc] at ha hb
  have h1 := halfWidth_snoc m w a
  have h2 := halfWidth_snoc m w b
  have e : halfWidth m (w ++ [a]) = halfWidth m (w ++ [b]) := by grind
  rw [e] at ha
  generalize halfWidth m (w ++ [b]) = r at *
  generalize signs (frameAfter m start w) a = s at *
  generalize signs (frameAfter m start w) b = t at *
  rcases s with ⟨s1, s2⟩; rcases t with ⟨t1, t2⟩
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;> simp [rsign] at ha hb ⊢ <;> grind

theorem child_inside (m w c z) (h : Inside m (w ++ [c]) z) : Inside m w z := by
  rw [inside_iff, cu_snoc, cv_snoc] at h
  rw [inside_iff]
  have hh := halfWidth_snoc m w c
  generalize halfWidth m (w ++ [c]) = r at *
  generalize signs (frameAfter m start w) c = s at *
  rcases s with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;> simp [rsign] at h ⊢ <;> grind
theorem prefix_inside (m) (r w : Word) (z) (h : Inside m (w ++ r) z) : Inside m w z := by
  induction r generalizing w with
  | nil => simpa using h
  | cons c r ih =>
    apply child_inside m w c
    exact ih (w ++ [c]) (by simpa using h)
theorem own_centre (m w) : Inside m w (centre m start w) := by
  have := halfWidth_pos m w
  rw [inside_iff]; unfold cu cv; grind
/-- The parent centre is a vertex of each child, never an interior point. -/
theorem parent_not_inside (m w c) : ¬ Inside m (w ++ [c]) (centre m start w) := by
  intro h
  rw [inside_iff, cu_snoc, cv_snoc] at h
  change (_ < cu m w - _ ∧ cu m w - _ < _) ∧ _ at h
  have hp := halfWidth_pos m (w ++ [c])
  generalize halfWidth m (w ++ [c]) = r at *
  generalize signs (frameAfter m start w) c = s at *
  rcases s with ⟨s1, s2⟩
  cases s1 <;> simp [rsign] at h <;> grind

/-- A centre is strictly inside a tile exactly when its word extends that tile's word. -/
theorem inside_iff_prefix (m : Mode) (v w : Word) :
    Inside m w (centre m start v) ↔ ∃ r, v = w ++ r := by
  constructor
  · intro h
    suffices H : ∀ (w a v : Word), Inside m (a ++ w) (centre m start (a ++ v)) → ∃ r, v = w ++ r by
      exact H w [] v h
    clear h
    intro w
    induction w with
    | nil => intro a v _; exact ⟨v, rfl⟩
    | cons c w ih =>
      intro a v h
      have hc : Inside m (a ++ [c]) (centre m start (a ++ v)) :=
        prefix_inside m w _ _ (by simpa using h)
      cases v with
      | nil => exact absurd (by simpa using hc) (parent_not_inside m a c)
      | cons d v =>
        have hd : Inside m (a ++ [d]) (centre m start (a ++ d :: v)) :=
          prefix_inside m v _ _ (by simpa using own_centre m (a ++ d :: v))
        have e := T2_disjoint m a c d _ hc hd
        subst e
        obtain ⟨r, hr⟩ := ih (a ++ [c]) v (by simpa using h)
        exact ⟨r, by simp [hr]⟩
  · rintro ⟨r, rfl⟩
    exact prefix_inside m r w _ (own_centre m _)

/-! ## Reserved doors -/

theorem chain_prefix (w r : Word) (a : Letter) (h : Chain a (w ++ r)) : Chain a w := by
  induction w generalizing a with
  | nil => trivial
  | cons c w ih => exact ⟨h.1, ih c h.2⟩

/-- **Reserved door exclusion**, both modes, every depth: no legal centre lies strictly inside
    the tile of an illegal word. Door tiles are those whose proper prefixes are all legal. -/
theorem door_exclusion (m : Mode) (w v : Word) (hw : ¬ Legal w) (hv : Legal v) :
    ¬ Inside m w (centre m start v) := by
  intro h
  obtain ⟨r, rfl⟩ := (inside_iff_prefix m v w).mp h
  exact hw (chain_prefix w r _ hv)

/-! ## Excluded subtrees are exact translates -/

theorem signedValue_append (a b : List Bool) :
    signedValue (a ++ b) = signedValue a + 2 ^ a.length * signedValue b := by
  induction a with
  | nil => simp [signedValue]
  | cons x a ih => simp only [List.cons_append, signedValue, ih, List.length_cons, Int.pow_succ]; grind

/-- Continuing past `w` adds a frame-dependent word's coordinates to a shifted copy of `w`'s. -/
theorem continue_coords (m : Mode) (w t : Word) :
    p (wordDigits m start (w ++ t)) =
      p (wordDigits m (frameAfter m start w) t) + 2 ^ t.length * p (wordDigits m start w) ∧
    q (wordDigits m start (w ++ t)) =
      q (wordDigits m (frameAfter m start w) t) + 2 ^ t.length * q (wordDigits m start w) := by
  constructor <;> simp [wordDigits_append, p, q, signedValue_append, wordDigits_length]

/-- The set of offsets below any word, at each relative depth, equals the root's set. -/
theorem subtree_translate (m : Mode) (w : Word) (d : Nat) (a b : ℤ) :
    (∃ t : Word, t.length = d + 1 ∧
      p (wordDigits m start (w ++ t)) = a + 2 ^ (d+1) * p (wordDigits m start w) ∧
      q (wordDigits m start (w ++ t)) = b + 2 ^ (d+1) * q (wordDigits m start w)) ↔
    (∃ t : Word, t.length = d + 1 ∧
      p (wordDigits m start t) = a ∧ q (wordDigits m start t) = b) := by
  rw [T1_image m start, ← T1_image m (frameAfter m start w)]
  constructor <;> rintro ⟨t, hl, h1, h2⟩ <;> refine ⟨t, hl, ?_, ?_⟩ <;>
    have := continue_coords m w t <;> rw [hl] at this <;> omega

/-! ## Cross-mode separation (Proposition C) -/

theorem open_first_two (a b : Letter) (h : b ≠ a) :
    ∀ f : Frame, let ds := wordDigits .openMode f [a, b]
      6 ≤ 2 * (p ds).natAbs ∨ 6 ≤ 2 * (q ds).natAbs := by
  rintro ⟨x, y⟩
  cases x <;> cases y <;> cases a <;> cases b <;> first | exact absurd rfl h | decide

theorem natAbs_step (b : Bool) (l : List Bool) (n : Nat)
    (h : (2 : ℤ) ^ n + 2 ≤ 2 * (signedValue l).natAbs) :
    (2 : ℤ) ^ (n+1) + 2 ≤ 2 * (signedValue (b :: l)).natAbs := by
  rw [Int.pow_succ]
  cases b <;> simp only [signedValue, digit] <;> simp <;> omega

theorem open_grow (l pre : List Bool) (n : Nat)
    (h : (2 : ℤ) ^ n + 2 ≤ 2 * (signedValue l).natAbs) :
    (2 : ℤ) ^ (n + pre.length) + 2 ≤ 2 * (signedValue (pre ++ l)).natAbs := by
  induction pre with
  | nil => simpa using h
  | cons b pre ih => exact natAbs_step b _ _ ih

/-- A non-empty legal open word has |p| or |q| at least 2^d / 2. -/
theorem open_norm (w : Word) (hw : Legal w) (hn : w ≠ []) :
    (2 : ℤ) ^ w.length ≤ 2 * (p (wordDigits .openMode start w)).natAbs ∨
    (2 : ℤ) ^ w.length ≤ 2 * (q (wordDigits .openMode start w)).natAbs := by
  match w, hw, hn with
  | [a], _, _ => cases a <;> decide
  | a :: b :: r, hw, _ =>
    have e : wordDigits .openMode start (a :: b :: r) =
        wordDigits .openMode (frameAfter .openMode start [a, b]) r ++
          wordDigits .openMode start [a, b] := wordDigits_append .openMode [a, b] r start
    have hr := wordDigits_length .openMode r (frameAfter .openMode start [a, b])
    rw [e]
    have hlen : (a :: b :: r).length = 2 + r.length := by simp; omega
    rw [hlen]
    rcases open_first_two a b hw.2.1 start with h | h
    · left
      have := open_grow ((wordDigits .openMode start [a, b]).map Prod.fst)
        ((wordDigits .openMode (frameAfter .openMode start [a, b]) r).map Prod.fst) 2
        (by unfold p at h; omega)
      simp only [List.length_map, hr] at this
      simp only [p, List.map_append]; omega
    · right
      have := open_grow ((wordDigits .openMode start [a, b]).map Prod.snd)
        ((wordDigits .openMode (frameAfter .openMode start [a, b]) r).map Prod.snd) 2
        (by unfold q at h; omega)
      simp only [List.length_map, hr] at this
      simp only [q, List.map_append]; omega

theorem cross_aux (a b : ℤ) (i j : Nat) (e : (3 * a) * 2 ^ j = b * 2 ^ i)
    (ha : (2 : ℤ) ^ i ≤ 2 * a.natAbs) (hb : -(2 ^ j : ℤ) < b ∧ b < 2 ^ j) : False := by
  have hi := two_pow_pos i
  have hj := two_pow_pos j
  generalize (2 : ℤ) ^ i = I at *
  generalize (2 : ℤ) ^ j = J at *
  have e2 : (3 * a.natAbs : ℤ) * J = b.natAbs * I := by
    have := congrArg Int.natAbs e
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at this
    have h3 := congrArg (Nat.cast (R := ℤ)) this
    simp only [Int.natCast_mul] at h3
    have hI : (I.natAbs : ℤ) = I := by omega
    have hJ : (J.natAbs : ℤ) = J := by omega
    rw [hI, hJ] at h3
    exact h3
  have h1 : (b.natAbs : ℤ) * I < J * I := Int.mul_lt_mul_of_pos_right (by omega) hi
  have h2 : I * J ≤ (3 * a.natAbs : ℤ) * J := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.mul_comm I J] at h2
  omega

/-- No non-empty legal open-mode word has the centre of any fold-mode word. -/
theorem cross_mode (w v : Word) (hw : Legal w) (hn : w ≠ []) :
    centre .openMode start w ≠ centre .fold start v := by
  intro h
  have hi := ratPow_pos w.length
  have hj := ratPow_pos v.length
  rcases open_norm w hw hn with H | H
  · have e := centre_add .openMode start w
    rw [h, centre_add] at e
    refine cross_aux _ _ w.length v.length (cross_mul _ _ _ _ ?_) H (p_bound .fold start v)
    simp only [scale] at e
    rw [Rat.intCast_mul, Rat.intCast_ofNat]; grind
  · have e := centre_sub .openMode start w
    rw [h, centre_sub] at e
    refine cross_aux _ _ w.length v.length (cross_mul _ _ _ _ ?_) H (q_bound .fold start v)
    simp only [scale] at e
    rw [Rat.intCast_mul, Rat.intCast_ofNat]; grind

/-- Legality cannot be dropped: Dalet Dalet has centre (3/4, 0) in both modes. -/
example : centre .openMode start [.dalet, .dalet] = centre .fold start [.dalet, .dalet] := by
  decide +kernel

/-- Every illegal word lies below a door, i.e. a legal prefix
    followed by one forbidden letter. -/
theorem illegal_has_door (x : Word) (h : ¬ Legal x) :
    ∃ (w : Word) (c : Letter) (r : Word), x = w ++ [c] ++ r ∧ Legal w ∧ ¬ Legal (w ++ [c]) := by
  suffices H : ∀ (r w : Word), Legal w → ¬ Legal (w ++ r) →
      ∃ (w' : Word) (c : Letter) (r' : Word), w ++ r = w' ++ [c] ++ r' ∧ Legal w' ∧ ¬ Legal (w' ++ [c]) by
    simpa using H x [] trivial (by simpa using h)
  intro r
  induction r with
  | nil => intro w hw hn; exact absurd (by simpa using hw) hn
  | cons c r ih =>
    intro w hw hn
    by_cases hc : Legal (w ++ [c])
    · simpa using ih (w ++ [c]) hc (by simpa using hn)
    · exact ⟨w, c, r, by simp, hw, hc⟩

end NMA53

#print axioms NMA53.signedValue_injective_fixed
#print axioms NMA53.signs_injective
#print axioms NMA53.T1_image
#print axioms NMA53.T1
#print axioms NMA53.frame_from_centre
#print axioms NMA53.decode_sound
#print axioms NMA53.decode_centre
#print axioms NMA53.T2_cover
#print axioms NMA53.T2_disjoint
#print axioms NMA53.inside_iff_prefix
#print axioms NMA53.door_exclusion
#print axioms NMA53.illegal_has_door
#print axioms NMA53.subtree_translate
#print axioms NMA53.cross_mode
