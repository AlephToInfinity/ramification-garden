/- The Breathing Hypercube: which changes of the step lengths keep every meeting of roads.
   Question by the gardener. Statement and written proof by ChatGPT (Research Seed 001, 28 December 2026).
   Machine-checked version by Claude, 29 December 2026.  Steps are counted from 0 here, and from 1 in the seed. -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Breath

/-! ## Definitions -/
/-- a door of the D-dimensional cube: a sign (true = +1) in every direction -/
abbrev Door (D : ℕ) := Fin D → Bool
/-- an endless road: a door at every step -/
abbrev Road (D : ℕ) := ℕ → Door D
def sg (b : Bool) : ℝ := if b then 1 else -1
/-- the frame turns completely at every step -/
def dir {D} (l : Road D) (i : ℕ) (k : Fin D) : ℝ := (-1) ^ i * sg (l i k)
/-- never the same door twice in a row, and the first door is not the closed one (if one is closed) -/
def Legal {D} (h : Option (Door D)) (l : Road D) : Prop := (∀ i, l (i+1) ≠ l i) ∧ ∀ c, h = some c → l 0 ≠ c
/-- where a road arrives, when step i in direction k has length w i k -/
noncomputable def arrive {D} (w : ℕ → Fin D → ℝ) (l : Road D) (k : Fin D) : ℝ := ∑' i, w i k * dir l i k
/-- the lengths of the Hypercube Multiplicity Theorem: 1/2, 1/4, 1/8, ... -/
noncomputable def half (D : ℕ) : ℕ → Fin D → ℝ := fun i _ => (1/2) ^ (i+1)
/-- the same lengths in every direction -/
def even (D : ℕ) (w : ℕ → ℝ) : ℕ → Fin D → ℝ := fun i _ => w i
/-- each step is K times the last, normalised so that the cube keeps its size -/
noncomputable def ratio (D : ℕ) (K : ℝ) : ℕ → Fin D → ℝ := even D fun i => (1 - K) * K ^ i
/-- every meeting of two legal roads is still a meeting -/
def Keeps {D} (h : Option (Door D)) (w : ℕ → Fin D → ℝ) : Prop :=
  ∀ u v : Road D, Legal h u → Legal h v → arrive (half D) u = arrive (half D) v → arrive w u = arrive w v

/-! ## The two test roads -/
/-- digits: any beginning p, then s at step j, then the opposite of s for ever -/
def digit (p : ℕ → Bool) (j : ℕ) (s : Bool) (i : ℕ) : Bool := if i < j then p i else if i = j then s else !s
def flip (i : ℕ) (b : Bool) : Bool := if i % 2 = 0 then b else !b
/-- direction a carries the digits; every other direction k keeps the constant digit c k -/
def test {D} (a : Fin D) (c : Door D) (p : ℕ → Bool) (j : ℕ) (s : Bool) : Road D :=
  fun i k => flip i (if k = a then digit p j s i else c k)

theorem sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]
theorem sg_flip (i : ℕ) (b : Bool) : (-1) ^ i * sg (flip i b) = sg b := by
  rcases Nat.even_or_odd i with e | o
  · rw [e.neg_one_pow]; simp [flip, Nat.even_iff.1 e]
  · rw [o.neg_one_pow]; cases b <;> simp [flip, Nat.odd_iff.1 o, sg]
theorem dir_test {D} (a : Fin D) (c p j s i k) : dir (test a c p j s) i k = sg (if k = a then digit p j s i else c k) := sg_flip _ _
theorem dir_abs {D} (l : Road D) (i k) : |dir l i k| = 1 := by simp [dir, abs_mul, sg_abs]

/-- LEGALITY. In two or more dimensions both test roads are legal, for every beginning, every pivot and any closed first door. -/
theorem test_legal {D} {a b : Fin D} (ab : b ≠ a) (h : Option (Door D)) (c : Door D) (hc : ∀ x, h = some x → c b = x b) (p j s) :
    Legal h (test a c p j s) := by
  refine ⟨fun i e => ?_, fun x hx e => hc x hx ?_⟩
  · have := congrFun e b
    simp only [test, ab, ite_false, flip] at this
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · have n : (i+1) % 2 = 1 := by omega
      cases hb : c b <;> simp [m, n, hb] at this
    · have n : (i+1) % 2 = 0 := by omega
      cases hb : c b <;> simp [m, n, hb] at this
  · have := congrFun e b
    simpa [test, ab, flip] using this

theorem summ {w : ℕ → ℝ} (hw : Summable w) {e : ℕ → ℝ} (he : ∀ i, |e i| = 1) : Summable fun i => w i * e i :=
  Summable.of_norm_bounded hw.abs (fun i => by rw [Real.norm_eq_abs, abs_mul, he, mul_one])

/-- THE GAP between the two test roads, exactly: twice (the pivot step minus everything after it). -/
theorem test_gap {D} (a : Fin D) (c p j) {w : ℕ → Fin D → ℝ} (hw : Summable fun i => w i a) :
    arrive w (test a c p j true) a - arrive w (test a c p j false) a = 2 * (w j a - ∑' i, w (i + (j+1)) a) := by
  unfold arrive
  rw [← (summ hw (fun i => dir_abs _ i a)).tsum_sub (summ hw (fun i => dir_abs _ i a))]
  have S := (summ hw (fun i => dir_abs (test a c p j true) i a)).sub (summ hw (fun i => dir_abs (test a c p j false) i a))
  rw [← S.sum_add_tsum_nat_add (j+1), Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · have t : ∀ i, w (i+(j+1)) a * dir (test a c p j true) (i+(j+1)) a - w (i+(j+1)) a * dir (test a c p j false) (i+(j+1)) a = (-2) * w (i+(j+1)) a := by
      intro i
      have n1 : ¬ (i + (j+1) < j) := by omega
      have n2 : ¬ (i + (j+1) = j) := by omega
      simp only [dir_test, ite_true, digit, n1, n2, ite_false, sg]; norm_num; ring
    simp only [t, tsum_mul_left]
    simp only [dir_test, ite_true, digit, lt_irrefl, ite_false, sg]; norm_num; ring
  · intro i hi
    have := Finset.mem_range.1 hi
    simp [dir_test, digit, this]
/-- in every other direction the two roads arrive at the same place, whatever the lengths -/
theorem test_other {D} {a k : Fin D} (ka : k ≠ a) (c p j) (w : ℕ → Fin D → ℝ) :
    arrive w (test a c p j true) k = arrive w (test a c p j false) k := by
  simp [arrive, dir_test, ka]

theorem geo {K : ℝ} (h0 : 0 ≤ K) (h1 : K < 1) (c : ℝ) (n : ℕ) : HasSum (fun i => c * K ^ (i+n)) (c * K ^ n / (1 - K)) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (c * K ^ n)
  rw [div_eq_mul_inv]; convert this using 2; rw [pow_add]; ring
theorem half_tail (j : ℕ) : ∑' i, ((1:ℝ)/2) ^ (i + (j+1) + 1) = (1/2) ^ (j+1) := by
  have := (geo (K := 1/2) (by norm_num) (by norm_num) 1 (j+1+1)).tsum_eq
  simp only [one_mul] at this
  simp only [Nat.add_assoc] at this ⊢; rw [this]; rw [show j + (1+1) = (j+1)+1 from rfl, pow_succ]; ring
theorem half_summable : Summable fun i : ℕ => ((1:ℝ)/2) ^ (i+1) :=
  (by simpa using (geo (K := 1/2) (by norm_num) (by norm_num) 1 1).summable)

/-- COINCIDENCE. The test roads meet when every step is half the last. -/
theorem test_meet {D} (a : Fin D) (c p j) : arrive (half D) (test a c p j true) = arrive (half D) (test a c p j false) := by
  funext k
  by_cases ka : k = a
  · subst ka
    have := test_gap k c p j (w := half D) half_summable
    simp only [show ∀ i, half D i k = (1/2) ^ (i+1) from fun _ => rfl, half_tail] at this
    linarith [this]
  · exact test_other ka c p j _
/-- COINCIDENCE, general lengths: they meet exactly when the pivot step equals everything after it. -/
theorem test_meet_iff {D} (a : Fin D) (c p j) {w : ℕ → Fin D → ℝ} (hw : Summable fun i => w i a) :
    arrive w (test a c p j true) = arrive w (test a c p j false) ↔ w j a = ∑' i, w (i + (j+1)) a := by
  have g := test_gap a c p j hw
  constructor
  · intro e; rw [e, sub_self] at g; linarith
  · intro e; funext k
    by_cases ka : k = a
    · subst ka; rw [e, sub_self, mul_zero] at g; linarith
    · exact test_other ka c p j _

/-! ## Rigidity -/
/-- "each step equals everything after it" forces halving -/
theorem halving {w : ℕ → ℝ} (hw : Summable w) (e : ∀ j, w j = ∑' i, w (i + (j+1))) (i : ℕ) : w i = 2 * w 0 * (1/2) ^ (i+1) := by
  have s : ∀ j, w j = 2 * w (j+1) := by
    intro j
    have T := ((summable_nat_add_iff (j+1)).2 hw).tsum_eq_zero_add
    simp only [Nat.zero_add] at T
    have E := e (j+1)
    have c : ∀ i, w (i + 1 + (j+1)) = w (i + (j+1+1)) := fun i => congrArg w (by omega)
    simp only [c] at T; rw [e j, T, ← E]; ring
  induction i with
  | zero => ring
  | succ n ih => have := s n; rw [pow_succ]; linarith

/-- RIGIDITY, strongest form. Two or more dimensions, any closed first door or none, summable step lengths which may even
    differ from direction to direction and need not be positive. If every meeting is kept, then in each direction the lengths halve. -/
theorem rigid_each_direction {D} (hD : 2 ≤ D) (h : Option (Door D)) {w : ℕ → Fin D → ℝ} (hw : ∀ k, Summable fun i => w i k) (K : Keeps h w) :
    ∀ i k, w i k = 2 * w 0 k * (1/2) ^ (i+1) := by
  intro i a
  obtain ⟨b, ab⟩ : ∃ b : Fin D, b ≠ a := by
    by_cases z : a = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [z]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun e => z e.symm⟩
  let c : Door D := match h with | none => fun _ => true | some x => fun k => !x k
  have hc : ∀ x, h = some x → c b ≠ x b := by rintro x rfl; simp [c]
  refine halving (w := fun i => w i a) (hw a) (fun j => ?_) i
  exact (test_meet_iff a c (fun _ => true) j (hw a)).1 (K _ _ (test_legal ab h c hc _ _ _) (test_legal ab h c hc _ _ _) (test_meet a c _ j))

theorem scaled {D} (s : Fin D → ℝ) (l : Road D) (k) : arrive (fun i k => s k * (1/2) ^ (i+1)) l k = s k * arrive (half D) l k := by
  unfold arrive half; rw [← tsum_mul_left]; congr 1; funext i; ring

/-- RIGIDITY, as stated in the seed (section 5), both directions: positive lengths, the same in every direction. -/
theorem rigid {D} (hD : 2 ≤ D) (h : Option (Door D)) {w : ℕ → ℝ} (pos : ∀ i, 0 < w i) (hw : Summable w) :
    Keeps h (even D w) ↔ ∃ c, 0 < c ∧ ∀ i, w i = c * (1/2) ^ (i+1) := by
  constructor
  · intro K
    exact ⟨2 * w 0, by have := pos 0; linarith, fun i => rigid_each_direction hD h (w := even D w) (fun _ => hw) K i ⟨0, by omega⟩⟩
  · rintro ⟨c, _, e⟩ u v _ _ m
    have : even D w = fun i k => (fun _ : Fin D => c) k * (1/2) ^ (i+1) := by funext i k; exact e i
    funext k; rw [this, scaled, scaled, m]

/-- EVEN BREATHING. Scaling everything by b ≠ 0 keeps every meeting and makes no new one, for all roads, in every dimension. -/
theorem even_breathing {D} {b : ℝ} (hb : b ≠ 0) (u v : Road D) :
    arrive (fun i _ => b * (1/2) ^ (i+1)) u = arrive (fun i _ => b * (1/2) ^ (i+1)) v ↔ arrive (half D) u = arrive (half D) v := by
  constructor
  · intro e; funext k; have := congrFun e k
    rw [scaled (fun _ => b), scaled (fun _ => b)] at this; exact mul_left_cancel₀ hb this
  · intro e; funext k; rw [scaled (fun _ => b), scaled (fun _ => b), e]
/-- AT ZERO every road arrives at the same place. -/
theorem at_zero {D} (u v : Road D) : arrive (fun i (_ : Fin D) => 0 * (1/2 : ℝ) ^ (i+1)) u = arrive (fun i _ => 0 * (1/2) ^ (i+1)) v := by
  funext k; simp [arrive]

/-! ## Changing the ratio -/
/-- the gap of the seed's section 4, exactly -/
theorem ratio_gap {D} (a : Fin D) (c p j) {K : ℝ} (h0 : 0 < K) (h1 : K < 1) :
    arrive (ratio D K) (test a c p j true) a - arrive (ratio D K) (test a c p j false) a = 2 * K ^ j * (1 - 2 * K) := by
  have g := geo h0.le h1 (1 - K)
  have z := (g 0).summable; simp only [Nat.add_zero] at z
  rw [test_gap a c p j (w := ratio D K) z]
  simp only [ratio, even, (g (j+1)).tsum_eq]
  have : 1 - K ≠ 0 := by linarith
  field_simp; ring
/-- ONLY THE HALF. In two or more dimensions a constant ratio K keeps every meeting exactly when K = 1/2. -/
theorem only_the_half {D} (hD : 2 ≤ D) (h : Option (Door D)) {K : ℝ} (h0 : 0 < K) (h1 : K < 1) : Keeps h (ratio D K) ↔ K = 1/2 := by
  have z := (geo h0.le h1 (1 - K) 0).summable; simp only [Nat.add_zero] at z
  rw [ratio, rigid hD h (fun i => mul_pos (by linarith) (pow_pos h0 i)) z]
  constructor
  · rintro ⟨c, _, e⟩
    have e0 := e 0; have e1 := e 1; norm_num at e0 e1
    have q : 1 - K ≠ 0 := by linarith
    have : (1 - K) * (2 * K) = (1 - K) * 1 := by linarith
    have := mul_left_cancel₀ q this; linarith
  · rintro rfl; exact ⟨1, one_pos, fun i => by rw [pow_succ]; ring⟩

/-- SEPARATION, for any two roads at all, legal or not (it only says something when K < 1/2, where the bound is positive): if they first differ in direction k at step j,
    then in that direction they end at least 2 K^j (1 - 2K) apart. -/
theorem separation {D} {K : ℝ} (h0 : 0 < K) (h1 : K < 1) (u v : Road D) (k : Fin D) (j : ℕ) (same : ∀ i, i < j → u i k = v i k) (d : u j k ≠ v j k) :
    2 * K ^ j * (1 - 2 * K) ≤ |arrive (ratio D K) u k - arrive (ratio D K) v k| := by
  have g := geo h0.le h1 (1 - K)
  have z := (g 0).summable; simp only [Nat.add_zero] at z
  have Su := summ z (fun i => dir_abs u i k)
  have Sv := summ z (fun i => dir_abs v i k)
  have S := Su.sub Sv
  unfold arrive ratio even
  rw [← Su.tsum_sub Sv, ← S.sum_add_tsum_nat_add (j+1), Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · have P : 0 < (1 - K) * K ^ j := mul_pos (by linarith) (pow_pos h0 j)
    have head : |(1 - K) * K ^ j * dir u j k - (1 - K) * K ^ j * dir v j k| = 2 * ((1 - K) * K ^ j) := by
      have q : |sg (u j k) - sg (v j k)| = 2 := by
        revert d; cases u j k <;> cases v j k <;> simp [sg] <;> norm_num
      rw [← mul_sub, abs_mul, abs_of_pos P, dir, dir, ← mul_sub, abs_mul, q]; simp; ring
    have tail : |∑' i, ((1 - K) * K ^ (i+(j+1)) * dir u (i+(j+1)) k - (1 - K) * K ^ (i+(j+1)) * dir v (i+(j+1)) k)| ≤ 2 * K ^ (j+1) := by
      have G := (g (j+1)).mul_left 2
      have val : 2 * ((1 - K) * K ^ (j+1) / (1 - K)) = 2 * K ^ (j+1) := by
        have : 1 - K ≠ 0 := by linarith
        field_simp
      rw [val] at G
      have := tsum_of_norm_bounded (f := fun i => (1 - K) * K ^ (i+(j+1)) * dir u (i+(j+1)) k - (1 - K) * K ^ (i+(j+1)) * dir v (i+(j+1)) k) G (fun i => by
        have Q : 0 < (1 - K) * K ^ (i+(j+1)) := mul_pos (by linarith) (pow_pos h0 _)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos Q, mul_comm]
        have := abs_sub (dir u (i+(j+1)) k) (dir v (i+(j+1)) k)
        rw [dir_abs, dir_abs] at this
        exact mul_le_mul_of_nonneg_right (by linarith) Q.le)
      rwa [Real.norm_eq_abs] at this
    have tri := abs_sub_abs_le_abs_sub ((1 - K) * K ^ j * dir u j k - (1 - K) * K ^ j * dir v j k)
      (-(∑' i, ((1 - K) * K ^ (i+(j+1)) * dir u (i+(j+1)) k - (1 - K) * K ^ (i+(j+1)) * dir v (i+(j+1)) k)))
    rw [sub_neg_eq_add, abs_neg, head] at tri
    have : 2 * K ^ j * (1 - 2 * K) = 2 * ((1 - K) * K ^ j) - 2 * K ^ (j+1) := by rw [pow_succ]; ring
    linarith
  · intro i hi
    simp [dir, same i (Finset.mem_range.1 hi)]
/-- so below one half no two different roads ever meet -/
theorem no_meetings_below_half {D} {K : ℝ} (h0 : 0 < K) (h1 : K < 1/2) : Function.Injective (arrive (ratio D K)) := by
  classical
  intro u v e
  by_contra n
  have : ∃ i, ∃ k, u i k ≠ v i k := by
    by_contra q; push Not at q; exact n (funext fun i => funext fun k => q i k)
  let j := Nat.find this
  obtain ⟨k, hk⟩ := Nat.find_spec this
  have s := separation h0 (by linarith) u v k j (fun i hi => by have := Nat.find_min this hi; push Not at this; exact this k) hk
  rw [e, sub_self, abs_zero] at s
  have : 0 < 2 * K ^ j * (1 - 2 * K) := mul_pos (mul_pos two_pos (pow_pos h0 j)) (by linarith)
  linarith

/-! ## Why two dimensions are needed -/
/-- On a line, two legal roads that start with the same door are the same road ... -/
theorem line_forced {h} {u v : Road 1} (U : Legal h u) (V : Legal h v) (e : u 0 0 = v 0 0) : u = v := by
  have s : ∀ i, u i 0 = v i 0 := by
    intro i
    induction i with
    | zero => exact e
    | succ n ih =>
      have a : u (n+1) 0 ≠ u n 0 := fun q => U.1 n (funext fun k => by rw [Subsingleton.elim k 0]; exact q)
      have b : v (n+1) 0 ≠ v n 0 := fun q => V.1 n (funext fun k => by rw [Subsingleton.elim k 0]; exact q)
      revert a b; rw [ih]; cases u (n+1) 0 <;> cases v (n+1) 0 <;> cases v n 0 <;> simp
  funext i k; rw [Subsingleton.elim k 0]; exact s i
theorem line_dir {h} {u : Road 1} (U : Legal h u) (i : ℕ) : dir u i 0 = sg (u 0 0) := by
  have s : ∀ i, u i 0 = flip i (u 0 0) := by
    intro i
    induction i with
    | zero => simp [flip]
    | succ n ih =>
      have a : u (n+1) 0 ≠ u n 0 := fun q => U.1 n (funext fun k => by rw [Subsingleton.elim k 0]; exact q)
      rw [ih] at a; revert a
      rcases Nat.mod_two_eq_zero_or_one n with m | m
      · have q : (n+1) % 2 = 1 := by omega
        simp only [flip, m, q]; cases u (n+1) 0 <;> cases u 0 0 <;> simp
      · have q : (n+1) % 2 = 0 := by omega
        simp only [flip, m, q]; cases u (n+1) 0 <;> cases u 0 0 <;> simp
  rw [dir, s, sg_flip]
/-- ... and different ones never meet, so on a line EVERY choice of lengths keeps all meetings. Rigidity fails there. -/
theorem line_not_rigid (h : Option (Door 1)) (w : ℕ → Fin 1 → ℝ) : Keeps h w := by
  intro u v U V m
  have g := (geo (K := 1/2) (by norm_num) (by norm_num) 1 1).tsum_eq
  simp only [one_mul] at g
  have e : sg (u 0 0) = sg (v 0 0) := by
    have := congrFun m 0
    simp only [arrive, half, line_dir U, line_dir V, tsum_mul_right, g] at this
    norm_num at this; exact this
  have : u 0 0 = v 0 0 := by revert e; cases u 0 0 <;> cases v 0 0 <;> simp [sg] <;> norm_num
  rw [line_forced U V this]
/-- On a line, if the lengths do not add up to 0, no new meeting appears either: two legal roads meet only if they are the same road. -/
theorem line_exact {h : Option (Door 1)} {w : ℕ → Fin 1 → ℝ} (hw : ∑' i, w i 0 ≠ 0) {u v : Road 1} (U : Legal h u) (V : Legal h v) :
    arrive w u = arrive w v ↔ u = v := by
  refine ⟨fun m => ?_, fun e => by rw [e]⟩
  have := congrFun m 0
  simp only [arrive, line_dir U, line_dir V, tsum_mul_right] at this
  have e := mul_left_cancel₀ hw this
  exact line_forced U V (by revert e; cases u 0 0 <;> cases v 0 0 <;> simp [sg] <;> norm_num)

end Breath
