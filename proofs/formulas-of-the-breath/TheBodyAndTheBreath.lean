/-
The body and the breath: the geometry under the exact formula.

A road is a sequence of doors. A door is a corner of a cube with D directions, so it has a sign, 1 or -1,
in every direction. No door is taken twice in a row. The picture turns over at every step, so the sign that
counts at step i is (-1)^i times the sign of the door (`turned`). Every step is K times as long as the last.
Distance is measured in the direction in which two places are farthest apart.
Everything is proved from these definitions. Written by Claude for the gardener, 29 December 2026.
-/
import Mathlib

open Finset

namespace Golem

variable {D : ℕ} {K : ℝ}

/-- The signs of a road, as they count in the picture. -/
structure Road (D : ℕ) where
  sign : ℕ → Fin D → ℝ
  unit : ∀ i k, sign i k = 1 ∨ sign i k = -1
  /-- no step turns straight back -/
  rule : ∀ i, sign (i + 1) ≠ -sign i

/-- The rule of the garden: "no door twice in a row" is the same as "no step turns straight back". -/
theorem turned (l : ℕ → Fin D → ℝ) (i : ℕ) :
    ((fun k => (-1) ^ (i + 1) * l (i + 1) k) = -(fun k => (-1) ^ i * l i k)) ↔ l (i + 1) = l i := by
  constructor
  · intro h; funext k
    have := congrFun h k
    have p : ((-1 : ℝ)) ^ i ≠ 0 := by positivity
    simp only [Pi.neg_apply, pow_succ] at this
    apply mul_left_cancel₀ p; linarith
  · intro h; funext k; simp [h, pow_succ]

/-- Where a road without end leads. The whole cube reaches from -1 to 1 in every direction. -/
noncomputable def place (K : ℝ) (s : Road D) : Fin D → ℝ := fun k => (1 - K) * ∑' i, K ^ i * s.sign i k

/-- Where a road stands after n letters. -/
noncomputable def stop (n : ℕ) (K : ℝ) (s : Road D) : Fin D → ℝ :=
  fun k => (1 - K) * ∑ i ∈ range n, K ^ i * s.sign i k

/-- Two roads share their first m letters and then part. -/
def Part (m : ℕ) (s t : Road D) : Prop := (∀ i < m, s.sign i = t.sign i) ∧ s.sign m ≠ t.sign m

/-! ### Sums -/

theorem summ (h0 : 0 < K) (h1 : K < 1) {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 2) : Summable fun i => K ^ i * u i := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0.le h1).mul_right 2) fun i => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h0 i)]
  exact mul_le_mul_of_nonneg_left (hu i) (pow_pos h0 i).le

theorem tail (h0 : 0 < K) (h1 : K < 1) {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 2) :
    |(1 - K) * ∑' i, K ^ i * u i| ≤ 2 := by
  have g : HasSum (fun i => K ^ i * 2) ((1 - K)⁻¹ * 2) := (hasSum_geometric_of_lt_one h0.le h1).mul_right 2
  have b : ‖∑' i, K ^ i * u i‖ ≤ (1 - K)⁻¹ * 2 := by
    refine tsum_of_norm_bounded g fun i => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h0 i)]
    exact mul_le_mul_of_nonneg_left (hu i) (pow_pos h0 i).le
  have p : 0 < 1 - K := by linarith
  rw [abs_mul, abs_of_pos p]
  calc (1 - K) * |∑' i, K ^ i * u i| ≤ (1 - K) * ((1 - K)⁻¹ * 2) := mul_le_mul_of_nonneg_left b p.le
    _ = 2 := by field_simp

theorem split (h0 : 0 < K) (h1 : K < 1) {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 2) {m : ℕ} (hz : ∀ i < m, u i = 0) :
    (1 - K) * ∑' i, K ^ i * u i
      = K ^ m * ((1 - K) * u m) + K ^ (m + 1) * ((1 - K) * ∑' j, K ^ j * u (j + (m + 1))) := by
  have s := summ h0 h1 hu
  rw [← s.sum_add_tsum_nat_add (m + 1), sum_range_succ, sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi), mul_zero]]
  have : ∀ j, K ^ (j + (m + 1)) * u (j + (m + 1)) = K ^ (m + 1) * (K ^ j * u (j + (m + 1))) := fun j => by ring
  simp_rw [this]
  rw [tsum_mul_left]; ring

theorem tailN (h0 : 0 < K) (h1 : K < 1) {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 2) (r : ℕ) :
    |(1 - K) * ∑ i ∈ range r, K ^ i * u i| ≤ 2 * (1 - K ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have p : 0 ≤ (1 - K) * K ^ r := mul_nonneg (by linarith) (pow_pos h0 r).le
    have a : |(1 - K) * K ^ r * u r| ≤ (1 - K) * K ^ r * 2 := by
      rw [abs_mul, abs_of_nonneg p]; exact mul_le_mul_of_nonneg_left (hu r) p
    calc |(1 - K) * ∑ i ∈ range (r + 1), K ^ i * u i|
        = |(1 - K) * ∑ i ∈ range r, K ^ i * u i + (1 - K) * K ^ r * u r| := by rw [sum_range_succ]; ring_nf
      _ ≤ 2 * (1 - K ^ r) + (1 - K) * K ^ r * 2 := (abs_add_le _ _).trans (add_le_add ih a)
      _ = 2 * (1 - K ^ (r + 1)) := by ring

theorem splitN {u : ℕ → ℝ} {m : ℕ} (hz : ∀ i < m, u i = 0) (r : ℕ) :
    (1 - K) * ∑ i ∈ range (m + 1 + r), K ^ i * u i
      = K ^ m * ((1 - K) * u m) + K ^ (m + 1) * ((1 - K) * ∑ j ∈ range r, K ^ j * u (m + 1 + j)) := by
  rw [sum_range_add, sum_range_succ, sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi), mul_zero]]
  have : ∀ j, K ^ (m + 1 + j) * u (m + 1 + j) = K ^ (m + 1) * (K ^ j * u (m + 1 + j)) := fun j => by ring
  simp_rw [this]
  rw [← mul_sum]; ring

theorem geo (h0 : 0 < K) (h1 : K < 1) (c : ℝ) : (1 - K) * ∑' j : ℕ, K ^ j * c = c := by
  have p : (1 : ℝ) - K ≠ 0 := by linarith
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0.le h1]; field_simp

theorem geoN (c : ℝ) (r : ℕ) : (1 - K) * ∑ j ∈ range r, K ^ j * c = c * (1 - K ^ r) := by
  rw [← sum_mul, ← mul_assoc, mul_neg_geom_sum]; ring

/-! ### One direction of two roads -/

theorem diff_two (s t : Road D) (k : Fin D) (i : ℕ) : |s.sign i k - t.sign i k| ≤ 2 := by
  rcases s.unit i k with a | a <;> rcases t.unit i k with b | b <;> rw [a, b] <;> norm_num

theorem diff_eq (s t : Road D) (k : Fin D) (i : ℕ) (h : s.sign i k ≠ t.sign i k) : |s.sign i k - t.sign i k| = 2 := by
  rcases s.unit i k with a | a <;> rcases t.unit i k with b | b <;> rw [a, b] at h ⊢ <;> first | exact absurd rfl h | norm_num

theorem unit_abs (s : Road D) (k : Fin D) (i : ℕ) : |s.sign i k| ≤ 2 := by
  rcases s.unit i k with a | a <;> rw [a] <;> norm_num

theorem place_sub (h0 : 0 < K) (h1 : K < 1) (s t : Road D) (k : Fin D) :
    place K s k - place K t k = (1 - K) * ∑' i, K ^ i * (s.sign i k - t.sign i k) := by
  have a := summ h0 h1 (unit_abs s k)
  have b := summ h0 h1 (unit_abs t k)
  unfold place; rw [← mul_sub, ← a.tsum_sub b]; simp_rw [mul_sub]

theorem stop_sub (n : ℕ) (s t : Road D) (k : Fin D) :
    stop n K s k - stop n K t k = (1 - K) * ∑ i ∈ range n, K ^ i * (s.sign i k - t.sign i k) := by
  unfold stop; rw [← mul_sub, ← sum_sub_distrib]; simp_rw [mul_sub]

/-! ### The body: how near and how far two roads can be -/

/-- **The rooms.** Roads that share m letters stay in one room, 2 K^m wide. -/
theorem in_one_room (h0 : 0 < K) (h1 : K < 1) {m : ℕ} {s t : Road D} (h : ∀ i < m, s.sign i = t.sign i) :
    dist (place K s) (place K t) ≤ 2 * K ^ m := by
  have pm := pow_pos h0 m
  refine (dist_pi_le_iff (by positivity)).mpr fun k => ?_
  rw [Real.dist_eq, place_sub h0 h1]
  have hz : ∀ i < m, s.sign i k - t.sign i k = 0 := fun i hi => by rw [h i hi, sub_self]
  rw [split h0 h1 (diff_two s t k) hz]
  have a := diff_two s t k m
  have b := tail h0 h1 (fun j => diff_two s t k (j + (m + 1)))
  have p1 : 0 < K ^ (m + 1) := pow_pos h0 _
  rw [abs_le] at a b ⊢
  have q : 0 < 1 - K := by linarith
  have a1 := mul_le_mul_of_nonneg_left a.1 (mul_pos pm q).le
  have a2 := mul_le_mul_of_nonneg_left a.2 (mul_pos pm q).le
  have b1 := mul_le_mul_of_nonneg_left b.1 p1.le
  have b2 := mul_le_mul_of_nonneg_left b.2 p1.le
  have e : K ^ (m + 1) = K ^ m * K := pow_succ K m
  constructor <;> nlinarith

/-- **The space between.** Roads that part after m letters are at least this far apart. -/
theorem apart (h0 : 0 < K) (h1 : K < 1) {m : ℕ} {s t : Road D} (h : Part m s t) :
    2 * K ^ m * (1 - 2 * K) ≤ dist (place K s) (place K t) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h.2
  refine le_trans ?_ (dist_le_pi_dist _ _ k)
  rw [Real.dist_eq, place_sub h0 h1]
  have hz : ∀ i < m, s.sign i k - t.sign i k = 0 := fun i hi => by rw [h.1 i hi, sub_self]
  rw [split h0 h1 (diff_two s t k) hz]
  have b := tail h0 h1 (fun j => diff_two s t k (j + (m + 1)))
  have pm := pow_pos h0 m
  have p1 : 0 < K ^ (m + 1) := pow_pos h0 _
  have q : 0 < 1 - K := by linarith
  have a : |K ^ m * ((1 - K) * (s.sign m k - t.sign m k))| = 2 * K ^ m * (1 - K) := by
    rw [abs_mul, abs_mul, abs_of_pos pm, abs_of_pos q, diff_eq s t k m hk]; ring
  have c : |K ^ (m + 1) * ((1 - K) * ∑' j, K ^ j * (s.sign (j + (m + 1)) k - t.sign (j + (m + 1)) k))| ≤ K ^ (m + 1) * 2 := by
    rw [abs_mul, abs_of_pos p1]; exact mul_le_mul_of_nonneg_left b p1.le
  have tri := abs_sub_abs_le_abs_sub (K ^ m * ((1 - K) * (s.sign m k - t.sign m k)))
    (-(K ^ (m + 1) * ((1 - K) * ∑' j, K ^ j * (s.sign (j + (m + 1)) k - t.sign (j + (m + 1)) k))))
  rw [abs_neg, sub_neg_eq_add, a] at tri
  have e : K ^ (m + 1) = K ^ m * K := pow_succ K m
  nlinarith

/-! ### Roads that reach these limits -/

/-- A road that moves only in one direction and holds still in a second one. -/
noncomputable def line (k₀ k₁ : Fin D) (hk : k₁ ≠ k₀) (w : ℝ) (hw : w = 1 ∨ w = -1) (a : ℕ → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    Road D where
  sign i k := if k = k₀ then a i else if k = k₁ then w else 1
  unit i k := by split_ifs <;> [exact ha i; exact hw; exact Or.inl rfl]
  rule i h := by
    have := congrFun h k₁
    simp only [Pi.neg_apply, hk, ite_false, ite_true] at this
    rcases hw with r | r <;> rw [r] at this <;> norm_num at this

/-- Every sign the same. -/
def same (_ : ℕ) : ℝ := 1
/-- The same up to letter m, and from there on the other sign. -/
noncomputable def turnAt (m i : ℕ) : ℝ := if i < m then 1 else -1

theorem same_unit (i : ℕ) : same i = 1 ∨ same i = -1 := Or.inl rfl
theorem turnAt_unit (m i : ℕ) : turnAt m i = 1 ∨ turnAt m i = -1 := by unfold turnAt; split_ifs <;> simp

/-- One letter m of its own, and then back. -/
noncomputable def lone (m i : ℕ) : ℝ := if i = m then -1 else 1
theorem lone_unit (m i : ℕ) : lone m i = 1 ∨ lone m i = -1 := by unfold lone; split_ifs <;> simp

theorem exists_two (hD : 2 ≤ D) : ∃ k₀ k₁ : Fin D, k₁ ≠ k₀ :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

theorem exists_open {k₁ : Fin D} (c : Fin D → ℝ) : ∃ w : ℝ, (w = 1 ∨ w = -1) ∧ w ≠ c k₁ := by
  by_cases h : c k₁ = 1
  · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  · exact ⟨1, Or.inl rfl, fun e => h e.symm⟩

/-- **The farthest pair.** Even with one door `c` closed at home, two lawful roads that part after m letters
stand 2 K^m apart. -/
theorem farthest (hD : 2 ≤ D) (h0 : 0 < K) (h1 : K < 1) (c : Fin D → ℝ) (m : ℕ) :
    ∃ s t : Road D, s.sign 0 ≠ c ∧ t.sign 0 ≠ c ∧ Part m s t ∧ dist (place K s) (place K t) = 2 * K ^ m ∧
      ∀ n, m < n → dist (stop n K s) (stop n K t) = 2 * (K ^ m - K ^ n) := by
  obtain ⟨k₀, k₁, hk⟩ := exists_two hD
  obtain ⟨w, hw, hc⟩ := exists_open (k₁ := k₁) c
  set s := line k₀ k₁ hk w hw same same_unit with hs
  set t := line k₀ k₁ hk w hw (turnAt m) (turnAt_unit m) with ht
  have sv : ∀ i k, s.sign i k = if k = k₀ then 1 else if k = k₁ then w else 1 := fun i k => rfl
  have tv : ∀ i k, t.sign i k = if k = k₀ then turnAt m i else if k = k₁ then w else 1 := fun i k => rfl
  have d0 : ∀ i, s.sign i k₀ - t.sign i k₀ = if i < m then 0 else 2 := fun i => by
    rw [sv, tv, ite_eq_left rfl, ite_eq_left rfl]; unfold turnAt; split_ifs <;> norm_num
  have dk : ∀ i k, k ≠ k₀ → s.sign i k - t.sign i k = 0 := fun i k h => by rw [sv, tv, ite_eq_right h, ite_eq_right h, sub_self]
  have P : Part m s t := by
    refine ⟨fun i hi => funext fun k => ?_, fun h => ?_⟩
    · by_cases hh : k = k₀
      · have := d0 i; rw [ite_eq_left hi] at this; rw [hh]; linarith
      · linarith [dk i k hh]
    · have := d0 m; rw [ite_eq_right (lt_irrefl m), h, sub_self] at this; norm_num at this
  have hz : ∀ i < m, s.sign i k₀ - t.sign i k₀ = 0 := fun i hi => by rw [d0, ite_eq_left hi]
  have dm : s.sign m k₀ - t.sign m k₀ = 2 := by rw [d0, ite_eq_right (lt_irrefl m)]
  refine ⟨s, t, fun h => hc ?_, fun h => hc ?_, P, le_antisymm (in_one_room h0 h1 P.1) ?_, fun n hn => ?_⟩
  · have := congrFun h k₁; rwa [sv, ite_eq_right hk, ite_eq_left rfl] at this
  · have := congrFun h k₁; rwa [tv, ite_eq_right hk, ite_eq_left rfl] at this
  · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ k₀)
    have ts : ∀ j, s.sign (j + (m + 1)) k₀ - t.sign (j + (m + 1)) k₀ = 2 := fun j => by rw [d0, ite_eq_right (by omega)]
    rw [Real.dist_eq, place_sub h0 h1, split h0 h1 (diff_two s t k₀) hz, dm]
    simp_rw [ts]
    rw [geo h0 h1, abs_of_nonneg] <;> [ring; (have := pow_pos h0 m; have := pow_pos h0 (m + 1); nlinarith)]
  · obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
    have ts : ∀ j, s.sign (m + 1 + j) k₀ - t.sign (m + 1 + j) k₀ = 2 := fun j => by rw [d0, ite_eq_right (by omega)]
    have v : stop (m + 1 + r) K s k₀ - stop (m + 1 + r) K t k₀ = 2 * (K ^ m - K ^ (m + 1 + r)) := by
      rw [stop_sub, splitN hz, dm]; simp_rw [ts]; rw [geoN]; ring
    have pos : 0 ≤ 2 * (K ^ m - K ^ (m + 1 + r)) := by
      have := pow_le_pow_of_le_one h0.le h1.le (show m ≤ m + 1 + r by omega); linarith
    refine le_antisymm ((dist_pi_le_iff pos).mpr fun k => ?_) ?_
    · by_cases hh : k = k₀
      · rw [hh, Real.dist_eq, v, abs_of_nonneg pos]
      · rw [Real.dist_eq, stop_sub]; simp_rw [dk _ k hh]; simpa using pos
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ k₀); rw [Real.dist_eq, v, abs_of_nonneg pos]

/-- **The nearest pair.** Two lawful roads that part after m letters and then lean toward each other. -/
theorem nearest (hD : 2 ≤ D) (h0 : 0 < K) (h1 : K < 1) (c : Fin D → ℝ) (m : ℕ) :
    ∃ s t : Road D, s.sign 0 ≠ c ∧ t.sign 0 ≠ c ∧ Part m s t ∧
      dist (place K s) (place K t) = |2 * K ^ m * (1 - 2 * K)| ∧
      ∀ n, m < n → dist (stop n K s) (stop n K t) = |2 * K ^ m * (1 - 2 * K) + 2 * K ^ n| := by
  obtain ⟨k₀, k₁, hk⟩ := exists_two hD
  obtain ⟨w, hw, hc⟩ := exists_open (k₁ := k₁) c
  set s := line k₀ k₁ hk w hw (turnAt (m + 1)) (turnAt_unit _) with hs
  set t := line k₀ k₁ hk w hw (lone m) (lone_unit m) with ht
  have sv : ∀ i k, s.sign i k = if k = k₀ then turnAt (m + 1) i else if k = k₁ then w else 1 := fun i k => rfl
  have tv : ∀ i k, t.sign i k = if k = k₀ then lone m i else if k = k₁ then w else 1 := fun i k => rfl
  have d0 : ∀ i, s.sign i k₀ - t.sign i k₀ = if i < m then 0 else if i = m then 2 else -2 := fun i => by
    rw [sv, tv, ite_eq_left rfl, ite_eq_left rfl]; unfold turnAt lone
    split_ifs <;> first | omega | norm_num
  have dk : ∀ i k, k ≠ k₀ → s.sign i k - t.sign i k = 0 := fun i k h => by rw [sv, tv, ite_eq_right h, ite_eq_right h, sub_self]
  have hz : ∀ i < m, s.sign i k₀ - t.sign i k₀ = 0 := fun i hi => by rw [d0, ite_eq_left hi]
  have dm : s.sign m k₀ - t.sign m k₀ = 2 := by rw [d0, ite_eq_right (lt_irrefl m), ite_eq_left rfl]
  have P : Part m s t := by
    refine ⟨fun i hi => funext fun k => ?_, fun h => ?_⟩
    · by_cases hh : k = k₀
      · rw [hh]; linarith [hz i hi]
      · linarith [dk i k hh]
    · rw [h, sub_self] at dm; norm_num at dm
  refine ⟨s, t, fun h => hc ?_, fun h => hc ?_, P, ?_, fun n hn => ?_⟩
  · have := congrFun h k₁; rwa [sv, ite_eq_right hk, ite_eq_left rfl] at this
  · have := congrFun h k₁; rwa [tv, ite_eq_right hk, ite_eq_left rfl] at this
  · have ts : ∀ j, s.sign (j + (m + 1)) k₀ - t.sign (j + (m + 1)) k₀ = -2 := fun j => by
      rw [d0, ite_eq_right (by omega), ite_eq_right (by omega)]
    have v : place K s k₀ - place K t k₀ = 2 * K ^ m * (1 - 2 * K) := by
      rw [place_sub h0 h1, split h0 h1 (diff_two s t k₀) hz, dm]; simp_rw [ts]; rw [geo h0 h1]; ring
    refine le_antisymm ((dist_pi_le_iff (abs_nonneg _)).mpr fun k => ?_) ?_
    · by_cases hh : k = k₀
      · rw [hh, Real.dist_eq, v]
      · rw [Real.dist_eq, place_sub h0 h1]; simp_rw [dk _ k hh]; simp only [mul_zero, tsum_zero, abs_zero]; exact abs_nonneg _
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ k₀); rw [Real.dist_eq, v]
  · obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
    have ts : ∀ j, s.sign (m + 1 + j) k₀ - t.sign (m + 1 + j) k₀ = -2 := fun j => by
      rw [d0, ite_eq_right (by omega), ite_eq_right (by omega)]
    have v : stop (m + 1 + r) K s k₀ - stop (m + 1 + r) K t k₀ = 2 * K ^ m * (1 - 2 * K) + 2 * K ^ (m + 1 + r) := by
      rw [stop_sub, splitN hz, dm]; simp_rw [ts]; rw [geoN]; ring
    refine le_antisymm ((dist_pi_le_iff (abs_nonneg _)).mpr fun k => ?_) ?_
    · by_cases hh : k = k₀
      · rw [hh, Real.dist_eq, v]
      · rw [Real.dist_eq, stop_sub]; simp_rw [dk _ k hh]; simp only [mul_zero, sum_const_zero, abs_zero]; exact abs_nonneg _
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ k₀); rw [Real.dist_eq, v]

/-! ### Roads that have stopped -/

theorem in_one_room_stop (h0 : 0 < K) (h1 : K < 1) {m n : ℕ} (hn : m ≤ n) {s t : Road D} (h : ∀ i < m, s.sign i = t.sign i) :
    dist (stop n K s) (stop n K t) ≤ 2 * (K ^ m - K ^ n) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + r := ⟨n - m, by omega⟩
  have pm := pow_pos h0 m
  have q : K ^ r ≤ 1 := pow_le_one₀ h0.le h1.le
  have e : 2 * (K ^ m - K ^ (m + r)) = K ^ m * (2 * (1 - K ^ r)) := by rw [pow_add]; ring
  rw [e]
  refine (dist_pi_le_iff (mul_nonneg pm.le (by linarith))).mpr fun k => ?_
  rw [Real.dist_eq, stop_sub, sum_range_add,
    sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi), sub_self, mul_zero], zero_add]
  have : ∀ j, K ^ (m + j) * (s.sign (m + j) k - t.sign (m + j) k) = K ^ m * (K ^ j * (s.sign (m + j) k - t.sign (m + j) k)) :=
    fun j => by ring
  simp_rw [this]
  rw [← mul_sum, mul_left_comm, abs_mul, abs_of_pos pm]
  exact mul_le_mul_of_nonneg_left (tailN h0 h1 (fun j => diff_two s t k (m + j)) r) pm.le

theorem apart_stop (h0 : 0 < K) (h1 : K < 1) {m n : ℕ} (hn : m < n) {s t : Road D} (h : Part m s t) :
    2 * K ^ m * (1 - 2 * K) + 2 * K ^ n ≤ dist (stop n K s) (stop n K t) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h.2
  refine le_trans ?_ (dist_le_pi_dist _ _ k)
  rw [Real.dist_eq, stop_sub]
  have hz : ∀ i < m, s.sign i k - t.sign i k = 0 := fun i hi => by rw [h.1 i hi, sub_self]
  rw [splitN hz]
  have pm := pow_pos h0 m
  have p1 : 0 < K ^ (m + 1) := pow_pos h0 _
  have q : 0 < 1 - K := by linarith
  have a : |K ^ m * ((1 - K) * (s.sign m k - t.sign m k))| = 2 * K ^ m * (1 - K) := by
    rw [abs_mul, abs_mul, abs_of_pos pm, abs_of_pos q, diff_eq s t k m hk]; ring
  have c : |K ^ (m + 1) * ((1 - K) * ∑ j ∈ range r, K ^ j * (s.sign (m + 1 + j) k - t.sign (m + 1 + j) k))|
      ≤ K ^ (m + 1) * (2 * (1 - K ^ r)) := by
    rw [abs_mul, abs_of_pos p1]
    exact mul_le_mul_of_nonneg_left (tailN h0 h1 (fun j => diff_two s t k (m + 1 + j)) r) p1.le
  have tri := abs_sub_abs_le_abs_sub (K ^ m * ((1 - K) * (s.sign m k - t.sign m k)))
    (-(K ^ (m + 1) * ((1 - K) * ∑ j ∈ range r, K ^ j * (s.sign (m + 1 + j) k - t.sign (m + 1 + j) k))))
  rw [abs_neg, sub_neg_eq_add, a] at tri
  have e : K ^ (m + 1) = K ^ m * K := pow_succ K m
  have e2 : K ^ (m + 1 + r) = K ^ (m + 1) * K ^ r := pow_add K (m + 1) r
  rw [e2]; nlinarith

/-! ### The breath -/

/-- The narrowest space of a road of `n` letters that may still grow. -/
noncomputable def space (n : ℕ) (K : ℝ) : ℝ := 2 * K ^ (n - 1) * (1 - 3 * K)

/-- The breath of the living road. -/
noncomputable def breath (n : ℕ) : ℝ := ((n : ℝ) - 1) / (3 * n)

theorem key_strict (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≠ 1) :
    ((m + 1 : ℕ) + 1 : ℝ) * x ^ (m + 1) < 1 + (m + 1 : ℕ) * x ^ (m + 2) := by
  induction m with
  | zero =>
    have : 0 < (x - 1) ^ 2 := by have := sub_ne_zero.mpr h1; positivity
    norm_num; nlinarith
  | succ m ih =>
    have h : 0 ≤ ((m : ℝ) + 2) * x ^ (m + 1) * (x - 1) ^ 2 := by positivity
    have e : 1 + ((m : ℝ) + 1 + 1) * x ^ (m + 1 + 2) - ((m : ℝ) + 1 + 1 + 1) * x ^ (m + 1 + 1)
        = (1 + ((m : ℝ) + 1) * x ^ (m + 2) - ((m : ℝ) + 1 + 1) * x ^ (m + 1))
          + ((m : ℝ) + 2) * x ^ (m + 1) * (x - 1) ^ 2 := by ring
    push_cast at ih ⊢
    linarith

/-- **The formula of the breath.** For every road of at least two letters that may still grow,
no breath leaves a wider narrowest space than `(n - 1) / (3n)`, and every other breath leaves a narrower one. -/
theorem breath_is_best {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) (hne : K ≠ breath n) :
    space n K < space n (breath n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hb : breath (m + 2) = ((m : ℝ) + 1) / (3 * (m + 2)) := by
    unfold breath; push_cast; ring_nf
  have h0 : 0 < breath (m + 2) := by rw [hb]; positivity
  have hx : 0 ≤ K / breath (m + 2) := by positivity
  have h1 : K / breath (m + 2) ≠ 1 := by
    intro h; exact hne ((div_eq_one_iff_eq h0.ne').mp h)
  have k := key_strict m hx h1
  set b := breath (m + 2) with hbd
  set x := K / b with hxd
  have hKx : K = x * b := by rw [hxd]; field_simp
  have h3 : 3 * b * ((m : ℝ) + 2) = m + 1 := by rw [hb]; field_simp
  have hp : 0 < b ^ (m + 1) := by positivity
  have e : space (m + 2) K * ((m : ℝ) + 2) = 2 * b ^ (m + 1) * (((m : ℝ) + 2) * x ^ (m + 1) - (m + 1) * x ^ (m + 2)) := by
    have : m + 2 - 1 = m + 1 := by omega
    rw [space, this, hKx, mul_pow]
    linear_combination (-2 * x ^ (m + 1) * b ^ (m + 1) * x) * h3
  have e1 : space (m + 2) b * ((m : ℝ) + 2) = 2 * b ^ (m + 1) := by
    have : m + 2 - 1 = m + 1 := by omega
    rw [space, this]
    linear_combination (-2 * b ^ (m + 1)) * h3
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  push_cast at k
  have : space (m + 2) K * ((m : ℝ) + 2) < space (m + 2) b * ((m : ℝ) + 2) := by
    rw [e, e1]; nlinarith
  exact lt_of_mul_lt_mul_right this hm.le

/-- What the living road keeps open is one letter's share of the finished room. -/
theorem kept_open {n : ℕ} (hn : 1 ≤ n) : (1 / 3 : ℝ) - breath n = (1 / n) * (1 / 3) := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold breath; field_simp; ring

/-- Twenty-two letters: the breath is 7/22, and two rooms leave 8/22 between them. -/
theorem twenty_two : breath 22 = 7 / 22 ∧ 1 - 2 * breath 22 = 8 / 22 := by
  unfold breath; norm_num

theorem powers {K : ℝ} (h1 : 1 / 3 ≤ K) (h2 : K ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    K ^ n - (1 / 3) ^ n ≤ K - 1 / 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have a : (0 : ℝ) ≤ (1 / 3) ^ n := by positivity
    have b : ((1 : ℝ) / 3) ^ n ≤ 1 / 3 := by
      calc ((1 : ℝ) / 3) ^ n ≤ (1 / 3) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ = 1 / 3 := by norm_num
    have e : K ^ (n + 1) - (1 / 3) ^ (n + 1) = K * (K ^ n - (1 / 3) ^ n) + (1 / 3) ^ n * (K - 1 / 3) := by ring
    rw [e]
    have c1 : K * (K ^ n - (1 / 3) ^ n) ≤ K * (K - 1 / 3) := mul_le_mul_of_nonneg_left ih (by linarith)
    have c2 : K * (K - 1 / 3) ≤ 1 / 2 * (K - 1 / 3) := mul_le_mul_of_nonneg_right h2 (by linarith)
    have c3 : (1 / 3 : ℝ) ^ n * (K - 1 / 3) ≤ 1 / 3 * (K - 1 / 3) := mul_le_mul_of_nonneg_right b (by linarith)
    linarith

/-- A road that has stopped at `n` letters: at a breath of 1/3 all its spaces are equal. -/
theorem finished_equal {n : ℕ} (hn : 2 ≤ n) :
    (∀ d ≤ n - 2, 2 * (1 / 3 : ℝ) ^ d * (1 - 3 * (1 / 3) + 2 * (1 / 3) ^ (n - d)) = 4 / 3 ^ n) ∧
      2 * (1 / 3 : ℝ) ^ (n - 1) * (1 - 1 / 3) = 4 / 3 ^ n := by
  constructor
  · intro d hd
    have h : (1 / 3 : ℝ) ^ d * (1 / 3) ^ (n - d) = (1 / 3) ^ n := by
      rw [← pow_add]; congr 1; omega
    have e : (1 / 3 : ℝ) ^ n = 1 / 3 ^ n := by rw [div_pow, one_pow]
    calc _ = 4 * ((1 / 3 : ℝ) ^ d * (1 / 3) ^ (n - d)) := by ring
      _ = 4 / 3 ^ n := by rw [h, e]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : (1 / 3 : ℝ) ^ m = 1 / 3 ^ m := by rw [div_pow, one_pow]
    simp only [Nat.add_sub_cancel]
    rw [e, pow_succ]; field_simp; norm_num

/-- And no other breath up to one half does as well: one of its spaces is narrower. -/
theorem finished_best {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) (h2 : K ≤ 1 / 2) (hne : K ≠ 1 / 3) :
    2 * K ^ (n - 1) * (1 - K) < 4 / 3 ^ n ∨ 2 * (1 - 3 * K + 2 * K ^ n) < 4 / 3 ^ n := by
  have e : (4 : ℝ) / 3 ^ n = 4 * (1 / 3) ^ n := by rw [div_pow, one_pow]; ring
  rcases lt_or_gt_of_ne hne with h | h
  · left
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : m + 2 - 1 = m + 1 := by omega
    rw [this, e]
    have p : K ^ m ≤ (1 / 3 : ℝ) ^ m := pow_le_pow_left₀ hK h.le m
    have q : K * (1 - K) < 1 / 3 * (2 / 3) := by nlinarith
    have q0 : 0 ≤ K * (1 - K) := by nlinarith
    have r0 : (0 : ℝ) < (1 / 3) ^ m := by positivity
    calc 2 * K ^ (m + 1) * (1 - K) = 2 * (K ^ m * (K * (1 - K))) := by ring
      _ ≤ 2 * ((1 / 3) ^ m * (K * (1 - K))) := by nlinarith [mul_le_mul_of_nonneg_right p q0]
      _ < 2 * ((1 / 3) ^ m * (1 / 3 * (2 / 3))) := by nlinarith [mul_lt_mul_of_pos_left q r0]
      _ = 4 * (1 / 3) ^ (m + 2) := by ring
  · right
    have p := powers h.le h2 (show 1 ≤ n by omega)
    rw [e]; linarith


/-! ### The body and the breath together -/

/-- `g` is a space between two distances: one pair of roads parts after m letters, with m below n,
and another pair still shares one letter more. All four roads are lawful, and none begins with the closed door `c`. -/
def Gap (n : ℕ) (K : ℝ) (c : Fin D → ℝ) (g : ℝ) : Prop :=
  ∃ m < n, ∃ s t s' t' : Road D, (s.sign 0 ≠ c ∧ t.sign 0 ≠ c ∧ s'.sign 0 ≠ c ∧ t'.sign 0 ≠ c) ∧
    Part m s t ∧ (∀ i < m + 1, s'.sign i = t'.sign i) ∧
    g = dist (place K s) (place K t) - dist (place K s') (place K t')

/-- The same for roads that have stopped at n letters. Here the distances themselves count too:
two different places must also be told apart. -/
def GapStop (n : ℕ) (K : ℝ) (c : Fin D → ℝ) (g : ℝ) : Prop :=
  (∃ m, m + 1 < n ∧ ∃ s t s' t' : Road D, (s.sign 0 ≠ c ∧ t.sign 0 ≠ c ∧ s'.sign 0 ≠ c ∧ t'.sign 0 ≠ c) ∧
    Part m s t ∧ (∀ i < m + 1, s'.sign i = t'.sign i) ∧
    g = dist (stop n K s) (stop n K t) - dist (stop n K s') (stop n K t')) ∨
  ∃ m < n, ∃ s t : Road D, (s.sign 0 ≠ c ∧ t.sign 0 ≠ c) ∧ Part m s t ∧ g = dist (stop n K s) (stop n K t)

/-- For 1 - 3K at least 0, every space is at least the one in the formula. -/
theorem gap_ge {n : ℕ} (h0 : 0 < K) (h1 : K ≤ 1 / 3) {c : Fin D → ℝ} {g : ℝ} (h : Gap n K c g) : space n K ≤ g := by
  obtain ⟨m, hm, s, t, s', t', -, P, Q, rfl⟩ := h
  have a := apart h0 (by linarith) P
  have b := in_one_room h0 (by linarith) Q
  have p : K ^ (n - 1) ≤ K ^ m := pow_le_pow_of_le_one h0.le (by linarith) (by omega)
  have e : K ^ (m + 1) = K ^ m * K := pow_succ K m
  unfold space
  nlinarith [mul_le_mul_of_nonneg_right p (show 0 ≤ 1 - 3 * K by linarith)]

/-- And that space really occurs, between lawful roads. -/
theorem gap_occurs (hD : 2 ≤ D) {n : ℕ} (hn : 1 ≤ n) (h0 : 0 < K) (h1 : K ≤ 1 / 2) (c : Fin D → ℝ) :
    Gap n K c (space n K) := by
  obtain ⟨s, t, a, b, P, d, -⟩ := nearest hD h0 (by linarith) c (n - 1)
  obtain ⟨s', t', a', b', P', d', -⟩ := farthest hD h0 (by linarith) c (n - 1 + 1)
  refine ⟨n - 1, by omega, s, t, s', t', ⟨a, b, a', b'⟩, P, P'.1, ?_⟩
  have p := pow_pos h0 (n - 1)
  rw [d, d', abs_of_nonneg (mul_nonneg (by positivity) (by linarith)), pow_succ]; unfold space; ring

/-- **The living road, from the ground up.** In two or more directions, with one door closed at home, look at the first
n letters of roads without end. At K = (n - 1)/(3n) every space between two kinds of distance is at least
`space n (breath n)`, and this one occurs. At every other K between 0 and 1 some space is narrower. -/
theorem the_living_road (hD : 2 ≤ D) {n : ℕ} (hn : 2 ≤ n) (c : Fin D → ℝ) :
    (∀ g, Gap n (breath n) c g → space n (breath n) ≤ g) ∧ Gap n (breath n) c (space n (breath n)) ∧
      ∀ K, 0 < K → K < 1 → K ≠ breath n → ∃ g, Gap n K c g ∧ g < space n (breath n) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have b0 : 0 < breath n := by unfold breath; exact div_pos (by linarith) (by linarith)
  have b1 : breath n ≤ 1 / 3 := by unfold breath; rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨fun g h => gap_ge b0 b1 h, gap_occurs hD (by omega) b0 (by linarith) c, fun K h0 h1 hne => ?_⟩
  by_cases h2 : K ≤ 1 / 2
  · exact ⟨_, gap_occurs hD (by omega) h0 h2 c, breath_is_best hn h0.le hne⟩
  · have pos : 0 ≤ space n (breath n) := by
      unfold space; exact mul_nonneg (by positivity) (by linarith)
    push Not at h2
    obtain ⟨s, t, a, b, P, d, -⟩ := nearest hD h0 h1 c 0
    obtain ⟨s', t', a', b', P', d', -⟩ := farthest hD h0 h1 c (0 + 1)
    refine ⟨_, ⟨0, by omega, s, t, s', t', ⟨a, b, a', b'⟩, P, P'.1, rfl⟩, lt_of_lt_of_le ?_ pos⟩
    rw [d, d', abs_of_nonpos (by simp only [pow_zero]; linarith)]; simp only [pow_zero, zero_add, pow_one]; linarith

/-- **The finished road, from the ground up.** For roads that stop at n letters every space is at least 4/3^n at K = 1/3,
and at every other K up to 1/2 some space is narrower. -/
theorem the_finished_road (hD : 2 ≤ D) {n : ℕ} (hn : 2 ≤ n) (c : Fin D → ℝ) :
    (∀ g, GapStop n (1 / 3) c g → 4 / 3 ^ n ≤ g) ∧ GapStop n (1 / 3) c (4 / 3 ^ n) ∧
      ∀ K, 0 < K → K ≤ 1 / 2 → K ≠ 1 / 3 → ∃ g, GapStop n K c g ∧ g < 4 / 3 ^ n := by
  have e : (4 : ℝ) / 3 ^ n = 4 * (1 / 3) ^ n := by rw [div_pow, one_pow]; ring
  have last : ∀ K : ℝ, 0 < K → K ≤ 1 / 2 → GapStop n K c (2 * K ^ (n - 1) * (1 - K)) := fun K h0 h1 => by
    obtain ⟨s, t, a, b, P, -, d⟩ := nearest hD h0 (by linarith) c (n - 1)
    refine Or.inr ⟨n - 1, by omega, s, t, ⟨a, b⟩, P, ?_⟩
    have p := pow_pos h0 (n - 1)
    have q : K ^ n = K ^ (n - 1) * K := by rw [← pow_succ]; congr 1; omega
    rw [d n (by omega), abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)), q]; ring
  refine ⟨fun g h => ?_, ?_, fun K h0 h2 hne => ?_⟩
  · rw [e]
    rcases h with ⟨m, hm, s, t, s', t', -, P, Q, rfl⟩ | ⟨m, hm, s, t, -, P, rfl⟩
    · have a := apart_stop (K := 1 / 3) (by norm_num) (by norm_num) (show m < n by omega) P
      have b := in_one_room_stop (K := 1 / 3) (by norm_num) (by norm_num) (show m + 1 ≤ n by omega) Q
      rw [pow_succ] at b; linarith
    · have a := apart_stop (K := 1 / 3) (by norm_num) (by norm_num) hm P
      have p : (1 / 3 : ℝ) ^ (n - 1) ≤ (1 / 3) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have q : (1 / 3 : ℝ) ^ n = (1 / 3) ^ (n - 1) * (1 / 3) := by rw [← pow_succ]; congr 1; omega
      linarith
  · have := last (1 / 3) (by norm_num) (by norm_num)
    rwa [(finished_equal hn).2] at this
  · rcases finished_best hn h0.le h2 hne with h | h
    · exact ⟨_, last K h0 h2, h⟩
    · obtain ⟨s, t, a, b, P, -, d⟩ := nearest hD h0 (by linarith) c 0
      obtain ⟨s', t', a', b', P', -, d'⟩ := farthest hD h0 (by linarith) c (0 + 1)
      refine ⟨_, Or.inl ⟨0, by omega, s, t, s', t', ⟨a, b, a', b'⟩, P, P'.1, rfl⟩, ?_⟩
      have p := pow_pos h0 n
      rw [d n (by omega), d' n (by omega), abs_of_nonneg (by simp only [pow_zero]; linarith)]
      simp only [pow_zero, zero_add, pow_one]; linarith

/-! ### The white road -/

/-- The road that uses the hidden letter once: it takes a door `a`, turns straight back, and then keeps on.
It breaks the walking rule at its second step, so it is not a `Road`. -/
def white (a : Fin D → ℝ) (i : ℕ) : Fin D → ℝ := if i = 0 then a else -a

/-- It really turns straight back, and only once. -/
theorem white_turns (a : Fin D → ℝ) : white a 1 = -white a 0 ∧ ∀ i, 1 ≤ i → white a (i + 1) = white a i := by
  refine ⟨by simp [white], fun i hi => ?_⟩
  have : i ≠ 0 := by omega
  simp [white, this]

/-- **The white road.** It ends on the straight line between its first door and HOME, 1 - 2K from HOME,
where the wall of the whole cube is 1 from HOME. -/
theorem white_road (h0 : 0 < K) (h1 : K < 1) (a : Fin D → ℝ) (ha : ∀ k, a k = 1 ∨ a k = -1) (k : Fin D) :
    (1 - K) * ∑' i, K ^ i * white a i k = (1 - 2 * K) * a k := by
  have hu : ∀ i, |white a i k| ≤ 2 := fun i => by
    unfold white; split_ifs <;> rcases ha k with h | h <;> simp only [Pi.neg_apply, h] <;> norm_num
  rw [split h0 h1 hu (m := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))]
  have w0 : white a 0 k = a k := by simp [white]
  have wj : ∀ j, white a (j + (0 + 1)) k = -a k := fun j => by simp [white]
  simp_rw [wj]
  rw [geo h0 h1, w0]; ring

/-- **The same eight.** At the breath of 22 letters, what two rooms leave between them, and what is left
between the end of the white road and HOME, are both 1 - 2K = 8/22. -/
theorem the_same_eight (a : Fin D → ℝ) (ha : ∀ k, a k = 1 ∨ a k = -1) (k : Fin D) :
    1 - 2 * breath 22 = 8 / 22 ∧ |(1 - breath 22) * ∑' i, breath 22 ^ i * white a i k| = 8 / 22 := by
  have b := twenty_two.1
  refine ⟨twenty_two.2, ?_⟩
  rw [white_road (by rw [b]; norm_num) (by rw [b]; norm_num) a ha k, twenty_two.2]
  rcases ha k with h | h <;> rw [h] <;> norm_num [abs_of_pos]

/-- When the rooms touch, the white road arrives. -/
theorem white_road_home (a : Fin D → ℝ) (ha : ∀ k, a k = 1 ∨ a k = -1) (k : Fin D) :
    (1 - (1 / 2 : ℝ)) * ∑' i, (1 / 2 : ℝ) ^ i * white a i k = 0 := by
  rw [white_road (by norm_num) (by norm_num) a ha k]; norm_num

/-- **One space.** Look along any one direction. The white roads of two opposite doors end at two points.
HOME, the point 0, is exactly in the middle between them, and the space between them is 1 - 2K of the whole width 2.
So the space between two rooms and the two last stretches home are the same space. -/
theorem one_space (h0 : 0 < K) (h1 : K ≤ 1 / 2) (a : Fin D → ℝ) (ha : ∀ k, a k = 1 ∨ a k = -1) (k : Fin D) :
    ((1 - K) * ∑' i, K ^ i * white a i k) + ((1 - K) * ∑' i, K ^ i * white (-a) i k) = 0 ∧
      |((1 - K) * ∑' i, K ^ i * white a i k) - ((1 - K) * ∑' i, K ^ i * white (-a) i k)| = (1 - 2 * K) * 2 := by
  have hb : ∀ k, (-a) k = 1 ∨ (-a) k = -1 := fun k => by
    rcases ha k with h | h <;> simp [h]
  rw [white_road h0 (by linarith) a ha k, white_road h0 (by linarith) (-a) hb k, Pi.neg_apply]
  refine ⟨by ring, ?_⟩
  have p : 0 ≤ 1 - 2 * K := by linarith
  rcases ha k with h | h <;> rw [h]
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

/-! ### How close our distances come to a tree -/

/-- One direction of a road, seen from the end of its first m letters. -/
theorem from_here (h0 : 0 < K) (h1 : K < 1) (a : Road D) (k : Fin D) (m : ℕ) :
    ∃ r, |r| ≤ 1 ∧ place K a k = (1 - K) * ∑ i ∈ range m, K ^ i * a.sign i k + K ^ m * ((1 - K) * a.sign m k + K * r) := by
  have hu := unit_abs a k
  have S := summ h0 h1 hu
  refine ⟨(1 - K) * ∑' j, K ^ j * a.sign (j + (m + 1)) k, ?_, ?_⟩
  · have b := tail h0 h1 (u := fun j => 2 * a.sign (j + (m + 1)) k) (fun j => by
      rcases a.unit (j + (m + 1)) k with e | e <;> simp only [e] <;> norm_num)
    have e : (1 - K) * ∑' j, K ^ j * (2 * a.sign (j + (m + 1)) k) = 2 * ((1 - K) * ∑' j, K ^ j * a.sign (j + (m + 1)) k) := by
      rw [show (fun j => K ^ j * (2 * a.sign (j + (m + 1)) k)) = fun j => 2 * (K ^ j * a.sign (j + (m + 1)) k) from
        funext fun j => by ring, tsum_mul_left]; ring
    rw [e, abs_mul, abs_two] at b; linarith
  · unfold place
    rw [← S.sum_add_tsum_nat_add (m + 1), sum_range_succ,
      show (fun j => K ^ (j + (m + 1)) * a.sign (j + (m + 1)) k) = fun j => K ^ (m + 1) * (K ^ j * a.sign (j + (m + 1)) k) from
        funext fun j => by rw [pow_add]; ring, tsum_mul_left]
    ring

/-- The heart of it, in one direction: `a` stands on one side of the space between, `b` and `e` on the other. -/
theorem one_side (h0 : 0 < K) (h1 : K ≤ 1 / 2) {a b e : ℝ} (ha : 1 - 2 * K ≤ a) (hb : b ≤ 1) (he : 1 - 2 * K ≤ e) :
    (1 - 2 * K) * (a + b) ≤ (1 - K) * (a + e) := by
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 ha), mul_nonneg (show (0 : ℝ) ≤ 1 - K by linarith) (sub_nonneg.2 he),
    mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * K by linarith) (sub_nonneg.2 hb)]

/-- **How tree-like our distances are.** In a tree-like world, such as the p-adic numbers, the distance from s to u is
never more than the larger of the distances from s to t and from t to u. Here it is never more than (1 - K)/(1 - 2K) times that. -/
theorem like_a_tree (h0 : 0 < K) (h1 : K ≤ 1 / 2) (s t u : Road D) :
    (1 - 2 * K) * dist (place K s) (place K u) ≤
      (1 - K) * max (dist (place K s) (place K t)) (dist (place K t) (place K u)) := by
  classical
  have hK : K < 1 := by linarith
  have p : 0 ≤ 1 - 2 * K := by linarith
  have q : 0 < 1 - K := by linarith
  set M := max (dist (place K s) (place K t)) (dist (place K t) (place K u)) with hM
  have M0 : 0 ≤ M := le_max_of_le_left dist_nonneg
  by_cases e : ∀ i, s.sign i = u.sign i
  · have : place K s = place K u := by unfold place; simp [e]
    rw [this, dist_self, mul_zero]; positivity
  push Not at e
  set m := Nat.find e with hm
  have hs : ∀ i < m, s.sign i = u.sign i := fun i hi => not_not.1 (Nat.find_min e hi)
  have hne : s.sign m ≠ u.sign m := Nat.find_spec e
  have far := in_one_room h0 hK hs
  have pm := pow_pos h0 m
  by_cases ht : ∀ i < m, s.sign i = t.sign i
  · -- t shares the first m letters too
    have low : 2 * K ^ m * (1 - 2 * K) ≤ M := by
      by_cases st : s.sign m = t.sign m
      · exact le_max_of_le_right (apart h0 hK ⟨fun i hi => (ht i hi).symm.trans (hs i hi), fun h => hne (st.trans h)⟩)
      · exact le_max_of_le_left (apart h0 hK ⟨ht, st⟩)
    have main : ∀ k, (1 - 2 * K) * |place K s k - place K u k| ≤ (1 - K) * M := fun k => by
      obtain ⟨x, hx, ex⟩ := from_here h0 hK s k m
      obtain ⟨y, hy, ey⟩ := from_here h0 hK t k m
      obtain ⟨z, hz, ez⟩ := from_here h0 hK u k m
      have et : ∑ i ∈ range m, K ^ i * t.sign i k = ∑ i ∈ range m, K ^ i * s.sign i k :=
        sum_congr rfl fun i hi => by rw [ht i (mem_range.1 hi)]
      have eu : ∑ i ∈ range m, K ^ i * u.sign i k = ∑ i ∈ range m, K ^ i * s.sign i k :=
        sum_congr rfl fun i hi => by rw [hs i (mem_range.1 hi)]
      rw [et] at ey; rw [eu] at ez
      have d1 : |place K s k - place K t k| ≤ M := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ k).trans (le_max_left _ _)
      have d2 : |place K t k - place K u k| ≤ M := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ k).trans (le_max_right _ _)
      rw [abs_le] at hx hy hz
      have X1 := mul_le_mul_of_nonneg_left hx.1 h0.le
      have X2 := mul_le_mul_of_nonneg_left hx.2 h0.le
      have Y1 := mul_le_mul_of_nonneg_left hy.1 h0.le
      have Y2 := mul_le_mul_of_nonneg_left hy.2 h0.le
      have Z1 := mul_le_mul_of_nonneg_left hz.1 h0.le
      have Z2 := mul_le_mul_of_nonneg_left hz.2 h0.le
      have esu : place K s k - place K u k = K ^ m * (((1 - K) * s.sign m k + K * x) - ((1 - K) * u.sign m k + K * z)) := by
        rw [ex, ez]; ring
      have est : place K s k - place K t k = K ^ m * (((1 - K) * s.sign m k + K * x) - ((1 - K) * t.sign m k + K * y)) := by
        rw [ex, ey]; ring
      have etu : place K t k - place K u k = K ^ m * (((1 - K) * t.sign m k + K * y) - ((1 - K) * u.sign m k + K * z)) := by
        rw [ey, ez]; ring
      have scale : ∀ {v w : ℝ}, (1 - 2 * K) * v ≤ (1 - K) * w → K ^ m * w ≤ M → (1 - 2 * K) * (K ^ m * v) ≤ (1 - K) * M := by
        intro v w h h'
        calc (1 - 2 * K) * (K ^ m * v) = K ^ m * ((1 - 2 * K) * v) := by ring
          _ ≤ K ^ m * ((1 - K) * w) := mul_le_mul_of_nonneg_left h pm.le
          _ = (1 - K) * (K ^ m * w) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h' q.le
      have small : s.sign m k = u.sign m k → (1 - 2 * K) * |place K s k - place K u k| ≤ (1 - K) * M := fun h => by
        rw [esu, h, abs_mul, abs_of_pos pm]
        refine scale (w := 2 * (1 - 2 * K)) ?_ (by linarith)
        have : |((1 - K) * u.sign m k + K * x) - ((1 - K) * u.sign m k + K * z)| ≤ 2 * K := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left this p]
      rw [est, abs_le] at d1
      rw [etu, abs_le] at d2
      rcases s.unit m k with a | a <;> rcases u.unit m k with b | b
      · exact small (a.trans b.symm)
      · rw [esu, a, b, abs_mul, abs_of_pos pm, abs_of_nonneg (by linarith)]
        rcases t.unit m k with c | c
        · rw [b, c] at d2
          refine scale (w := ((1 - K) - K * z) + ((1 - K) + K * y)) ?_ (by linarith [d2.2])
          have := one_side h0 h1 (a := (1 - K) - K * z) (b := (1 - K) + K * x) (e := (1 - K) + K * y) (by linarith) (by linarith) (by linarith)
          linarith
        · rw [a, c] at d1
          refine scale (w := ((1 - K) + K * x) + ((1 - K) - K * y)) ?_ (by linarith [d1.2])
          have := one_side h0 h1 (a := (1 - K) + K * x) (b := (1 - K) - K * z) (e := (1 - K) - K * y) (by linarith) (by linarith) (by linarith)
          linarith
      · rw [esu, a, b, abs_mul, abs_of_pos pm, abs_of_nonpos (by linarith)]
        rcases t.unit m k with c | c
        · rw [a, c] at d1
          refine scale (w := ((1 - K) - K * x) + ((1 - K) + K * y)) ?_ (by linarith [d1.1])
          have := one_side h0 h1 (a := (1 - K) - K * x) (b := (1 - K) + K * z) (e := (1 - K) + K * y) (by linarith) (by linarith) (by linarith)
          linarith
        · rw [b, c] at d2
          refine scale (w := ((1 - K) + K * z) + ((1 - K) - K * y)) ?_ (by linarith [d2.1])
          have := one_side h0 h1 (a := (1 - K) + K * z) (b := (1 - K) - K * x) (e := (1 - K) - K * y) (by linarith) (by linarith) (by linarith)
          linarith
      · exact small (a.trans b.symm)
    rcases p.eq_or_lt with z | z
    · rw [← z, zero_mul]; positivity
    · have : dist (place K s) (place K u) ≤ (1 - K) * M / (1 - 2 * K) :=
        (dist_pi_le_iff (by positivity)).mpr fun k => by
          rw [Real.dist_eq, le_div_iff₀ z, mul_comm]; exact main k
      rwa [le_div_iff₀ z, mul_comm] at this
  · -- t leaves earlier, and is farther away
    push Not at ht
    obtain ⟨i, hi, ne⟩ := ht
    have ex : ∃ i, s.sign i ≠ t.sign i := ⟨i, ne⟩
    have hle : Nat.find ex + 1 ≤ m := lt_of_le_of_lt (Nat.find_min' ex ne) hi
    have far' := apart h0 hK (s := s) (t := t) ⟨fun i hi => not_not.1 (Nat.find_min ex hi), Nat.find_spec ex⟩
    have w : K ^ m ≤ K ^ Nat.find ex * K := by rw [← pow_succ]; exact pow_le_pow_of_le_one h0.le hK.le hle
    have g : K ^ Nat.find ex * K ≤ K ^ Nat.find ex * (1 - K) := mul_le_mul_of_nonneg_left (by linarith) (pow_pos h0 _).le
    have M1 : 2 * K ^ Nat.find ex * (1 - 2 * K) ≤ M := far'.trans (le_max_left _ _)
    calc (1 - 2 * K) * dist (place K s) (place K u) ≤ (1 - 2 * K) * (2 * K ^ m) := mul_le_mul_of_nonneg_left far p
      _ ≤ (1 - 2 * K) * (2 * (K ^ Nat.find ex * (1 - K))) := mul_le_mul_of_nonneg_left (by linarith) p
      _ = (1 - K) * (2 * K ^ Nat.find ex * (1 - 2 * K)) := by ring
      _ ≤ (1 - K) * M := mul_le_mul_of_nonneg_left M1 q.le

/-- **And no better than that.** For K up to 1/3, three lawful roads reach the limit exactly, even with one door closed at home. -/
theorem like_a_tree_exactly (hD : 2 ≤ D) (h0 : 0 < K) (h1 : K ≤ 1 / 3) (c : Fin D → ℝ) :
    ∃ s t u : Road D, s.sign 0 ≠ c ∧ t.sign 0 ≠ c ∧ u.sign 0 ≠ c ∧ 0 < dist (place K s) (place K u) ∧
      (1 - 2 * K) * dist (place K s) (place K u) =
        (1 - K) * max (dist (place K s) (place K t)) (dist (place K t) (place K u)) := by
  have hK : K < 1 := by linarith
  obtain ⟨k₀, k₁, hk⟩ := exists_two hD
  obtain ⟨w, hw, hc⟩ := exists_open (k₁ := k₁) c
  let L : (a : ℕ → ℝ) → (∀ i, a i = 1 ∨ a i = -1) → Road D := line k₀ k₁ hk w hw
  have ne : ∀ a ha, (L a ha).sign 0 ≠ c := fun a ha h => hc (by
    have := congrFun h k₁
    simpa only [L, line, hk, ite_false, ite_true] using this)
  have dd : ∀ a ha b hb, dist (place K (L a ha)) (place K (L b hb)) = |place K (L a ha) k₀ - place K (L b hb) k₀| := fun a ha b hb => by
    refine le_antisymm ((dist_pi_le_iff (abs_nonneg _)).mpr fun k => ?_) (by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ k₀)
    by_cases h : k = k₀
    · rw [h, Real.dist_eq]
    · have : place K (L a ha) k = place K (L b hb) k := by simp only [place, L, line, h, ite_false]
      rw [this, dist_self]; exact abs_nonneg _
  have V : ∀ a ha, place K (L a ha) k₀ = (1 - K) * ∑' i, K ^ i * a i := fun a ha => by simp only [place, L, line, ite_true]
  let A : ℕ → ℝ := fun i => if i = 0 then 1 else -1
  let B : ℕ → ℝ := fun i => if i = 0 then -1 else 1
  have hA : ∀ i, A i = 1 ∨ A i = -1 := fun i => by simp only [A]; split_ifs <;> simp
  have hB : ∀ i, B i = 1 ∨ B i = -1 := fun i => by simp only [B]; split_ifs <;> simp
  have vA : place K (L A hA) k₀ = 1 - 2 * K := by
    have := white_road h0 hK (fun _ : Fin D => (1 : ℝ)) (fun _ => Or.inl rfl) k₀
    rw [V, ← mul_one (1 - 2 * K), ← this]; congr 1; refine tsum_congr fun i => ?_
    simp only [A, white]; split_ifs <;> simp
  have vB : place K (L B hB) k₀ = -(1 - 2 * K) := by
    have := white_road h0 hK (fun _ : Fin D => (-1 : ℝ)) (fun _ => Or.inr rfl) k₀
    rw [V, show -(1 - 2 * K) = (1 - 2 * K) * -1 by ring, ← this]; congr 1; refine tsum_congr fun i => ?_
    simp only [B, white]; split_ifs <;> simp
  have vC : place K (L (fun _ => -1) fun _ => Or.inr rfl) k₀ = -1 := by rw [V, geo h0 hK]
  refine ⟨L A hA, L B hB, L (fun _ => -1) fun _ => Or.inr rfl, ne _ _, ne _ _, ne _ _, ?_, ?_⟩
  · rw [dd, vA, vC, abs_of_pos (by linarith)]; linarith
  · rw [dd, dd, dd, vA, vB, vC, abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_left (by linarith)]
    ring

/-- **Where 1/3 comes in.** Every distance whatever obeys the tree's rule up to the factor 1/2: that is only the way round by t.
Ours does better exactly when K is smaller than 1/3. At 7/22 the factor is 8/15. -/
theorem better_than_any (h1 : K < 1) : 1 / 2 < (1 - 2 * K) / (1 - K) ↔ K < 1 / 3 := by
  rw [lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem any_distance {X : Type*} [PseudoMetricSpace X] (s t u : X) : 1 / 2 * dist s u ≤ max (dist s t) (dist t u) := by
  linarith [dist_triangle s t u, le_max_left (dist s t) (dist t u), le_max_right (dist s t) (dist t u)]

theorem eight_fifteenths : (1 - 2 * (7 / 22 : ℝ)) / (1 - 7 / 22) = 8 / 15 := by norm_num

/-! ### Laying the world of four letters on a line -/

/-- Which of the three ways on is taken after `v`: straight on, or a turn in one of the two directions. -/
noncomputable def way (v w : Fin 2 → ℝ) : ℝ := if w = v then 0 else if w 0 = v 0 then 1 else 2

/-- The letter before letter i. Before the first one it is the opposite of the closed door `c`. -/
def before (c : Fin 2 → ℝ) (s : Road 2) : ℕ → Fin 2 → ℝ
  | 0 => -c
  | i + 1 => s.sign i

/-- The place of a road on the line from 0 to 1. -/
noncomputable def onLine (K : ℝ) (c : Fin 2 → ℝ) (s : Road 2) : ℝ :=
  (1 - K) * ∑' i, K ^ i * (way (before c s i) (s.sign i) / 2)

theorem way_bounds (v w : Fin 2 → ℝ) : 0 ≤ way v w ∧ way v w ≤ 2 := by
  unfold way; split_ifs <;> norm_num

/-- Different ways on have different numbers, because turning straight back is not allowed. -/
theorem way_apart {v w w' : Fin 2 → ℝ} (hv : ∀ k, v k = 1 ∨ v k = -1) (hw : ∀ k, w k = 1 ∨ w k = -1)
    (hw' : ∀ k, w' k = 1 ∨ w' k = -1) (b : w ≠ -v) (b' : w' ≠ -v) (ne : w ≠ w') : 1 ≤ |way v w - way v w'| := by
  have e : ∀ {a b : Fin 2 → ℝ}, a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := fun {a b} => by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩; funext k; fin_cases k <;> assumption
  rw [Ne, e] at b b' ne
  simp only [Pi.neg_apply] at b b'
  unfold way
  simp only [e]
  have h1 := hv 0; have h2 := hv 1; have h3 := hw 0; have h4 := hw 1; have h5 := hw' 0; have h6 := hw' 1
  clear hv hw hw' e
  generalize v 0 = v0 at *; generalize v 1 = v1 at *; generalize w 0 = w0 at *; generalize w 1 = w1 at *
  generalize w' 0 = x0 at *; generalize w' 1 = x1 at *
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
    rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> norm_num at *

/-- **The flat world.** For K below 1/3 the endless roads of four letters can be laid on a line. Up to two fixed factors,
the line keeps every distance of the plane. -/
theorem on_a_line (h0 : 0 < K) (h1 : K < 1 / 3) (c : Fin 2 → ℝ) (hc : ∀ k, c k = 1 ∨ c k = -1) {s t : Road 2}
    (hs : s.sign 0 ≠ c) (ht : t.sign 0 ≠ c) :
    (1 - 3 * K) * dist (place K s) (place K t) ≤ 4 * |onLine K c s - onLine K c t| ∧
      2 * (1 - 2 * K) * |onLine K c s - onLine K c t| ≤ dist (place K s) (place K t) := by
  classical
  have hK : K < 1 := by linarith
  by_cases same : ∀ i, s.sign i = t.sign i
  · have a : place K s = place K t := by unfold place; simp [same]
    have b : onLine K c s = onLine K c t := by
      have : ∀ i, before c s i = before c t i := fun i => by cases i <;> simp [before, same]
      unfold onLine; simp [same, this]
    rw [a, b]; simp
  push Not at same
  set m := Nat.find same with hm
  have hz : ∀ i < m, s.sign i = t.sign i := fun i hi => not_not.1 (Nat.find_min same hi)
  have P : Part m s t := ⟨hz, Nat.find_spec same⟩
  have near := in_one_room h0 hK hz
  have far := apart h0 hK P
  have pm := pow_pos h0 m
  have hb : ∀ i ≤ m, before c s i = before c t i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact hz i (by omega)
  have unit : ∀ r : Road 2, ∀ i k, before c r i k = 1 ∨ before c r i k = -1 := fun r i k => by
    cases i with
    | zero => rcases hc k with h | h <;> simp [before, h]
    | succ i => exact r.unit i k
  have open' : ∀ r : Road 2, r.sign 0 ≠ c → ∀ i, r.sign i ≠ -before c r i := fun r hr i => by
    cases i with
    | zero => simpa [before] using hr
    | succ i => exact r.rule i
  let u : ℕ → ℝ := fun i => way (before c s i) (s.sign i) - way (before c t i) (t.sign i)
  have hu : ∀ i, |u i| ≤ 2 := fun i => by
    have a := way_bounds (before c s i) (s.sign i); have b := way_bounds (before c t i) (t.sign i)
    rw [abs_le]; constructor <;> simp only [u] <;> linarith
  have u0 : ∀ i < m, u i = 0 := fun i hi => by simp only [u, hb i hi.le, hz i hi, sub_self]
  have um : 1 ≤ |u m| := by
    have := way_apart (unit s m) (s.unit m) (t.unit m) (open' s hs m) (hb m le_rfl ▸ open' t ht m) P.2
    simpa only [u, ← hb m le_rfl] using this
  have half : ∀ r : Road 2, Summable fun i => K ^ i * (way (before c r i) (r.sign i) / 2) := fun r =>
    summ h0 hK fun i => by have a := way_bounds (before c r i) (r.sign i); rw [abs_le]; constructor <;> linarith
  have eq : onLine K c s - onLine K c t = ((1 - K) * ∑' i, K ^ i * u i) / 2 := by
    unfold onLine
    rw [← mul_sub, ← (half s).tsum_sub (half t), mul_div_assoc, ← tsum_div_const]
    congr 1; refine tsum_congr fun i => ?_
    simp only [u]; ring
  have T := tail h0 hK (fun j => hu (j + (m + 1)))
  have key : 2 * (onLine K c s - onLine K c t) =
      K ^ m * ((1 - K) * u m + K * ((1 - K) * ∑' j, K ^ j * u (j + (m + 1)))) := by
    rw [eq, split h0 hK hu u0, pow_succ]; ring
  have A : 2 * |onLine K c s - onLine K c t| = K ^ m * |(1 - K) * u m + K * ((1 - K) * ∑' j, K ^ j * u (j + (m + 1)))| := by
    rw [show 2 * |onLine K c s - onLine K c t| = |2 * (onLine K c s - onLine K c t)| by rw [abs_mul, abs_two], key, abs_mul, abs_of_pos pm]
  set r := (1 - K) * ∑' j, K ^ j * u (j + (m + 1)) with hr
  have x1 : |(1 - K) * u m| = (1 - K) * |u m| := by rw [abs_mul, abs_of_pos (by linarith)]
  have x2 : |K * r| ≤ K * 2 := by rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left T h0.le
  have up : |(1 - K) * u m + K * r| ≤ 2 := by
    have := abs_add_le ((1 - K) * u m) (K * r)
    nlinarith [mul_le_mul_of_nonneg_left (hu m) (show (0 : ℝ) ≤ 1 - K by linarith)]
  have low : 1 - 3 * K ≤ |(1 - K) * u m + K * r| := by
    have := abs_sub_abs_le_abs_sub ((1 - K) * u m) (-(K * r))
    rw [abs_neg, sub_neg_eq_add] at this
    nlinarith [mul_le_mul_of_nonneg_left um (show (0 : ℝ) ≤ 1 - K by linarith)]
  have up' := mul_le_mul_of_nonneg_left up pm.le
  have low' := mul_le_mul_of_nonneg_left low pm.le
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left near (show (0 : ℝ) ≤ 1 - 3 * K by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left up' (show (0 : ℝ) ≤ 1 - 2 * K by linarith)]

/-- **What stays open on the line.** Three rooms of size K leave 1 - 3K of the line. For the living road of n letters
that is 1/n: one letter's share. For 22 letters: 7 + 7 + 7 + 1. -/
theorem one_share_on_the_line {n : ℕ} (hn : 1 ≤ n) : 1 - 3 * breath n = 1 / n := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold breath; field_simp; ring

/-! ### The critical boundary: at 1/3 and above, no line keeps the distances. The argument is ChatGPT's. -/

/-- The next step after `v`, for each of the three ways on. -/
def nxt (v : Fin 2 → ℝ) (d : Fin 3) : Fin 2 → ℝ := if d = 0 then v else if d = 1 then ![v 0, -v 1] else ![-v 0, v 1]

/-- The road that takes the ways `t 0, t 1, t 2, ...`. -/
def walk (c : Fin 2 → ℝ) (t : ℕ → Fin 3) : ℕ → Fin 2 → ℝ
  | 0 => nxt (-c) (t 0)
  | i + 1 => nxt (walk c t i) (t (i + 1))

theorem nxt_unit {v : Fin 2 → ℝ} (hv : ∀ k, v k = 1 ∨ v k = -1) (d : Fin 3) (k : Fin 2) : nxt v d k = 1 ∨ nxt v d k = -1 := by
  have h0 := hv 0; have h1 := hv 1
  unfold nxt; split_ifs <;> fin_cases k <;> simp <;> first | exact h0 | exact h1 | (rcases h0 with h | h <;> simp [h]) | (rcases h1 with h | h <;> simp [h])

theorem nxt_rule {v : Fin 2 → ℝ} (hv : ∀ k, v k = 1 ∨ v k = -1) (d : Fin 3) : nxt v d ≠ -v := by
  intro h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have a := hv 0; have b := hv 1
  unfold nxt at h0 h1
  split_ifs at h0 h1 <;> simp at h0 h1 <;> rcases a with a | a <;> rcases b with b | b <;>
    first | (rw [a] at h0; norm_num at h0) | (rw [b] at h1; norm_num at h1)

theorem nxt_inj {v : Fin 2 → ℝ} (hv : ∀ k, v k = 1 ∨ v k = -1) {d e : Fin 3} (h : nxt v d = nxt v e) : d = e := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have a := hv 0; have b := hv 1
  unfold nxt at h0 h1
  fin_cases d <;> fin_cases e <;> simp at h0 h1 ⊢ <;> rcases a with a | a <;> rcases b with b | b <;>
    first | (rw [a] at h0; norm_num at h0) | (rw [b] at h1; norm_num at h1)

theorem walk_unit {c : Fin 2 → ℝ} (hc : ∀ k, c k = 1 ∨ c k = -1) (t : ℕ → Fin 3) : ∀ i k, walk c t i k = 1 ∨ walk c t i k = -1
  | 0 => nxt_unit (fun k => by rcases hc k with h | h <;> simp [h]) _
  | i + 1 => nxt_unit (walk_unit hc t i) _

/-- Every choice of ways is a lawful road. -/
def road (c : Fin 2 → ℝ) (hc : ∀ k, c k = 1 ∨ c k = -1) (t : ℕ → Fin 3) : Road 2 where
  sign := walk c t
  unit := walk_unit hc t
  rule i := nxt_rule (walk_unit hc t i) _

theorem road_open (c : Fin 2 → ℝ) (hc : ∀ k, c k = 1 ∨ c k = -1) (t : ℕ → Fin 3) : (road c hc t).sign 0 ≠ c := by
  have := nxt_rule (v := -c) (fun k => by rcases hc k with h | h <;> simp [h]) (t 0)
  rwa [neg_neg] at this

theorem road_part (c : Fin 2 → ℝ) (hc : ∀ k, c k = 1 ∨ c k = -1) {t u : ℕ → Fin 3} {m : ℕ} (h : ∀ i < m, t i = u i) (ne : t m ≠ u m) :
    Part m (road c hc t) (road c hc u) := by
  have eq : ∀ i < m, walk c t i = walk c u i := fun i => by
    induction i with
    | zero => intro hi; simp only [walk, h 0 hi]
    | succ i ih => intro hi; simp only [walk, h (i + 1) hi, ih (by omega)]
  refine ⟨eq, fun e => ne ?_⟩
  change walk c t m = walk c u m at e
  cases m with
  | zero => exact nxt_inj (v := -c) (fun k => by rcases hc k with h | h <;> simp [h]) e
  | succ m => simp only [walk, eq m (by omega)] at e; exact nxt_inj (walk_unit hc u m) e

/-- A list that visits many classes must change class often. -/
theorem changes {α : Type*} [DecidableEq α] (p : ℕ → α) (n : ℕ) :
    ((range (n + 1)).image p).card ≤ 1 + ((range n).filter fun i => p i ≠ p (i + 1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one (n := n + 1), image_insert, range_add_one (n := n), filter_insert]
    by_cases h : p n = p (n + 1)
    · rw [ite_eq_right (by simpa using h), insert_eq_of_mem (mem_image.2 ⟨n, by simp, h⟩)]
      rw [← range_add_one]; exact ih
    · rw [ite_eq_left h]
      have e : (insert n ((range n).filter fun i => p i ≠ p (i + 1))).card = ((range n).filter fun i => p i ≠ p (i + 1)).card + 1 :=
        card_insert_of_notMem (by simp)
      have e' := card_insert_le (p (n + 1)) ((insert n (range n)).image p)
      rw [← range_add_one (n := n)] at e' ⊢
      omega

/-- The parts of one distance, shared out over the scales, never add up to more than it. -/
theorem shares (h0 : 0 < K) (j N : ℕ) : ∑ m ∈ (range N).filter (fun m => j ≤ m), (1 - K) * K ^ m ≤ K ^ j := by
  have : ∀ N, j ≤ N → ∑ m ∈ (range N).filter (fun m => j ≤ m), (1 - K) * K ^ m = K ^ j - K ^ N := fun N hN => by
    induction N, hN using Nat.le_induction with
    | base => rw [filter_eq_empty_iff.2 fun m hm => by simp at hm; omega]; simp
    | succ N hN ih => rw [range_add_one, filter_insert, ite_eq_left hN, sum_insert (by simp), ih, pow_succ]; ring
  rcases le_total j N with h | h
  · rw [this N h]; linarith [pow_pos h0 N]
  · rw [filter_eq_empty_iff.2 fun m hm => by simp at hm; omega]; simpa using (pow_pos h0 j).le

/-- **The critical boundary.** For K from 1/3 on, and below 1/2, the endless roads of four letters cannot be laid on a line
in any way that keeps every distance up to two fixed factors. At K = 1/3 their dimension is exactly 1, and still it is impossible. -/
theorem not_on_a_line (h1 : 1 / 3 ≤ K) (h2 : K < 1 / 2) (c : Fin 2 → ℝ) (hc : ∀ k, c k = 1 ∨ c k = -1) :
    ¬ ∃ (f : Road 2 → ℝ) (a b : ℝ), 0 < a ∧ ∀ s t : Road 2, s.sign 0 ≠ c → t.sign 0 ≠ c →
      a * dist (place K s) (place K t) ≤ |f s - f t| ∧ |f s - f t| ≤ b * dist (place K s) (place K t) := by
  classical
  rintro ⟨f, a, b, ha, hf⟩
  have h0 : 0 < K := by linarith
  have hK : K < 1 := by linarith
  set C := a * (2 * (1 - 2 * K)) with hC
  have C0 : 0 < C := by have : 0 < 1 - 2 * K := by linarith
                        positivity
  have main : ∀ N : ℕ, 0 < N → C * (1 - K) * (2 * N) ≤ |b| * 2 := fun N hN => by
    let ext : (Fin N → Fin 3) → ℕ → Fin 3 := fun w i => if h : i < N then w ⟨i, h⟩ else 0
    let g : (Fin N → Fin 3) → ℝ := fun w => f (road c hc (ext w))
    -- two different words part somewhere, and there they are apart
    have first : ∀ w w', w ≠ w' → ∃ j < N, (∀ i < j, ext w i = ext w' i) ∧ ext w j ≠ ext w' j := fun w w' ne => by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
      have ex : ∃ j, ext w j ≠ ext w' j := ⟨k, by simpa [ext, k.2] using hk⟩
      exact ⟨Nat.find ex, lt_of_le_of_lt (Nat.find_min' ex (by simpa [ext, k.2] using hk)) k.2,
        fun i hi => not_not.1 (Nat.find_min ex hi), Nat.find_spec ex⟩
    have low : ∀ w w' j, (∀ i < j, ext w i = ext w' i) → ext w j ≠ ext w' j → C * K ^ j ≤ |g w - g w'| := fun w w' j e ne => by
      have := apart h0 hK (road_part c hc e ne)
      refine le_trans ?_ (hf _ _ (road_open c hc _) (road_open c hc _)).1
      calc C * K ^ j = a * (2 * K ^ j * (1 - 2 * K)) := by rw [hC]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this ha.le
    have inj : Function.Injective g := fun w w' e => by
      by_contra ne
      obtain ⟨j, -, h, h'⟩ := first w w' ne
      have := low w w' j h h'
      rw [e, sub_self, abs_zero] at this
      linarith [mul_pos C0 (pow_pos h0 j)]
    -- put them in order along the line
    let S : Finset ℝ := univ.image g
    have cS : S.card = 3 ^ N := by rw [card_image_of_injective _ inj]; simp
    have three : 0 < 3 ^ N := by positivity
    let o := S.orderEmbOfFin cS
    have pre : ∀ i, ∃ w, g w = o i := fun i => by
      obtain ⟨w, -, e⟩ := mem_image.1 (S.orderEmbOfFin_mem cS i); exact ⟨w, e⟩
    choose y hy using pre
    let x : ℕ → Fin N → Fin 3 := fun i => if h : i < 3 ^ N then y ⟨i, h⟩ else fun _ => 0
    have gx : ∀ i (h : i < 3 ^ N), g (x i) = o ⟨i, h⟩ := fun i h => by simp only [x, h, dite_true, hy]
    have up : ∀ i, i + 1 < 3 ^ N → g (x i) < g (x (i + 1)) := fun i h => by
      rw [gx i (by omega), gx (i + 1) h]; exact o.strictMono (by simp [Fin.lt_def])
    have all : ∀ w, ∃ i < 3 ^ N, x i = w := fun w => by
      have : g w ∈ Set.range o := by rw [S.range_orderEmbOfFin cS]; simp [S]
      obtain ⟨i, hi⟩ := this
      exact ⟨i, i.2, inj (by rw [gx i i.2]; exact hi)⟩
    obtain ⟨M, hM⟩ : ∃ M, 3 ^ N = M + 1 := ⟨3 ^ N - 1, by omega⟩
    -- the beginnings of length m + 1
    let p : (m : ℕ) → ℕ → Fin (m + 1) → Fin 3 := fun m i j => ext (x i) j
    let A : ℕ → Finset ℕ := fun m => (range M).filter fun i => p m i ≠ p m (i + 1)
    have many : ∀ m < N, 3 ^ (m + 1) ≤ 1 + (A m).card := fun m hm => by
      have : (range (M + 1)).image (p m) = univ := by
        refine eq_univ_of_forall fun q => ?_
        obtain ⟨i, hi, e⟩ := all fun k => if h : (k : ℕ) < m + 1 then q ⟨k, h⟩ else 0
        refine mem_image.2 ⟨i, mem_range.2 (hM ▸ hi), funext fun j => ?_⟩
        have hj : (j : ℕ) < N := by omega
        simp only [p, ext, e, hj, dite_true, j.2]
      have := this ▸ changes (p m) M
      simpa using this
    -- each neighbour pays for all the scales it crosses
    have pay : ∀ i ∈ range M, ∑ m ∈ range N, (if p m i ≠ p m (i + 1) then C * ((1 - K) * K ^ m) else 0) ≤ g (x (i + 1)) - g (x i) := fun i hi => by
      have hi' : i + 1 < 3 ^ N := by have := mem_range.1 hi; omega
      have lt := up i hi'
      obtain ⟨j, -, h, h'⟩ := first (x i) (x (i + 1)) fun e => by rw [e] at lt; exact lt.false
      have d := low _ _ j h h'
      rw [abs_sub_comm, abs_of_pos (by linarith)] at d
      refine le_trans ?_ d
      rw [← sum_filter]
      have sub : (range N).filter (fun m => p m i ≠ p m (i + 1)) ⊆ (range N).filter fun m => j ≤ m := fun m hm => by
        rw [mem_filter] at hm ⊢
        refine ⟨hm.1, not_lt.1 fun lt => hm.2 (funext fun k => h k (by omega))⟩
      calc _ ≤ ∑ m ∈ (range N).filter (fun m => j ≤ m), C * ((1 - K) * K ^ m) :=
            sum_le_sum_of_subset_of_nonneg sub fun m _ _ => by have := pow_pos h0 m; have : 0 < 1 - K := by linarith
                                                               positivity
        _ = C * ∑ m ∈ (range N).filter (fun m => j ≤ m), (1 - K) * K ^ m := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (shares h0 j N) C0.le
    have total : ∑ i ∈ range M, (g (x (i + 1)) - g (x i)) ≤ |b| * 2 := by
      rw [sum_range_sub fun i => g (x i)]
      have B := (hf _ _ (road_open c hc (ext (x M))) (road_open c hc (ext (x 0)))).2
      have D := in_one_room h0 hK (m := 0) (s := road c hc (ext (x M))) (t := road c hc (ext (x 0))) (by simp)
      rw [pow_zero, mul_one] at D
      calc _ ≤ _ := le_abs_self _
        _ ≤ _ := B
        _ ≤ |b| * dist (place K (road c hc (ext (x M)))) (place K (road c hc (ext (x 0)))) := mul_le_mul_of_nonneg_right (le_abs_self b) dist_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left D (abs_nonneg b)
    refine le_trans ?_ ((sum_le_sum pay).trans total)
    rw [sum_comm]
    have each : ∀ m ∈ range N, C * (1 - K) * 2 ≤ ∑ i ∈ range M, (if p m i ≠ p m (i + 1) then C * ((1 - K) * K ^ m) else 0) := fun m hm => by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have cnt : (3 : ℝ) ^ (m + 1) ≤ 1 + ((A m).card : ℝ) := by exact_mod_cast many m (mem_range.1 hm)
      have g1 : 1 ≤ (3 * K) ^ m := one_le_pow₀ (by linarith)
      have g2 : K ^ m ≤ 1 := pow_le_one₀ h0.le hK.le
      have g3 := pow_pos h0 m
      have two : 2 ≤ ((A m).card : ℝ) * K ^ m := by
        have : ((3 : ℝ) ^ (m + 1) - 1) * K ^ m ≤ (A m).card * K ^ m := mul_le_mul_of_nonneg_right (by linarith) g3.le
        rw [mul_pow] at g1
        have e : ((3 : ℝ) ^ (m + 1) - 1) * K ^ m = 3 * (3 ^ m * K ^ m) - K ^ m := by ring
        linarith
      have pos : 0 ≤ C * (1 - K) := mul_nonneg C0.le (by linarith)
      calc C * (1 - K) * 2 ≤ C * (1 - K) * ((A m).card * K ^ m) := mul_le_mul_of_nonneg_left two pos
        _ = _ := by simp only [A]; ring
    calc C * (1 - K) * (2 * N) = ∑ _m ∈ range N, C * (1 - K) * 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum each
  have pos : 0 < C * (1 - K) := mul_pos C0 (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (|b| / (C * (1 - K)))
  have N0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (abs_nonneg b) pos.le) hN
    exact_mod_cast this
  rw [div_lt_iff₀ pos] at hN
  linarith [main N N0]

end Golem

#print axioms Golem.turned
#print axioms Golem.in_one_room
#print axioms Golem.apart
#print axioms Golem.farthest
#print axioms Golem.nearest
#print axioms Golem.in_one_room_stop
#print axioms Golem.apart_stop
#print axioms Golem.breath_is_best
#print axioms Golem.kept_open
#print axioms Golem.twenty_two
#print axioms Golem.the_living_road
#print axioms Golem.the_finished_road
#print axioms Golem.white_turns
#print axioms Golem.white_road
#print axioms Golem.the_same_eight
#print axioms Golem.white_road_home
#print axioms Golem.one_space
#print axioms Golem.like_a_tree
#print axioms Golem.like_a_tree_exactly
#print axioms Golem.better_than_any
#print axioms Golem.any_distance
#print axioms Golem.eight_fifteenths
#print axioms Golem.on_a_line
#print axioms Golem.one_share_on_the_line
#print axioms Golem.not_on_a_line
