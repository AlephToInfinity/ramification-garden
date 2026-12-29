/- The Breathing Room: the empty room around the centre of the breathing cube. Named by the gardener.
   The gardener, 28 December 2026: "the empty center! this must not be lost, it is what makes the home".
   Found and machine-checked by Claude. The files imported here are unchanged. Steps are counted from 0. -/
import BreathingBridge
import Mathlib.Analysis.SpecificLimits.Normed

namespace Breath

theorem ratio_summable {K : ℝ} (h0 : 0 < K) (h1 : K < 1) : Summable fun i : ℕ => (1 - K) * K ^ i := by
  have := (geo h0.le h1 (1 - K) 0).summable; simpa using this
theorem ratio_tail {K : ℝ} (h0 : 0 < K) (h1 : K < 1) (n : ℕ) : HasSum (fun i => (1 - K) * K ^ (i+n)) (K ^ n) := by
  have g := geo h0.le h1 (1 - K) n
  have : 1 - K ≠ 0 := by linarith
  rwa [mul_div_right_comm, div_self this, one_mul] at g
/-- the first two steps, and then the rest, which is at most K^2 -/
theorem two_then_rest {D} {K : ℝ} (h0 : 0 < K) (h1 : K < 1) (l : Road D) (k : Fin D) :
    |arrive (ratio D K) l k - ((1 - K) * dir l 0 k + (1 - K) * K * dir l 1 k)| ≤ K ^ 2 := by
  have S := summ (ratio_summable h0 h1) (fun i => dir_abs l i k)
  unfold arrive ratio even
  rw [← S.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have := tsum_of_norm_bounded (f := fun i => (1 - K) * K ^ (i+2) * dir l (i+2) k) (ratio_tail h0 h1 2) (fun i => by
    rw [Real.norm_eq_abs, abs_mul, dir_abs, mul_one, abs_of_pos (mul_pos (by linarith) (pow_pos h0 _))])
  rw [Real.norm_eq_abs] at this
  simp only [pow_zero, mul_one, pow_one, add_sub_cancel_left]; exact this

/-- NOBODY TURNS STRAIGHT BACK: in some direction the second step goes the same way as the first. -/
theorem goes_on {D} {h} {l : Road D} (L : Legal h l) : ∃ k, dir l 1 k = dir l 0 k := by
  by_contra q
  push Not at q
  refine L.1 0 (funext fun k => ?_)
  have := q k; revert this
  simp only [dir, pow_zero, pow_one, Nat.zero_add]
  cases l 1 k <;> cases l 0 k <;> simp [sg]

/-- THE EMPTY ROOM. For every ratio K between 0 and 1, in every dimension: every legal road ends at least 1 - 2K^2 from the centre in some direction.
    So no legal road ends inside the cube of that half-width around the centre. -/
theorem empty_room {D} {h : Option (Door D)} {K : ℝ} (h0 : 0 < K) (h1 : K < 1) {l : Road D} (L : ∀ c, h = some c → l 0 ≠ c) : ∃ k, 1 - 2 * K ^ 2 ≤ |arrive (ratio D K) l k| := by
  obtain ⟨k, e⟩ := goes_on L
  refine ⟨k, ?_⟩
  have t := two_then_rest h0 h1 l k
  rw [e] at t
  have s : |(1 - K) * dir l 0 k + (1 - K) * K * dir l 0 k| = 1 - K ^ 2 := by
    rw [show (1 - K) * dir l 0 k + (1 - K) * K * dir l 0 k = (1 - K ^ 2) * dir l 0 k by ring, abs_mul, dir_abs, mul_one, abs_of_pos (by nlinarith)]
  have := abs_sub_abs_le_abs_sub ((1 - K) * dir l 0 k + (1 - K) * K * dir l 0 k) (arrive (ratio D K) l k)
  rw [abs_sub_comm] at this
  linarith
/-- THE CENTRE STAYS EMPTY while the ratio is below 1/√2, that is, while 2K^2 < 1. -/
theorem home_stays_empty {D} {h} {K : ℝ} (h0 : 0 < K) (h2 : 2 * K ^ 2 < 1) {l : Road D} (L : Legal h l) : arrive (ratio D K) l ≠ 0 := by
  intro e
  obtain ⟨k, r⟩ := empty_room h0 (by nlinarith) L
  rw [e] at r; simp at r; linarith
/-- AT ONE HALF, with own sizes: the room reaches half of the size in every direction. It breathes with the cube, and is never lost while no size is 0. -/
theorem room_breathes {D} {h} (c : Fin D → ℝ) {l : Road D} (L : Legal h l) : ∃ k, |c k| / 2 ≤ |arrive (fun i k => c k * (1/2) ^ (i+1)) l k| := by
  obtain ⟨k, r⟩ := empty_room (K := 1/2) (by norm_num) (by norm_num) L
  have e : ratio D (1/2) = half D := by funext i k; simp only [ratio, even, half, pow_succ]; ring
  rw [e] at r
  refine ⟨k, ?_⟩
  rw [scaled, abs_mul]
  have := mul_le_mul_of_nonneg_left r (abs_nonneg (c k)); norm_num at this; linarith
theorem home_breathes {D} {h} {c : Fin D → ℝ} (hc : ∀ k, c k ≠ 0) {l : Road D} (L : Legal h l) : arrive (fun i k => c k * (1/2) ^ (i+1)) l ≠ 0 := by
  intro e
  obtain ⟨k, r⟩ := room_breathes c L
  rw [e] at r; simp at r; have := abs_pos.2 (hc k); linarith

/-! ## The room is not larger, and where it closes -/
/-- a road given by its digits -/
def ofDigits {D} (e : ℕ → Door D) : Road D := fun i k => flip i (e i k)
theorem dir_digits {D} (e : ℕ → Door D) (i k) : dir (ofDigits e) i k = sg (e i k) := sg_flip _ _
theorem digits_legal {D} {h : Option (Door D)} {e : ℕ → Door D} (s : ∀ i, ∃ k, e (i+1) k = e i k) (o : ∀ x, h = some x → e 0 ≠ x) : Legal h (ofDigits e) := by
  refine ⟨fun i q => ?_, fun x hx q => o x hx ?_⟩
  · obtain ⟨k, hk⟩ := s i
    have := congrFun q k
    simp only [ofDigits, flip, hk] at this
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · have n : (i+1) % 2 = 1 := by omega
      cases hb : e i k <;> simp [m, n, hb] at this
    · have n : (i+1) % 2 = 0 := by omega
      cases hb : e i k <;> simp [m, n, hb] at this
  · funext k; have := congrFun q k; simpa [ofDigits, flip] using this
/-- turning every direction of the road over, if needed, keeps clear of the closed door -/
theorem two_ways {D} (hD : 0 < D) (h : Option (Door D)) : ∃ m : Bool, ∀ x, h = some x → (fun _ : Fin D => m) ≠ x := by
  cases h with
  | none => exact ⟨true, by simp⟩
  | some y => exact ⟨!y ⟨0, hD⟩, by
      intro x hx q; cases hx; have := congrFun q ⟨0, hD⟩; cases hy : y ⟨0, hD⟩ <;> simp [hy] at this⟩
/-- where a road of digits ends in one direction, if from step 2 on they are known -/
theorem ends {K : ℝ} (h0 : 0 < K) (h1 : K < 1) {f : ℕ → ℝ} (hf : ∀ i, |f i| = 1) {s : ℝ} (hs : HasSum (fun i => (1 - K) * K ^ (i+2) * f (i+2)) s) :
    ∑' i, (1 - K) * K ^ i * f i = (1 - K) * f 0 + (1 - K) * K * f 1 + s := by
  have S := summ (ratio_summable h0 h1) hf
  rw [← S.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, hs.tsum_eq]; simp

/-- THE ROOM IS EXACTLY THAT SIZE. Two or more dimensions, K + K^2 ≤ 1: some legal road ends on the wall of the room. -/
theorem room_is_touched {D} (hD : 2 ≤ D) (h : Option (Door D)) {K : ℝ} (h0 : 0 < K) (h2 : K + K ^ 2 ≤ 1) :
    ∃ l : Road D, Legal h l ∧ ∀ k, |arrive (ratio D K) l k| ≤ 1 - 2 * K ^ 2 := by
  have h1 : K < 1 := by nlinarith
  obtain ⟨m, hm⟩ := two_ways (by omega) h
  let a : Fin D := ⟨0, by omega⟩
  let b : Fin D := ⟨1, by omega⟩
  have ba : b ≠ a := by simp [a, b, Fin.ext_iff]
  -- first direction + + - - - ..., all others + - - - - ...
  let e : ℕ → Door D := fun i k => m == (if k = a then decide (i ≤ 1) else decide (i = 0))
  refine ⟨ofDigits e, digits_legal (fun i => ?_) (fun x hx q => hm x hx ?_), fun k => ?_⟩
  · rcases Nat.eq_zero_or_pos i with z | z
    · exact ⟨a, by subst z; simp [e]⟩
    · exact ⟨b, by have u : i ≠ 0 := by omega
                   simp [e, ba, u]⟩
  · rw [← q]; funext k; by_cases ka : k = a <;> simp [e, ka]
  · have T : HasSum (fun i => (1 - K) * K ^ (i+2) * sg (e (i+2) k)) (-(sg m * K ^ 2)) := by
      have g := (ratio_tail h0 h1 2).mul_left (-(sg m))
      convert g using 1
      · funext i
        have u : ¬ (i + 2 ≤ 1) := by omega
        by_cases ka : k = a <;> cases hh : m <;> simp [e, ka, u, sg, hh] <;> ring
      · ring
    have E := ends h0 h1 (f := fun i => sg (e i k)) (fun i => sg_abs _) T
    unfold arrive ratio even; simp only [dir_digits]; rw [E]
    by_cases ka : k = a
    · have : (1 - K) * sg (e 0 k) + (1 - K) * K * sg (e 1 k) + -(sg m * K ^ 2) = (1 - 2 * K ^ 2) * sg m := by
        cases hh : m <;> simp [e, ka, sg, hh] <;> ring
      rw [this, abs_mul, sg_abs, mul_one, abs_of_nonneg (by nlinarith)]
    · have : (1 - K) * sg (e 0 k) + (1 - K) * K * sg (e 1 k) + -(sg m * K ^ 2) = (1 - 2 * K) * sg m := by
        cases hh : m <;> simp [e, ka, sg, hh] <;> ring
      rw [this, abs_mul, sg_abs, mul_one, abs_le]; constructor <;> nlinarith

/-- THE ROOM CLOSES at 1/√2. There, in two or more dimensions, a legal road ends exactly at the centre. -/
theorem home_is_reached {D} (hD : 2 ≤ D) (h : Option (Door D)) {K : ℝ} (h0 : 0 < K) (h2 : 2 * K ^ 2 = 1) :
    ∃ l : Road D, Legal h l ∧ arrive (ratio D K) l = 0 := by
  have h1 : K < 1 := by nlinarith
  obtain ⟨m, hm⟩ := two_ways (by omega) h
  let a : Fin D := ⟨0, by omega⟩
  let b : Fin D := ⟨1, by omega⟩
  have ba : b ≠ a := by simp [a, b, Fin.ext_iff]
  -- first direction + + - - - - ..., all others + - - + - + - + ...
  let e : ℕ → Door D := fun i k => m == (if k = a then decide (i ≤ 1) else decide (i = 0 ∨ (i ≠ 1 ∧ i % 2 = 1)))
  refine ⟨ofDigits e, digits_legal (fun i => ?_) (fun x hx q => hm x hx ?_), funext fun k => ?_⟩
  · by_cases z : i = 1
    · exact ⟨b, by subst z; simp [e, ba]⟩
    · refine ⟨a, ?_⟩
      rcases Nat.eq_zero_or_pos i with y | y
      · subst y; simp [e]
      · have u : ¬ (i ≤ 1) := by omega
        have v : ¬ (i + 1 ≤ 1) := by omega
        simp only [e, ite_true, u, v]
  · rw [← q]; funext k; by_cases ka : k = a <;> simp [e, ka]
  · unfold arrive ratio even; simp only [dir_digits, Pi.zero_apply]
    by_cases ka : k = a
    · have T : HasSum (fun i => (1 - K) * K ^ (i+2) * sg (e (i+2) k)) (-(sg m * K ^ 2)) := by
        have g := (ratio_tail h0 h1 2).mul_left (-(sg m))
        convert g using 1
        · funext i
          have u : ¬ (i + 2 ≤ 1) := by omega
          cases hh : m <;> simp [e, ka, u, sg, hh] <;> ring
        · ring
      rw [ends h0 h1 (f := fun i => sg (e i k)) (fun i => sg_abs _) T]
      have : (1 - K) * sg (e 0 k) + (1 - K) * K * sg (e 1 k) + -(sg m * K ^ 2) = (1 - 2 * K ^ 2) * sg m := by
        cases hh : m <;> simp [e, ka, sg, hh] <;> ring
      rw [this, h2]; ring
    · have G : HasSum (fun i => (-K) ^ i) (1 - (-K))⁻¹ := hasSum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos h0]; exact h1)
      have T : HasSum (fun i => (1 - K) * K ^ (i+2) * sg (e (i+2) k)) (-(sg m * (1 - K) * K ^ 2) * (1 - (-K))⁻¹) := by
        convert G.mul_left (-(sg m * (1 - K) * K ^ 2)) using 1
        funext i
        have u : i + 2 ≠ 1 := by omega
        rcases Nat.even_or_odd i with o | o
        · have w : ¬ ((i+2) % 2 = 1) := by have := Nat.even_iff.1 o; omega
          rw [neg_pow, o.neg_one_pow]; cases hh : m <;> simp [e, ka, w, sg, hh, Nat.even_iff.1 o] <;> ring
        · have w : (i+2) % 2 = 1 := by have := Nat.odd_iff.1 o; omega
          rw [neg_pow, o.neg_one_pow]; cases hh : m <;> simp [e, ka, w, sg, hh, Nat.odd_iff.1 o] <;> ring
      rw [ends h0 h1 (f := fun i => sg (e i k)) (fun i => sg_abs _) T]
      have q : (1 - (-K)) ≠ 0 := by linarith
      have : (1 - K) * sg (e 0 k) + (1 - K) * K * sg (e 1 k) = (1 - K) ^ 2 * sg m := by
        cases hh : m <;> simp [e, ka, sg, hh] <;> ring
      rw [this]; field_simp
      rw [show (1 - K) * sg m * ((1 - K) * (1 - -K) + -K ^ 2) = (1 - K) * sg m * (1 - 2 * K ^ 2) by ring, h2]; ring

end Breath
