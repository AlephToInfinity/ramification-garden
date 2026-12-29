/- The Breathing Room is exactly as large as we say, for every ratio up to 1/√2.
   Written deduction by ChatGPT, 29 December 2026 (UTC), from the road in `home_is_reached`. Machine-checked by Claude. The files imported here are unchanged. -/
import TheBreathingRoom

namespace Breath

/-- THE WALL IS TOUCHED for every ratio K with 0 < K ≤ 1/√2, in two or more dimensions, with any closed first door or none.
    First direction + + - - - ..., all others + - - + - + - ... -/
theorem wall_is_touched {D} (hD : 1 ≤ D) (h : Option (Door D)) {K : ℝ} (h0 : 0 < K) (h2 : 2 * K ^ 2 ≤ 1) :
    ∃ l : Road D, Legal h l ∧ (∀ k, |arrive (ratio D K) l k| ≤ 1 - 2 * K ^ 2) ∧ ∃ k, |arrive (ratio D K) l k| = 1 - 2 * K ^ 2 := by
  have h1 : K < 1 := by nlinarith
  have r0 : 0 ≤ 1 - 2 * K ^ 2 := by linarith
  obtain ⟨m, hm⟩ := two_ways (by omega) h
  let a : Fin D := ⟨0, by omega⟩
  let b : Fin D := ⟨1, by omega⟩
  have ba : b ≠ a := by simp [a, b, Fin.ext_iff]
  let e : ℕ → Door D := fun i k => m == (if k = a then decide (i ≤ 1) else decide (i = 0 ∨ (i ≠ 1 ∧ i % 2 = 1)))
  have A : arrive (ratio D K) (ofDigits e) a = (1 - 2 * K ^ 2) * sg m := by
    have T : HasSum (fun i => (1 - K) * K ^ (i+2) * sg (e (i+2) a)) (-(sg m * K ^ 2)) := by
      have g := (ratio_tail h0 h1 2).mul_left (-(sg m))
      convert g using 1
      · funext i
        have u : ¬ (i + 2 ≤ 1) := by omega
        cases hh : m <;> simp [e, u, sg, hh] <;> ring
      · ring
    unfold arrive ratio even; simp only [dir_digits]
    rw [ends h0 h1 (f := fun i => sg (e i a)) (fun i => sg_abs _) T]
    cases hh : m <;> simp [e, sg, hh] <;> ring
  have B : ∀ k, k ≠ a → arrive (ratio D K) (ofDigits e) k = (1 - K) / (1 + K) * (1 - 2 * K ^ 2) * sg m := by
    intro k ka
    have G : HasSum (fun i => (-K) ^ i) (1 - (-K))⁻¹ := hasSum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos h0]; exact h1)
    have T : HasSum (fun i => (1 - K) * K ^ (i+2) * sg (e (i+2) k)) (-(sg m * (1 - K) * K ^ 2) * (1 - (-K))⁻¹) := by
      convert G.mul_left (-(sg m * (1 - K) * K ^ 2)) using 1
      funext i
      rcases Nat.even_or_odd i with o | o
      · rw [neg_pow, o.neg_one_pow]; cases hh : m <;> simp [e, ka, sg, hh, Nat.even_iff.1 o] <;> ring
      · rw [neg_pow, o.neg_one_pow]; cases hh : m <;> simp [e, ka, sg, hh, Nat.odd_iff.1 o] <;> ring
    unfold arrive ratio even; simp only [dir_digits]
    rw [ends h0 h1 (f := fun i => sg (e i k)) (fun i => sg_abs _) T]
    have : (1 - K) * sg (e 0 k) + (1 - K) * K * sg (e 1 k) = (1 - K) ^ 2 * sg m := by
      cases hh : m <;> simp [e, ka, sg, hh] <;> ring
    have q : (1 + K) ≠ 0 := by linarith
    rw [this, sub_neg_eq_add]; field_simp; ring
  refine ⟨ofDigits e, digits_legal (fun i => ?_) (fun x hx q => hm x hx ?_), fun k => ?_, a, ?_⟩
  · by_cases z : i = 1
    · exact ⟨b, by subst z; simp [e, ba]⟩
    · refine ⟨a, ?_⟩
      rcases Nat.eq_zero_or_pos i with y | y
      · subst y; simp [e]
      · have u : ¬ (i ≤ 1) := by omega
        have v : ¬ (i + 1 ≤ 1) := by omega
        simp only [e, ite_true, u, v]
  · rw [← q]; funext k; by_cases ka : k = a <;> simp [e, ka]
  · by_cases ka : k = a
    · rw [ka, A, abs_mul, sg_abs, mul_one, abs_of_nonneg r0]
    · have p : 0 < 1 + K := by linarith
      have f0 : 0 ≤ (1 - K) / (1 + K) := div_nonneg (by linarith) p.le
      have f1 : (1 - K) / (1 + K) ≤ 1 := by rw [div_le_one p]; linarith
      rw [B k ka, abs_mul, sg_abs, mul_one, abs_of_nonneg (mul_nonneg f0 r0)]
      exact mul_le_of_le_one_left r0 f1
  · rw [A, abs_mul, sg_abs, mul_one, abs_of_nonneg r0]

/-- THE EXACT ROOM. For 0 < K ≤ 1/√2 and two or more dimensions, 1 - 2K^2 is the largest half-width r such that
    every legal road ends at distance at least r from the centre in some direction. -/
theorem exact_room {D} (hD : 2 ≤ D) (h : Option (Door D)) {K : ℝ} (h0 : 0 < K) (h2 : 2 * K ^ 2 ≤ 1) (r : ℝ) :
    (∀ l : Road D, Legal h l → ∃ k, r ≤ |arrive (ratio D K) l k|) ↔ r ≤ 1 - 2 * K ^ 2 := by
  constructor
  · intro H
    obtain ⟨l, L, w, _⟩ := wall_is_touched hD h h0 h2
    obtain ⟨k, q⟩ := H l L
    exact q.trans (w k)
  · intro q l L
    obtain ⟨k, p⟩ := empty_room h0 (by nlinarith) L
    exact ⟨k, q.trans p⟩

end Breath
