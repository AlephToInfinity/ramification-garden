/- Additions asked for by ChatGPT's review of BDCBA-20. Claude, 29 December 2026 (UTC). CubeBreath.lean is unchanged. -/
import CubeBreath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace CubeBreath
open Complex
/-- the inward end of the breath -/
theorem inward_end : turning Real.pi = 1/2 := by apply Complex.ext <;> norm_num [turning]
/-- so at angle π every legal endless road keeps a quarter away from the centre -/
theorem inward_room_at_pi {D} {r : Road D} (L : Legal r) : ∃ k, 1/4 ≤ ‖place (turning Real.pi) r k‖ := by
  rw [inward_end]; exact inward_room L

/-! ## The arithmetic of the finite leap (extension by ChatGPT)
`s` stands for sin(π/n) and `t` for tan(π/n). For n ≥ 10, s < 31/100. The geometry itself is not in Lean. -/
/-- every solution of the older outward equation is smaller than 6/5·s² -/
theorem outward_below {s K : ℝ} (hs : 0 < s) (h0 : 0 ≤ K) (h : K = s^2 * (1 - K) * (1 + K)^2) : K < 6/5 * s^2 := by
  have b : (1 - K) * (1 + K)^2 ≤ 32/27 := by nlinarith [mul_nonneg (sq_nonneg (3*K - 1)) (by linarith : (0:ℝ) ≤ 3*K + 5)]
  have p : 0 < s^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left b p.le]
/-- and 6/5·s² satisfies both safety conditions, for every angle after 0 -/
theorem finite_leap_sizes {s t : ℝ} (hs : 0 < s) (h1 : s ≤ 31/100) (ht : s ≤ t) :
    let K := 6/5 * s^2; K < 1/3 ∧ K * (1 + K) / (1 - 3*K) < t ∧ K * (1 + K) / (1 - K)^2 < s := by
  intro K
  have k1 : K ≤ 6/5 * (31/100) * s := by simp only [K]; nlinarith
  have k2 : K ≤ 12/100 := by nlinarith
  have k0 : 0 < K := by simp only [K]; positivity
  refine ⟨by linarith, lt_of_lt_of_le ?_ ht, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]; nlinarith [mul_pos hs k0]
  · have q : (88/100:ℝ)^2 ≤ (1 - K)^2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hs k0, mul_le_mul_of_nonneg_left q hs.le]
end CubeBreath
