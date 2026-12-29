/- Different legal roads do meet at the inward end, in two or more dimensions. Claude, 29 December 2026 (UTC). -/
import BreathEnds
namespace CubeBreath
open Complex
/-- first direction: one sign, then the other for ever. Other directions: + - + - … -/
def twin (D : ℕ) (b : Bool) : Road (D+2) := fun i k => if k = 0 then (if i = 0 then b else !b) else decide (i % 2 = 0)
theorem twin_legal (D b) : Legal (twin D b) := by
  intro i e
  have ne : (1 : Fin (D+2)) ≠ 0 := by simp
  have h := congrFun e 1
  simp only [twin, ne, ite_false, decide_eq_decide] at h
  omega
theorem twin_differ (D) : twin D true ≠ twin D false := by
  intro e; have := congrFun (congrFun e 0) 0; simp [twin] at this
theorem twin_centre (D b) : place (1/2) (twin D b) 0 = 0 := by
  have n1 : ‖(1/2:ℂ)‖ ≤ 1/2 := by norm_num
  have t : ∑' i, (1/2:ℂ) ^ i * (sg (twin D b (i+1) 0) : ℂ) = 2 * (sg (!b) : ℂ) := by
    have : ∀ i, (1/2:ℂ) ^ i * (sg (twin D b (i+1) 0) : ℂ) = ((((1/2:ℝ)^i * sg (!b)) : ℝ) : ℂ) := by intro i; simp [twin]
    simp_rw [this]; rw [← Complex.ofReal_tsum, tsum_mul_right, tsum_geometric_two]; push_cast; ring
  simp only [place]
  rw [peel n1 (f := fun i => sg (twin D b i 0)) (fun i => (sg_abs _).le), t]
  cases b <;> simp [twin, sg]
/-- TWO DIFFERENT LEGAL ROADS MEET AT π. -/
theorem meeting_at_pi (D) : ∃ r s : Road (D+1), Legal r ∧ Legal s ∧ r ≠ s ∧ ∀ k, place (turning Real.pi) r k = place (turning Real.pi) s k := by
  refine ⟨twin D true, twin D false, twin_legal D _, twin_legal D _, twin_differ D, fun k => ?_⟩
  rw [inward_end]
  by_cases hk : k = 0
  · subst hk; rw [twin_centre, twin_centre]
  · simp [place, twin, hk]
end CubeBreath
