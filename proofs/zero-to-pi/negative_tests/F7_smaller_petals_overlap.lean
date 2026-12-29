/- The arithmetic of the leap in single wheels, without the older outward formula. Claude, 29 December 2026 (UTC), after an extension by ChatGPT.
   The geometry of circles is in the written proof, not here. -/
import BreathEnds
namespace CubeBreath
/-- At angle 0 the centre of a petal beside a hinge is at distance (1+K)·|1 - K·e^(iψ)| from the big centre.
    With c = cos ψ and (1-c)/2 = sin²(ψ/2): if sin²(ψ/2)·(1+K)² < K, that is less than 1 + K², so the petal and the big circle overlap. -/
theorem petal_overlaps {K c : ℝ} (hK : 0 < K) (h : (1 - c)/2 * (1 + K)^2 < 2*K) :
    (1 + K)^2 * (1 - 2*K*c + K^2) < (1 + K^2)^2 := by
  nlinarith [mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 4*K)]
/-- the size 6/5·s² overlaps at angle 0 when s ≤ 7/25, that is from 12 letters on; `finite_leap_sizes` says it is safe afterwards -/
theorem overlap_size {s : ℝ} (hs : 0 < s) (h : s ≤ 7/25) : s^2 * (1 + 6/5*s^2)^2 < 6/5 * s^2 := by
  have a : s^2 ≤ 49/625 := by nlinarith
  have p : 0 < s^2 := by positivity
  have q : (1 + 6/5*s^2)^2 < 6/5 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left q p]
end CubeBreath
