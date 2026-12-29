/- The cube breathes from 0 to π (BDCBA-16, sections 3 and 4). Question by the gardener. Written proof by Claude, reviewed by ChatGPT.
   Machine-checked version by Claude, 29 December 2026 (UTC). Steps are counted from 0 here.
   At angle θ the turning number is c = -(1/2)·e^(iθ). c = -1/2 is outward, c = 1/2 is inward, and c.im ≠ 0 is every angle between. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace CubeBreath
open Complex

abbrev Door (D : ℕ) := Fin D → Bool
abbrev Road (D : ℕ) := ℕ → Door D
/-- never the same door twice in a row -/
def Legal {D} (r : Road D) : Prop := ∀ i, r i ≠ r (i+1)
def sg (b : Bool) : ℝ := if b then 1 else -1
/-- where an endless road ends, in direction k -/
noncomputable def place {D} (c : ℂ) (r : Road D) (k : Fin D) : ℂ := (1 - c) * ∑' i, c ^ i * (sg (r i k) : ℂ)

theorem sg_abs (b) : |sg b| = 1 := by cases b <;> simp [sg]
theorem sg_ne {a b : Bool} (h : a ≠ b) : sg b = - sg a := by cases a <;> cases b <;> simp_all [sg]
theorem sg_inj {a b : Bool} (h : sg a = sg b) : a = b := by cases a <;> cases b <;> simp_all [sg] <;> norm_num at h

section series
variable {c : ℂ} (hc : ‖c‖ ≤ 1/2) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1)
include hc hf
theorem term_le (i) : ‖c ^ i * (f i : ℂ)‖ ≤ (1/2 : ℝ) ^ i := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc ‖c‖ ^ i * |f i| ≤ (1/2) ^ i * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc i) (hf i) (abs_nonneg _) (by positivity)
    _ = _ := mul_one _
theorem summ : Summable fun i => c ^ i * (f i : ℂ) := Summable.of_norm_bounded summable_geometric_two (term_le hc hf)
theorem sum_le : ‖∑' i, c ^ i * (f i : ℂ)‖ ≤ 2 := tsum_of_norm_bounded hasSum_geometric_two (term_le hc hf)
theorem peel : ∑' i, c ^ i * (f i : ℂ) = f 0 + c * ∑' i, c ^ i * (f (i+1) : ℂ) := by
  rw [(summ hc hf).tsum_eq_zero_add, ← tsum_mul_left]; simp only [pow_zero, one_mul]
  congr 1; apply tsum_congr; intro i; ring
/-- the first two steps, and a rest of size at most 1/2 -/
theorem two_steps : ∃ R : ℂ, ‖R‖ ≤ 1/2 ∧ ∑' i, c ^ i * (f i : ℂ) = f 0 + c * f 1 + R := by
  refine ⟨c * (c * ∑' i, c ^ i * (f (i+1+1) : ℂ)), ?_, ?_⟩
  · have := sum_le hc (f := fun i => f (i+1+1)) (fun i => hf _)
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg c, norm_nonneg (∑' i, c ^ i * (f (i+1+1) : ℂ)), mul_nonneg (norm_nonneg c) (norm_nonneg (∑' i, c ^ i * (f (i+1+1) : ℂ))), mul_le_mul hc this (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]
  · rw [peel hc hf, peel hc (f := fun i => f (i+1)) (fun i => hf _)]; ring
end series

/-! ## The meetings live only at the two ends -/
def Digit (a : ℕ → ℝ) : Prop := ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1
theorem Digit.le {a} (h : Digit a) (i) : |a i| ≤ 1 := by rcases h i with h | h | h <;> simp [h]

theorem far {c : ℂ} (hc : ‖c‖ = 1/2) (hi : c.im ≠ 0) {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) : 1/2 < ‖(x:ℂ) + c * y‖ := by
  have n : c.re * c.re + c.im * c.im = 1/4 := by
    have := Complex.sq_norm c; rw [hc, Complex.normSq_apply] at this; linarith
  have p : 0 < c.im * c.im := mul_self_pos.2 hi
  have r1 : c.re < 1/2 := by nlinarith
  have r2 : -(1/2) < c.re := by nlinarith
  have q : (1/2:ℝ)^2 < ‖(x:ℂ) + c * y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_add]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) q

theorem digits_vanish {c : ℂ} (hc : ‖c‖ = 1/2) (hi : c.im ≠ 0) (n : ℕ) : ∀ a, Digit a → ∑' i, c ^ i * (a i : ℂ) = 0 → a n = 0 := by
  have first : ∀ a, Digit a → ∑' i, c ^ i * (a i : ℂ) = 0 → a 0 = 0 := by
    intro a ha h
    rcases ha 0 with h0 | h0
    · exact h0
    · obtain ⟨R, hR, e⟩ := two_steps hc.le ha.le
      have := far hc hi h0 (ha 1)
      have e' : (a 0 : ℂ) + c * a 1 = -R := by rw [h] at e; linear_combination -e
      rw [e', norm_neg] at this; linarith
  have c0 : c ≠ 0 := by rintro rfl; simp at hi
  induction n with
  | zero => exact first
  | succ n ih =>
    intro a ha h
    refine ih (fun i => a (i+1)) (fun i => ha _) ?_
    have := peel hc.le ha.le
    rw [h, first a ha h] at this; simpa [c0] using this.symm

/-- half the difference of two roads -/
noncomputable def diff {D} (r s : Road D) (k : Fin D) (i : ℕ) : ℝ := (sg (r i k) - sg (s i k)) / 2
theorem diff_digit {D} (r s : Road D) (k) : Digit (diff r s k) := by
  intro i; simp only [diff]; cases r i k <;> cases s i k <;> norm_num [sg]
theorem diff_sum {D} {c : ℂ} (hc : ‖c‖ ≤ 1/2) (r s : Road D) (k) (h : place c r k = place c s k) : ∑' i, c ^ i * (diff r s k i : ℂ) = 0 := by
  have ne : (1:ℂ) - c ≠ 0 := by
    intro e; have : c = 1 := by linear_combination -e
    rw [this] at hc; norm_num at hc
  have e := mul_left_cancel₀ ne h
  have a := summ hc (f := fun i => sg (r i k)) (fun i => (sg_abs _).le)
  have b := summ hc (f := fun i => sg (s i k)) (fun i => (sg_abs _).le)
  have t : ∑' i, c ^ i * (diff r s k i : ℂ) = (∑' i, c ^ i * (sg (r i k) : ℂ) - ∑' i, c ^ i * (sg (s i k) : ℂ)) / 2 := by
    rw [← a.tsum_sub b, ← tsum_div_const]; apply tsum_congr; intro i; simp only [diff]; push_cast; ring
  rw [t, e]; simp
theorem same_of_diff {D} {r s : Road D} (h : ∀ k i, diff r s k i = 0) : r = s := by
  funext i k; exact sg_inj (by have := h k i; simp only [diff] at this; linarith)

/-- BETWEEN THE ENDS NO TWO DIFFERENT ROADS MEET, in every number of dimensions, legal or not. -/
theorem no_meetings_between {D} {c : ℂ} (hc : ‖c‖ = 1/2) (hi : c.im ≠ 0) {r s : Road D} (h : ∀ k, place c r k = place c s k) : r = s :=
  same_of_diff fun k i => digits_vanish hc hi i _ (diff_digit r s k) (diff_sum hc.le r s k (h k))

/-- NO TWO DIFFERENT ROADS MEET AT BOTH ENDS. -/
theorem not_both_ends {D} {r s : Road D} (o : ∀ k, place (-(1/2)) r k = place (-(1/2)) s k) (j : ∀ k, place (1/2) r k = place (1/2) s k) : r = s := by
  have n1 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have n2 : ‖(-(1/2):ℂ)‖ = 1/2 := by rw [norm_neg]; exact n1
  have first : ∀ a, Digit a → ∑' i, (1/2:ℂ) ^ i * (a i : ℂ) = 0 → ∑' i, (-(1/2):ℂ) ^ i * (a i : ℂ) = 0 → a 0 = 0 := by
    intro a ha h1 h2
    obtain ⟨R, hR, e⟩ := two_steps n1.le ha.le
    obtain ⟨T, hT, g⟩ := two_steps n2.le ha.le
    have e' : ((a 0 + a 1 / 2 : ℝ) : ℂ) = -R := by rw [h1] at e; push_cast; linear_combination -e
    have g' : ((a 0 - a 1 / 2 : ℝ) : ℂ) = -T := by rw [h2] at g; push_cast; linear_combination -g
    have E := congrArg norm e'; have G := congrArg norm g'
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at E G
    rw [← E] at hR; rw [← G] at hT
    rw [abs_le] at hR hT
    rcases ha 0 with h | h | h <;> rcases ha 1 with h' | h' | h' <;> rw [h, h'] at hR hT <;> first | exact h | (exfalso; linarith [hR.1, hR.2, hT.1, hT.2])
  have all : ∀ n a, Digit a → ∑' i, (1/2:ℂ) ^ i * (a i : ℂ) = 0 → ∑' i, (-(1/2):ℂ) ^ i * (a i : ℂ) = 0 → a n = 0 := by
    intro n; induction n with
    | zero => exact first
    | succ n ih =>
      intro a ha h1 h2
      have z := first a ha h1 h2
      refine ih (fun i => a (i+1)) (fun i => ha _) ?_ ?_
      · have := peel n1.le ha.le; rw [h1, z] at this; simpa using this.symm
      · have := peel n2.le ha.le; rw [h2, z] at this; simpa using this.symm
  exact same_of_diff fun k i => all i _ (diff_digit r s k) (diff_sum n1.le r s k (j k)) (diff_sum n2.le r s k (o k))

/-! ## The centre stays empty all the way -/
/-- everywhere but at the inward end, some direction stays this far from the centre -/
theorem centre_open {D} {c : ℂ} (hc : ‖c‖ = 1/2) (hn : c ≠ 1/2) {r : Road D} (L : Legal r) :
    1/2 < ‖1 - c‖ ∧ ∃ k, ‖1 - c‖ * (‖1 - c‖ - 1/2) ≤ ‖place c r k‖ := by
  constructor
  · have n : c.re * c.re + c.im * c.im = 1/4 := by
      have := Complex.sq_norm c; rw [hc, Complex.normSq_apply] at this; linarith
    have r1 : c.re < 1/2 := by
      rcases lt_or_ge c.re (1/2) with h | h
      · exact h
      · exfalso; apply hn
        have i0 : c.im = 0 := by nlinarith [mul_self_nonneg c.im]
        have r0 : c.re = 1/2 := by rw [i0] at n; nlinarith
        apply Complex.ext <;> simp [i0, r0]
    have q : (1/2:ℝ)^2 < ‖1 - c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) q
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (L 0)
    refine ⟨k, ?_⟩
    obtain ⟨R, hR, e⟩ := two_steps hc.le (f := fun i => sg (r i k)) (fun i => (sg_abs _).le)
    simp only [place]; rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e2 : ∑' i, c ^ i * (sg (r i k) : ℂ) = (1 - c) * sg (r 0 k) - (-R) := by
      rw [e, sg_ne hk]; push_cast; ring
    rw [e2]
    have m : ‖(1 - c) * (sg (r 0 k) : ℂ)‖ = ‖1 - c‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sg_abs, mul_one]
    have := norm_sub_norm_le ((1 - c) * (sg (r 0 k) : ℂ)) (-R)
    rw [m, norm_neg] at this; linarith

/-- the first three steps inward, and a rest of size at most 1/4 -/
theorem inward {D} (r : Road D) (k) : ∃ R : ℂ, ‖R‖ ≤ 1/4 ∧ place (1/2) r k = 1/2 * (((sg (r 0 k) + sg (r 1 k) / 2 + sg (r 2 k) / 4 : ℝ) : ℂ) + R) := by
  have n1 : ‖(1/2:ℂ)‖ ≤ 1/2 := by norm_num
  have b : ∀ i, |sg (r i k)| ≤ 1 := fun i => (sg_abs _).le
  obtain ⟨T, hT, e⟩ := two_steps n1 (f := fun i => sg (r (i+1) k)) (fun i => b _)
  refine ⟨1/2 * T, ?_, ?_⟩
  · rw [norm_mul]; norm_num; linarith
  · simp only [place]; rw [peel n1 b, e]; push_cast; ring

/-- AT THE INWARD END THE ROOM IS AT LEAST A QUARTER. -/
theorem inward_room {D} {r : Road D} (L : ∀ i, r i ≠ r (i+2)) : ∃ k, 1/4 ≤ ‖place (1/2) r k‖ := by
  have key : ∀ k, 3/4 ≤ |sg (r 0 k) + sg (r 1 k) / 2 + sg (r 2 k) / 4| → 1/4 ≤ ‖place (1/2) r k‖ := by
    intro k h
    obtain ⟨R, hR, e⟩ := inward r k
    rw [e, norm_mul]
    have := norm_sub_norm_le (((sg (r 0 k) + sg (r 1 k) / 2 + sg (r 2 k) / 4 : ℝ) : ℂ)) (-R)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
    have h2 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [h2]; linarith
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (L 1)
  refine ⟨k, key k ?_⟩
  revert hk; cases r 0 k <;> cases r 1 k <;> cases r 2 k <;> simp [sg] <;> norm_num [abs_of_pos, abs_of_neg]

/-- THE CENTRE IS NEVER REACHED, at any angle. -/
theorem centre_never {D} {c : ℂ} (hc : ‖c‖ = 1/2) {r : Road D} (L : Legal r) : ∃ k, place c r k ≠ 0 := by
  by_cases hn : c = 1/2
  · obtain ⟨k, h⟩ := inward_room L
    refine ⟨k, fun e => ?_⟩; rw [hn] at e; rw [e, norm_zero] at h; linarith
  · obtain ⟨p, k, h⟩ := centre_open hc hn L
    refine ⟨k, fun e => ?_⟩; rw [e, norm_zero] at h; nlinarith [norm_nonneg (1 - c)]

/-- a legal road that stops on the wall: + - + - - - … in the first direction, + - - + - + … in the others -/
def wall (D : ℕ) : Road (D+2) := fun i k => if k = 0 then i = 0 ∨ i = 2 else i = 0 ∨ (i ≠ 1 ∧ i % 2 = 1)
theorem wall_legal (D) : Legal (wall D) := by
  intro i e
  have a := congrFun e 0; have b := congrFun e 1
  have ne : (1 : Fin (D+2)) ≠ 0 := by simp
  simp only [wall, ite_true, decide_eq_decide] at a
  simp only [wall, ne, ite_false, decide_eq_decide] at b
  omega
/-- THE INWARD ROOM IS EXACTLY A QUARTER in two or more dimensions. -/
theorem wall_touched (D) (k) : ‖place (1/2) (wall D) k‖ ≤ 1/4 := by
  have h2 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  by_cases hk : k = 0
  · subst hk
    have n1 : ‖(1/2:ℂ)‖ ≤ 1/2 := h2.le
    have b : ∀ i, |sg (wall D i 0)| ≤ 1 := fun i => (sg_abs _).le
    have t : ∑' i, (1/2:ℂ) ^ i * (sg (wall D (i+1+1+1) 0) : ℂ) = -2 := by
      have : ∀ i, (1/2:ℂ) ^ i * (sg (wall D (i+1+1+1) 0) : ℂ) = ((-(1/2)^i : ℝ) : ℂ) := by intro i; simp [wall, sg]
      simp_rw [this]; rw [← Complex.ofReal_tsum, tsum_neg, tsum_geometric_two]; norm_num
    have e : place (1/2) (wall D) 0 = 1/4 := by
      simp only [place]
      rw [peel n1 b, peel n1 (f := fun i => sg (wall D (i+1) 0)) (fun i => b _), peel n1 (f := fun i => sg (wall D (i+1+1) 0)) (fun i => b _), t]
      norm_num [wall, sg]
    rw [e]; norm_num
  · have n1 : ‖(1/2:ℂ)‖ ≤ 1/2 := h2.le
    have b : ∀ i, |sg (wall D i k)| ≤ 1 := fun i => (sg_abs _).le
    obtain ⟨T, hT, e⟩ := two_steps n1 (f := fun i => sg (wall D (i+1+1) k)) (fun i => b _)
    have : place (1/2) (wall D) k = 3/16 + 1/8 * T := by
      simp only [place]; rw [peel n1 b, peel n1 (f := fun i => sg (wall D (i+1) k)) (fun i => b _), e]
      norm_num [wall, sg, hk]; ring
    rw [this]
    calc _ ≤ ‖(3/16:ℂ)‖ + ‖(1/8:ℂ) * T‖ := norm_add_le _ _
      _ ≤ 1/4 := by rw [norm_mul]; norm_num; linarith

/-! ## The same, said with the angle -/
/-- the turning number at angle θ: -(1/2)·(cos θ + i sin θ) -/
noncomputable def turning (θ : ℝ) : ℂ := ⟨-(Real.cos θ / 2), -(Real.sin θ / 2)⟩
theorem turning_size (θ) : ‖turning θ‖ = 1/2 := by
  have q : ‖turning θ‖ ^ 2 = (1/2:ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [turning]; nlinarith [Real.sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 q
theorem outward_end : turning 0 = -(1/2) := by apply Complex.ext <;> simp [turning]
/-- two different roads can meet only where sin θ = 0: at 0, π, 2π … -/
theorem meetings_only_at_the_ends {D} {θ : ℝ} {r s : Road D} (ne : r ≠ s) (h : ∀ k, place (turning θ) r k = place (turning θ) s k) : Real.sin θ = 0 := by
  by_contra q
  exact ne (no_meetings_between (turning_size θ) (by simp only [turning]; intro e; apply q; linarith) h)
theorem home_stays_open {D} (θ : ℝ) {r : Road D} (L : Legal r) : ∃ k, place (turning θ) r k ≠ 0 := centre_never (turning_size θ) L
end CubeBreath
