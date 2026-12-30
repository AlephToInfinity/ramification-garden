/-
The exact formula of the breath.

A road of n letters shrinks by K at every letter. When it may still grow, the narrowest space
between neighbouring distances is 2 * K^(n-1) * (1 - 3K). When it stops at n letters, the spaces are
2 * K^d * (1 - 3K + 2 * K^(n-d)) for d = 0, ..., n-2, and the smallest distance is 2 * K^(n-1) * (1 - K).
These expressions come from the written note "The exact breathing room". Here they are taken as given:
this file proves which K is best for them. It does not prove the geometry that leads to them.
Written by Claude for the gardener, 29 December 2026.
-/
import Mathlib

namespace LivingRoad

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

end LivingRoad

#print axioms LivingRoad.breath_is_best
#print axioms LivingRoad.kept_open
#print axioms LivingRoad.twenty_two
#print axioms LivingRoad.finished_equal
#print axioms LivingRoad.finished_best
