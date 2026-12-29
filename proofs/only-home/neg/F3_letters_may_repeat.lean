/- Only HOME lives in the room: the garden of four letters, steps of one half, open and folded.
   Claude, 29 December 2026 (UTC). Lean 4 only, no Mathlib. InfiniteRoads.lean is an unchanged copy; X, Y, legal and Mode are its definitions.
   After n letters the centre is at X/2^n, Y/2^n, on a scale where endless roads reach |x| + |y| = 1. -/
import InfiniteRoads
namespace Garden
open Mode

theorem up (a : Signs) (k : Nat) : ∀ j, (U a k - 1) * 2 ^ j + 1 ≤ U a (k + j)
  | 0 => by simp
  | j+1 => by
    have h := up a k j
    have s : -1 ≤ sg (a (k+j)) := by cases a (k+j) <;> decide
    show _ ≤ 2 * U a (k+j) + sg (a (k+j))
    have e : (U a k - 1) * (2:Int) ^ (j+1) = 2 * ((U a k - 1) * 2 ^ j) := by rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm]
    omega
theorem down (a : Signs) (k : Nat) : ∀ j, U a (k + j) ≤ (U a k + 1) * 2 ^ j - 1
  | 0 => by simp
  | j+1 => by
    have h := down a k j
    have s : sg (a (k+j)) ≤ 1 := by cases a (k+j) <;> decide
    show 2 * U a (k+j) + sg (a (k+j)) ≤ _
    have e : (U a k + 1) * (2:Int) ^ (j+1) = 2 * ((U a k + 1) * 2 ^ j) := by rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm]
    omega
/-- once a diagonal stands at 3 or more, it keeps more than its distance -/
theorem keeps (a : Signs) (k j : Nat) (h : 3 ≤ U a k ∨ U a k ≤ -3) : 2 * 2 ^ j + 1 ≤ U a (k+j) ∨ U a (k+j) ≤ -(2 * 2 ^ j + 1) := by
  have P : (0:Int) < 2 ^ j := Int.pow_pos (by decide)
  rcases h with h | h
  · left; have u := up a k j
    have := Int.mul_le_mul_of_nonneg_right (show (2:Int) ≤ U a k - 1 by omega) (Int.le_of_lt P); omega
  · right; have u := down a k j
    have := Int.mul_le_mul_of_nonneg_right (show U a k + 1 ≤ (-2:Int) by omega) (Int.le_of_lt P); omega
/-- distance from HOME after n letters, in whole numbers -/
def away (m : Mode) (w : Road) (n : Nat) : Nat := (X m w n).natAbs + (Y m w n).natAbs
theorem away_a (m w n) : (U (sa m w) n).natAbs ≤ away m w n := by have := U_XY m w n; unfold away; omega
theorem away_b (m w n) : (U (sb m w) n).natAbs ≤ away m w n := by have := U_XY m w n; unfold away; omega

/-- OPEN GARDEN. After one letter the centre is exactly on the wall. After two or more it is outside: |x| + |y| > 1/2. -/
theorem open_wall {w : Road} : 2 * away opn w 1 = 2 ^ 1 := by
  simp only [away, X, Y, fr]; cases w 0 <;> decide
theorem open_outside {w : Road} (L : w 0 ≠ Letter.D) (j : Nat) : 2 ^ (j+2) < 2 * away opn w (j+2) := by
  have o := ((closed_door_is_a_direction opn w).1 L).2 0
  have P : (2:Int) ^ (j+2) = 4 * 2 ^ j := by rw [Int.pow_succ, Int.pow_succ]; omega
  have k : (3 ≤ U (sa opn w) 2 ∨ U (sa opn w) 2 ≤ -3) ∨ (3 ≤ U (sb opn w) 2 ∨ U (sb opn w) 2 ≤ -3) := by
    simp only [U]; revert o
    cases sa opn w 0 <;> cases sa opn w (0+1) <;> cases sb opn w 0 <;> cases sb opn w (0+1) <;> decide
  have : ((2 ^ (j+2) : Nat) : Int) = 2 ^ (j+2) := by simp
  rcases k with k | k
  · have h := keeps _ 2 j k; have a := away_a opn w (2+j); rw [Nat.add_comm 2 j] at h a; omega
  · have h := keeps _ 2 j k; have a := away_b opn w (2+j); rw [Nat.add_comm 2 j] at h a; omega

/-- FOLDED GARDEN. One letter is well outside. Two letters are on the wall or outside. Three or more are outside: |x| + |y| > 1/4. -/
theorem fold_one {w : Road} : 2 ^ 1 < 4 * away fold w 1 := by
  simp only [away, X, Y, fr]; cases w 0 <;> decide
theorem fold_two {w : Road} (L : legal w) : 2 ^ 2 ≤ 4 * away fold w 2 := by
  have a := away_a fold w 2
  have : 1 ≤ (U (sa fold w) 2).natAbs := by simp only [U]; cases sa fold w 0 <;> cases sa fold w (0+1) <;> decide
  omega
theorem fold_outside {w : Road} (L : legal w) (j : Nat) : 2 ^ (j+3) < 4 * away fold w (j+3) := by
  have o := ((closed_door_is_a_direction fold w).1 L).2 0
  have o' := ((closed_door_is_a_direction fold w).1 L).2 1
  have P : (2:Int) ^ (j+3) = 8 * 2 ^ j := by rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]; omega
  have k : (3 ≤ U (sa fold w) 3 ∨ U (sa fold w) 3 ≤ -3) ∨ (3 ≤ U (sb fold w) 3 ∨ U (sb fold w) 3 ≤ -3) := by
    simp only [U]; revert o o'
    cases sa fold w 0 <;> cases sa fold w (0+1) <;> cases sa fold w (0+1+1) <;> cases sb fold w 0 <;> cases sb fold w (0+1) <;> cases sb fold w (0+1+1) <;> decide
  have : ((2 ^ (j+3) : Nat) : Int) = 2 ^ (j+3) := by simp
  rcases k with k | k
  · have h := keeps _ 3 j k; have a := away_a fold w (3+j); rw [Nat.add_comm 3 j] at h a; omega
  · have h := keeps _ 3 j k; have a := away_b fold w (3+j); rw [Nat.add_comm 3 j] at h a; omega

/-- ONLY HOME LIVES IN THE ROOM: for every address of one or more letters, the centre is not inside. -/
theorem only_home_open {w : Road} (L : legal w) {n : Nat} (h : 1 ≤ n) : 2 ^ n ≤ 2 * away opn w n := by
  match n, h with
  | 1, _ => exact Nat.le_of_eq open_wall.symm
  | j+2, _ => exact Nat.le_of_lt (open_outside L j)
theorem only_home_fold {w : Road} (L : legal w) {n : Nat} (h : 1 ≤ n) : 2 ^ n ≤ 4 * away fold w n := by
  match n, h with
  | 1, _ => exact Nat.le_of_lt fold_one
  | 2, _ => exact fold_two L
  | j+3, _ => exact Nat.le_of_lt (fold_outside L j)
end Garden
