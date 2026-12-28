import InfiniteRoads
open Garden Letter Mode
-- FALSE ON PURPOSE: claims that o1, o2, o3 have no fourth companion. This file must not compile.
theorem only_three : ¬ ∃ s, legal s ∧ meet opn o1 s ∧ s ≠ o1 ∧ s ≠ o2 ∧ s ≠ o3 := by
  intro ⟨s, h, k, a, b, c⟩; simp_all [legal, meet]
