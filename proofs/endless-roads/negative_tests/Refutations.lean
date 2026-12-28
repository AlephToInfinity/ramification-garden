import InfiniteRoads
open Garden Letter Mode
/-- V1 is false: in open mode o1, o2 and o3 meet and differ. -/
theorem V1_is_false : ¬ ∀ (m : Mode) (p q r : Road), legal p → meet m p q → meet m p r → p ≠ q → p ≠ r → q = r := fun h =>
  open_four_roads.2.2.2.2.2.1 (h opn o1 o2 o3 open_four_roads.1.1 open_four_roads.2.1.1 open_four_roads.2.1.2.1 open_four_roads.2.2.1 open_four_roads.2.2.2.1)
/-- V2 is false: without the closed door, folded roads can meet three (indeed four) at a time. -/
theorem V2_is_false : ¬ ∀ p q r : Road, meet fold p q → meet fold p r → p ≠ q → p ≠ r → q = r := by
  intro h
  have e := h (spell fold uP vP) (spell fold uP vN) (spell fold uN vP) (meet_spell (same_refl _) same_v) (meet_spell same_u (same_refl _))
    (fun e => absurd (congrFun e 2) (by decide)) (fun e => absurd (congrFun e 0) (by decide))
  exact absurd (congrFun e 0) (by decide)
/-- V3 is false: o4 is the fourth companion. -/
theorem V3_is_false : ∃ s, legal s ∧ meet opn o1 s ∧ s ≠ o1 ∧ s ≠ o2 ∧ s ≠ o3 :=
  ⟨o4, open_four_roads.1.2.2.2, open_four_roads.2.1.2.2, Ne.symm open_four_roads.2.2.2.2.1, Ne.symm open_four_roads.2.2.2.2.2.2.1, Ne.symm open_four_roads.2.2.2.2.2.2.2⟩
#print axioms V1_is_false
#print axioms V2_is_false
#print axioms V3_is_false
