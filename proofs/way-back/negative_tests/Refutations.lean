-- Each false variant is not just unproved: Lean proves that it is false. This file must be ACCEPTED.
import NMA53_Full
namespace NMA53

/-- V1: without legality, cross-mode separation fails (Dalet Dalet, centre (3/4, 0) in both modes). -/
theorem V1_false : ¬ ∀ w v : Word, w ≠ [] → centre .openMode start w ≠ centre .fold start v :=
  fun h => h [.dalet, .dalet] [.dalet, .dalet] (by simp) (by decide +kernel)

/-- V2: a legal word's tile does contain a legal centre, namely its own. -/
theorem V2_false : ¬ ∀ (m : Mode) (w v : Word), Legal w → Legal v → ¬ Inside m w (centre m start v) :=
  fun h => h .fold [.aleph] [.aleph] (by decide) (by decide) (own_centre _ _)

/-- V3: with Bet's direction changed, sign pairs no longer identify the letter. -/
def badSigns (f : Frame) (c : Letter) : Bool × Bool :=
  match c with | .bet => (f.1, f.1) | c => signs f c
theorem V3_false : ¬ ∀ (f : Frame) (a b : Letter), badSigns f a = badSigns f b → a = b :=
  fun h => absurd (h start .bet .dalet rfl) (by decide)

end NMA53
#print axioms NMA53.V1_false
#print axioms NMA53.V2_false
#print axioms NMA53.V3_false
