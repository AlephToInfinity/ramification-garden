notation "ℤ" => Int
notation "ℚ" => Rat

/- NMA53 starter proof. Digits use true = +1 and false = -1.
   Digits are ordered from last movement to first movement. -/
namespace NMA53

inductive Letter where
  | aleph | bet | gimel | dalet
  deriving DecidableEq, Repr
inductive Mode where
  | fold | openMode
  deriving DecidableEq
abbrev Frame := Bool × Bool
abbrev Digits := List (Bool × Bool)

def flip (b : Bool) (x : Bool) : Bool := if b then x else !x

def signs (f : Frame) (c : Letter) : Bool × Bool :=
  match c with
  | .aleph => (f.2, !f.2)
  | .bet => (!f.1, !f.1)
  | .gimel => (!f.2, f.2)
  | .dalet => (f.1, f.1)

def nextFrame (m : Mode) (f : Frame) (c : Letter) : Frame :=
  match m with
  | .openMode => (!f.1, !f.2)
  | .fold => match c with
    | .aleph | .gimel => (!f.1, f.2)
    | .bet | .dalet => (f.1, !f.2)

def wordDigits (m : Mode) (f : Frame) : List Letter → Digits
  | [] => []
  | c :: cs => wordDigits m (nextFrame m f c) cs ++ [signs f c]

def digit (b : Bool) : ℤ := if b then 1 else -1

def signedValue : List Bool → ℤ
  | [] => 0
  | b :: bs => digit b + 2 * signedValue bs

def p (ds : Digits) : ℤ := signedValue (ds.map Prod.fst)
def q (ds : Digits) : ℤ := signedValue (ds.map Prod.snd)

def centre (m : Mode) (f : Frame) (w : List Letter) : ℚ × ℚ :=
  let ds := wordDigits m f w
  let k : ℚ := match m with | .fold => 1 | .openMode => 3
  let den : ℚ := 2 ^ (w.length + 1)
  (k * (p ds + q ds) / den, k * (p ds - q ds) / den)

-- First core lemma: the signed binary encoding is injective at fixed length.
theorem signedValue_injective_fixed (a b : List Bool)
    (hl : a.length = b.length) (hv : signedValue a = signedValue b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hl
      have he : x = y := by
        -- Opposite low digits differ by 2, not 1. The tail parity
        -- distinguishes them at positive tail length.
        cases xs with
        | nil =>
          have hy : ys = [] := by
            cases ys with
            | nil => rfl
            | cons v vs => simp at ht
          subst ys
          cases x <;> cases y <;> simp_all [signedValue, digit]
        | cons u us =>
          cases ys with
          | nil => simp at ht
          | cons v vs =>
            cases x <;> cases y <;> cases u <;> cases v <;>
              simp [signedValue, digit] at hv ⊢ <;> omega
      subst y
      have htail : signedValue xs = signedValue ys := by
        simp only [signedValue] at hv
        omega
      exact congrArg (List.cons x) (ih ys ht htail)

-- The frame permutes the four sign pairs, for every incoming frame.
theorem signs_injective (f : Frame) (a b : Letter)
    (h : signs f a = signs f b) : a = b := by
  rcases f with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all [signs]

end NMA53

#print axioms NMA53.signedValue_injective_fixed
#print axioms NMA53.signs_injective
