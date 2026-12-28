import InfiniteRoads
open Garden Letter Mode
def ch : Letter → String | A => "A" | B => "B" | C => "C" | D => "D"
def words : Nat → List (List Letter) | 0 => [[]] | n+1 => (words n).flatMap fun w => [A,B,C,D].map fun l => w ++ [l]
def main : IO Unit := do
  for (m, nm) in [(fold,"fold"),(opn,"open")] do
    for n in [1,2,3,4,5,6] do
      for w in words n do
        let r : Road := fun k => w.getD k A
        IO.println s!"{nm} {String.join (w.map ch)} {X m r n} {Y m r n}"
