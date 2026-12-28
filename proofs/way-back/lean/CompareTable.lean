import NMA53_Full
open NMA53
def ch : Letter → Char | .aleph => 'A' | .bet => 'B' | .gimel => 'G' | .dalet => 'D'
def ws : Nat → List Word | 0 => [[]] | n+1 => (ws n).flatMap fun w => [Letter.aleph,.bet,.gimel,.dalet].map (w ++ [·])
def main : IO Unit := do
  for (mn, m) in [("fold", Mode.fold), ("open", Mode.openMode)] do
    for d in List.range 7 do for w in ws d do
      let z := centre m start w
      IO.println s!"{mn} .{String.ofList (w.map ch)} {z.1.num} {z.1.den} {z.2.num} {z.2.den} {decide (Legal w)} {decide (decode m z = some w)}"
