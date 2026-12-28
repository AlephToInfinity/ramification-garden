import SixteenDoors
open Cube
def r (m : Nat) : Road 1 := fun n _ => m.testBit n
#eval ((List.range 256).map fun m => (List.range 9).map fun n => pos (r m) 0 n)
