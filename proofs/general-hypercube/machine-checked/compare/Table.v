Require Import SamePlace ZArith List NArith. Import ListNotations.
Definition r (m:N) : road := fun n _ => N.testbit_nat m n.
Set Printing Width 100000. Set Printing Depth 100000.
Eval vm_compute in (map (fun m => map (fun n => pos (r (N.of_nat m)) 0 n) (seq 0 9)) (seq 0 256)).
