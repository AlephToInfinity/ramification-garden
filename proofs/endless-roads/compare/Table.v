Require Import List ZArith Roads. Import ListNotations. Open Scope nat_scope.
Fixpoint words n : list (list letter) := match n with O => [[]] | S k => flat_map (fun w => map (fun l => w ++ [l]) [A;B;C;D]) (words k) end.
Definition row m w := (m, w, X m (fun k => nth k w A) (length w), Y m (fun k => nth k w A) (length w)).
Set Printing Width 100000. Set Printing Depth 1000000.
Eval vm_compute in flat_map (fun n => map (row Fold) (words n) ++ map (row Open) (words n)) [1;2;3;4;5].
