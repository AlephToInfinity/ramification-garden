Require Import NMA53. From Coq Require Import List ZArith QArith. Import ListNotations.
Fixpoint ws (d : nat) : list word := match d with O => [[]] | S k => flat_map (fun w => map (fun c => w ++ [c]) letters) (ws k) end.
Definition row m w := (length w, X (run m frame0 w), Y (run m frame0 w), chainb Dalet w,
  match decode m (centre m w) with Some v => if list_eq_dec (fun a b : letter => ltac:(decide equality)) v w then 1%Z else 2%Z | None => 0%Z end).
Set Printing Width 100000. Set Printing Depth 100000.
Eval vm_compute in map (row Fold) (flat_map ws [0;1;2;3;4;5]%nat).
Eval vm_compute in map (row Open) (flat_map ws [0;1;2;3;4;5]%nat).
