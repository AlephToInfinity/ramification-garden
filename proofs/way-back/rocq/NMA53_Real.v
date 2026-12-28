(** Companion to NMA53.v: the tile covering and disjointness for every REAL point of the plane.
    Unlike NMA53.v, this file uses Coq's standard real numbers, which rest on declared axioms. *)
From Coq Require Import Reals ZArith List Lra Lia.
Require Import NMA53.
Import ListNotations.
Open Scope R_scope.

Definition hR m (w : word) : R := IZR (kappa m) / IZR (Zpos (pow2 (length w))).
Definition cxR m w : R := IZR (X (run m frame0 w)) * hR m w.
Definition cyR m w : R := IZR (Y (run m frame0 w)) * hR m w.
Definition tileR m w (x y : R) := Rabs (x - cxR m w) + Rabs (y - cyR m w) <= hR m w.
Definition insideR m w (x y : R) := Rabs (x - cxR m w) + Rabs (y - cyR m w) < hR m w.

Lemma hR_pos : forall m w, 0 < hR m w.
Proof. intros. unfold hR. apply Rdiv_lt_0_compat; apply IZR_lt; [apply kappa_pos|lia]. Qed.
Lemma hR_snoc : forall m w c, hR m w = 2 * hR m (w ++ [c]).
Proof.
  intros. unfold hR. rewrite len_snoc, pow2_S, mult_IZR. field.
  apply not_0_IZR. lia.
Qed.
Lemma cR_snoc : forall m w c,
  cxR m (w ++ [c]) = cxR m w + hR m (w ++ [c]) * IZR (fst (D (act (fr (run m frame0 w)) c))) /\
  cyR m (w ++ [c]) = cyR m w + hR m (w ++ [c]) * IZR (snd (D (act (fr (run m frame0 w)) c))).
Proof.
  intros. unfold cxR, cyR. rewrite run_snoc, step_X, step_Y, !plus_IZR, !mult_IZR, (hR_snoc m w c).
  split; ring.
Qed.
Ltac abs := unfold Rabs in *; repeat destruct (Rcase_abs _); lra.

Theorem cover_real : forall m w x y, tileR m w x y -> exists c, tileR m (w ++ [c]) x y.
Proof.
  intros m w x y T. set (f := fr (run m frame0 w)).
  assert (K : forall e, tileR m (w ++ [act f e]) x y <->
    Rabs (x - (cxR m w + hR m w / 2 * IZR (fst (D e)))) +
    Rabs (y - (cyR m w + hR m w / 2 * IZR (snd (D e)))) <= hR m w / 2).
  { intros e. unfold tileR. destruct (cR_snoc m w (act f e)) as [A B]. fold f in A, B.
    rewrite act_inv in A, B. rewrite A, B, (hR_snoc m w (act f e)).
    replace (2 * hR m (w ++ [act f e]) / 2) with (hR m (w ++ [act f e])) by field. tauto. }
  unfold tileR in T. pose proof (hR_pos m w).
  destruct (Rle_dec 0 ((x - cxR m w) + (y - cyR m w))), (Rle_dec 0 ((x - cxR m w) - (y - cyR m w)));
    [exists (act f Dalet)|exists (act f Aleph)|exists (act f Gimel)|exists (act f Bet)];
    apply K; cbn [D fst snd]; abs.
Qed.
Theorem disjoint_real : forall m w c1 c2 x y,
  insideR m (w ++ [c1]) x y -> insideR m (w ++ [c2]) x y -> c1 = c2.
Proof.
  intros m w c1 c2 x y I1 I2. unfold insideR in *.
  destruct (cR_snoc m w c1) as [A1 B1], (cR_snoc m w c2) as [A2 B2].
  assert (H : hR m (w ++ [c1]) = hR m (w ++ [c2])) by (pose proof (hR_snoc m w c1); pose proof (hR_snoc m w c2); lra).
  rewrite A1, B1 in I1. rewrite A2, B2 in I2. rewrite H in I1. pose proof (hR_pos m (w ++ [c2])).
  set (f := fr (run m frame0 w)) in *.
  assert (E : act f c1 = act f c2).
  { destruct (act f c1), (act f c2); try reflexivity; cbn [D fst snd] in I1, I2; exfalso; abs. }
  rewrite <- (act_inv f c1), E. apply act_inv.
Qed.
