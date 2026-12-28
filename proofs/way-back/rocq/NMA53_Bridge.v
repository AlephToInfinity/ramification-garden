(** Bridge: the definitions of ChatGPT's Lean starter (NMA53.lean, namespace NMA53),
    transcribed by hand into Coq and proved to give the same centres as NMA53.v. *)
From Coq Require Import ZArith QArith List Bool Lia.
Require Import NMA53.
Import ListNotations.
Open Scope Z_scope.

(** * Transcription of the Lean definitions *)
Definition signs (f : frame) (c : letter) : bool * bool :=
  match c with
  | Aleph => (snd f, negb (snd f)) | Bet => (negb (fst f), negb (fst f))
  | Gimel => (negb (snd f), snd f) | Dalet => (fst f, fst f)
  end.
Definition nextFrame (m : mode) (f : frame) (c : letter) : frame :=
  match m with
  | Open => (negb (fst f), negb (snd f))
  | Fold => match c with
            | Aleph | Gimel => (negb (fst f), snd f)
            | Bet | Dalet => (fst f, negb (snd f)) end
  end.
Fixpoint wordDigits (m : mode) (f : frame) (w : word) : list (bool * bool) :=
  match w with [] => [] | c :: cs => wordDigits m (nextFrame m f c) cs ++ [signs f c] end.
Definition digit (b : bool) : Z := if b then 1 else -1.
Fixpoint signedValue (l : list bool) : Z :=
  match l with [] => 0 | b :: bs => digit b + 2 * signedValue bs end.
Definition p ds := signedValue (map (@fst bool bool) ds).
Definition q ds := signedValue (map (@snd bool bool) ds).
(** Lean divides by 2^(length + 1). *)
Definition centreL (m : mode) (f : frame) (w : word) : Q * Q :=
  let ds := wordDigits m f w in
  ((kappa m * (p ds + q ds) # pow2 (length w + 1))%Q,
   (kappa m * (p ds - q ds) # pow2 (length w + 1))%Q).

(** * The two Lean starter lemmas, proved again here *)
Lemma sv_odd : forall b l, exists k, signedValue (b :: l) = 2 * k + 1.
Proof. intros [] l; cbn [signedValue digit]; [exists (signedValue l)|exists (signedValue l - 1)]; lia. Qed.
Theorem signedValue_injective_fixed : forall a b, length a = length b ->
  signedValue a = signedValue b -> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] L V; try discriminate; [reflexivity|].
  injection L as L. cbn [signedValue] in V.
  assert (E : x = y).
  { destruct xs as [|u us], ys as [|v vs]; try discriminate.
    - destruct x, y; cbn in V; reflexivity || lia.
    - destruct (sv_odd u us) as [k K], (sv_odd v vs) as [j J]. rewrite K, J in V.
      destruct x, y; cbn [digit] in V; reflexivity || lia. }
  subst y. f_equal. apply IH; [exact L|lia].
Qed.
Theorem signs_injective : forall f a b, signs f a = signs f b -> a = b.
Proof. intros [[] []] [] [] H; cbn in H; congruence. Qed.

(** * Agreement with NMA53.v *)
Lemma nextFrame_update : forall m f c, nextFrame m f c = update m f c.
Proof. intros [] f []; reflexivity. Qed.
Lemma run_cons_frame : forall m f c w, fr (run m f (c :: w)) = fr (run m (update m f c) w).
Proof.
  intros. unfold run at 1, runfrom. cbn [fold_left].
  change (fold_left (step m) w (step m (mk 0 0 f) c)) with (runfrom m (step m (mk 0 0 f) c) w).
  destruct (step m (mk 0 0 f) c) as [x y g] eqn:E.
  destruct (runfrom_add m w x y g) as (_ & _ & ->).
  replace g with (update m f c); [reflexivity|].
  change (update m f c) with (fr (step m (mk 0 0 f) c)). now rewrite E.
Qed.
Lemma digits_snoc : forall m w f c,
  wordDigits m f (w ++ [c]) = signs (fr (run m f w)) c :: wordDigits m f w.
Proof.
  intros m w. induction w as [|a w IH]; intros f c; [reflexivity|].
  cbn [app wordDigits]. rewrite IH, run_cons_frame, nextFrame_update. reflexivity.
Qed.
Theorem pq_agree : forall m f w,
  p (wordDigits m f w) = X (run m f w) + Y (run m f w) /\
  q (wordDigits m f w) = X (run m f w) - Y (run m f w).
Proof.
  intros m f w. induction w as [|c w [P Q]] using rev_ind; [split; reflexivity|].
  rewrite digits_snoc, run_snoc, step_X, step_Y. unfold p, q in *. cbn [map signedValue].
  rewrite P, Q. destruct (fr (run m f w)) as [[] []], c; cbn [signs act fst snd negb digit D]; lia.
Qed.
Theorem centre_agree : forall m w, same (centreL m frame0 w) (centre m w).
Proof.
  intros m w. unfold centreL, centre, same, Qeq. cbv zeta. destruct (pq_agree m frame0 w) as [-> ->].
  cbn [fst snd Qnum Qden]. rewrite pow2_add. change (Zpos (pow2 1)) with 2. split; ring.
Qed.

(** So T1 and door exclusion hold for the centre exactly as the Lean file defines it. *)
Theorem T1_for_lean_centre : forall m w1 w2,
  same (centreL m frame0 w1) (centreL m frame0 w2) -> w1 = w2.
Proof.
  intros m w1 w2 [A B]. apply (T1_uniqueness m).
  destruct (centre_agree m w1) as [A1 B1], (centre_agree m w2) as [A2 B2].
  split; [now rewrite <- A1, A, A2|now rewrite <- B1, B, B2].
Qed.
