(* "Same place" really means the same point, in every number of dimensions.
   The Lean files say that two roads meet when, in every direction, their whole-number positions never differ by more than 2.
   Here this is proved equal to: the two roads arrive at the same real point. Also: every road arrives, and every point of the cube
   [-1,1]^D is reached by some road (perhaps an unlawful one), so the Lean theorems really speak about every point.
   The argument for all dimensions was written by ChatGPT; this machine-checked version is by Claude, 28 December 2026. *)
Require Import Reals Lra Lia ZArith Bool.
Open Scope R_scope.

(* exactly as in SixteenDoors.lean: a door gives a sign in every direction; the frame turns at every step *)
Definition road := nat -> nat -> bool.
Definition sg (b:bool) : Z := if b then 1%Z else (-1)%Z.
Fixpoint frame n := match n with O => true | S n => negb (frame n) end.
Fixpoint pos (w:road) (i n:nat) : Z := match n with O => 0%Z | S n => (2 * pos w i n + sg (frame n) * sg (w n i))%Z end.
Definition meet (D:nat) (p q:road) := forall i, (i < D)%nat -> forall n, (-2 <= pos p i n - pos q i n <= 2)%Z.
(* the real place after n steps, and where the endless road arrives *)
Definition at_step w i n := IZR (pos w i n) / 2 ^ n.
Definition arrives D w (x:nat->R) := forall i, (i < D)%nat -> Un_cv (at_step w i) (x i).

Lemma p2 n : 0 < 2 ^ n. Proof. apply pow_lt; lra. Qed.
Lemma tail_Z w i n k : (Z.abs (pos w i (n+k) - 2 ^ Z.of_nat k * pos w i n) <= 2 ^ Z.of_nat k - 1)%Z.
Proof.
  induction k as [|k IH].
  - rewrite Nat.add_0_r. change (2 ^ Z.of_nat 0)%Z with 1%Z. lia.
  - replace (n + S k)%nat with (S (n+k)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. cbn [pos].
    assert (Z.abs (sg (frame (n+k)) * sg (w (n+k)%nat i)) <= 1)%Z by (destruct (frame (n+k)), (w (n+k)%nat i); cbn; lia). lia.
Qed.
Lemma IZR_p2 k : IZR (2 ^ Z.of_nat k) = 2 ^ k. Proof. rewrite <- pow_IZR. reflexivity. Qed.
Lemma tail_R w i n k : Rabs (at_step w i (n+k) - at_step w i n) <= / 2 ^ n.
Proof.
  pose proof (tail_Z w i n k) as H. apply IZR_le in H. rewrite abs_IZR, !minus_IZR, mult_IZR, IZR_p2 in H.
  pose proof (p2 n) as Pn. pose proof (p2 k) as Pk. unfold at_step.
  replace (IZR (pos w i (n+k)) / 2 ^ (n+k) - IZR (pos w i n) / 2 ^ n) with (/ (2 ^ n * 2 ^ k) * (IZR (pos w i (n+k)) - 2 ^ k * IZR (pos w i n))) by (rewrite pow_add; field; lra).
  assert (Q : 0 < / (2 ^ n * 2 ^ k)) by (apply Rinv_0_lt_compat, Rmult_lt_0_compat; lra).
  rewrite Rabs_mult, (Rabs_pos_eq (/ (2 ^ n * 2 ^ k))) by lra.
  apply Rle_trans with (/ (2 ^ n * 2 ^ k) * 2 ^ k); [apply Rmult_le_compat_l; lra|right; field; lra].
Qed.
Lemma small_pow c eps : 0 < c -> 0 < eps -> exists N, forall n, (N <= n)%nat -> c / 2 ^ n < eps.
Proof.
  intros C E. destruct (pow_lt_1_zero (/2) ltac:(rewrite Rabs_pos_eq; lra) (eps / c) ltac:(apply Rdiv_lt_0_compat; lra)) as [N H].
  exists N. intros n L. specialize (H n L). rewrite Rabs_pos_eq in H by (apply pow_le; lra). rewrite pow_inv in H.
  apply (Rmult_lt_compat_l c) in H; [|lra]. replace (c * (eps / c)) with eps in H by (field; lra). exact H.
Qed.

(* THEOREM. Every endless road arrives somewhere. *)
Theorem every_road_arrives D w : exists x, arrives D w x.
Proof.
  assert (G : forall i, { l | Un_cv (at_step w i) l }).
  { intros i. apply R_complete. intros eps E. destruct (small_pow 2 eps ltac:(lra) E) as [N HN]. exists N. intros n k Ln Lk. unfold R_dist.
    pose proof (tail_R w i N (n-N)) as A. pose proof (tail_R w i N (k-N)) as B.
    replace (N + (n-N))%nat with n in A by lia. replace (N + (k-N))%nat with k in B by lia.
    specialize (HN N ltac:(lia)). unfold Rdiv in HN. revert A B HN. generalize (/ 2 ^ N) (at_step w i n) (at_step w i k) (at_step w i N).
    intros. unfold Rabs in *. repeat destruct Rcase_abs; lra. }
  exists (fun i => proj1_sig (G i)). intros i _. exact (proj2_sig (G i)).
Qed.
(* THEOREM. After n steps you are within 1 / 2^n of where the road arrives, in every direction. *)
Theorem how_close w i x n : Un_cv (at_step w i) x -> Rabs (x - at_step w i n) <= / 2 ^ n.
Proof.
  intros H. apply Rnot_lt_le. intros L. destruct (H (Rabs (x - at_step w i n) - / 2 ^ n) ltac:(lra)) as [N HN].
  specialize (HN (n+N)%nat ltac:(lia)). pose proof (tail_R w i n N) as T. unfold R_dist in HN.
  revert L HN T. generalize (/ 2 ^ n) (at_step w i n) (at_step w i (n+N)). intros. unfold Rabs in *. repeat destruct Rcase_abs; lra.
Qed.

(* THEOREM. "meet" says exactly that the two roads arrive at the same point. *)
Theorem meet_is_same_point D p q x y : arrives D p x -> arrives D q y -> (meet D p q <-> forall i, (i < D)%nat -> x i = y i).
Proof.
  intros P Q. split.
  - intros M i L. specialize (P i L). specialize (Q i L). specialize (M i L).
    destruct (Req_dec (x i) (y i)) as [e|ne]; [exact e|exfalso].
    assert (Z0 : 0 < Rabs (x i - y i)) by (apply Rabs_pos_lt; lra).
    destruct (small_pow 4 _ ltac:(lra) Z0) as [N HN]. specialize (HN N ltac:(lia)).
    pose proof (how_close _ _ _ N P) as A. pose proof (how_close _ _ _ N Q) as B. specialize (M N). destruct M as [M1 M2].
    apply IZR_le in M1, M2. rewrite minus_IZR in M1, M2. pose proof (p2 N) as PN. pose proof (Rinv_0_lt_compat _ PN) as I.
    unfold at_step, Rdiv in *. revert A B HN M1 M2 I. generalize (/ 2 ^ N) (IZR (pos p i N)) (IZR (pos q i N)). intros u a b A B HN M1 M2 I.
    assert (a * u - b * u <= 2 * u) by (rewrite <- Rmult_minus_distr_r; apply Rmult_le_compat_r; lra).
    assert (-2 * u <= a * u - b * u) by (rewrite <- Rmult_minus_distr_r; apply Rmult_le_compat_r; lra).
    unfold Rabs in *. repeat destruct Rcase_abs; lra.
  - intros E i L n. specialize (P i L). specialize (Q i L). specialize (E i L). rewrite <- E in Q.
    pose proof (how_close _ _ _ n P) as A. pose proof (how_close _ _ _ n Q) as B. pose proof (p2 n) as PN. pose proof (Rinv_0_lt_compat _ PN) as I.
    unfold at_step, Rdiv in *.
    assert (C : -2 * / 2 ^ n <= (IZR (pos p i n) - IZR (pos q i n)) * / 2 ^ n <= 2 * / 2 ^ n).
    { rewrite Rmult_minus_distr_r. revert A B. generalize (IZR (pos p i n) * / 2 ^ n) (IZR (pos q i n) * / 2 ^ n). intros.
      unfold Rabs in *. repeat destruct Rcase_abs; lra. }
    destruct C as [C1 C2]. apply Rmult_le_reg_r in C1, C2; auto. rewrite <- minus_IZR in C1, C2. split; apply le_IZR; assumption.
Qed.

(* THEOREM. Every point of the cube [-1,1]^D is reached by some road. *)
Fixpoint rest (x:R) (n:nat) : R := match n with O => x | S n => 2 * rest x n - (if Rle_dec 0 (rest x n) then 1 else -1) end.
Definition toward (x:nat->R) : road := fun n i => if Rle_dec 0 (rest (x i) n) then frame n else negb (frame n).
Theorem every_point_is_reached D x : (forall i, (i < D)%nat -> -1 <= x i <= 1) -> arrives D (toward x) x.
Proof.
  intros H i L. specialize (H i L).
  assert (R1 : forall n, -1 <= rest (x i) n <= 1) by (induction n; cbn [rest]; [lra|destruct Rle_dec; lra]).
  assert (R2 : forall n, x i - at_step (toward x) i n = rest (x i) n * / 2 ^ n).
  { induction n; [unfold at_step; cbn; field|]. unfold at_step in *. pose proof (p2 n).
    assert (E : IZR (pos (toward x) i (S n)) = 2 * IZR (pos (toward x) i n) + (if Rle_dec 0 (rest (x i) n) then 1 else -1)).
    { cbn [pos]. rewrite plus_IZR, mult_IZR. f_equal. unfold toward. destruct Rle_dec, (frame n); cbn; lra. }
    rewrite E. cbn [rest pow]. apply Rmult_eq_reg_r with (2 * 2 ^ n); [|lra].
    assert (E2 : (x i - IZR (pos (toward x) i n) / 2 ^ n) * 2 ^ n = rest (x i) n) by (rewrite IHn; field; lra).
    assert (E3 : x i * 2 ^ n - IZR (pos (toward x) i n) = rest (x i) n) by (rewrite <- E2; field; lra).
    field_simplify; [|lra|lra]. destruct Rle_dec; lra. }
  intros eps E. destruct (small_pow 1 eps ltac:(lra) E) as [N HN]. exists N. intros n Ln. unfold R_dist. specialize (HN n Ln).
  rewrite Rabs_minus_sym, R2. pose proof (Rinv_0_lt_compat _ (p2 n)) as I. rewrite Rabs_mult, (Rabs_pos_eq (/ 2 ^ n)) by lra.
  unfold Rdiv in HN. rewrite Rmult_1_l in HN. apply Rle_lt_trans with (1 * / 2 ^ n); [|lra].
  apply Rmult_le_compat_r; [lra|]. apply Rabs_le. apply R1.
Qed.
Print Assumptions meet_is_same_point.
Print Assumptions every_point_is_reached.
