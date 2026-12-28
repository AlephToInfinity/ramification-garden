(* The same results about real points in the plane: actual limits, with the garden's own scale
   (1 folded and fixed frame, 3 open). Claude, 27 December 2026. *)
Require Import Reals Lra Lia ZArith List Bool.
Require Import Roads Meetings.
Open Scope R_scope.

Definition kappa (m:mode) : R := match m with Open => 3 | _ => 1 end.
Definition px m w n := kappa m * IZR (X m w n) / 2 ^ n.      (* where the first n letters end *)
Definition py m w n := kappa m * IZR (Y m w n) / 2 ^ n.
Definition arrives m w (x y:R) := Un_cv (px m w) x /\ Un_cv (py m w) y.

Lemma kpos m : 0 < kappa m. Proof. destruct m; cbn; lra. Qed.
Lemma p2 n : 0 < 2 ^ n. Proof. apply pow_lt; lra. Qed.

Lemma tail_Z m w n k : (Z.abs (X m w (n+k) - 2 ^ Z.of_nat k * X m w n) + Z.abs (Y m w (n+k) - 2 ^ Z.of_nat k * Y m w n) <= 2 ^ Z.of_nat k - 1)%Z.
Proof.
  induction k as [|k IH].
  - rewrite Nat.add_0_r. change (2 ^ Z.of_nat 0)%Z with 1%Z. lia.
  - replace (n + S k)%nat with (S (n+k)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    change (X m w (S (n+k))) with (2 * X m w (n+k) + fst (fr m w (n+k)) * vx (w (n+k)%nat))%Z.
    change (Y m w (S (n+k))) with (2 * Y m w (n+k) + snd (fr m w (n+k)) * vy (w (n+k)%nat))%Z.
    pose proof (good_fr m w (n+k)) as G. destruct (fr m w (n+k)) as [a b]. unfold good in G. cbn [fst snd] in *.
    assert (Z.abs (a * vx (w (n+k)%nat)) + Z.abs (b * vy (w (n+k)%nat)) <= 1)%Z by (destruct (w (n+k)%nat); cbn [vx vy]; lia).
    lia.
Qed.
Lemma IZR_p2 k : IZR (2 ^ Z.of_nat k) = 2 ^ k.
Proof. rewrite <- pow_IZR. reflexivity. Qed.

Lemma tail_R m w n k : Rabs (px m w (n+k) - px m w n) + Rabs (py m w (n+k) - py m w n) <= kappa m / 2 ^ n.
Proof.
  pose proof (tail_Z m w n k) as H. apply IZR_le in H. rewrite plus_IZR, !abs_IZR, !minus_IZR, !mult_IZR, IZR_p2 in H.
  pose proof (kpos m) as K. pose proof (p2 n) as Pn. pose proof (p2 k) as Pk.
  assert (E : forall a b, kappa m * a / 2 ^ (n+k) - kappa m * b / 2 ^ n = kappa m / (2 ^ n * 2 ^ k) * (a - 2 ^ k * b)).
  { intros. rewrite pow_add. field. lra. }
  unfold px, py. rewrite !E, !Rabs_mult, <- Rmult_plus_distr_l.
  assert (Q : 0 < kappa m / (2 ^ n * 2 ^ k)) by (apply Rdiv_lt_0_compat; [lra|apply Rmult_lt_0_compat; lra]).
  rewrite (Rabs_pos_eq (kappa m / (2 ^ n * 2 ^ k))) by lra.
  apply Rle_trans with (kappa m / (2 ^ n * 2 ^ k) * 2 ^ k).
  - apply Rmult_le_compat_l; lra.
  - right. field. lra.
Qed.

Lemma small_pow c eps : 0 < c -> 0 < eps -> exists N, forall n, (N <= n)%nat -> c / 2 ^ n < eps.
Proof.
  intros C E. destruct (pow_lt_1_zero (/2) ltac:(rewrite Rabs_pos_eq; lra) (eps / c) ltac:(apply Rdiv_lt_0_compat; lra)) as [N H].
  exists N. intros n L. specialize (H n L). rewrite Rabs_pos_eq in H by (apply pow_le; lra). rewrite pow_inv in H.
  apply (Rmult_lt_compat_l c) in H; [|lra]. replace (c * (eps / c)) with eps in H by (field; lra). exact H.
Qed.

(* THEOREM. Every endless road arrives somewhere. *)
Theorem every_road_arrives m w : exists x y, arrives m w x y.
Proof.
  assert (G : forall f : nat -> R, (forall n k, Rabs (f (n+k)%nat - f n) <= kappa m / 2 ^ n) -> exists l, Un_cv f l).
  { intros f H. destruct (R_complete f) as [l Hl]; [|exists l; exact Hl]. intros eps E.
    destruct (small_pow (2 * kappa m) eps ltac:(pose proof (kpos m); lra) E) as [N HN]. exists N. intros n k Ln Lk. unfold R_dist.
    pose proof (H N (n-N)%nat) as A. pose proof (H N (k-N)%nat) as B. replace (N + (n-N))%nat with n in A by lia. replace (N + (k-N))%nat with k in B by lia.
    specialize (HN N ltac:(lia)). replace (2 * kappa m / 2 ^ N) with (kappa m / 2 ^ N + kappa m / 2 ^ N) in HN by (field; pose proof (p2 N); lra).
    replace (f n - f k) with ((f n - f N) - (f k - f N)) by ring. unfold Rabs in *. repeat destruct Rcase_abs; lra. }
  destruct (G (px m w)) as [x Hx]. { intros n k. pose proof (tail_R m w n k). pose proof (Rabs_pos (py m w (n+k) - py m w n)). lra. }
  destruct (G (py m w)) as [y Hy]. { intros n k. pose proof (tail_R m w n k). pose proof (Rabs_pos (px m w (n+k) - px m w n)). lra. }
  exists x, y. split; assumption.
Qed.

(* THEOREM. After n letters you are within kappa / 2^n of where the road arrives, across plus up. *)
Theorem how_close m w x y n : arrives m w x y -> Rabs (x - px m w n) + Rabs (y - py m w n) <= kappa m / 2 ^ n.
Proof.
  intros [Hx Hy]. apply Rnot_lt_le. intros L.
  set (d := Rabs (x - px m w n) + Rabs (y - py m w n) - kappa m / 2 ^ n). assert (D : 0 < d / 2) by (unfold d; lra).
  destruct (Hx _ D) as [N1 H1], (Hy _ D) as [N2 H2]. set (k := (N1 + N2)%nat).
  specialize (H1 (n+k)%nat ltac:(unfold k; lia)). specialize (H2 (n+k)%nat ltac:(unfold k; lia)). unfold R_dist in *.
  pose proof (tail_R m w n k) as T. unfold d in *. clear D.
  generalize dependent (px m w (n+k)). generalize dependent (py m w (n+k)). intros. unfold Rabs in *. repeat destruct Rcase_abs; lra.
Qed.

(* THEOREM. "meet" in Roads.v says exactly that the two roads arrive at the same point. *)
Theorem meet_is_arriving_together m p q x y x' y' : arrives m p x y -> arrives m q x' y' -> (meet m p q <-> x = x' /\ y = y').
Proof.
  intros P Q. pose proof (kpos m) as K.
  assert (E : forall n a b, kappa m * a / 2 ^ n - kappa m * b / 2 ^ n = kappa m / 2 ^ n * (a - b)) by (intros; field; pose proof (p2 n); lra).
  split.
  - intros H. assert (Z0 : Rabs (x - x') + Rabs (y - y') <= 0).
    { apply Rnot_lt_le. intros L. destruct (small_pow (4 * kappa m) _ ltac:(lra) L) as [N HN]. specialize (HN N ltac:(lia)).
      pose proof (how_close _ _ _ _ N P) as A. pose proof (how_close _ _ _ _ N Q) as B. specialize (H N).
      apply IZR_le in H. rewrite plus_IZR, !abs_IZR, !minus_IZR in H. pose proof (p2 N) as PN.
      assert (C : Rabs (px m p N - px m q N) + Rabs (py m p N - py m q N) <= 2 * (kappa m / 2 ^ N)).
      { unfold px, py. rewrite !E, !Rabs_mult, <- Rmult_plus_distr_l. assert (0 < kappa m / 2 ^ N) by (apply Rdiv_lt_0_compat; lra).
        rewrite (Rabs_pos_eq (kappa m / 2 ^ N)) by lra. rewrite (Rmult_comm 2). apply Rmult_le_compat_l; lra. }
      replace (4 * kappa m / 2 ^ N) with (4 * (kappa m / 2 ^ N)) in HN by (field; lra).
      revert A B C HN. generalize (kappa m / 2 ^ N) (px m p N) (px m q N) (py m p N) (py m q N). intros. unfold Rabs in *. repeat destruct Rcase_abs; lra. }
    unfold Rabs in Z0. repeat destruct Rcase_abs; split; lra.
  - intros [-> ->] n. pose proof (how_close _ _ _ _ n P) as A. pose proof (how_close _ _ _ _ n Q) as B. pose proof (p2 n) as PN.
    assert (C : Rabs (px m p n - px m q n) + Rabs (py m p n - py m q n) <= 2 * (kappa m / 2 ^ n)).
    { revert A B. generalize (kappa m / 2 ^ n) (px m p n) (px m q n) (py m p n) (py m q n). intros. unfold Rabs in *. repeat destruct Rcase_abs; lra. }
    unfold px, py in C. rewrite !E, !Rabs_mult, <- Rmult_plus_distr_l in C. assert (0 < kappa m / 2 ^ n) by (apply Rdiv_lt_0_compat; lra).
    rewrite (Rabs_pos_eq (kappa m / 2 ^ n)), (Rmult_comm 2) in C by lra. apply Rmult_le_reg_l in C; [|lra].
    apply le_IZR. rewrite plus_IZR, !abs_IZR, !minus_IZR. exact C.
Qed.

(* ---------- the results, as statements about points ---------- *)
Definition reached m w (x y:R) := legal w /\ arrives m w x y.

Theorem folded_real m x y p q r : m <> Open -> reached m p x y -> reached m q x y -> reached m r x y ->
  differ p q -> differ p r -> forall n, q n = r n.
Proof.
  intros M [Lp Ap] [Lq Aq] [Lr Ar]. apply folded_at_most_two with m; auto.
  - apply (meet_is_arriving_together _ _ _ _ _ _ _ Ap Aq); auto.
  - apply (meet_is_arriving_together _ _ _ _ _ _ _ Ap Ar); auto.
Qed.
Theorem open_real x y (p:nat->road) : (forall i, (i < 5)%nat -> reached Open (p i) x y) ->
  exists i j, (i < j < 5)%nat /\ forall n, p i n = p j n.
Proof.
  intros H. apply open_at_most_four; [intros i L; apply (H i L)|].
  intros i L. apply (meet_is_arriving_together _ _ _ _ _ _ _ (proj2 (H O ltac:(lia))) (proj2 (H i L))). auto.
Qed.
Theorem never_three_real x y p q r : reached Open p x y -> reached Open q x y -> reached Open r x y ->
  differ p q -> differ p r -> differ q r -> exists s, reached Open s x y /\ differ s p /\ differ s q /\ differ s r.
Proof.
  intros [Lp Ap] [Lq Aq] [Lr Ar] D1 D2 D3.
  destruct (open_never_exactly_three p q r) as (s & Ls & Ms & Ds); auto.
  - apply (meet_is_arriving_together _ _ _ _ _ _ _ Ap Aq); auto.
  - apply (meet_is_arriving_together _ _ _ _ _ _ _ Ap Ar); auto.
  - destruct (every_road_arrives Open s) as (x' & y' & As). destruct (proj1 (meet_is_arriving_together _ _ _ _ _ _ _ Ap As) Ms) as [-> ->].
    exists s. split; [split; assumption|exact Ds].
Qed.

(* THEOREM (density). As close as you like to every place, there is a place where two roads meet. *)
Theorem meeting_places_are_dense m w x y eps : reached m w x y -> 0 < eps ->
  exists x' y' p q, reached m p x' y' /\ reached m q x' y' /\ differ p q /\ Rabs (x - x') + Rabs (y - y') < eps.
Proof.
  intros [Lw Aw] E. destruct (small_pow (2 * kappa m) eps ltac:(pose proof (kpos m); lra) E) as [N HN]. specialize (HN N ltac:(lia)).
  destruct (a_meeting_near_every_place m w N Lw) as (p & q & Lp & Lq & D & M & Ag).
  destruct (every_road_arrives m p) as (x' & y' & Ap), (every_road_arrives m q) as (x'' & y'' & Aq).
  destruct (proj1 (meet_is_arriving_together _ _ _ _ _ _ _ Ap Aq) M) as [<- <-].
  exists x', y', p, q. split; [split; assumption|]. split; [split; assumption|]. split; [exact D|].
  assert (S : forall k, (k <= N)%nat -> fr m p k = fr m w k /\ X m p k = X m w k /\ Y m p k = Y m w k).
  { induction k as [|k IH]; intros L; [auto|]. destruct IH as (F & G & H); [lia|]. destruct (Ag k ltac:(lia)) as [T _]. cbn [fr X Y]. rewrite F, G, H, T. auto. }
  destruct (S N ltac:(lia)) as (_ & G & H).
  pose proof (how_close _ _ _ _ N Aw) as A. pose proof (how_close _ _ _ _ N Ap) as B.
  assert (px m p N = px m w N) as Ex by (unfold px; rewrite G; reflexivity). assert (py m p N = py m w N) as Ey by (unfold py; rewrite H; reflexivity).
  rewrite Ex, Ey in B. replace (2 * kappa m / 2 ^ N) with (2 * (kappa m / 2 ^ N)) in HN by (field; pose proof (p2 N); lra).
  revert A B HN. generalize (kappa m / 2 ^ N) (px m w N) (py m w N). intros. unfold Rabs in *. repeat destruct Rcase_abs; lra.
Qed.

(* ---------- the two places on the website ---------- *)
Lemma cv_of f l c : 0 < c -> (forall n, (3 <= n)%nat -> Rabs (f n - l) <= c / 2 ^ n) -> Un_cv f l.
Proof.
  intros C H eps E. destruct (small_pow c eps C E) as [N HN]. exists (N + 3)%nat. intros n L. unfold R_dist.
  specialize (H n ltac:(lia)). specialize (HN n ltac:(lia)). lra.
Qed.
Theorem folded_example : reached Fold f1 (-1/3) (1/3) /\ reached Fold f2 (-1/3) (1/3) /\ differ f1 f2.
Proof.
  destruct folded_two_roads as (L1 & L2 & D & M).
  assert (A : arrives Fold f1 (-1/3) (1/3)).
  { split; apply (cv_of _ _ 1 ltac:(lra)); intros n L; destruct (folded_place n ltac:(lia)) as [P Q]; apply IZR_le in P, Q;
      rewrite abs_IZR in P, Q; rewrite plus_IZR, mult_IZR, IZR_p2 in P; rewrite minus_IZR, mult_IZR, IZR_p2 in Q; pose proof (p2 n) as K; unfold px, py, kappa.
    - replace (1 * IZR (X Fold f1 n) / 2 ^ n - -1/3) with ((3 * IZR (X Fold f1 n) + 2 ^ n) / (3 * 2 ^ n)) by (field; lra).
      unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ _)) by (left; apply Rinv_0_lt_compat; lra).
      replace (1 * / 2 ^ n) with (3 * / (3 * 2 ^ n)) by (field; lra). apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra|exact P].
    - replace (1 * IZR (Y Fold f1 n) / 2 ^ n - 1/3) with ((3 * IZR (Y Fold f1 n) - 2 ^ n) / (3 * 2 ^ n)) by (field; lra).
      unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ _)) by (left; apply Rinv_0_lt_compat; lra).
      replace (1 * / 2 ^ n) with (3 * / (3 * 2 ^ n)) by (field; lra). apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra|exact Q]. }
  destruct (every_road_arrives Fold f2) as (x & y & B). destruct (proj1 (meet_is_arriving_together _ _ _ _ _ _ _ A B) M) as [<- <-].
  split; [split; assumption|]. split; [split; assumption|exact D].
Qed.
Theorem open_example : reached Open o1 (-9/8) (9/8) /\ reached Open o2 (-9/8) (9/8) /\ reached Open o3 (-9/8) (9/8) /\ reached Open o4 (-9/8) (9/8).
Proof.
  destruct open_four_roads as ((L1 & L2 & L3 & L4) & (M2 & M3 & M4) & _).
  assert (A : arrives Open o1 (-9/8) (9/8)).
  { split; apply (cv_of _ _ 3 ltac:(lra)); intros n L; destruct (open_place n L) as [P Q]; apply IZR_le in P, Q;
      rewrite abs_IZR in P, Q; rewrite plus_IZR, !mult_IZR, IZR_p2 in P; rewrite minus_IZR, !mult_IZR, IZR_p2 in Q; pose proof (p2 n) as K; unfold px, py, kappa.
    - replace (3 * IZR (X Open o1 n) / 2 ^ n - -9/8) with ((8 * IZR (X Open o1 n) + 3 * 2 ^ n) * (3 * / (8 * 2 ^ n))) by (field; lra).
      rewrite Rabs_mult, (Rabs_pos_eq (3 * / _)) by (apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]).
      replace (3 / 2 ^ n) with (8 * (3 * / (8 * 2 ^ n))) by (field; lra). apply Rmult_le_compat_r; [apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]|exact P].
    - replace (3 * IZR (Y Open o1 n) / 2 ^ n - 9/8) with ((8 * IZR (Y Open o1 n) - 3 * 2 ^ n) * (3 * / (8 * 2 ^ n))) by (field; lra).
      rewrite Rabs_mult, (Rabs_pos_eq (3 * / _)) by (apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]).
      replace (3 / 2 ^ n) with (8 * (3 * / (8 * 2 ^ n))) by (field; lra). apply Rmult_le_compat_r; [apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]|exact Q]. }
  assert (G : forall w, legal w -> meet Open o1 w -> reached Open w (-9/8) (9/8)).
  { intros w Lw M. destruct (every_road_arrives Open w) as (x & y & B). destruct (proj1 (meet_is_arriving_together _ _ _ _ _ _ _ A B) M) as [<- <-]. split; assumption. }
  split; [split; assumption|]. split; [|split]; apply G; assumption.
Qed.
