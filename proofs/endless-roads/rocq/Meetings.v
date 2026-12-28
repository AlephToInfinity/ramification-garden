(* Meetings that do happen, a meeting near every place, countability, and the first door. Claude, 27 December 2026. *)
Require Import ZArith Lia List Bool Classical.
Require Import Roads.
Import ListNotations.
Open Scope Z_scope.

(* ---------- how to continue a road so that it meets another ---------- *)
Definition cont_a (a:nat->bool) (N:nat) (c:bool) : nat -> bool :=
  fun k => if (k <? N)%nat then a k else if (k =? N)%nat then c else negb c.
Definition cont_b (m:mode) (b:nat->bool) (N:nat) : nat -> bool :=   (* N >= 1 *)
  fun k => if (k <? N)%nat then b k else match m with Open => b (N-1)%nat | _ => xorb (b (N-1)%nat) (Nat.even (k - N)) end.

Lemma cont_shape a N : shape (cont_a a N true) (cont_a a N false) N.
Proof.
  unfold shape, cont_a. repeat split.
  - intros k L. apply Nat.ltb_lt in L. rewrite L. reflexivity.
  - rewrite Nat.ltb_irrefl, Nat.eqb_refl. discriminate.
  - rewrite Nat.ltb_irrefl, Nat.eqb_refl. destruct (Nat.ltb_spec k N); [lia|]. destruct (Nat.eqb_spec k N); [lia|]. reflexivity.
  - rewrite Nat.ltb_irrefl, Nat.eqb_refl. destruct (Nat.ltb_spec k N); [lia|]. destruct (Nat.eqb_spec k N); [lia|]. reflexivity.
Qed.

Lemma cont_lawful m a b N c : (1 <= N)%nat -> lawful m a b -> lawful m (cont_a a N c) (cont_b m b N).
Proof.
  intros L [P Q]. split.
  - unfold cont_a, cont_b. destruct (Nat.ltb_spec 0 N); [exact P|lia].
  - intros n. specialize (Q n). unfold cont_a, cont_b.
    destruct (Nat.ltb_spec n N) as [l1|l1], (Nat.ltb_spec (S n) N) as [l2|l2]; try lia.
    + exact Q.
    + assert (n = N - 1)%nat as -> by lia. replace (S (N-1) - N)%nat with 0%nat by lia. cbn [Nat.even].
      destruct m; cbn [ok]; intros [e f]; [destruct (b (N-1)%nat); discriminate|apply f; reflexivity|destruct (b (N-1)%nat); discriminate].
    + replace (S n - N)%nat with (S (n - N)) by lia. rewrite Nat.even_succ, <- Nat.negb_even.
      destruct m; cbn [ok]; intros [e f];
      [destruct (b (N-1)%nat), (Nat.even (n-N)); discriminate|apply f; reflexivity|destruct (b (N-1)%nat), (Nat.even (n-N)); discriminate].
Qed.

(* THEOREM (density). Any beginning of any legal road can be continued in two different ways that meet. *)
Theorem a_meeting_near_every_place m w N : legal w ->
  exists p q, legal p /\ legal q /\ differ p q /\ meet m p q /\ forall k, (k < N)%nat -> p k = w k /\ q k = w k.
Proof.
  intros H. apply (closed_door_is_a_direction m) in H.
  set (M := S N). set (a := a_ m w) in *. set (b := b_ m w) in *.
  exists (spell m (cont_a a M true) (cont_b m b M)), (spell m (cont_a a M false) (cont_b m b M)).
  split; [apply spell_legal, cont_lawful; [unfold M; lia|exact H]|].
  split; [apply spell_legal, cont_lawful; [unfold M; lia|exact H]|].
  split; [apply differ_spell; left; intros E; apply (proj1 (proj2 (cont_shape a M))), E|].
  split; [apply meet_spell; [apply (shape_same _ _ M), cont_shape|apply eqs_same; intros n; reflexivity]|].
  assert (G : forall c k, (k < N)%nat -> spell m (cont_a a M c) (cont_b m b M) k = w k).
  { intros c k L. apply (signs_agree m _ _ N); [|exact L]. intros i Li.
    destruct (spell_signs m (cont_a a M c) (cont_b m b M)) as [P Q]. rewrite P, Q. unfold cont_a, cont_b.
    destruct (Nat.ltb_spec i M); [split; reflexivity|unfold M in *; lia]. }
  intros k L. split; apply G; exact L.
Qed.

(* ---------- open: a whole line of meeting places ---------- *)
(* u = 0, and v may be anything that starts with two minus signs. *)
Theorem open_line_of_meetings (b:nat->bool) : b 0%nat = false -> b 1%nat = false ->
  let p := spell Open (fun k => (k =? 0)%nat) b in let q := spell Open (fun k => negb (k =? 0)%nat) b in
  legal p /\ legal q /\ differ p q /\ meet Open p q /\ forall n, X Open p n - Y Open p n = U b n.
Proof.
  intros B0 B1 p q.
  assert (LW : forall c, lawful Open (fun k => xorb c (k =? 0)%nat) b).
  { intros c. split; [rewrite B0; intros [_ ?]; discriminate|]. intros [|n]; cbn; [rewrite B0, B1; tauto|tauto]. }
  assert (Lp : lawful Open (fun k => (k =? 0)%nat) b) by (apply (lawful_ext Open (fun k => xorb false (k =? 0)%nat) b); [intros n; destruct (n =? 0)%nat; reflexivity|intros n; reflexivity|apply LW]).
  assert (Lq : lawful Open (fun k => negb (k =? 0)%nat) b) by (apply (lawful_ext Open (fun k => xorb true (k =? 0)%nat) b); [intros n; destruct (n =? 0)%nat; reflexivity|intros n; reflexivity|apply LW]).
  split; [apply spell_legal, Lp|]. split; [apply spell_legal, Lq|].
  split; [apply differ_spell; left; intros E; specialize (E 0%nat); discriminate|].
  split.
  - apply meet_spell; [|apply eqs_same; intros n; reflexivity]. apply (shape_same _ _ 0). repeat split; cbn; try discriminate; try lia;
    destruct k; try lia; reflexivity.
  - intros n. rewrite <- (proj2 (U_is_XplusY Open p n)). apply U_agree. intros k _. apply (spell_signs Open).
Qed.

(* ---------- the examples on the website ---------- *)
Definition loop (start rep:list letter) : road := fun n =>
  if (n <? length start)%nat then nth n start A else nth ((n - length start) mod length rep) rep A.
Definition f1 := loop [A] [D;A;B;C].          Definition f2 := loop [B] [C;B;A;D].
Definition o1 := loop [A;D;C] [D;B].          Definition o2 := loop [A;D;B] [A;C].
Definition o3 := loop [B;C;D] [C;A].          Definition o4 := loop [B;C;A] [B;D].

(* A repeating pair is settled by checking one full turn of the pattern. *)
Lemma loop_shift s r n : r <> [] -> (length s <= n)%nat -> loop s r (n + length r)%nat = loop s r n.
Proof.
  intros R L. unfold loop. destruct (Nat.ltb_spec n (length s)); [lia|]. destruct (Nat.ltb_spec (n + length r) (length s)); [lia|].
  replace (n + length r - length s)%nat with ((n - length s) + 1 * length r)%nat by lia. rewrite Nat.mod_add by (destruct r; [congruence|discriminate]). reflexivity.
Qed.

Lemma loop_fr m s r : r <> [] -> fr m (loop s r) (length s + length r) = fr m (loop s r) (length s) ->
  forall n, (length s <= n)%nat -> fr m (loop s r) (n + length r) = fr m (loop s r) n.
Proof.
  intros R E n L. replace n with (length s + (n - length s))%nat by lia. induction (n - length s)%nat as [|i IH].
  - rewrite Nat.add_0_r. exact E.
  - replace (length s + S i)%nat with (S (length s + i)) by lia. cbn [Nat.add fr]. rewrite IH, loop_shift by (auto; lia). reflexivity.
Qed.
Lemma check_all (P:nat->Prop) s r : (0 < r)%nat -> (forall n, (s <= n)%nat -> P n -> P (n + r)%nat) ->
  (forall n, (n < s + r)%nat -> P n) -> forall n, P n.
Proof.
  intros R H K n. induction n as [n IH] using lt_wf_ind. destruct (le_lt_dec (s + r) n); [|auto].
  replace n with ((n - r) + r)%nat by lia. apply H; [lia|]. apply IH. lia.
Qed.
(* the signs of a looping road equal a given pattern *)
Lemma loop_signs m s r (a b:nat->bool) : r <> [] ->
  fr m (loop s r) (length s + length r) = fr m (loop s r) (length s) ->
  (forall n, (length s <= n)%nat -> a (n + length r)%nat = a n /\ b (n + length r)%nat = b n) ->
  (forall n, (n < length s + length r)%nat -> a_ m (loop s r) n = a n /\ b_ m (loop s r) n = b n) ->
  eqs (a_ m (loop s r)) a /\ eqs (b_ m (loop s r)) b.
Proof.
  intros R E H K.
  assert (G : forall n, a_ m (loop s r) n = a n /\ b_ m (loop s r) n = b n).
  { apply (check_all _ (length s) (length r)); [destruct r; [congruence|cbn; lia]| |exact K].
    intros n L [P Q]. destruct (H n L) as [A B]. rewrite A, B, <- P, <- Q. unfold a_, b_.
    rewrite loop_fr, loop_shift by auto. auto. }
  split; intros n; apply G.
Qed.

Definition uP := fun k => (k =? 0)%nat.              (* + - - - ... *)
Definition uN := fun k => negb (k =? 0)%nat.         (* - + + + ... *)
Definition alt := fun k => andb (1 <=? k)%nat (Nat.even k).   (* - - + - + ... *)
Definition vP := fun k => (k =? 2)%nat.              (* - - + - - ... *)
Definition vN := fun k => (3 <=? k)%nat.             (* - - - + + ... *)

Ltac small n := do 8 (destruct n as [|n]; [try (split; reflexivity); try lia|]); try lia.
Ltac pat := intros n L; unfold uP, uN, alt, vP, vN; cbn [length] in *;
  replace (n + 4)%nat with (S (S (S (S n)))) by lia || replace (n + 2)%nat with (S (S n)) by lia;
  destruct n as [|[|[|n]]]; cbn [length] in *; try lia; split; reflexivity.
Ltac road_signs := apply loop_signs; [discriminate|reflexivity|pat|intros n L; cbn [length Nat.add] in L; small n].

Lemma f1_signs : eqs (a_ Fold f1) uP /\ eqs (b_ Fold f1) alt.  Proof. road_signs. Qed.
Lemma f2_signs : eqs (a_ Fold f2) uN /\ eqs (b_ Fold f2) alt.  Proof. road_signs. Qed.
Lemma o1_signs : eqs (a_ Open o1) uP /\ eqs (b_ Open o1) vP.  Proof. road_signs. Qed.
Lemma o2_signs : eqs (a_ Open o2) uP /\ eqs (b_ Open o2) vN.  Proof. road_signs. Qed.
Lemma o3_signs : eqs (a_ Open o3) uN /\ eqs (b_ Open o3) vP.  Proof. road_signs. Qed.
Lemma o4_signs : eqs (a_ Open o4) uN /\ eqs (b_ Open o4) vN.  Proof. road_signs. Qed.

Lemma legal_of m w a b : eqs (a_ m w) a -> eqs (b_ m w) b -> lawful m a b -> legal w.
Proof. intros P Q H. apply (closed_door_is_a_direction m). apply (lawful_ext m a b); auto using eqs_sym. Qed.
Lemma meet_of m p q a b a' b' : eqs (a_ m p) a -> eqs (b_ m p) b -> eqs (a_ m q) a' -> eqs (b_ m q) b' -> same a a' -> same b b' -> meet m p q.
Proof. intros. apply meet_signs. split; [apply (same_ext a a')|apply (same_ext b b')]; auto using eqs_sym. Qed.
Lemma same_refl a : same a a. Proof. apply eqs_same. intros n; reflexivity. Qed.
Lemma same_u : same uP uN.
Proof. apply (shape_same _ _ 0). unfold uP, uN. repeat split; try discriminate; intros; try lia; destruct k; try lia; reflexivity. Qed.
Lemma same_v : same vP vN.
Proof. apply (shape_same _ _ 2). unfold vP, vN. repeat split; try discriminate; intros.
  - destruct k as [|[|]]; try lia; reflexivity.
  - destruct (Nat.eqb_spec k 2); [lia|reflexivity].
  - destruct k as [|[|[|]]]; try lia; reflexivity.
Qed.

Lemma lawful_uP_alt : lawful Fold uP alt.
Proof. split; [intros [_ ?]; discriminate|]. intros [|n]; cbn [ok]; intros [E F]; [discriminate|]. revert F. unfold alt.
  rewrite (Nat.even_succ (S n)), <- Nat.negb_even. destruct (Nat.even (S n)); cbn; discriminate. Qed.
Lemma lawful_uN_alt : lawful Fold uN alt.
Proof. split; [intros [_ ?]; discriminate|]. intros [|n]; cbn [ok]; intros [E F]; [discriminate|]. revert F. unfold alt.
  rewrite (Nat.even_succ (S n)), <- Nat.negb_even. destruct (Nat.even (S n)); cbn; discriminate. Qed.
Lemma lawful_open_four (c d:bool) : lawful Open (if c then uP else uN) (if d then vP else vN).
Proof. destruct c, d; (split; [intros [E F]; discriminate|]); intros [|[|[|n]]]; cbn; intuition congruence. Qed.

Theorem folded_two_roads : legal f1 /\ legal f2 /\ differ f1 f2 /\ meet Fold f1 f2.
Proof.
  destruct f1_signs as [P Q], f2_signs as [P' Q'].
  split; [apply (legal_of Fold f1 uP alt); auto using lawful_uP_alt|].
  split; [apply (legal_of Fold f2 uN alt); auto using lawful_uN_alt|].
  split; [exists 0%nat; discriminate|]. apply (meet_of _ _ _ uP alt uN alt); auto using same_u, same_refl.
Qed.

Theorem open_four_roads :
  (legal o1 /\ legal o2 /\ legal o3 /\ legal o4) /\ (meet Open o1 o2 /\ meet Open o1 o3 /\ meet Open o1 o4) /\
  (differ o1 o2 /\ differ o1 o3 /\ differ o1 o4 /\ differ o2 o3 /\ differ o2 o4 /\ differ o3 o4).
Proof.
  destruct o1_signs as [a1 b1], o2_signs as [a2 b2], o3_signs as [a3 b3], o4_signs as [a4 b4].
  pose proof (lawful_open_four true true) as l1. pose proof (lawful_open_four true false) as l2.
  pose proof (lawful_open_four false true) as l3. pose proof (lawful_open_four false false) as l4. cbn iota in l1, l2, l3, l4.
  split; [|split].
  - split; [|split; [|split]]; eapply legal_of; eauto.
  - split; [|split]; eapply meet_of; eauto using same_u, same_v, same_refl.
  - split; [exists 2%nat; discriminate|]. split; [exists 0%nat; discriminate|]. split; [exists 0%nat; discriminate|].
    split; [exists 0%nat; discriminate|]. split; [exists 0%nat; discriminate|]. exists 2%nat; discriminate.
Qed.

(* Where they arrive: (-1/3, 1/3) folded, and (-3/8, 3/8) before the open scale of 3, so (-9/8, 9/8). *)
Lemma U_uP n : (1 <= n)%nat -> U uP n = 1.
Proof. induction n as [|n IH]; [lia|]. intros _. destruct n; [reflexivity|]. change (U uP (S (S n))) with (2 * U uP (S n) + -1). rewrite IH by lia. reflexivity. Qed.
Lemma U_alt n : (2 <= n)%nat -> 3 * U alt n + 2 * 2 ^ Z.of_nat n = if Nat.even n then -1 else 1.
Proof.
  induction n as [|n IH]; [lia|]. intros L. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  specialize (IH ltac:(lia)). rewrite (Nat2Z.inj_succ (S (S n))), Z.pow_succ_r by lia.
  change (U alt (S (S (S n)))) with (2 * U alt (S (S n)) + sg (alt (S (S n)))).
  rewrite (Nat.even_succ (S (S n))), <- Nat.negb_even. unfold alt at 2. cbn [Nat.leb andb].
  destruct (Nat.even (S (S n))); cbn [sg negb]; lia.
Qed.
Lemma U_vP n : (3 <= n)%nat -> 4 * U vP n + 3 * 2 ^ Z.of_nat n = 4.
Proof.
  induction n as [|n IH]; [lia|]. intros L. destruct n as [|[|[|n]]]; try lia; [reflexivity|].
  specialize (IH ltac:(lia)). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  change (U vP (S (S (S (S n))))) with (2 * U vP (S (S (S n))) + -1). lia.
Qed.
Theorem folded_place n : (2 <= n)%nat ->
  Z.abs (3 * X Fold f1 n + 2 ^ Z.of_nat n) <= 3 /\ Z.abs (3 * Y Fold f1 n - 2 ^ Z.of_nat n) <= 3.
Proof.
  intros L. destruct f1_signs as [P Q], (U_is_XplusY Fold f1 n) as [E F].
  rewrite (U_agree _ uP n) in E by (intros; apply P). rewrite (U_agree _ alt n) in F by (intros; apply Q).
  rewrite U_uP in E by lia. pose proof (U_alt n L). destruct (Nat.even n); lia.
Qed.
Theorem open_place n : (3 <= n)%nat ->
  Z.abs (8 * X Open o1 n + 3 * 2 ^ Z.of_nat n) <= 8 /\ Z.abs (8 * Y Open o1 n - 3 * 2 ^ Z.of_nat n) <= 8.
Proof.
  intros L. destruct o1_signs as [P Q], (U_is_XplusY Open o1 n) as [E F].
  rewrite (U_agree _ uP n) in E by (intros; apply P). rewrite (U_agree _ vP n) in F by (intros; apply Q).
  rewrite U_uP in E by lia. pose proof (U_vP n L). lia.
Qed.

(* ---------- folded: the meeting roads can be listed ---------- *)
Definition nxt (t:bool) (d:bool*bool) : bool*bool := if t then (fst d, negb (snd d)) else (negb (fst d), snd d).
Fixpoint ext (t:bool) (l:list (bool*bool)) (n:nat) : bool*bool :=
  match nth_error l n with Some d => d | None => match n with O => (false,false) | S k => nxt t (ext t l k) end end.
Lemma ext_S t l n : ext t l (S n) = match nth_error l (S n) with Some d => d | None => nxt t (ext t l n) end.
Proof. reflexivity. Qed.
Definition listed m (c:list (bool*bool) * bool) : road := spell m (fun n => fst (ext (snd c) (fst c) n)) (fun n => snd (ext (snd c) (fst c) n)).

Theorem folded_meetings_countable m : m <> Open -> forall p, legal p -> (exists q, legal q /\ differ p q /\ meet m p q) ->
  exists c, forall n, p n = listed m c n.
Proof.
  intros M p Lp (q & Lq & Dq & Hq). apply (closed_door_is_a_direction m) in Lp. destruct Lp as [_ Lp].
  apply meet_signs in Hq. destruct Hq as [Aq Bq].
  assert (T : exists t N, forall n, (N <= n)%nat -> (a_ m p (S n), b_ m p (S n)) = nxt t (a_ m p n, b_ m p n)).
  { destruct (differ_signs m _ _ Dq) as [E|E].
    - destruct (settled_of _ _ Aq E) as [N H]. exists true, N. intros n L. specialize (Lp n). specialize (H n L). unfold nxt. cbn [fst snd].
      f_equal; [exact H|]. apply neqb. intros F. destruct m; cbn in Lp; try congruence; apply Lp; auto.
    - destruct (settled_of _ _ Bq E) as [N H]. exists false, N. intros n L. specialize (Lp n). specialize (H n L). unfold nxt. cbn [fst snd].
      f_equal; [|exact H]. apply neqb. intros F. destruct m; cbn in Lp; try congruence; apply Lp; auto. }
  destruct T as (t & N & T). set (g := fun n => (a_ m p n, b_ m p n)). exists (map g (seq 0 (S N)), t).
  assert (G : forall n, ext t (map g (seq 0 (S N))) n = g n).
  { induction n as [n IH] using lt_wf_ind. destruct (lt_dec n (S N)) as [L|L].
    - assert (E : nth_error (map g (seq 0 (S N))) n = Some (g n)).
      { rewrite nth_error_map. assert (nth_error (seq 0 (S N)) n = Some n) as ->; [|reflexivity].
        rewrite (nth_error_nth' _ 0%nat) by (rewrite seq_length; exact L). rewrite seq_nth by exact L. reflexivity. }
      destruct n; cbn [ext]; rewrite E; reflexivity.
    - assert (E : nth_error (map g (seq 0 (S N))) n = None) by (apply nth_error_None; rewrite map_length, seq_length; lia).
      destruct n as [|n]; [lia|]. rewrite ext_S, E, IH by lia. symmetry. apply T. lia. }
  set (l := map g (seq 0 (S N))) in *.
  destruct (spell_signs m (fun n => fst (ext t l n)) (fun n => snd (ext t l n))) as [P Q].
  apply (signs_inj m); intros n; unfold listed; cbn [fst snd]; [rewrite P|rewrite Q]; rewrite G; reflexivity.
Qed.

(* ---------- turning changes the letters, not the places ---------- *)
Theorem folded_places_are_fixed_places w : legal w ->
  (exists w', legal w' /\ forall n, X Fixed w' n = X Fold w n /\ Y Fixed w' n = Y Fold w n) /\
  (exists w', legal w' /\ forall n, X Fold w' n = X Fixed w n /\ Y Fold w' n = Y Fixed w n).
Proof.
  intros H.
  assert (K : forall m m', m <> Open -> m' <> Open -> exists w', legal w' /\ forall n, X m' w' n = X m w n /\ Y m' w' n = Y m w n).
  { intros m m' M M'. pose proof (proj1 (closed_door_is_a_direction m w) H) as L.
    assert (L' : lawful m' (a_ m w) (b_ m w)) by (destruct m, m'; try congruence; exact L).
    exists (spell m' (a_ m w) (b_ m w)). split; [apply spell_legal, L'|]. intros n.
    destruct (spell_signs m' (a_ m w) (b_ m w)) as [P Q].
    destruct (U_is_XplusY m w n) as [E F], (U_is_XplusY m' (spell m' (a_ m w) (b_ m w)) n) as [E' F'].
    rewrite (U_agree _ (a_ m w) n) in E' by (intros; apply P). rewrite (U_agree _ (b_ m w) n) in F' by (intros; apply Q). lia. }
  split; apply K; discriminate.
Qed.

(* ---------- the first door ---------- *)
(* after n+1 letters the first direction still wins, by at least one unit *)
Lemma U_first a n : 2 ^ Z.of_nat n * sg (a 0%nat) - 2 ^ Z.of_nat n + 1 <= U a (S n) <= 2 ^ Z.of_nat n * sg (a 0%nat) + 2 ^ Z.of_nat n - 1.
Proof.
  induction n as [|n IH]; [change (U a 1) with (2 * 0 + sg (a 0%nat)); change (2 ^ Z.of_nat 0) with 1; lia|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  change (U a (S (S n))) with (2 * U a (S n) + sg (a (S n))). destruct (a (S n)); cbn [sg]; lia.
Qed.
Theorem first_door_wins m w n : legal w ->
  match w 0%nat with
  | A => Y m w (S n) - Z.abs (X m w (S n)) >= 1
  | B => - X m w (S n) - Z.abs (Y m w (S n)) >= 1
  | C => - Y m w (S n) - Z.abs (X m w (S n)) >= 1
  | D => False end.
Proof.
  intros [H _]. destruct (U_is_XplusY m w (S n)) as [E F].
  pose proof (U_first (a_ m w) n) as P. pose proof (U_first (b_ m w) n) as Q. rewrite E in P. rewrite F in Q.
  assert (S1 : good (1,1)) by (unfold good; cbn; lia).
  change (a_ m w 0) with (da (1,1) (w 0%nat)) in P. change (b_ m w 0) with (db (1,1) (w 0%nat)) in Q.
  destruct (sg_dir (1,1) (w 0%nat) S1) as [G K]. rewrite G in P. rewrite K in Q. clear E F G K.
  generalize dependent (X m w (S n)). generalize dependent (Y m w (S n)). generalize (2 ^ Z.of_nat n). intros c y x P Q.
  destruct (w 0%nat); cbn [fst snd vx vy] in P, Q; try congruence; lia.
Qed.
(* take the first letter away: what is left is a smaller journey, seen through the first turn *)
Definition rest (w:road) : road := fun n => w (S n).
Theorem suffix_rule m w n :
  X m w (S n) = 2 ^ Z.of_nat n * vx (w 0%nat) + fst (turn m (w 0%nat) (1,1)) * X m (rest w) n /\
  Y m w (S n) = 2 ^ Z.of_nat n * vy (w 0%nat) + snd (turn m (w 0%nat) (1,1)) * Y m (rest w) n.
Proof.
  set (t := turn m (w 0%nat) (1,1)).
  assert (G : forall n, fr m w (S n) = (fst t * fst (fr m (rest w) n), snd t * snd (fr m (rest w) n))).
  { induction n0 as [|k IH]; [change (t = (fst t * 1, snd t * 1)); clearbody t; destruct t; cbn [fst snd]; f_equal; ring|].
    change (fr m w (S (S k))) with (turn m (w (S k)) (fr m w (S k))). rewrite IH. cbn [fr]. change (rest w k) with (w (S k)).
    destruct (fr m (rest w) k) as [x y]. destruct m, (w (S k)); cbn [turn fst snd]; apply f_equal2; ring. }
  induction n as [|n [I J]].
  - cbn [X Y fr]. fold t. cbn [fst snd]. change (2 ^ Z.of_nat 0) with 1. lia.
  - change (X m w (S (S n))) with (2 * X m w (S n) + fst (fr m w (S n)) * vx (w (S n))).
    change (Y m w (S (S n))) with (2 * Y m w (S n) + snd (fr m w (S n)) * vy (w (S n))).
    rewrite I, J, G, Nat2Z.inj_succ, Z.pow_succ_r by lia. change (rest w n) with (w (S n)). cbn [fst snd X Y]. change (rest w n) with (w (S n)). split; ring.
Qed.
