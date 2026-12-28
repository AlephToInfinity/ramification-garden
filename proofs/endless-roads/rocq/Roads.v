(* Infinite roads that meet: four letters, folded / open / fixed frame.
   Claude, 27 December 2026. Whole numbers only in this file; real limits are in RoadsReal.v. *)
Require Import ZArith Lia List Bool Classical.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the garden's rules, as in letters.js ---------- *)
Inductive letter := A | B | C | D.          (* aleph, bet, gimel, dalet *)
Inductive mode := Fold | Open | Fixed.
Definition frame := (Z * Z)%type.            (* (sx, sy), each 1 or -1 *)
Definition vx (l:letter) : Z := match l with A => 0 | B => -1 | C => 0 | D => 1 end.
Definition vy (l:letter) : Z := match l with A => 1 | B => 0 | C => -1 | D => 0 end.
Definition turn (m:mode) (l:letter) (s:frame) : frame :=
  match m with
  | Fixed => s
  | Open => (- fst s, - snd s)
  | Fold => match l with A | C => (- fst s, snd s) | B | D => (fst s, - snd s) end
  end.
Definition road := nat -> letter.
Fixpoint fr (m:mode) (w:road) (n:nat) : frame :=
  match n with O => (1,1) | S k => turn m (w k) (fr m w k) end.
Fixpoint X (m:mode) (w:road) (n:nat) : Z :=
  match n with O => 0 | S k => 2 * X m w k + fst (fr m w k) * vx (w k) end.
Fixpoint Y (m:mode) (w:road) (n:nat) : Z :=
  match n with O => 0 | S k => 2 * Y m w k + snd (fr m w k) * vy (w k) end.
Definition legal (w:road) : Prop := w O <> D /\ forall n, w (S n) <> w n.
Definition differ (p q:road) : Prop := exists n, p n <> q n.
(* Two endless roads arrive at the same place. After n letters the place is within 1/2^n
   (across plus up) of (X,Y)/2^n, so this is the whole-number form. RoadsReal.v proves
   that it says exactly that the two limits are equal. *)
Definition meet (m:mode) (p q:road) : Prop :=
  forall n, Z.abs (X m p n - X m q n) + Z.abs (Y m p n - Y m q n) <= 2.

(* ---------- signs: u = x + y, v = x - y ---------- *)
Definition sg (b:bool) : Z := if b then 1 else -1.
Fixpoint U (a:nat->bool) (n:nat) : Z := match n with O => 0 | S k => 2 * U a k + sg (a k) end.
Definition same (a b:nat->bool) := forall n, Z.abs (U a n - U b n) <= 2.
Definition eqs (a b:nat->bool) := forall n, a n = b n.

Lemma sg_cases b : (b = true /\ sg b = 1) \/ (b = false /\ sg b = -1).
Proof. destruct b; auto. Qed.

Lemma neqb x y : x <> y -> y = negb x.
Proof. destruct x, y; cbn; congruence. Qed.

(* A number has at most two spellings: + - - - ...  =  - + + + ... *)
Lemma stuck a b : same a b -> forall j, U a j = U b j -> a j <> b j ->
  forall i, U a (S j + i) - U b (S j + i) = 2 * sg (a j) /\ a (S j + i)%nat = b j /\ b (S j + i)%nat = a j.
Proof.
  intros H j E N.
  assert (Bj : b j = negb (a j)) by (apply neqb; exact N).
  assert (K : forall k, U a k - U b k = 2 * sg (a j) -> U a (S k) - U b (S k) = 2 * sg (a j) /\ a k = b j /\ b k = a j).
  { intros k Hk. specialize (H (S k)). cbn [U] in *. rewrite Bj.
    destruct (sg_cases (a k)) as [[e1 e2]|[e1 e2]], (sg_cases (b k)) as [[f1 f2]|[f1 f2]], (sg_cases (a j)) as [[g1 g2]|[g1 g2]];
      rewrite ?e1, ?f1, ?g1, ?e2, ?f2, ?g2 in *; cbn [negb]; repeat split; try reflexivity; lia. }
  assert (Z0 : U a (S j) - U b (S j) = 2 * sg (a j)).
  { cbn [U]. rewrite E, Bj. destruct (a j); cbn; lia. }
  induction i as [|i [IH _]].
  - rewrite Nat.add_0_r. split; [exact Z0|]. apply (K _ Z0).
  - replace (S j + S i)%nat with (S (S j + i)) by lia. pose proof (proj1 (K _ IH)) as Q. split; [exact Q|]. apply (K _ Q).
Qed.

Definition shape (a b:nat->bool) (j:nat) :=
  (forall k, (k < j)%nat -> a k = b k) /\ a j <> b j /\ (forall k, (j < k)%nat -> a k = b j /\ b k = a j).

Lemma U_agree a b n : (forall k, (k < n)%nat -> a k = b k) -> U a n = U b n.
Proof. induction n; intros H; [reflexivity|]. cbn [U]. rewrite IHn, (H n) by (intros; try apply H; lia). reflexivity. Qed.

Lemma first_diff a b : ~ eqs a b -> exists j, (forall k, (k < j)%nat -> a k = b k) /\ a j <> b j.
Proof.
  intros H. apply not_all_ex_not in H. destruct H as [n Hn].
  induction n as [n IH] using lt_wf_ind.
  destruct (classic (exists k, (k < n)%nat /\ a k <> b k)) as [[k [L Q]]|E]; [eauto|].
  exists n. split; [|exact Hn]. intros k L. destruct (Bool.bool_dec (a k) (b k)); [assumption|]. exfalso. eauto.
Qed.

Theorem two_spellings a b : same a b -> eqs a b \/ exists j, shape a b j.
Proof.
  intros H. destruct (classic (eqs a b)) as [E|E]; [auto|]. right.
  destruct (first_diff _ _ E) as [j [P Q]]. exists j. split; [exact P|]. split; [exact Q|].
  intros k L. destruct (stuck a b H j (U_agree _ _ _ P) Q (k - S j)) as [_ R].
  replace (S j + (k - S j))%nat with k in R by lia. exact R.
Qed.

Lemma shape_same a b j : shape a b j -> same a b.
Proof.
  intros (P & Q & R).
  assert (K : forall i, U a (S j + i) - U b (S j + i) = 2 * sg (a j)).
  { induction i.
    - rewrite Nat.add_0_r. cbn [U]. rewrite (U_agree _ _ _ P), (neqb _ _ Q). destruct (a j); cbn; lia.
    - replace (S j + S i)%nat with (S (S j + i)) by lia. cbn [U]. destruct (R (S j + i)%nat) as [e f]; [lia|]. rewrite e, f, (neqb _ _ Q).
      destruct (a j); cbn [negb sg] in *; lia. }
  intros n. destruct (le_lt_dec n j) as [L|L].
  - rewrite (U_agree a b n) by (intros; apply P; lia). lia.
  - specialize (K (n - S j)%nat). replace (S j + (n - S j))%nat with n in K by lia. rewrite K. destruct (a j); cbn; lia.
Qed.
Lemma eqs_same a b : eqs a b -> same a b.
Proof. intros H n. rewrite (U_agree a b n) by (intros; apply H). lia. Qed.

(* Never three spellings. *)
Lemma no_third a b c : same a b -> same a c -> ~ eqs a b -> ~ eqs a c -> eqs b c.
Proof.
  intros H1 H2 N1 N2.
  destruct (two_spellings _ _ H1) as [E|[j (P & Q & R)]]; [tauto|]. destruct (two_spellings _ _ H2) as [E|[k (P' & Q' & R')]]; [tauto|].
  assert (j = k) as ->.
  { destruct (lt_eq_lt_dec j k) as [[L|E]|L]; [exfalso|exact E|exfalso].
    - destruct (R k L) as [e _]. destruct (R' (S k)) as [f _]; [lia|]. destruct (R (S k)) as [g _]; [lia|].
      apply Q'. congruence.
    - destruct (R' j L) as [e _]. destruct (R (S j)) as [f _]; [lia|]. destruct (R' (S j)) as [g _]; [lia|]. apply Q. congruence. }
  intros n. destruct (lt_eq_lt_dec n k) as [[L| ->]|L].
  - rewrite <- (P n L). auto.
  - rewrite (neqb _ _ Q), (neqb _ _ Q'). reflexivity.
  - rewrite (proj2 (R n L)), (proj2 (R' n L)). reflexivity.
Qed.

(* ---------- letters <-> directions, one to one in every frame ---------- *)
Definition good (s:frame) := (fst s = 1 \/ fst s = -1) /\ (snd s = 1 \/ snd s = -1).
Lemma good_turn m l s : good s -> good (turn m l s).
Proof. destruct s as [x y], m, l; unfold good; cbn [turn fst snd]; lia. Qed.
Lemma good_fr m w n : good (fr m w n).
Proof. induction n; [unfold good; cbn; lia|]. apply good_turn, IHn. Qed.
(* the direction really taken, as signs of (u, v) *)
Definition da (s:frame) (l:letter) : bool := 0 <? fst s * vx l + snd s * vy l.
Definition db (s:frame) (l:letter) : bool := 0 <? fst s * vx l - snd s * vy l.
Definition a_ m w n := da (fr m w n) (w n).
Definition b_ m w n := db (fr m w n) (w n).

Ltac frames H := destruct H as [[?|?] [?|?]]; cbn in *; subst.

Lemma sg_dir s l : good s -> sg (da s l) = fst s * vx l + snd s * vy l /\ sg (db s l) = fst s * vx l - snd s * vy l.
Proof. intros G. destruct s as [x y]. unfold da, db. frames G; destruct l; cbn; auto. Qed.

Lemma U_is_XplusY m w n : U (a_ m w) n = X m w n + Y m w n /\ U (b_ m w) n = X m w n - Y m w n.
Proof.
  induction n as [|n [I J]]; [split; reflexivity|]. cbn [U X Y]. rewrite I, J. unfold a_, b_.
  destruct (sg_dir _ (w n) (good_fr m w n)) as [e f]. rewrite e, f. lia.
Qed.

Lemma meet_signs m p q : meet m p q <-> same (a_ m p) (a_ m q) /\ same (b_ m p) (b_ m q).
Proof.
  unfold meet, same. split.
  - intros H. split; intros n; specialize (H n);
      destruct (U_is_XplusY m p n) as [e f], (U_is_XplusY m q n) as [g h]; rewrite ?e, ?f, ?g, ?h; lia.
  - intros [H K] n. specialize (H n). specialize (K n).
    destruct (U_is_XplusY m p n) as [e f], (U_is_XplusY m q n) as [g h]; rewrite e, g in H; rewrite f, h in K; lia.
Qed.

(* The closed door, seen as a direction. *)
Definition ok (m:mode) (a b a' b':bool) : Prop :=
  match m with Open => ~ (a' <> a /\ b' <> b) | _ => ~ (a' = a /\ b' = b) end.
Definition lawful (m:mode) (a b:nat->bool) : Prop :=
  ~ (a O = true /\ b O = true) /\ forall n, ok m (a n) (b n) (a (S n)) (b (S n)).

Lemma door m s k l : good s ->
  (l <> k <-> ok m (da s k) (db s k) (da (turn m k s) l) (db (turn m k s) l)).
Proof. intros G. destruct s as [x y]. frames G; destruct m, k, l; cbn; split; intros H; try congruence; intuition congruence. Qed.

Theorem closed_door_is_a_direction m w : legal w <-> lawful m (a_ m w) (b_ m w).
Proof.
  unfold legal, lawful. split; intros [H K]; split.
  - unfold a_, b_. cbn. destruct (w O); cbn; intuition congruence.
  - intros n. apply (door m (fr m w n) (w n) (w (S n)) (good_fr m w n)), K.
  - intros E. apply H. unfold a_, b_. cbn. rewrite E. split; reflexivity.
  - intros n. apply (door m (fr m w n) (w n) (w (S n)) (good_fr m w n)), K.
Qed.

Lemma dir_inj s k l : good s -> da s k = da s l -> db s k = db s l -> k = l.
Proof. intros G. destruct s as [x y]. frames G; destruct k, l; cbn; congruence. Qed.

Lemma signs_inj m p q : eqs (a_ m p) (a_ m q) -> eqs (b_ m p) (b_ m q) -> forall n, p n = q n.
Proof.
  intros H K. assert (Q : forall n, fr m p n = fr m q n /\ p n = q n).
  { induction n as [|n [I J]].
    - split; [reflexivity|]. apply (dir_inj (1,1)); [unfold good; cbn; lia|apply (H O)|apply (K O)].
    - assert (E : fr m p (S n) = fr m q (S n)) by (cbn; congruence). split; [exact E|].
      apply (dir_inj (fr m p (S n))); [apply good_fr|..].
      + pose proof (H (S n)) as T. unfold a_ in T. rewrite <- E in T. exact T.
      + pose proof (K (S n)) as T. unfold b_ in T. rewrite <- E in T. exact T. }
  intros n. apply Q.
Qed.
Lemma signs_agree m p q n : (forall k, (k < n)%nat -> a_ m p k = a_ m q k /\ b_ m p k = b_ m q k) -> forall k, (k < n)%nat -> p k = q k.
Proof.
  intros H. assert (Q : forall k, (k <= n)%nat -> fr m p k = fr m q k /\ ((k < n)%nat -> p k = q k)).
  { induction k as [|k IH]; intros L.
    - split; [reflexivity|]. intros L'. destruct (H O L'). apply (dir_inj (1,1)); auto. unfold good; cbn; lia.
    - destruct IH as [I J]; [lia|]. assert (E : fr m p (S k) = fr m q (S k)) by (cbn; rewrite I, J by lia; reflexivity).
      split; [exact E|]. intros L'. destruct (H _ L') as [T T']. unfold a_ in T. unfold b_ in T'. rewrite <- E in T, T'.
      apply (dir_inj (fr m p (S k))); auto. apply good_fr. }
  intros k L. apply Q; lia.
Qed.

(* spelling a road from directions *)
Definition pick (s:frame) (a b:bool) : letter :=
  if andb (eqb (da s A) a) (eqb (db s A) b) then A else if andb (eqb (da s B) a) (eqb (db s B) b) then B
  else if andb (eqb (da s C) a) (eqb (db s C) b) then C else D.
Lemma pick_ok s a b : good s -> da s (pick s a b) = a /\ db s (pick s a b) = b.
Proof. intros G. destruct s as [x y]. frames G; destruct a, b; cbn; auto. Qed.
Fixpoint st (m:mode) (a b:nat->bool) (n:nat) : frame :=
  match n with O => (1,1) | S k => turn m (pick (st m a b k) (a k) (b k)) (st m a b k) end.
Definition spell m a b : road := fun n => pick (st m a b n) (a n) (b n).
Lemma spell_fr m a b n : fr m (spell m a b) n = st m a b n.
Proof. induction n; [reflexivity|]. cbn. rewrite IHn. reflexivity. Qed.
Lemma spell_signs m a b : eqs (a_ m (spell m a b)) a /\ eqs (b_ m (spell m a b)) b.
Proof.
  split; intros n; unfold a_, b_; rewrite spell_fr; unfold spell; apply pick_ok; rewrite <- spell_fr; apply good_fr.
Qed.
Lemma lawful_ext m a b a' b' : eqs a a' -> eqs b b' -> lawful m a b -> lawful m a' b'.
Proof. intros H K [P Q]. split; [rewrite <- H, <- K; exact P|]. intros n. rewrite <- !H, <- !K. apply Q. Qed.
Lemma spell_legal m a b : lawful m a b -> legal (spell m a b).
Proof. intros H. apply (closed_door_is_a_direction m). destruct (spell_signs m a b) as [P Q].
  apply (lawful_ext m a b); [intros n; symmetry; apply P|intros n; symmetry; apply Q|exact H]. Qed.
Lemma same_ext a b a' b' : eqs a a' -> eqs b b' -> same a b -> same a' b'.
Proof. intros H K S n. rewrite <- (U_agree a a' n), <- (U_agree b b' n) by (intros; auto). apply S. Qed.
Lemma eqs_sym a b : eqs a b -> eqs b a. Proof. intros H n; symmetry; apply H. Qed.
Lemma eqs_trans a b c : eqs a b -> eqs b c -> eqs a c. Proof. intros H K n; rewrite H; apply K. Qed.
Lemma same_sym a b : same a b -> same b a. Proof. intros H n. specialize (H n). lia. Qed.
Lemma same_trans_spell a b c : same a b -> same a c -> same b c.
Proof.
  intros H K. destruct (classic (eqs a b)) as [E|E]. { apply (same_ext a c); auto using eqs_sym. intros n; reflexivity. }
  destruct (classic (eqs a c)) as [F|F]. { apply same_sym, (same_ext a b); auto. intros n; reflexivity. }
  apply eqs_same, (no_third a); auto.
Qed.
Lemma meet_spell m a b a' b' : same a a' -> same b b' -> meet m (spell m a b) (spell m a' b').
Proof.
  intros H K. apply meet_signs. destruct (spell_signs m a b) as [P Q], (spell_signs m a' b') as [P' Q'].
  split; [apply (same_ext a a')|apply (same_ext b b')]; auto using eqs_sym.
Qed.
Lemma differ_spell m a b a' b' : ~ eqs a a' \/ ~ eqs b b' -> differ (spell m a b) (spell m a' b').
Proof.
  intros H. apply NNPP. intros N.
  assert (E : forall n, spell m a b n = spell m a' b' n) by (intros n; apply NNPP; intros F; apply N; exists n; exact F).
  destruct (spell_signs m a b) as [P Q], (spell_signs m a' b') as [P' Q'].
  assert (F : forall n, fr m (spell m a b) n = fr m (spell m a' b') n) by (induction n; [reflexivity|]; cbn; rewrite IHn, E; reflexivity).
  destruct H as [H|H]; apply H; intros n.
  - rewrite <- P, <- P'. unfold a_. rewrite F, E. reflexivity.
  - rewrite <- Q, <- Q'. unfold b_. rewrite F, E. reflexivity.
Qed.
Lemma differ_signs m p q : differ p q -> ~ eqs (a_ m p) (a_ m q) \/ ~ eqs (b_ m p) (b_ m q).
Proof.
  intros [n N]. destruct (classic (eqs (a_ m p) (a_ m q))) as [E|E]; [|auto]. right. intros F. apply N, (signs_inj m); auto.
Qed.

(* ---------- folded and fixed frame: at most two ---------- *)
Definition settled (a:nat->bool) := exists N, forall n, (N <= n)%nat -> a (S n) = a n.
Lemma settled_of a b : same a b -> ~ eqs a b -> settled a.
Proof.
  intros H N. destruct (two_spellings _ _ H) as [E|[j (_ & _ & R)]]; [tauto|]. exists (S j). intros n L.
  rewrite (proj1 (R (S n) ltac:(lia))), (proj1 (R n ltac:(lia))). reflexivity.
Qed.
Lemma not_both m a b : m <> Open -> lawful m a b -> settled a -> settled b -> False.
Proof.
  intros M [_ H] [N P] [K Q]. specialize (H (N + K)%nat). specialize (P (N + K)%nat ltac:(lia)). specialize (Q (N + K)%nat ltac:(lia)).
  destruct m; cbn in H; tauto.
Qed.

Theorem folded_at_most_two m p q r : m <> Open -> legal p -> legal q -> legal r ->
  meet m p q -> meet m p r -> differ p q -> differ p r -> forall n, q n = r n.
Proof.
  intros M Lp _ _ Hq Hr Dq Dr. apply (closed_door_is_a_direction m) in Lp.
  apply meet_signs in Hq, Hr. destruct Hq as [Aq Bq], Hr as [Ar Br].
  set (a := a_ m p) in *. set (b := b_ m p) in *.
  assert (V : forall c d, same a c -> same b d -> ~ eqs a c -> ~ eqs b d -> False)
    by (intros; eapply (not_both m a b); eauto using settled_of).
  apply (signs_inj m).
  - destruct (classic (eqs a (a_ m q))) as [E|E], (classic (eqs a (a_ m r))) as [F|F].
    + apply (eqs_trans _ a); auto using eqs_sym.
    + exfalso. destruct (differ_signs m _ _ Dq) as [G|G]; [tauto|]. eauto.
    + exfalso. destruct (differ_signs m _ _ Dr) as [G|G]; [tauto|]. eauto.
    + apply (no_third a); auto.
  - destruct (classic (eqs b (b_ m q))) as [E|E], (classic (eqs b (b_ m r))) as [F|F].
    + apply (eqs_trans _ b); auto using eqs_sym.
    + exfalso. destruct (differ_signs m _ _ Dq) as [G|G]; [|tauto]. eauto.
    + exfalso. destruct (differ_signs m _ _ Dr) as [G|G]; [|tauto]. eauto.
    + apply (no_third b); auto.
Qed.

(* ---------- open: at most four, and never exactly three ---------- *)
Theorem open_at_most_four (p:nat->road) : (forall i, (i < 5)%nat -> legal (p i)) ->
  (forall i, (i < 5)%nat -> meet Open (p O) (p i)) -> exists i j, (i < j < 5)%nat /\ forall n, p i n = p j n.
Proof.
  intros _ H. apply NNPP. intros N.
  assert (V : forall i j, (i < j < 5)%nat -> ~ (eqs (a_ Open (p i)) (a_ Open (p j)) /\ eqs (b_ Open (p i)) (b_ Open (p j)))).
  { intros i j L [E F]. apply N. exists i, j. split; [exact L|]. apply (signs_inj Open); auto. }
  assert (SA : forall i, (i<5)%nat -> same (a_ Open (p O)) (a_ Open (p i))) by (intros i L; apply (proj1 (meet_signs _ _ _) (H i L))).
  assert (SB : forall i, (i<5)%nat -> same (b_ Open (p O)) (b_ Open (p i))) by (intros i L; apply (proj1 (meet_signs _ _ _) (H i L))).
  assert (TA : forall i, (i<5)%nat -> exists t:bool, if t then eqs (a_ Open (p O)) (a_ Open (p i)) else ~ eqs (a_ Open (p O)) (a_ Open (p i)))
    by (intros i _; destruct (classic (eqs (a_ Open (p O)) (a_ Open (p i)))); [exists true|exists false]; auto).
  assert (TB : forall i, (i<5)%nat -> exists t:bool, if t then eqs (b_ Open (p O)) (b_ Open (p i)) else ~ eqs (b_ Open (p O)) (b_ Open (p i)))
    by (intros i _; destruct (classic (eqs (b_ Open (p O)) (b_ Open (p i)))); [exists true|exists false]; auto).
  assert (G : forall i j (s t:bool), (i < j < 5)%nat ->
     (if s then eqs (a_ Open (p O)) (a_ Open (p i)) else ~ eqs (a_ Open (p O)) (a_ Open (p i))) ->
     (if s then eqs (a_ Open (p O)) (a_ Open (p j)) else ~ eqs (a_ Open (p O)) (a_ Open (p j))) ->
     (if t then eqs (b_ Open (p O)) (b_ Open (p i)) else ~ eqs (b_ Open (p O)) (b_ Open (p i))) ->
     (if t then eqs (b_ Open (p O)) (b_ Open (p j)) else ~ eqs (b_ Open (p O)) (b_ Open (p j))) -> False).
  { intros i j s t L P Q P' Q'. apply (V i j L). split.
    - destruct s; [eapply eqs_trans; [apply eqs_sym; exact P|exact Q]|apply (no_third (a_ Open (p O))); auto; apply SA; lia].
    - destruct t; [eapply eqs_trans; [apply eqs_sym; exact P'|exact Q']|apply (no_third (b_ Open (p O))); auto; apply SB; lia]. }
  destruct (TA 0%nat) as [s0 a0], (TA 1%nat) as [s1 a1], (TA 2%nat) as [s2 a2], (TA 3%nat) as [s3 a3], (TA 4%nat) as [s4 a4]; try lia.
  destruct (TB 0%nat) as [t0 b0], (TB 1%nat) as [t1 b1], (TB 2%nat) as [t2 b2], (TB 3%nat) as [t3 b3], (TB 4%nat) as [t4 b4]; try lia.
  assert (W : forall i j (s t s' t':bool), (i<j<5)%nat -> s = s' -> t = t' -> 
     (if s then eqs (a_ Open (p O)) (a_ Open (p i)) else ~ eqs (a_ Open (p O)) (a_ Open (p i))) ->
     (if s' then eqs (a_ Open (p O)) (a_ Open (p j)) else ~ eqs (a_ Open (p O)) (a_ Open (p j))) ->
     (if t then eqs (b_ Open (p O)) (b_ Open (p i)) else ~ eqs (b_ Open (p O)) (b_ Open (p i))) ->
     (if t' then eqs (b_ Open (p O)) (b_ Open (p j)) else ~ eqs (b_ Open (p O)) (b_ Open (p j))) -> False)
    by (intros; subst; eapply (G i j); eauto).
  pose proof (W 0%nat 1%nat s0 t0 s1 t1 ltac:(lia)) as W01. pose proof (W 0%nat 2%nat s0 t0 s2 t2 ltac:(lia)) as W02.
  pose proof (W 0%nat 3%nat s0 t0 s3 t3 ltac:(lia)) as W03. pose proof (W 0%nat 4%nat s0 t0 s4 t4 ltac:(lia)) as W04.
  pose proof (W 1%nat 2%nat s1 t1 s2 t2 ltac:(lia)) as W12. pose proof (W 1%nat 3%nat s1 t1 s3 t3 ltac:(lia)) as W13.
  pose proof (W 1%nat 4%nat s1 t1 s4 t4 ltac:(lia)) as W14. pose proof (W 2%nat 3%nat s2 t2 s3 t3 ltac:(lia)) as W23.
  pose proof (W 2%nat 4%nat s2 t2 s4 t4 ltac:(lia)) as W24. pose proof (W 3%nat 4%nat s3 t3 s4 t4 ltac:(lia)) as W34. clear W G V N.
  assert (R : forall x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : bool,
    (x1=x2/\y1=y2)\/(x1=x3/\y1=y3)\/(x1=x4/\y1=y4)\/(x1=x5/\y1=y5)\/(x2=x3/\y2=y3)\/(x2=x4/\y2=y4)\/(x2=x5/\y2=y5)\/(x3=x4/\y3=y4)\/(x3=x5/\y3=y5)\/(x4=x5/\y4=y5)).
  { intros [] [] [] [] [] [] [] [] [] []; tauto. }
  destruct (R s0 t0 s1 t1 s2 t2 s3 t3 s4 t4) as [[]|[[]|[[]|[[]|[[]|[[]|[[]|[[]|[[]|[]]]]]]]]]]; eauto.
Qed.

(* a, a' two spellings; b, b' two spellings. If three of the four pairs are lawful, so is the fourth. *)
Lemma fourth_pair a a' b b' j k : shape a a' j -> shape b b' k ->
  lawful Open a b -> lawful Open a' b -> lawful Open a b' -> lawful Open a' b'.
Proof.
  intros (P & Q & R) (P' & Q' & R') [I1 L1] [I2 L2] [I3 L3].
  assert (NJ : j <> k).
  { intros ->. specialize (L1 k). cbn in L1. apply L1. destruct (R (S k)) as [e _]; [lia|]. destruct (R' (S k)) as [f _]; [lia|].
    rewrite e, f. split; congruence. }
  split.
  - intros [e f]. assert (j = O).
    { destruct j; [reflexivity|]. exfalso. apply I3. rewrite (P O) by lia. auto. }
    assert (k = O). { destruct k; [reflexivity|]. exfalso. apply I2. rewrite (P' O) by lia. auto. } congruence.
  - intros n [e f]. specialize (L1 n). specialize (L2 n). specialize (L3 n). cbn in L1, L2, L3.
    assert (E1 : b (S n) = b n) by (destruct (Bool.bool_dec (b (S n)) (b n)); tauto).
    assert (E2 : a (S n) = a n) by (destruct (Bool.bool_dec (a (S n)) (a n)); tauto).
    assert (S n = j).
    { destruct (lt_eq_lt_dec (S n) j) as [[L|E]|L]; [exfalso|exact E|exfalso].
      - apply e. rewrite <- (P (S n)), <- (P n) by lia. exact E2.
      - destruct (Nat.eq_dec n j) as [->|N]; [destruct (R (S j)); [lia|]; congruence|]. apply e. destruct (R n), (R (S n)); [lia|lia|..]; congruence. }
    assert (S n = k).
    { destruct (lt_eq_lt_dec (S n) k) as [[L|E]|L]; [exfalso|exact E|exfalso].
      - apply f. rewrite <- (P' (S n)), <- (P' n) by lia. exact E1.
      - destruct (Nat.eq_dec n k) as [->|N]; [destruct (R' (S k)); [lia|]; congruence|]. apply f. destruct (R' n), (R' (S n)); [lia|lia|..]; congruence. }
    congruence.
Qed.

Lemma corner p q r : legal p -> legal q -> legal r -> meet Open p q -> meet Open p r ->
  eqs (a_ Open p) (a_ Open q) -> ~ eqs (b_ Open p) (b_ Open q) -> eqs (b_ Open p) (b_ Open r) -> ~ eqs (a_ Open p) (a_ Open r) ->
  exists s, legal s /\ meet Open p s /\ differ s p /\ differ s q /\ differ s r.
Proof.
  intros Lp Lq Lr Hq Hr Ea Nb Eb Na.
  apply (closed_door_is_a_direction Open) in Lp, Lq, Lr. apply meet_signs in Hq, Hr.
  destruct Hq as [_ Bq], Hr as [Ar _].
  destruct (two_spellings _ _ Ar) as [?|[j Hj]]; [tauto|]. destruct (two_spellings _ _ Bq) as [?|[k Hk]]; [tauto|].
  set (s := spell Open (a_ Open r) (b_ Open q)). destruct (spell_signs Open (a_ Open r) (b_ Open q)) as [Sa Sb]. fold s in Sa, Sb.
  assert (LW : lawful Open (a_ Open r) (b_ Open q)).
  { apply (fourth_pair (a_ Open p) _ (b_ Open p) _ j k); auto.
    - apply (lawful_ext Open (a_ Open r) (b_ Open r)); auto using eqs_sym. intros n; reflexivity.
    - apply (lawful_ext Open (a_ Open q) (b_ Open q)); auto using eqs_sym. intros n; reflexivity. }
  assert (DF : forall w, ~ eqs (a_ Open r) (a_ Open w) \/ ~ eqs (b_ Open q) (b_ Open w) -> differ s w).
  { intros w H. apply NNPP. intros N. assert (E : forall n, s n = w n) by (intros n; apply NNPP; intros F; apply N; exists n; exact F).
    assert (F : forall n, fr Open s n = fr Open w n) by (induction n; [reflexivity|]; cbn; rewrite IHn; reflexivity).
    destruct H as [H|H]; apply H; intros n; [rewrite <- Sa|rewrite <- Sb]; unfold a_, b_; rewrite F, E; reflexivity. }
  exists s. split; [apply spell_legal, LW|]. split.
  - apply meet_signs. split; [apply (same_ext (a_ Open p) (a_ Open r))|apply (same_ext (b_ Open p) (b_ Open q))]; auto using eqs_sym; intros n; reflexivity.
  - repeat split; apply DF.
    + left. intros E. apply Na, eqs_sym, E.
    + left. intros E. apply Na. apply (eqs_trans _ (a_ Open q)); auto using eqs_sym.
    + right. intros E. apply Nb. apply (eqs_trans _ (b_ Open r)); auto using eqs_sym.
Qed.

Lemma meet_sym m p q : meet m p q -> meet m q p.
Proof. intros H n. specialize (H n). lia. Qed.
Lemma meet_trans m p q r : meet m p q -> meet m p r -> meet m q r.
Proof. rewrite !meet_signs. intros [? ?] [? ?]. split; eapply same_trans_spell; eauto. Qed.
Lemma meet_step m p q r : meet m p q -> meet m q r -> meet m p r.
Proof. intros H K. apply (meet_trans m q); auto using meet_sym. Qed.
Lemma differ_sym p q : differ p q -> differ q p. Proof. intros [n H]; exists n; auto. Qed.

(* Three different roads at one place always have a fourth companion. *)
Theorem open_never_exactly_three p q r : legal p -> legal q -> legal r -> meet Open p q -> meet Open p r ->
  differ p q -> differ p r -> differ q r -> exists s, legal s /\ meet Open p s /\ differ s p /\ differ s q /\ differ s r.
Proof.
  intros Lp Lq Lr Hq Hr Dq Dr Dqr. pose proof (meet_trans _ _ _ _ Hq Hr) as Hqr.
  pose proof (proj1 (meet_signs _ _ _) Hq) as [Aq Bq]. pose proof (proj1 (meet_signs _ _ _) Hr) as [Ar Br].
  apply (differ_signs Open) in Dq, Dr, Dqr.
  destruct (classic (eqs (a_ Open p) (a_ Open q))) as [a1|a1], (classic (eqs (b_ Open p) (b_ Open q))) as [b1|b1]; try tauto;
  destruct (classic (eqs (a_ Open p) (a_ Open r))) as [a2|a2], (classic (eqs (b_ Open p) (b_ Open r))) as [b2|b2]; try tauto.
  - exfalso. destruct Dqr as [N|N]; apply N; [apply (eqs_trans _ (a_ Open p)); auto using eqs_sym|apply (no_third (b_ Open p)); auto].
  - apply (corner p q r); auto.
  - (* q is the corner: shares a with p, shares b with r *)
    destruct (corner q p r) as (s & S1 & S2 & S3 & S4 & S5); auto using eqs_sym, meet_sym.
    + apply (no_third (b_ Open p)); auto.
    + intros E. apply a2. apply (eqs_trans _ (a_ Open q)); auto.
    + exists s. split; [exact S1|]. split; [eapply meet_step; [|exact S2]; auto using meet_sym|]. auto.
  - destruct (corner p r q) as (s & S1 & S2 & S3 & S4 & S5); auto. exists s. auto.
  - exfalso. destruct Dqr as [N|N]; apply N; [apply (no_third (a_ Open p)); auto|apply (eqs_trans _ (b_ Open p)); auto using eqs_sym].
  - (* q shares b with p, shares a with r *)
    destruct (corner q r p) as (s & S1 & S2 & S3 & S4 & S5); auto using eqs_sym, meet_sym.
    + apply (no_third (a_ Open p)); auto.
    + intros E. apply b2. apply (eqs_trans _ (b_ Open q)); auto.
    + exists s. split; [exact S1|]. split; [eapply meet_step; [|exact S2]; auto using meet_sym|]. auto.
  - (* r shares a with p, b with q *)
    destruct (corner r p q) as (s & S1 & S2 & S3 & S4 & S5); auto using eqs_sym, meet_sym.
    + apply (no_third (b_ Open p)); auto.
    + intros E. apply a1. apply (eqs_trans _ (a_ Open r)); auto.
    + exists s. split; [exact S1|]. split; [eapply meet_step; [|exact S2]; auto using meet_sym|]. auto.
  - destruct (corner r q p) as (s & S1 & S2 & S3 & S4 & S5); auto using eqs_sym, meet_sym.
    + apply (no_third (a_ Open p)); auto.
    + intros E. apply b1. apply (eqs_trans _ (b_ Open r)); auto using eqs_sym.
    + exists s. split; [exact S1|]. split; [eapply meet_step; [|exact S2]; auto using meet_sym|]. auto.
  - exfalso. destruct Dqr as [N|N]; apply N; [apply (no_third (a_ Open p))|apply (no_third (b_ Open p))]; auto.
Qed.
