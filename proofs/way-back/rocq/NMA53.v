(** NMA53 - formal verification of the NMA52 address geometry.
    Checked with Coq 8.18.0, standard library only.
    Definitions follow NMA52 Geometric Foundations, T1 section 0 (PDF p. 6). *)
From Coq Require Import ZArith QArith Qabs Qcanon Znumtheory Zpow_facts Lqa List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

(** * 1. Definitions *)

Inductive letter := Aleph | Bet | Gimel | Dalet.
Definition word := list letter.               (* c1 first, cd last *)
Inductive mode := Fold | Open.

(** Direction vectors D. *)
Definition D (c : letter) : Z * Z :=
  match c with Aleph => (0,1) | Bet => (-1,0) | Gimel => (0,-1) | Dalet => (1,0) end.
Definition horizontal (c : letter) : bool :=
  match c with Bet | Dalet => true | _ => false end.

(** A frame is the pair of signs (sx, sy); true is +1, false is -1. *)
Definition frame := (bool * bool)%type.
Definition sg (b : bool) : Z := if b then 1 else -1.
Definition frame0 : frame := (true, true).

(** Fold: a horizontal letter flips sy, a vertical one flips sx. Open: both flip. *)
Definition update (m : mode) (f : frame) (c : letter) : frame :=
  match m with
  | Open => (negb (fst f), negb (snd f))
  | Fold => if horizontal c then (fst f, negb (snd f)) else (negb (fst f), snd f)
  end.

Record state := mk { X : Z; Y : Z; fr : frame }.

(** One step: X' = 2X + sx*u, Y' = 2Y + sy*v, using the frame before the move. *)
Definition step (m : mode) (s : state) (c : letter) : state :=
  mk (2 * X s + sg (fst (fr s)) * fst (D c))
     (2 * Y s + sg (snd (fr s)) * snd (D c))
     (update m (fr s) c).

Definition runfrom (m : mode) (s : state) (w : word) : state := fold_left (step m) w s.
Definition run (m : mode) (f : frame) (w : word) : state := runfrom m (mk 0 0 f) w.

(** kappa and 2^d, then the exact centre kappa * (X, Y) / 2^d as rationals. *)
Definition kappa (m : mode) : Z := match m with Fold => 1 | Open => 3 end.
Fixpoint pow2 (n : nat) : positive := match n with O => 1%positive | S k => xO (pow2 k) end.
Definition centre (m : mode) (w : word) : Q * Q :=
  ((kappa m * X (run m frame0 w) # pow2 (length w))%Q,
   (kappa m * Y (run m frame0 w) # pow2 (length w))%Q).
Definition same (a b : Q * Q) : Prop := (fst a == fst b /\ snd a == snd b)%Q.

(** Legal words: the first letter is not Dalet and no letter repeats. *)
Fixpoint chain (prev : letter) (w : word) : Prop :=
  match w with [] => True | c :: r => c <> prev /\ chain c r end.
Definition legal (w : word) : Prop := chain Dalet w.

(** * 2. Basic facts *)

Lemma pow2_S : forall n, Zpos (pow2 (S n)) = 2 * Zpos (pow2 n).
Proof. reflexivity. Qed.
Lemma pow2_Z : forall n, Zpos (pow2 n) = 2 ^ Z.of_nat n.
Proof. induction n; [reflexivity|]. rewrite pow2_S, IHn, Nat2Z.inj_succ, Z.pow_succ_r; lia. Qed.
Lemma pow2_add : forall a b, Zpos (pow2 (a + b)) = Zpos (pow2 a) * Zpos (pow2 b).
Proof. induction a; intros; [reflexivity|]. simpl Nat.add. rewrite !pow2_S, IHa. lia. Qed.

Lemma run_snoc : forall m f w c, run m f (w ++ [c]) = step m (run m f w) c.
Proof. intros. unfold run, runfrom. now rewrite fold_left_app. Qed.
Lemma len_snoc : forall (w : word) c, length (w ++ [c]) = S (length w).
Proof. intros. rewrite app_length; simpl; lia. Qed.

(** Displacement as a letter: the direction actually moved in. *)
Definition act (f : frame) (c : letter) : letter :=
  match c with
  | Aleph => if snd f then Aleph else Gimel
  | Gimel => if snd f then Gimel else Aleph
  | Bet => if fst f then Bet else Dalet
  | Dalet => if fst f then Dalet else Bet
  end.
Lemma act_D : forall f c, D (act f c) = (sg (fst f) * fst (D c), sg (snd f) * snd (D c)).
Proof. intros [[] []] []; reflexivity. Qed.
Lemma act_inv : forall f c, act f (act f c) = c.
Proof. intros [[] []] []; reflexivity. Qed.
Lemma step_X : forall m s c, X (step m s c) = 2 * X s + fst (D (act (fr s) c)).
Proof. intros. rewrite act_D. reflexivity. Qed.
Lemma step_Y : forall m s c, Y (step m s c) = 2 * Y s + snd (D (act (fr s) c)).
Proof. intros. rewrite act_D. reflexivity. Qed.

(** Lemma 2: parity and bound. *)
Lemma parity : forall m f w, w <> [] -> Z.odd (X (run m f w) + Y (run m f w)) = true.
Proof.
  intros m f w. destruct w as [|c w] using rev_ind; [congruence|intros _].
  rewrite run_snoc, step_X, step_Y. apply Zodd_bool_iff.
  apply Zodd_ex_iff.
  set (a := X (run m f w)); set (b := Y (run m f w)).
  destruct (act (fr (run m f w)) c); cbn [D fst snd];
    [exists (a+b)|exists (a+b-1)|exists (a+b-1)|exists (a+b)]; lia.
Qed.
Lemma bound : forall m f w,
  Z.abs (X (run m f w)) + Z.abs (Y (run m f w)) < Zpos (pow2 (length w)).
Proof.
  intros m f w. induction w as [|c w IH] using rev_ind; [simpl; lia|].
  rewrite run_snoc, step_X, step_Y, len_snoc, pow2_S.
  destruct (act (fr (run m f w)) c); cbn [D fst snd]; lia.
Qed.

(** * 3. Decoder on integer coordinates at a known depth *)

Definition valid (d : nat) (x y : Z) : bool :=
  match d with O => (x =? 0) && (y =? 0) | S _ => Z.odd (x + y) end.
Definition cand (d : nat) (x y : Z) (e : letter) : bool :=
  Z.even (x - fst (D e)) && Z.even (y - snd (D e))
  && valid d ((x - fst (D e)) / 2) ((y - snd (D e)) / 2).
Definition letters := [Aleph; Bet; Gimel; Dalet].

Fixpoint dec (m : mode) (f : frame) (d : nat) (x y : Z) : option (word * frame) :=
  match d with
  | O => if (x =? 0) && (y =? 0) then Some ([], f) else None
  | S k =>
    match find (cand k x y) letters with
    | None => None
    | Some e =>
      match dec m f k ((x - fst (D e)) / 2) ((y - snd (D e)) / 2) with
      | None => None
      | Some (w, g) => Some (w ++ [act g e], update m g (act g e))
      end
    end
  end.

Lemma dec_S : forall m f k x y, dec m f (S k) x y =
    match find (cand k x y) letters with
    | None => None
    | Some e =>
      match dec m f k ((x - fst (D e)) / 2) ((y - snd (D e)) / 2) with
      | None => None
      | Some (w, g) => Some (w ++ [act g e], update m g (act g e))
      end
    end.
Proof. reflexivity. Qed.
Lemma half : forall a b, (2 * a + b - b) / 2 = a.
Proof. intros. replace (2*a+b-b) with (a*2) by lia. apply Z.div_mul; lia. Qed.
Lemma cand_spec : forall d x y e, cand d x y e = true <->
  exists a b, x = 2 * a + fst (D e) /\ y = 2 * b + snd (D e) /\ valid d a b = true.
Proof.
  intros. unfold cand. rewrite !andb_true_iff, !Z.even_spec. split.
  - intros [[[a Ha] [b Hb]] V]. exists a, b.
    replace x with (2*a + fst (D e)) in * by lia.
    replace y with (2*b + snd (D e)) in * by lia. rewrite !half in V. auto.
  - intros (a & b & -> & -> & V). rewrite !half. repeat split; auto; [exists a|exists b]; lia.
Qed.

(** Theorem 3: the final displacement is unique. *)
Theorem final_move_unique : forall d x y e1 e2,
  cand d x y e1 = true -> cand d x y e2 = true -> e1 = e2.
Proof.
  intros d x y e1 e2 H1 H2. apply cand_spec in H1, H2.
  destruct H1 as (a & b & Ha & Hb & V), H2 as (a' & b' & Ha' & Hb' & V').
  destruct d; simpl in V, V'.
  - apply andb_true_iff in V, V'. rewrite !Z.eqb_eq in *.
    destruct e1, e2; cbn [D fst snd] in *; reflexivity || lia.
  - apply Zodd_bool_iff, Zodd_ex_iff in V, V'. destruct V as [p V], V' as [q V'].
    destruct e1, e2; cbn [D fst snd] in *; reflexivity || lia.
Qed.
Lemma find_cand : forall d x y e, cand d x y e = true -> find (cand d x y) letters = Some e.
Proof.
  intros d x y e H. destruct (find (cand d x y) letters) as [e'|] eqn:F.
  - apply find_some in F. f_equal. eapply final_move_unique; [apply F|apply H].
  - exfalso. assert (In e letters) by (destruct e; simpl; tauto).
    pose proof (find_none _ _ F e H0). congruence.
Qed.

Lemma run_valid : forall m f w, valid (length w) (X (run m f w)) (Y (run m f w)) = true.
Proof.
  intros. destruct w as [|c w]; [reflexivity|]. simpl length. unfold valid.
  apply parity. discriminate.
Qed.

(** Completeness: decoding an encoded word returns the word and its final frame. *)
Theorem dec_run : forall m f w,
  dec m f (length w) (X (run m f w)) (Y (run m f w)) = Some (w, fr (run m f w)).
Proof.
  intros m f w. induction w as [|c w IH] using rev_ind; [reflexivity|].
  rewrite run_snoc, len_snoc, step_X, step_Y. set (s := run m f w) in *. rewrite dec_S.
  rewrite (find_cand _ _ _ (act (fr s) c)).
  - rewrite !half, IH, act_inv. reflexivity.
  - apply cand_spec. exists (X s), (Y s). repeat split. apply run_valid.
Qed.
(** Soundness: whatever the decoder returns encodes to the input. *)
Theorem dec_sound : forall m f d x y w g, dec m f d x y = Some (w, g) ->
  length w = d /\ X (run m f w) = x /\ Y (run m f w) = y /\ fr (run m f w) = g.
Proof.
  intros m f d. induction d as [|d IH]; intros x y w g H.
  - simpl in H. destruct ((x =? 0) && (y =? 0)) eqn:E; [|discriminate]. injection H as <- <-.
    apply andb_true_iff in E. rewrite !Z.eqb_eq in E. simpl. intuition.
  - rewrite dec_S in H. destruct (find _ _) as [e|] eqn:F; [|discriminate].
    destruct (dec _ _ _ _ _) as [[w' g']|] eqn:R; [|discriminate]. injection H as <- <-.
    apply find_some in F. destruct F as [_ F]. apply cand_spec in F.
    destruct F as (a & b & -> & -> & _). rewrite !half in R.
    destruct (IH _ _ _ _ R) as (L & HX & HY & HF).
    rewrite len_snoc, run_snoc, step_X, step_Y, HF, act_inv, HX, HY, L. unfold step. simpl.
    rewrite HF. auto.
Qed.
Lemma dec_total : forall m f d x y, Z.odd (x + y) = true ->
  Z.abs x + Z.abs y < Zpos (pow2 (S d)) -> exists r, dec m f (S d) x y = Some r.
Proof.
  intros m f d. induction d as [|d IH]; intros x y O B.
  - rewrite pow2_S in B. change (Zpos (pow2 0)) with 1 in B.
    apply Zodd_bool_iff, Zodd_ex_iff in O. destruct O as [k O].
    assert (E : (x = 0 /\ (y = 1 \/ y = -1)) \/ (y = 0 /\ (x = 1 \/ x = -1))) by lia.
    destruct E as [[-> [->| ->]]|[-> [->| ->]]]; simpl; eauto.
  - assert (E : exists e, cand (S d) x y e = true).
    { apply Zodd_bool_iff, Zodd_ex_iff in O. destruct O as [k O].
      destruct (Z.Even_or_Odd x) as [[a Ha]|[a Ha]].
      - assert (Hy : y = 2 * (k - a) + 1) by lia.
        destruct (Z.Even_or_Odd (a + (k - a))) as [[j J]|[j J]].
        + exists Gimel. apply cand_spec. exists a, (k-a+1). simpl D; simpl fst; simpl snd.
          repeat split; try lia. simpl. apply Zodd_bool_iff, Zodd_ex_iff. exists j. lia.
        + exists Aleph. apply cand_spec. exists a, (k-a). simpl D; simpl fst; simpl snd.
          repeat split; try lia. simpl. apply Zodd_bool_iff, Zodd_ex_iff. exists j. lia.
      - assert (Hy : y = 2 * (k - a)) by lia.
        destruct (Z.Even_or_Odd (a + (k - a))) as [[j J]|[j J]].
        + exists Bet. apply cand_spec. exists (a+1), (k-a). simpl D; simpl fst; simpl snd.
          repeat split; try lia. simpl. apply Zodd_bool_iff, Zodd_ex_iff. exists j. lia.
        + exists Dalet. apply cand_spec. exists a, (k-a). simpl D; simpl fst; simpl snd.
          repeat split; try lia. simpl. apply Zodd_bool_iff, Zodd_ex_iff. exists j. lia. }
    destruct E as [e E]. pose proof (find_cand _ _ _ _ E) as F.
    apply cand_spec in E. destruct E as (a & b & -> & -> & V).
    rewrite pow2_S in B.
    assert (P : Zpos (pow2 (S d)) = 2 * Zpos (pow2 d)) by apply pow2_S.
    destruct (IH a b) as [[w g] R]; [exact V| |].
    { simpl in V. apply Zodd_bool_iff, Zodd_ex_iff in V. destruct V as [k V].
      rewrite P in *. destruct e; cbn [D fst snd] in B; lia. }
    rewrite dec_S, F, !half, R. eauto.
Qed.

(** * 4. Theorem 1: at depth d >= 1 the map is a bijection onto S_d *)

Theorem T1_fixed_depth_injective : forall m f w1 w2, length w1 = length w2 ->
  X (run m f w1) = X (run m f w2) -> Y (run m f w1) = Y (run m f w2) -> w1 = w2.
Proof.
  intros m f w1 w2 L HX HY. pose proof (dec_run m f w1) as A.
  rewrite L, HX, HY, dec_run in A. congruence.
Qed.
Theorem T1_image : forall m f d x y, (1 <= d)%nat ->
  (exists w, length w = d /\ X (run m f w) = x /\ Y (run m f w) = y)
  <-> (Z.odd (x + y) = true /\ Z.abs x + Z.abs y < Zpos (pow2 d)).
Proof.
  intros m f d x y Hd. split.
  - intros (w & <- & <- & <-). split; [apply parity; destruct w; simpl in *; [lia|discriminate]|apply bound].
  - intros [O B]. destruct d as [|d]; [lia|]. destruct (dec_total m f d x y O B) as [[w g] R].
    apply dec_sound in R. exists w. tauto.
Qed.

(** * 5. Theorem 2: uniqueness across all depths, for exact rational centres *)

Lemma kappa_pos : forall m, 0 < kappa m. Proof. intros []; reflexivity. Qed.
Lemma no_shallower : forall m w1 w2, (length w1 < length w2)%nat ->
  ~ same (centre m w1) (centre m w2).
Proof.
  intros m w1 w2 L [HX HY]. unfold centre, Qeq in *. simpl fst in *; simpl snd in *.
  simpl Qnum in *. simpl Qden in *.
  assert (NE : w2 <> []) by (destruct w2; simpl in L; [lia|discriminate]).
  pose proof (parity m frame0 w2 NE) as P.
  set (x1 := X (run m frame0 w1)) in *; set (y1 := Y (run m frame0 w1)) in *.
  set (x2 := X (run m frame0 w2)) in *; set (y2 := Y (run m frame0 w2)) in *.
  assert (exists k, length w2 = (length w1 + S k)%nat) as [k K] by (exists (length w2 - length w1 - 1)%nat; lia).
  rewrite K, pow2_add, pow2_S in HX, HY.
  pose proof (kappa_pos m) as KP. set (p := Zpos (pow2 (length w1))) in *.
  assert (0 < p) by (unfold p; lia). set (q := Zpos (pow2 k)) in *.
  assert (x2 = 2 * (x1 * q)) by (apply (Z.mul_reg_r _ _ (kappa m * p)); [nia|nia]).
  assert (y2 = 2 * (y1 * q)) by (apply (Z.mul_reg_r _ _ (kappa m * p)); [nia|nia]).
  apply Zodd_bool_iff, Zodd_ex_iff in P. destruct P as [j P]. lia.
Qed.

(** T1: within a mode, two words with the same exact centre are the same word.
    Legality is not needed. *)
Theorem T1_uniqueness : forall m w1 w2, same (centre m w1) (centre m w2) -> w1 = w2.
Proof.
  intros m w1 w2 S. destruct (lt_eq_lt_dec (length w1) (length w2)) as [[L|L]|L].
  - destruct (no_shallower _ _ _ L S).
  - destruct S as [HX HY]. unfold centre, Qeq in *. simpl in HX, HY. rewrite L in HX, HY.
    pose proof (kappa_pos m).
    apply (T1_fixed_depth_injective m frame0); auto.
    + apply (Z.mul_reg_r _ _ (kappa m * Zpos (pow2 (length w2)))); [nia|nia].
    + apply (Z.mul_reg_r _ _ (kappa m * Zpos (pow2 (length w2)))); [nia|nia].
  - destruct (no_shallower m _ _ L). destruct S; split; symmetry; auto.
Qed.
Corollary frame_from_centre : forall m w1 w2, same (centre m w1) (centre m w2) ->
  fr (run m frame0 w1) = fr (run m frame0 w2).
Proof. intros m w1 w2 S. now rewrite (T1_uniqueness _ _ _ S). Qed.

(** * 6. Decoder on exact rational centres (depth and legality not supplied) *)

Definition letter_eqb (a b : letter) : bool :=
  match a, b with Aleph,Aleph | Bet,Bet | Gimel,Gimel | Dalet,Dalet => true | _,_ => false end.
Fixpoint chainb (prev : letter) (w : word) : bool :=
  match w with [] => true | c :: r => negb (letter_eqb c prev) && chainb c r end.
Lemma letter_eqb_eq : forall a b, letter_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; congruence. Qed.
Lemma chainb_spec : forall w p, chainb p w = true <-> chain p w.
Proof.
  induction w as [|c w IH]; intros p; simpl; [tauto|].
  rewrite andb_true_iff, IH, negb_true_iff. split; intros [A B]; split; auto.
  - intro E. apply letter_eqb_eq in E. congruence.
  - destruct (letter_eqb c p) eqn:E; auto. apply letter_eqb_eq in E. contradiction.
Qed.

Definition sameb (a b : Q * Q) : bool := Qeq_bool (fst a) (fst b) && Qeq_bool (snd a) (snd b).
Lemma sameb_spec : forall a b, sameb a b = true <-> same a b.
Proof. intros. unfold sameb, same. now rewrite andb_true_iff, !Qeq_bool_iff. Qed.

(** Depth is read off the larger reduced denominator; the result is re-encoded and compared. *)
Definition decode (m : mode) (z : Q * Q) : option word :=
  let a := Qred (fst z * (1 # Z.to_pos (kappa m))) in
  let b := Qred (snd z * (1 # Z.to_pos (kappa m))) in
  let n := Pos.max (Qden a) (Qden b) in
  let x := Qnum a * Zpos n / Zpos (Qden a) in
  let y := Qnum b * Zpos n / Zpos (Qden b) in
  match dec m frame0 (Z.to_nat (Z.log2 (Zpos n))) x y with
  | Some (w, _) => if sameb (centre m w) z && chainb Dalet w then Some w else None
  | None => None
  end.

Theorem decode_sound : forall m z w, decode m z = Some w -> legal w /\ same (centre m w) z.
Proof.
  intros m z w H. unfold decode in H. cbv zeta in H.
  destruct (dec _ _ _ _ _) as [[w' g]|]; [|discriminate].
  destruct (sameb (centre m w') z && chainb Dalet w') eqn:E; [|discriminate].
  injection H as <-. apply andb_true_iff in E. destruct E as [E1 E2].
  split; [now apply chainb_spec|now apply sameb_spec].
Qed.

Lemma Qred_odd : forall x d, Z.odd x = true -> Qred (x # pow2 d) = (x # pow2 d).
Proof.
  intros x d O. apply Qred_identity. simpl. apply Zgcd_1_rel_prime. rewrite pow2_Z.
  apply rel_prime_Zpower_r; [lia|]. apply rel_prime_sym, prime_rel_prime; [apply prime_2|].
  intros [k K]. rewrite K, Z.odd_mul, andb_false_r in O. discriminate.
Qed.
Lemma Qred_num : forall x p, exists g, 0 < g /\
  x = Qnum (Qred (x # p)) * g /\ Zpos p = Zpos (Qden (Qred (x # p))) * g.
Proof.
  intros x p. unfold Qred. pose proof (Z.ggcd_gcd x (Zpos p)) as G.
  pose proof (Z.ggcd_correct_divisors x (Zpos p)) as C.
  destruct (Z.ggcd x (Zpos p)) as [g [a b]]. cbn [fst snd Qnum Qden] in *. destruct C as [C1 C2].
  assert (0 < g) by (subst g; pose proof (Z.gcd_nonneg x (Zpos p));
    assert (Z.gcd x (Zpos p) <> 0) by (intro Z0; apply Z.gcd_eq_0_r in Z0; lia); lia).
  exists g. assert (0 < b) by nia. rewrite Z2Pos.id by lia. repeat split; lia.
Qed.
Lemma recover : forall x n, Qnum (Qred (x # n)) * Zpos n / Zpos (Qden (Qred (x # n))) = x.
Proof.
  intros. destruct (Qred_num x n) as (g & Hg & A & B).
  set (a := Qnum (Qred (x # n))) in *. set (b := Qden (Qred (x # n))) in *. clearbody a b.
  rewrite A, B. replace (a * (Zpos b * g)) with (a * g * Zpos b) by ring.
  apply Z.div_mul. lia.
Qed.
Lemma den_le : forall x n, (Qden (Qred (x # n)) <= n)%positive.
Proof. intros. destruct (Qred_num x n) as (g & Hg & A & B). unfold Pos.le.
  change (Zpos (Qden (Qred (x # n))) <= Zpos n). nia. Qed.
Lemma unscale : forall m x n, (((kappa m * x) # n) * (1 # Z.to_pos (kappa m)) == x # n)%Q.
Proof.
  intros m x n. destruct m; unfold Qeq, Qmult; cbn [Qnum Qden kappa Z.to_pos]; rewrite Pos2Z.inj_mul; ring.
Qed.

(** Reversible decoding: every legal word is recovered from its exact centre. *)
Theorem decode_centre : forall m w z, legal w -> same (centre m w) z -> decode m z = Some w.
Proof.
  intros m w [zx zy] L S. unfold decode. cbv zeta. cbn [fst snd].
  assert (EX : Qred (zx * (1 # Z.to_pos (kappa m))) = Qred (X (run m frame0 w) # pow2 (length w))).
  { apply Qred_complete. rewrite <- (unscale m (X (run m frame0 w))). destruct S as [S _].
    apply Qmult_comp; [symmetry; exact S|reflexivity]. }
  assert (EY : Qred (zy * (1 # Z.to_pos (kappa m))) = Qred (Y (run m frame0 w) # pow2 (length w))).
  { apply Qred_complete. rewrite <- (unscale m (Y (run m frame0 w))). destruct S as [_ S].
    apply Qmult_comp; [symmetry; exact S|reflexivity]. }
  rewrite EX, EY.
  assert (N : Pos.max (Qden (Qred (X (run m frame0 w) # pow2 (length w))))
                      (Qden (Qred (Y (run m frame0 w) # pow2 (length w)))) = pow2 (length w)).
  { destruct w as [|c r]; [reflexivity|]. set (v := c :: r) in *.
    assert (P : Z.odd (X (run m frame0 v) + Y (run m frame0 v)) = true) by (apply parity; discriminate).
    pose proof (den_le (X (run m frame0 v)) (pow2 (length v))).
    pose proof (den_le (Y (run m frame0 v)) (pow2 (length v))).
    rewrite Z.odd_add in P. destruct (Z.odd (X (run m frame0 v))) eqn:OX.
    - rewrite (Qred_odd _ _ OX) in *. simpl Qden in *. now apply Pos.max_l.
    - destruct (Z.odd (Y (run m frame0 v))) eqn:OY; [|discriminate].
      rewrite (Qred_odd _ _ OY) in *. simpl Qden in *. now apply Pos.max_r. }
  rewrite N, !recover, pow2_Z, Z.log2_pow2, Nat2Z.id, dec_run by lia.
  rewrite (proj2 (sameb_spec _ _) S). rewrite (proj2 (chainb_spec _ _) L). reflexivity.
Qed.

(** * 7. Theorem 4: closed form for the preceding fold frame *)

Fixpoint pcp (p : positive) : nat := match p with xH => 1 | xO q => pcp q | xI q => S (pcp q) end.
Definition popcount (z : Z) : nat := match z with Zpos p => pcp p | _ => 0 end.
Fixpoint verticals (w : word) : nat :=
  match w with [] => 0 | c :: r => if horizontal c then verticals r else S (verticals r) end.
(** B_z = (z + 2^d - 1)/2 for z = X+Y and z = X-Y. *)
Definition Bp (m : mode) (w : word) := (X (run m frame0 w) + Y (run m frame0 w) + Zpos (pow2 (length w)) - 1) / 2.
Definition Bq (m : mode) (w : word) := (X (run m frame0 w) - Y (run m frame0 w) + Zpos (pow2 (length w)) - 1) / 2.

Lemma vert_snoc : forall w c, verticals (w ++ [c]) = (verticals w + (if horizontal c then 0 else 1))%nat.
Proof. induction w; intros; simpl; [destruct (horizontal c); auto|]. rewrite IHw. destruct (horizontal a); lia. Qed.
Lemma pq_even : forall m w, exists a b,
  X (run m frame0 w) + Y (run m frame0 w) + Zpos (pow2 (length w)) - 1 = 2 * a /\
  X (run m frame0 w) - Y (run m frame0 w) + Zpos (pow2 (length w)) - 1 = 2 * b /\ 0 <= a /\ 0 <= b /\
  popcount (Z.lxor a b) = verticals w.
Proof.
  intros m w. induction w as [|c w (a & b & A & B & A0 & B0 & V)] using rev_ind.
  - exists 0, 0. simpl. repeat split; lia.
  - rewrite run_snoc, step_X, step_Y, len_snoc, pow2_S, vert_snoc, <- V.
    assert (HV : forall f, horizontal (act f c) = horizontal c) by (intros [[] []]; destruct c; reflexivity).
    rewrite <- (HV (fr (run m frame0 w))).
    assert (XX : forall u v, 0 <= u -> 0 <= v ->
      popcount (Z.lxor (2*u) (2*v+1)) = (popcount (Z.lxor u v) + 1)%nat /\
      popcount (Z.lxor (2*u+1) (2*v)) = (popcount (Z.lxor u v) + 1)%nat /\
      popcount (Z.lxor (2*u) (2*v)) = popcount (Z.lxor u v) /\
      popcount (Z.lxor (2*u+1) (2*v+1)) = popcount (Z.lxor u v)).
    { intros [|u|u] [|v|v]; try lia; intros _ _; simpl; try (repeat split; lia).
      destruct (Pos.lxor u v); simpl; repeat split; lia. }
    destruct (XX a b A0 B0) as (P1 & P2 & P3 & P4).
    destruct (act (fr (run m frame0 w)) c); cbn [D fst snd horizontal].
    + exists (2*a+1), (2*b). rewrite P2. repeat split; lia.
    + exists (2*a), (2*b). rewrite P3. repeat split; lia.
    + exists (2*a), (2*b+1). rewrite P1. repeat split; lia.
    + exists (2*a+1), (2*b+1). rewrite P4. repeat split; lia.
Qed.
Lemma fold_frame : forall w,
  fr (run Fold frame0 w) = (Nat.even (verticals w), Nat.even (length w - verticals w)).
Proof.
  assert (LE : forall w, (verticals w <= length w)%nat)
    by (induction w as [|c w]; simpl; [lia|destruct (horizontal c); lia]).
  intros w. induction w as [|c w IH] using rev_ind; [reflexivity|].
  rewrite run_snoc, vert_snoc, len_snoc. unfold step. simpl fr. rewrite IH. specialize (LE w).
  destruct c; cbn [horizontal update fst snd].
  all: try (replace (S (length w) - (verticals w + 1))%nat with (length w - verticals w)%nat by lia;
            rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even; reflexivity).
  all: rewrite Nat.add_0_r;
       replace (S (length w) - verticals w)%nat with (S (length w - verticals w)) by lia;
       rewrite Nat.even_succ, <- Nat.negb_even; reflexivity.
Qed.
(** The frame before the last step, from the final centre alone: one XOR, one shift, one popcount. *)
Theorem T4_fold_frame : forall w c,
  let V := popcount (Z.shiftr (Z.lxor (Bp Fold (w ++ [c])) (Bq Fold (w ++ [c]))) 1) in
  fr (run Fold frame0 w) = (Nat.even V, Nat.even (length w - V)).
Proof.
  intros w c. cbv zeta. rewrite fold_frame.
  enough (E : popcount (Z.shiftr (Z.lxor (Bp Fold (w ++ [c])) (Bq Fold (w ++ [c]))) 1) = verticals w)
    by now rewrite E.
  destruct (pq_even Fold w) as (a & b & A & B & A0 & B0 & V). unfold Bp, Bq.
  rewrite run_snoc, step_X, step_Y, len_snoc, pow2_S, <- V. rewrite Z.shiftr_lxor, !Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2. f_equal. f_equal; rewrite Z.div_div by lia; symmetry;
  destruct (act (fr (run Fold frame0 w)) c); cbn [D fst snd].
  all: match goal with |- ?t = ?n / _ => apply (Z.div_unique_pos n (2*2) t (n - 4 * t)); lia end.
Qed.

(** * 8. Unknown suffix frames: the flip twin (Lemmas 5.1 and 5.2) *)
Definition sigma (c : letter) : letter :=
  match c with Aleph => Gimel | Gimel => Aleph | Bet => Dalet | Dalet => Bet end.
Definition neg (f : frame) : frame := (negb (fst f), negb (snd f)).
Theorem flip_twin : forall m x y f w,
  let a := runfrom m (mk x y f) w in let b := runfrom m (mk x y (neg f)) (map sigma w) in
  X a = X b /\ Y a = Y b /\ fr b = neg (fr a).
Proof.
  intros m x y f w. revert x y f. unfold runfrom.
  induction w as [|c w IH]; intros x y f; [simpl; auto|]. cbn [fold_left map].
  assert (E : step m (mk x y (neg f)) (sigma c) =
              mk (X (step m (mk x y f) c)) (Y (step m (mk x y f) c)) (neg (fr (step m (mk x y f) c)))).
  { destruct f as [[] []], c, m; unfold step; simpl; f_equal; lia. }
  rewrite E. destruct (step m (mk x y f) c) as [x' y' f']. apply (IH x' y' f').
Qed.
Theorem flip_legal : forall w p, chain p w <-> chain (sigma p) (map sigma w).
Proof.
  induction w as [|c w IH]; intros p; simpl; [tauto|]. rewrite IH.
  assert (c <> p <-> sigma c <> sigma p) by (destruct c, p; simpl; split; congruence). tauto.
Qed.

(** * 9. T2: diamond tiles *)

Open Scope Q_scope.
Definition cx m w := fst (centre m w).
Definition cy m w := snd (centre m w).
Definition hw (m : mode) (w : word) : Q := kappa m # pow2 (length w).   (* half-width kappa/2^d *)
(** Closed tile and its interior: l1-distance from the centre. *)
Definition tile m w (z : Q * Q) : Prop := Qabs (fst z - cx m w) + Qabs (snd z - cy m w) <= hw m w.
Definition inside m w (z : Q * Q) : Prop := Qabs (fst z - cx m w) + Qabs (snd z - cy m w) < hw m w.

Lemma abs4_lt : forall a b h, Qabs a + Qabs b < h <-> (a+b<h /\ a-b<h /\ -a+b<h /\ -a-b<h).
Proof. intros. apply Qabs_case; intros; apply Qabs_case; intros; split; intros; repeat split; lra. Qed.
Lemma abs4_le : forall a b h, Qabs a + Qabs b <= h <-> (a+b<=h /\ a-b<=h /\ -a+b<=h /\ -a-b<=h).
Proof. intros. apply Qabs_case; intros; apply Qabs_case; intros; split; intros; repeat split; lra. Qed.

Definition dx m w c : Q := inject_Z (fst (D (act (fr (run m frame0 w)) c))).
Definition dy m w c : Q := inject_Z (snd (D (act (fr (run m frame0 w)) c))).
Lemma hw_snoc : forall m w c, hw m w == 2 * hw m (w ++ [c]).
Proof. intros [] w c; unfold hw, Qeq; rewrite len_snoc; simpl; lia. Qed.
Lemma hw_pos : forall m w, 0 < hw m w.
Proof. intros [] w; unfold hw, Qlt; simpl; lia. Qed.
Lemma cx_snoc : forall m w c, cx m (w ++ [c]) == cx m w + hw m (w ++ [c]) * dx m w c.
Proof.
  intros. unfold cx, hw, dx, centre, Qeq. cbn [fst snd]. rewrite run_snoc, step_X, len_snoc.
  cbn [pow2 Qplus Qmult Qnum Qden inject_Z]. rewrite Pos.mul_1_r.
  generalize (pow2 (length w)) (kappa m) (X (run m frame0 w)) (fst (D (act (fr (run m frame0 w)) c))).
  intros p k u v. rewrite Pos2Z.inj_mul. change (Zpos p~0) with (2 * Zpos p)%Z. ring.
Qed.
Lemma cy_snoc : forall m w c, cy m (w ++ [c]) == cy m w + hw m (w ++ [c]) * dy m w c.
Proof.
  intros. unfold cy, hw, dy, centre, Qeq. cbn [fst snd]. rewrite run_snoc, step_Y, len_snoc.
  cbn [pow2 Qplus Qmult Qnum Qden inject_Z]. rewrite Pos.mul_1_r.
  generalize (pow2 (length w)) (kappa m) (Y (run m frame0 w)) (snd (D (act (fr (run m frame0 w)) c))).
  intros p k u v. rewrite Pos2Z.inj_mul. change (Zpos p~0) with (2 * Zpos p)%Z. ring.
Qed.
Lemma dirs : forall m w c,
  (dx m w c == 0 /\ dy m w c == 1) \/ (dx m w c == -1 /\ dy m w c == 0) \/
  (dx m w c == 0 /\ dy m w c == -1) \/ (dx m w c == 1 /\ dy m w c == 0).
Proof. intros. unfold dx, dy. destruct (act _ c); cbn; [left|right;left|do 2 right;left|do 3 right]; split; reflexivity. Qed.

(** Abstract the parent centre (a,b), child half-width h, and substitute the child centre. *)
Ltac child m w c :=
  let A := fresh in let B := fresh in let H := fresh in let P := fresh in
  pose proof (cx_snoc m w c) as A; pose proof (cy_snoc m w c) as B;
  pose proof (hw_snoc m w c) as H; pose proof (hw_pos m (w ++ [c])) as P;
  let E1 := fresh in let E2 := fresh in
  destruct (dirs m w c) as [[E1 E2]|[[E1 E2]|[[E1 E2]|[E1 E2]]]]; rewrite E1 in A; rewrite E2 in B.

(** Child tiles lie in the parent. *)
Lemma child_in : forall m w c z, tile m (w ++ [c]) z -> tile m w z.
Proof. intros m w c z. unfold tile. rewrite !abs4_le. child m w c; intros; lra. Qed.
Lemma child_inside : forall m w c z, inside m (w ++ [c]) z -> inside m w z.
Proof. intros m w c z. unfold inside. rewrite !abs4_lt. child m w c; intros; lra. Qed.

Ltac inj := cbn [D fst snd] in *;
  change (inject_Z (-1)) with (-1#1) in *; change (inject_Z 0) with (0#1) in *;
  change (inject_Z 1) with (1#1) in *.

(** The four child tiles cover the parent. *)
Theorem T2_cover : forall m w z, tile m w z -> exists c, tile m (w ++ [c]) z.
Proof.
  intros m w z T. set (f := fr (run m frame0 w)).
  assert (K : forall e, exists c, dx m w c == inject_Z (fst (D e)) /\ dy m w c == inject_Z (snd (D e))).
  { intros e. exists (act f e). unfold dx, dy. fold f. rewrite act_inv. split; reflexivity. }
  assert (G : forall c, tile m (w++[c]) z <->
     (fst z - cx m w - hw m w * (1#2) * dx m w c + (snd z - cy m w - hw m w * (1#2) * dy m w c) <= hw m w * (1#2) /\
      fst z - cx m w - hw m w * (1#2) * dx m w c - (snd z - cy m w - hw m w * (1#2) * dy m w c) <= hw m w * (1#2) /\
      -(fst z - cx m w - hw m w * (1#2) * dx m w c) + (snd z - cy m w - hw m w * (1#2) * dy m w c) <= hw m w * (1#2) /\
      -(fst z - cx m w - hw m w * (1#2) * dx m w c) - (snd z - cy m w - hw m w * (1#2) * dy m w c) <= hw m w * (1#2))).
  { intros c. unfold tile. rewrite abs4_le.
    assert (HH : hw m (w ++ [c]) == hw m w * (1#2)) by (pose proof (hw_snoc m w c); lra).
    rewrite cx_snoc, cy_snoc, HH.
    split; intros (?&?&?&?); repeat split; lra. }
  unfold tile in T. rewrite abs4_le in T.
  set (a := fst z - cx m w) in *. set (b := snd z - cy m w) in *. set (h := hw m w) in *.
  destruct (Qlt_le_dec (a + b) 0) as [P|P]; destruct (Qlt_le_dec (a - b) 0) as [R|R].
  - destruct (K Bet) as (c & E1 & E2). exists c. apply G. rewrite E1, E2. inj. repeat split; lra.
  - destruct (K Gimel) as (c & E1 & E2). exists c. apply G. rewrite E1, E2. inj. repeat split; lra.
  - destruct (K Aleph) as (c & E1 & E2). exists c. apply G. rewrite E1, E2. inj. repeat split; lra.
  - destruct (K Dalet) as (c & E1 & E2). exists c. apply G. rewrite E1, E2. inj. repeat split; lra.
Qed.

(** Interiors of different children are disjoint. *)
Theorem T2_disjoint : forall m w c1 c2 z,
  inside m (w ++ [c1]) z -> inside m (w ++ [c2]) z -> c1 = c2.
Proof.
  intros m w c1 c2 z I1 I2. unfold inside in *. rewrite abs4_lt in I1, I2.
  assert (HH : forall c, hw m (w ++ [c]) == hw m w * (1#2)) by (intro c; pose proof (hw_snoc m w c); lra).
  rewrite cx_snoc, cy_snoc, HH in I1, I2. pose proof (hw_pos m w).
  set (h := hw m w) in *.
  assert (A : act (fr (run m frame0 w)) c1 = act (fr (run m frame0 w)) c2).
  { unfold dx, dy in *.
    destruct (act _ c1), (act _ c2); try reflexivity; inj; exfalso; lra. }
  rewrite <- (act_inv (fr (run m frame0 w)) c1), A. apply act_inv.
Qed.

(** The parent centre is on the boundary of each child: a vertex, not an interior point. *)
Lemma parent_not_inside : forall m w c, ~ inside m (w ++ [c]) (centre m w).
Proof.
  intros m w c I. unfold inside in I. rewrite abs4_lt in I. fold (cx m w) in I. fold (cy m w) in I.
  child m w c; lra.
Qed.
Lemma own_centre : forall m w, inside m w (centre m w).
Proof. intros. unfold inside. rewrite abs4_lt. fold (cx m w). fold (cy m w). pose proof (hw_pos m w). repeat split; lra. Qed.
Lemma prefix_inside : forall m r w z, inside m (w ++ r) z -> inside m w z.
Proof.
  intros m r. induction r as [|c r IH] using rev_ind; intros w z I; [now rewrite app_nil_r in I|].
  rewrite app_assoc in I. eapply IH, child_inside, I.
Qed.

(** Key geometric fact, both modes: if the centre of v is strictly inside the tile of w,
    then v extends w. *)
Theorem inside_iff_prefix : forall m v w,
  inside m w (centre m v) <-> exists r, v = w ++ r.
Proof.
  intros m v w. split.
  - intro I. enough (G : forall w a v, inside m (a ++ w) (centre m (a ++ v)) -> exists r, v = w ++ r)
      by (apply (G w [] v I)).
    clear. induction w as [|c w IH]; intros a v I; [now exists v|].
    destruct v as [|c' v].
    + exfalso. rewrite app_nil_r in I. apply (parent_not_inside m a c).
      apply prefix_inside with (r := w). now rewrite <- app_assoc.
    + assert (c = c').
      { apply (T2_disjoint m a c c' (centre m (a ++ c' :: v))).
        - apply prefix_inside with (r := w). now rewrite <- app_assoc.
        - apply prefix_inside with (r := v). rewrite <- app_assoc. apply own_centre. }
      subst c'. destruct (IH (a ++ [c]) v) as [r ->]; [|now exists r].
      now rewrite <- !app_assoc.
  - intros [r ->]. apply prefix_inside with (r := r). apply own_centre.
Qed.

(** * 10. Reserved doors *)

Lemma legal_prefix : forall r w p, chain p (w ++ r) -> chain p w.
Proof. induction w as [|c w IH]; intros p H; simpl in *; [auto|]. destruct H. split; auto. Qed.

(** Door exclusion, both modes and every depth: the tile of an illegal word has no legal
    centre in its interior. Door tiles are the case where all proper prefixes are legal. *)
Theorem door_exclusion : forall m w v, ~ legal w -> legal v -> ~ inside m w (centre m v).
Proof.
  intros m w v NW LV I. apply inside_iff_prefix in I. destruct I as [r ->].
  apply NW. unfold legal in *. eapply legal_prefix, LV.
Qed.

Definition door (w : word) : Prop := ~ legal w /\ exists p c, w = p ++ [c] /\ legal p.
Lemma legal_dec : forall w, {legal w} + {~ legal w}.
Proof. intros. destruct (chainb Dalet w) eqn:E; [left; now apply chainb_spec|right; intro H; apply chainb_spec in H; congruence]. Qed.
(** Every illegal word lies below exactly one door. *)
Theorem unique_door : forall x, ~ legal x -> exists! w, door w /\ exists r, x = w ++ r.
Proof.
  intros x. assert (EX : ~ legal x -> exists w, door w /\ exists r, x = w ++ r).
  { induction x as [|c x IH] using rev_ind; intros N; [destruct N; exact I|].
    destruct (legal_dec x) as [L|L].
    - exists (x ++ [c]). split; [split; eauto|exists []; now rewrite app_nil_r].
    - destruct (IH L) as (w & Dw & r & ->). exists w. split; [auto|].
      exists (r ++ [c]). now rewrite app_assoc. }
  intros N. destruct (EX N) as (w & Dw & r & E). exists w. split; [eauto|].
  intros w' [Dw' [r' E']].
  assert (P : forall a b s, door a -> door b -> b = a ++ s -> a = b).
  { intros a b s [Na _] [_ (p & c & Eb & Lp)] E1. destruct s as [|t s] using rev_ind.
    - now rewrite app_nil_r in E1.
    - exfalso. rewrite E1, app_assoc in Eb. apply app_inj_tail in Eb. destruct Eb as [<- _].
      apply Na. eapply legal_prefix, Lp. }
  rewrite E' in E. apply app_eq_app in E. destruct E as (l & [[E _]|[E _]]).
  - eapply P; eauto.
  - symmetry. eapply P; eauto.
Qed.

(** Subtree = exact scaled translate, and the set of offsets does not depend on the frame. *)
Close Scope Q_scope.
Lemma runfrom_add : forall m w x y f,
  X (runfrom m (mk x y f) w) = x * Zpos (pow2 (length w)) + X (run m f w) /\
  Y (runfrom m (mk x y f) w) = y * Zpos (pow2 (length w)) + Y (run m f w) /\
  fr (runfrom m (mk x y f) w) = fr (run m f w).
Proof.
  intros m w x y f. induction w as [|c w (A & B & C)] using rev_ind; [simpl; repeat split; lia|].
  rewrite run_snoc, len_snoc, pow2_S. unfold runfrom in *. rewrite fold_left_app. simpl fold_left.
  rewrite !step_X, !step_Y, A, B, C. repeat split; try lia.
  change (update m (fr (fold_left (step m) w (mk x y f))) c = update m (fr (run m f w)) c). now rewrite C.
Qed.
Theorem subtree_translate : forall m w j a b, (1 <= j)%nat ->
  (exists t, length t = j /\
     X (run m frame0 (w ++ t)) = X (run m frame0 w) * Zpos (pow2 j) + a /\
     Y (run m frame0 (w ++ t)) = Y (run m frame0 w) * Zpos (pow2 j) + b)
  <-> (exists t, length t = j /\ X (run m frame0 t) = a /\ Y (run m frame0 t) = b).
Proof.
  intros m w j a b Hj. rewrite (T1_image m frame0 j a b Hj), <- (T1_image m (fr (run m frame0 w)) j a b Hj).
  assert (E : forall t, run m frame0 (w ++ t) =
     runfrom m (mk (X (run m frame0 w)) (Y (run m frame0 w)) (fr (run m frame0 w))) t).
  { intros t. unfold run, runfrom. rewrite fold_left_app. now destruct (fold_left (step m) w _). }
  split; intros (t & L & A & B); exists t; (split; [exact L|]);
    rewrite E in *; destruct (runfrom_add m t (X (run m frame0 w)) (Y (run m frame0 w)) (fr (run m frame0 w))) as (P & Q & _);
    rewrite L in *; lia.
Qed.

(** * 11. Cross-mode separation (Proposition C of the NMA52 review) *)

Lemma open_norm : forall w, legal w -> w <> [] ->
  Zpos (pow2 (length w)) <= 2 * (Z.abs (X (run Open frame0 w)) + Z.abs (Y (run Open frame0 w))).
Proof.
  assert (G : forall r a b, a <> Dalet -> b <> a ->
    Zpos (pow2 (length ([a;b] ++ r))) + 2 <=
    2 * (Z.abs (X (run Open frame0 ([a;b] ++ r))) + Z.abs (Y (run Open frame0 ([a;b] ++ r))))).
  { intros r a b Ha Hb. induction r as [|c r IH] using rev_ind.
    - destruct a, b; try congruence; vm_compute; congruence.
    - rewrite app_assoc, run_snoc, step_X, step_Y, len_snoc, pow2_S.
      destruct (act (fr (run Open frame0 ([a;b] ++ r))) c); cbn [D fst snd]; lia. }
  intros [|a [|b r]] L N; [congruence| |].
  - destruct a; vm_compute; congruence.
  - destruct L as (La & Lb & _). specialize (G r a b La Lb). change (a :: b :: r) with ([a;b] ++ r). lia.
Qed.
Theorem cross_mode : forall w v, legal w -> w <> [] -> ~ same (centre Open w) (centre Fold v).
Proof.
  intros w v L N [HX HY]. pose proof (open_norm w L N) as A. pose proof (bound Fold frame0 v) as B.
  unfold centre, Qeq in *. cbn [fst snd Qnum Qden kappa] in *.
  set (x := X (run Open frame0 w)) in *. set (y := Y (run Open frame0 w)) in *.
  set (x' := X (run Fold frame0 v)) in *. set (y' := Y (run Fold frame0 v)) in *.
  set (p := Zpos (pow2 (length w))) in *. set (q := Zpos (pow2 (length v))) in *.
  assert (0 < p) by (unfold p; lia). assert (0 < q) by (unfold q; lia).
  assert (E1 : 3 * Z.abs x * q = Z.abs x' * p) by (replace (3 * Z.abs x * q) with (Z.abs (3 * x * q)) by (rewrite !Z.abs_mul; lia);
    rewrite HX, Z.abs_mul; lia).
  assert (E2 : 3 * Z.abs y * q = Z.abs y' * p) by (replace (3 * Z.abs y * q) with (Z.abs (3 * y * q)) by (rewrite !Z.abs_mul; lia);
    rewrite HY, Z.abs_mul; lia).
  nia.
Qed.
(** Legality cannot be dropped: Dalet Dalet has centre (3/4, 0) in both modes. *)
Example cross_mode_needs_legal : same (centre Open [Dalet;Dalet]) (centre Fold [Dalet;Dalet]).
Proof. split; reflexivity. Qed.
(** Depth 0 is excluded from T1_image for a reason. *)
Example gimel_dalet_gimel : same (centre Fold [Gimel;Dalet;Gimel]) (-1 # 4, -3 # 8)%Q.
Proof. split; reflexivity. Qed.
