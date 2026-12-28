/- The product law for endless roads, in every number of dimensions.
   Claude, 28 December 2026. Lean 4 only, no Mathlib. The written law, with its exact conditions, is by ChatGPT and Claude.
   Definitions of `Road`, `Door`, `pos`, `meet`, `legal`, `exactly` are those of SixteenDoors.lean, which are stated for every dimension. -/
import SixteenDoors
namespace Cube
set_option linter.unusedSimpArgs false
open Garden

/-! ## the law -/
/-- r directions part first, s one step later, c later still; e and f say whether the no-repeat rule removes one combination. -/
def law (D k : Nat) : Prop := ∃ r s c e f, 1 ≤ r ∧ r + s + c ≤ D ∧ e ≤ 1 ∧ f ≤ 1 ∧ (s = 0 → f = 0) ∧ (f = 0 → r + s < D) ∧
  k = 2 ^ c * (2 ^ r - e) * (2 ^ s - f)

/-! ## all choices of spelling, in D directions -/
def cons {D} (b : Bool) (s : Fin D → Bool) : Fin (D+1) → Bool := Fin.cases b s
def tail {α} {D} (s : Fin (D+1) → α) : Fin D → α := fun i => s i.succ
theorem cons_eta {D} (s : Fin (D+1) → Bool) : cons (s 0) (tail s) = s := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
def sel : (D : Nat) → List (Fin D → Bool)
  | 0 => [fun i => i.elim0]
  | D+1 => (sel D).map (cons false) ++ (sel D).map (cons true)
theorem sel_all : ∀ {D} (s : Fin D → Bool), s ∈ sel D
  | 0, s => by simp only [sel, List.mem_singleton]; funext i; exact i.elim0
  | D+1, s => by
    rw [← cons_eta s]; have := sel_all (tail s)
    simp only [sel, List.mem_append, List.mem_map]
    cases s 0
    · exact .inl ⟨_, this, rfl⟩
    · exact .inr ⟨_, this, rfl⟩
theorem cons_inj {D b b'} {s s' : Fin D → Bool} (h : cons b s = cons b' s') : b = b' ∧ s = s' :=
  ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩
theorem sel_nodup : ∀ D, (sel D).Nodup
  | 0 => by simp [sel]
  | D+1 => by
    have ih := sel_nodup D
    have m : ∀ b, ((sel D).map (cons b)).Nodup := fun b => by
      rw [List.Nodup, List.pairwise_map]; exact ih.imp fun ne e => ne (cons_inj e).2
    refine List.nodup_append.2 ⟨m _, m _, ?_⟩
    intro x hx y hy e
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx; obtain ⟨v, _, rfl⟩ := List.mem_map.1 hy
    exact absurd (cons_inj e).1 (by decide)

/-- Is this choice lawful? x, y: may the first or second repeat still happen, after the directions already looked at? -/
def gd : {D : Nat} → (Fin D → Kind) → Bool → Bool → (Fin D → Bool) → Bool
  | 0, _, x, y, _ => !x && !y
  | _+1, K, x, y, s => imp (s 0) (K 0).d && gd (tail K) (x && (K 0).x (s 0)) (y && (K 0).y (s 0)) (tail s)
theorem forall_succ {D} {P : Fin (D+1) → Prop} : (∀ i, P i) ↔ P 0 ∧ ∀ i : Fin D, P i.succ :=
  ⟨fun h => ⟨h 0, fun _ => h _⟩, fun ⟨a, b⟩ i => Fin.cases a b i⟩
theorem gd_iff : ∀ {D} (K : Fin D → Kind) (x y : Bool) (s : Fin D → Bool), gd K x y s = true ↔
    (∀ i, s i = true → (K i).d = true) ∧ ¬ (x = true ∧ ∀ i, (K i).x (s i) = true) ∧ ¬ (y = true ∧ ∀ i, (K i).y (s i) = true)
  | 0, K, x, y, s => by
    have e : ∀ {P : Fin 0 → Prop}, (∀ i, P i) ↔ True := ⟨fun _ => trivial, fun _ i => i.elim0⟩
    simp only [gd, e]; cases x <;> cases y <;> simp
  | D+1, K, x, y, s => by
    simp only [gd, Bool.and_eq_true, gd_iff, forall_succ (D := D), tail, and_assoc]
    have im : ∀ p q, imp p q = true ↔ (p = true → q = true) := by decide
    rw [im]
def cnt {D} (K : Fin D → Kind) (x y : Bool) : Nat := ((sel D).filter (gd K x y)).length
theorem cnt_zero (K : Fin 0 → Kind) (x y) : cnt K x y = if x || y then 0 else 1 := by
  simp only [cnt, sel, List.filter, gd]; cases x <;> cases y <;> rfl
theorem cnt_succ {D} (K : Fin (D+1) → Kind) (x y) : cnt K x y =
    cnt (tail K) (x && (K 0).xF) (y && (K 0).yF) + if (K 0).d then cnt (tail K) (x && (K 0).xT) (y && (K 0).yT) else 0 := by
  simp only [cnt, sel, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have a : (gd K x y ∘ cons false) = gd (tail K) (x && (K 0).xF) (y && (K 0).yF) := by
    funext s; simp only [Function.comp, gd]; simp [cons, imp, Kind.x, Kind.y]; rfl
  have b : (gd K x y ∘ cons true) = fun s => (K 0).d && gd (tail K) (x && (K 0).xT) (y && (K 0).yT) s := by
    funext s; simp only [Function.comp, gd]; simp [cons, imp, Kind.x, Kind.y]; rfl
  rw [a, b]; cases (K 0).d <;> simp

/-! ## counting them: the product law -/
def Kind.isA (k : Kind) : Bool := k.d && (k.yF && k.yT) && !(k.xF && k.xT)
def Kind.isB (k : Kind) : Bool := k.d && (k.yF != k.yT)
def Kind.isC (k : Kind) : Bool := k.d && !k.isA && !k.isB
/-- does this direction leave the first repeat possible? and the second? -/
def Kind.ex (k : Kind) : Bool := k.xF || (k.isA && k.xT)
def Kind.fy (k : Kind) : Bool := k.yF || (k.isB && k.yT)
def num : {D : Nat} → (Kind → Bool) → (Fin D → Kind) → Nat
  | 0, _, _ => 0
  | _+1, p, K => num p (tail K) + bif p (K 0) then 1 else 0
def every : {D : Nat} → (Kind → Bool) → (Fin D → Kind) → Bool
  | 0, _, _ => true
  | _+1, p, K => p (K 0) && every p (tail K)
def bn (b : Bool) : Nat := bif b then 1 else 0

/-- one more direction: the arithmetic -/
theorem step (c a b : Nat) (E F x y : Bool) (k : Kind) (v : k.valid = true) :
    (c * (a + 1 - bn (x && k.xF && E)) * (b + 1 - bn (y && k.yF && F)) +
      if k.d = true then c * (a + 1 - bn (x && k.xT && E)) * (b + 1 - bn (y && k.yT && F)) else 0) =
    c * (bif k.isC then 2 else 1) * ((a + 1) * (bif k.isA then 2 else 1) - bn (x && (k.ex && E))) *
      ((b + 1) * (bif k.isB then 2 else 1) - bn (y && (k.fy && F))) := by
  have s1 : (a + 1) * 2 - 1 = 2 * a + 1 := by omega
  have s2 : (b + 1) * 2 - 1 = 2 * b + 1 := by omega
  revert v; obtain ⟨d, xF, xT, yF, yT⟩ := k
  cases d <;> cases xF <;> cases xT <;> cases yF <;> cases yT <;> intro v <;>
    first
    | exact absurd v (by decide)
    | (cases x <;> cases y <;> cases E <;> cases F <;>
        simp only [bn, Kind.isA, Kind.isB, Kind.isC, Kind.ex, Kind.fy, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false,
          Bool.false_or, Bool.or_true, Bool.true_or, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, bne_self_eq_false, Bool.bne_true, Bool.bne_false,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.mul_one, s1, s2, reduceIte, Bool.false_eq_true, Nat.add_zero] <;> grind)

theorem cnt_law : ∀ {D} (K : Fin D → Kind) (_ : ∀ i, (K i).valid = true) (x y : Bool), cnt K x y =
    2 ^ num Kind.isC K * (2 ^ num Kind.isA K - bn (x && every Kind.ex K)) * (2 ^ num Kind.isB K - bn (y && every Kind.fy K))
  | 0, K, _, x, y => by rw [cnt_zero]; cases x <;> cases y <;> rfl
  | D+1, K, v, x, y => by
    have ih := cnt_law (tail K) (fun i => v i.succ)
    have v0 := v 0
    rw [cnt_succ, ih, ih]
    simp only [num, every]
    have pa : ∃ a, 2 ^ num Kind.isA (tail K) = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    have pb : ∃ b, 2 ^ num Kind.isB (tail K) = b + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    obtain ⟨a, ha⟩ := pa; obtain ⟨b, hb⟩ := pb
    have P : ∀ n (t : Bool), 2 ^ (n + bif t then 1 else 0) = 2 ^ n * (bif t then 2 else 1) := by intro n t; cases t <;> simp [Nat.pow_succ]
    simp only [P, ha, hb]
    exact step _ a b _ _ x y _ v0

namespace Law
/-- Everything known about a place with at least one two-spelling direction, the earliest parting at step A. -/
structure Setup {D : Nat} (a b : Fin D → Signs) (t : Fin D → Bool) (j : Fin D → Nat) (A : Nat) : Prop where
  I : ∀ i, Info (a i) (b i) (t i) (j i)
  l : ∀ i, t i = true → A ≤ j i
  z : ∃ i, t i = true ∧ j i = A
abbrev pickS {D} (a b : Fin D → Signs) (s : Fin D → Bool) : Fin D → Signs := fun i => cs (a i) (b i) (s i)
def canon {D} (t : Fin D → Bool) (s : Fin D → Bool) : Prop := ∀ i, s i = true → t i = true
/-- the part of the rule that no choice of spelling can change -/
def before {D} (h : Option (Door D)) (a : Fin D → Signs) (A : Nat) : Prop :=
  (0 < A → ∀ e, h = some e → ¬ ∀ i, a i 0 = e i) ∧ ∀ n, n + 1 < A → ¬ ∀ i, a i (n+1) ≠ a i n

theorem lawful_iff {D} {a b : Fin D → Signs} {t j A} (S : Setup a b t j A) (h : Option (Door D)) {s} (q : canon t s) :
    lawful h (pickS a b s) ↔ before h a A ∧ ¬ (∀ i, xval h A i (pickS a b s i) = true) ∧ ¬ (∀ i, yval A (pickS a b s i) = true) := by
  have E : ∀ i k, k < A → pickS a b s i k = a i k := fun i k hk => cs_early (S.I i) (S.l i) (q i) hk
  have Y : (∀ i, yval A (pickS a b s i) = true) ↔ ∀ i, pickS a b s i (A+1) ≠ pickS a b s i A := by simp only [yval, bne_iff_ne]
  constructor
  · intro ⟨H, L⟩
    refine ⟨⟨fun hA e he c => H e he fun i => (E i 0 hA).trans (c i), fun n hn c => L n fun i => ?_⟩, ?_, fun c => L A (Y.1 c)⟩
    · rw [E i _ hn, E i n (by omega)]; exact c i
    · intro c
      cases A with
      | zero =>
        cases h with
        | none => exact S.z.elim fun i _ => absurd (c i) (by simp [xval])
        | some e => exact H e rfl fun i => by have := c i; simpa [xval] using this
      | succ m => exact L m fun i => by have := c i; simpa [xval] using this
  · intro ⟨⟨H, L⟩, X, Z⟩
    refine ⟨fun e he c => ?_, fun n c => ?_⟩
    · cases A with
      | zero => subst he; exact X fun i => by simpa [xval] using c i
      | succ m => exact H (by omega) e he fun i => (E i 0 (by omega)).symm.trans (c i)
    · rcases Nat.lt_trichotomy n A with l | rfl | l
      · by_cases l' : n + 1 < A
        · exact L n l' fun i => by rw [← E i _ l', ← E i n l]; exact c i
        · obtain rfl : A = n + 1 := by omega
          exact X fun i => by simpa [xval] using c i
      · exact Z (Y.2 c)
      · obtain ⟨i, ti, ji⟩ := S.z
        obtain ⟨u, _⟩ | ⟨_, sh⟩ := S.I i
        · rw [ti] at u; cases u
        · exact c i (cs_late sh (by omega))

theorem good_iff {D} {a b : Fin D → Signs} {t A} (h : Option (Door D)) (s : Fin D → Bool) :
    gd (fun i => kindOf h A i (a i) (b i) (t i)) true true s = true ↔
      canon t s ∧ ¬ (∀ i, xval h A i (pickS a b s i) = true) ∧ ¬ (∀ i, yval A (pickS a b s i) = true) := by
  rw [gd_iff]; simp only [canon, kind_x, kind_y, kind_d, pickS, true_and]

/-- The number of lawful roads is the number of lawful choices. -/
theorem exactly_iff {D} {a b : Fin D → Signs} {t j A} (S : Setup a b t j A) (h : Option (Door D)) (B : before h a A) :
    exactly h (mk a) (cnt (fun i => kindOf h A i (a i) (b i) (t i)) true true) := by
  let G := gd (fun i => kindOf h A i (a i) (b i) (t i)) true true
  refine ⟨((sel D).filter G).map fun s => mk (pickS a b s), ?_, ?_, by simp [cnt, G]⟩
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ (sel_nodup D))
    intro s s' m m' ne e
    have c := ((good_iff h s).1 (List.mem_filter.1 m).2).1
    have c' := ((good_iff h s').1 (List.mem_filter.1 m').2).1
    apply ne; funext i
    have r : pickS a b s i = pickS a b s' i := by rw [← dir_mk (pickS a b s) i, e, dir_mk]
    have w : t i = true → a i ≠ b i := by
      intro ti q
      obtain ⟨u, _⟩ | ⟨_, sh⟩ := S.I i
      · rw [ti] at u; cases u
      · exact sh.2.1 (by rw [q])
    have ci := c i; have ci' := c' i; revert r ci ci'; simp only [pickS]
    cases s i <;> cases s' i <;> intro r ci ci'
    · rfl
    · exact absurd r (w (ci' rfl))
    · exact absurd r.symm (w (ci rfl))
    · rfl
  · intro p
    rw [List.mem_map, legal_dir, meet_dir]
    constructor
    · rintro ⟨s, m, rfl⟩
      obtain ⟨c, x, y⟩ := (good_iff h s).1 (List.mem_filter.1 m).2
      have e : dir (mk (pickS a b s)) = pickS a b s := funext (dir_mk _)
      rw [e]; refine ⟨(lawful_iff S h c).2 ⟨B, x, y⟩, fun i => ?_⟩
      rw [dir_mk]; have ci := c i; revert ci; simp only [pickS]
      cases s i <;> intro ci
      · exact same_refl _
      · obtain ⟨u, _⟩ | ⟨_, sh⟩ := S.I i
        · rw [ci rfl] at u; cases u
        · exact shape_same sh
    · intro ⟨L, M⟩
      have ch : ∀ i, ∃ v, (v = true → t i = true) ∧ cs (a i) (b i) v = dir p i := by
        intro i; have Mi := M i; rw [dir_mk] at Mi
        by_cases e : a i = dir p i
        · exact ⟨false, (fun h => nomatch h), e⟩
        · obtain ⟨_, _, u⟩ | ⟨ti, sh⟩ := S.I i
          · exact absurd (u _ Mi).symm e
          · exact ⟨true, fun _ => ti, no_third (shape_same sh) Mi (fun q => sh.2.1 (congrFun q _)) e⟩
      obtain ⟨v, V⟩ := Classical.axiomOfChoice ch
      have e : pickS a b v = dir p := funext fun i => (V i).2
      have c : canon t v := fun i => (V i).1
      have g := (lawful_iff S h c).1 (by rw [e]; exact L)
      exact ⟨v, List.mem_filter.2 ⟨sel_all _, (good_iff h _).2 ⟨c, g.2⟩⟩, by rw [e, mk_dir]⟩

/-! ## which numbers the law allows -/
theorem num_le {D} (K : Fin D → Kind) : num Kind.isA K + num Kind.isB K + num Kind.isC K ≤ D := by
  induction D with
  | zero => simp [num]
  | succ D ih =>
    have := ih (tail K); simp only [num]
    have q : (bif (K 0).isA then 1 else 0) + (bif (K 0).isB then 1 else 0) + (bif (K 0).isC then 1 else 0) ≤ 1 := by
      obtain ⟨d, a, b, c, e⟩ := K 0; cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide
    omega
theorem fy_room {D} (K : Fin D → Kind) (F : every Kind.fy K = false) : num Kind.isA K + num Kind.isB K < D := by
  induction D with
  | zero => simp [every] at F
  | succ D ih =>
    have l := num_le (tail K)
    simp only [every, Bool.and_eq_false_iff] at F; simp only [num]
    have q : (bif (K 0).isA then 1 else 0) + (bif (K 0).isB then 1 else 0) ≤ 1 ∧ ((K 0).fy = false → (bif (K 0).isA then 1 else 0) + (bif (K 0).isB then 1 else 0) = 0) := by
      obtain ⟨d, a, b, c, e⟩ := K 0; cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide
    rcases F with F | F
    · have := q.2 F; omega
    · have := ih _ F; have := q.1; omega
theorem num_pos {D} (K : Fin D → Kind) (i : Fin D) (h : (K i).isA = true) : 1 ≤ num Kind.isA K := by
  induction D with
  | zero => exact i.elim0
  | succ D ih =>
    simp only [num]; revert h
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i
    · rw [h]; simp
    · have := ih (tail K) j h; omega
theorem count_obeys {D} (K : Fin D → Kind) (v : ∀ i, (K i).valid = true) (i : Fin D) (h : (K i).isA = true) :
    cnt K true true = 0 ∨ law D (cnt K true true) := by
  have b1 : ∀ b, bn b ≤ 1 := by decide
  by_cases z : cnt K true true = 0
  · exact .inl z
  · refine .inr ⟨_, _, _, _, _, num_pos K i h, num_le K, b1 _, b1 _, ?_, ?_, cnt_law K v true true⟩
    · intro s0; rw [cnt_law K v, s0] at z
      revert z; cases every Kind.fy K <;> simp [bn]
    · intro f0; apply fy_room; revert f0; cases every Kind.fy K <;> simp [bn]

theorem first_isA {D} {h : Option (Door D)} {i a b j} (S : shape a b j) : (kindOf h j i a b true).isA = true := by
  have f := flips_at S
  have x : (xval h j i a && xval h j i b) = false := by
    cases j with
    | zero =>
      cases h with
      | none => rfl
      | some e => have := S.2.1; simp only [xval]; revert this; cases a 0 <;> cases b 0 <;> cases e i <;> decide
    | succ m =>
      have := S.2.1; have q := S.1 m (by omega); simp only [xval, q]; revert this
      cases a (m+1) <;> cases b (m+1) <;> cases b m <;> decide
  simp only [Kind.isA, kindOf, f, x]; rfl

/-- THE PRODUCT LAW, in every dimension. Whatever the place, and whether or not one door is closed at home, the number of lawful endless roads
    reaching it is 0, or 1, or 2^c (2^r - e)(2^s - f) with the conditions in `law`. -/
theorem product_law {D} (h : Option (Door D)) (w : Road D) : ∃ k, exactly h w k ∧ (k = 0 ∨ (k = 1 ∧ 1 ≤ D) ∨ law D k) := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice fun i => info (dir w i)
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice hb
  obtain ⟨j, I⟩ := Classical.axiomOfChoice ht
  have ew := mk_dir w
  by_cases d2 : ∃ i, t i = true
  · have ⟨A, ⟨i0, ti, ji⟩, mn⟩ := least (P := fun n => ∃ i, t i = true ∧ j i = n) (d2.elim fun i q => ⟨j i, i, q, rfl⟩)
    have S : Setup (dir w) b t j A := ⟨I, fun i q => mn _ ⟨i, q, rfl⟩, i0, ti, ji⟩
    by_cases B : before h (dir w) A
    · have X := exactly_iff S h B; rw [ew] at X
      refine ⟨_, X, ?_⟩
      have := count_obeys (fun i => kindOf h A i (dir w i) (b i) (t i)) (fun i => kind_valid h (i := i) (I i) (S.l i)) i0 (by
        obtain ⟨u, _⟩ | ⟨_, sh⟩ := I i0
        · rw [ti] at u; cases u
        · simp only [ti]; rw [← ji]; exact first_isA sh)
      exact this.imp id .inr
    · refine ⟨0, ⟨[], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨L, M⟩ => (B ?_).elim⟩, rfl⟩, .inl rfl⟩
      have M := (meet_dir w p).1 M; have L := (legal_dir h p).1 L
      have E : ∀ i k, k < A → dir p i k = dir w i k := by
        intro i k hk
        obtain ⟨_, _, u⟩ | ⟨q, sh⟩ := I i
        · rw [u _ (M i)]
        · by_cases e : dir w i = dir p i
          · rw [e]
          · rw [← no_third (shape_same sh) (M i) (fun q => sh.2.1 (by rw [q])) e]; exact (sh.1 k (by have := S.l i q; omega)).symm
      exact ⟨fun hA e he c => L.1 e he fun i => (E i 0 hA).trans (c i), fun n hn c => L.2 n fun i => by rw [E i _ hn, E i n (by omega)]; exact c i⟩
  · have O : ∀ p, meet w p → p = w := by
      intro p M; have M := (meet_dir w p).1 M
      have : dir p = dir w := funext fun i => by
        obtain ⟨_, _, u⟩ | ⟨q, _⟩ := I i
        · exact u _ (M i)
        · exact absurd ⟨i, q⟩ d2
      rw [← mk_dir p, this, ew]
    by_cases L : legal h w
    · refine ⟨1, ⟨[w], by simp, fun p => ?_, rfl⟩, .inr (.inl ⟨rfl, ?_⟩)⟩
      · rw [List.mem_singleton]
        exact ⟨fun e => by rw [e]; exact ⟨L, (meet_dir w w).2 fun i => same_refl _⟩, fun ⟨_, M⟩ => O p M⟩
      · cases D with
        | zero => exact absurd (funext fun i => i.elim0) (L.2 0)
        | succ D => omega
    · exact ⟨0, ⟨[], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨l, M⟩ => (L (O p M ▸ l)).elim⟩, rfl⟩, .inl rfl⟩

/-! ## everything the law allows really happens (all doors open at home) -/
/-- Four kinds of direction: A parts at step 1, B at step 2, C at step 3, S has one spelling. p and q are the signs at steps 1 and 2. -/
inductive Co | A | B | C | S deriving DecidableEq
instance {P : Co → Prop} [∀ c, Decidable (P c)] : Decidable (∀ c, P c) :=
  decidable_of_iff (P .A ∧ P .B ∧ P .C ∧ P .S) ⟨fun ⟨a, b, c, d⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _, h _, h _⟩⟩
def solo (p q : Bool) (n : Nat) : Bool := match n with | 0 => true | 1 => p | 2 => q | n+3 => alt n
theorem solo_info (p q) : Info (solo p q) (solo p q) false 0 := by
  refine .inl ⟨rfl, rfl, fun c s => ?_⟩
  obtain f | ⟨j, _, _, R⟩ := two_spellings s
  · exact f.symm
  · have h := (R (j+3) (by omega)).1.trans (R (j+4) (by omega)).1.symm
    simp only [solo, alt] at h; exfalso
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · rw [e, show (j+1) % 2 = 1 by omega] at h; exact absurd h (by decide)
    · rw [e, show (j+1) % 2 = 0 by omega] at h; exact absurd h (by decide)
def Co.a (p q : Bool) : Co → Signs | A => up [true] | B => up [true, p] | C => up [true, p, q] | S => solo p q
def Co.b (p q : Bool) : Co → Signs | A => dn [true] | B => dn [true, p] | C => dn [true, p, q] | S => solo p q
def Co.t : Co → Bool | S => false | _ => true
def Co.j : Co → Nat | A => 1 | B => 2 | C => 3 | S => 0
theorem Co.info (p q) : ∀ c : Co, Info (c.a p q) (c.b p q) c.t c.j
  | A => Cube.two [true] | B => Cube.two [true, p] | C => Cube.two [true, p, q] | S => solo_info p q
def Co.kind (p q : Bool) : Co → Kind
  | A => ⟨true, false, true, true, true⟩ | B => ⟨true, !p, !p, !p, p⟩ | C => ⟨true, !p, !p, p != q, p != q⟩ | S => ⟨false, !p, !p, p != q, p != q⟩
theorem Co.kind_eq {D} (i : Fin D) (p q) (c : Co) : kindOf none 1 i (c.a p q) (c.b p q) c.t = c.kind p q := by
  cases c <;> cases p <;> cases q <;> rfl
theorem num_get (f : Kind → Bool) (g : Co → Kind) : ∀ l : List Co, num f (fun i => g (l.get i)) = l.countP fun c => f (g c)
  | [] => rfl
  | c :: l => by
    have := num_get f g l
    show num f (fun i => g (l.get i)) + (bif f (g c) then 1 else 0) = _
    rw [this, List.countP_cons]
    cases f (g c) <;> rfl
theorem every_get (f : Kind → Bool) (g : Co → Kind) : ∀ l : List Co, every f (fun i => g (l.get i)) = l.all fun c => f (g c)
  | [] => rfl
  | c :: l => by
    have := every_get f g l
    show (f (g c) && every f (fun i => g (l.get i))) = _
    rw [this, List.all_cons]

theorem place_count (l : List Co) (p q : Bool) (h : Co.A ∈ l) :
    exactly none (mk fun i : Fin l.length => (l.get i).a p q) (2 ^ (l.countP fun c => (c.kind p q).isC) *
      (2 ^ (l.countP fun c => (c.kind p q).isA) - bn (l.all fun c => (c.kind p q).ex)) *
      (2 ^ (l.countP fun c => (c.kind p q).isB) - bn (l.all fun c => (c.kind p q).fy))) := by
  obtain ⟨i0, hi⟩ := List.mem_iff_get.1 h
  have S : Setup (fun i => (l.get i).a p q) (fun i => (l.get i).b p q) (fun i => (l.get i).t) (fun i => (l.get i).j) 1 :=
    ⟨fun i => (l.get i).info p q, fun i => by cases l.get i <;> decide, i0, by rw [hi]; decide⟩
  have X := exactly_iff S none ⟨fun _ _ h => (nomatch h), fun n h => by omega⟩
  have V : ∀ i, kindOf (none : Option (Door l.length)) 1 i ((l.get i).a p q) ((l.get i).b p q) (l.get i).t = (l.get i).kind p q := fun i => Co.kind_eq i p q _
  simp only [V] at X
  rw [cnt_law _ (fun i => by cases l.get i <;> cases p <;> cases q <;> decide)] at X
  rw [num_get, num_get, num_get, every_get, every_get, Bool.true_and, Bool.true_and] at X
  exact X

/-- Roads to a place whose spellings all begin with + begin at the corner (1, 1, ..., 1). -/
theorem starts_at_ones {D} {a b : Fin D → Signs} {t : Fin D → Bool} {j : Fin D → Nat} (I : ∀ i, Info (a i) (b i) (t i) (j i)) (h : ∀ i, a i 0 = true ∧ b i 0 = true) :
    ∀ p : Road D, meet (mk a) p → p 0 = fun _ => true := by
  intro p M; have M := (meet_dir _ p).1 M; funext i; have Mi := M i; rw [dir_mk] at Mi
  have q : dir p i 0 = true := by
    by_cases e : a i = dir p i
    · rw [← e]; exact (h i).1
    · obtain ⟨_, _, u⟩ | ⟨_, sh⟩ := I i
      · exact absurd (u _ Mi).symm e
      · rw [← no_third (shape_same sh) Mi (fun q => sh.2.1 (by rw [q])) e]; exact (h i).2
  simpa [dir, frame] using q
theorem law_occurs' {D k} (h : law D k) : ∃ w : Road D, exactly none w k ∧ ∀ p, meet w p → p 0 = fun _ => true := by
  obtain ⟨r, s, c, e, f, r1, hD, he, hf, sf, fr, rfl⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, D = r + s + c + m := ⟨D - (r+s+c), by omega⟩
  let l := List.replicate r Co.A ++ (List.replicate s Co.B ++ (List.replicate c Co.C ++ List.replicate m Co.S))
  have len : l.length = r + s + c + m := by simp [l]; omega
  have hA : Co.A ∈ l := List.mem_append.2 (.inl (List.mem_replicate.2 ⟨by omega, rfl⟩))
  have go : ∀ {n k k'}, l.length = n → k = k' → (∃ w : Road l.length, exactly none w k ∧ ∀ p, meet w p → p 0 = fun _ => true) → ∃ w : Road n, exactly none w k' ∧ ∀ p, meet w p → p 0 = fun _ => true := by
    intro n k k' h e; subst h; subst e; exact id
  have st : ∀ p q, ∀ x : Road l.length, meet (mk fun i : Fin l.length => (l.get i).a p q) x → x 0 = fun _ => true := fun p q =>
    starts_at_ones (fun i => (l.get i).info p q) (fun i => by cases l.get i <;> exact ⟨rfl, rfl⟩)
  -- some direction other than A is present; if f = 0, some direction other than A and B
  have oB : 0 < s + c + m := by rcases Nat.eq_zero_or_pos f with h | h; have := fr h; omega; have : s ≠ 0 := fun q => by have := sf q; omega
                                omega
  have ho : ∀ g : Co → Bool, g .B = false → g .C = false → g .S = false → l.all g = false := by
    intro g h1 h2 h3; apply List.all_eq_false.2
    by_cases s0 : 0 < s
    · exact ⟨.B, by simp [l]; omega, by simp [h1]⟩
    by_cases c0 : 0 < c
    · exact ⟨.C, by simp [l]; omega, by simp [h2]⟩
    · exact ⟨.S, by simp [l]; omega, by simp [h3]⟩
  have hs : f = 0 → ∀ g : Co → Bool, g .C = false → g .S = false → l.all g = false := by
    intro f0 g h2 h3; have := fr f0; apply List.all_eq_false.2
    by_cases c0 : 0 < c
    · exact ⟨.C, by simp [l]; omega, by simp [h2]⟩
    · exact ⟨.S, by simp [l]; omega, by simp [h3]⟩
  have ht : ∀ g : Co → Bool, (∀ c, g c = true) → l.all g = true := fun g h => List.all_eq_true.2 fun c _ => h c
  have cn : ∀ g : Co → Bool, l.countP g = (if g .A then r else 0) + ((if g .B then s else 0) + ((if g .C then c else 0) + (if g .S then m else 0))) := by
    intro g; simp only [l, List.countP_append, List.countP_replicate]
  have e01 : e = 0 ∨ e = 1 := by omega
  have f01 : f = 0 ∨ f = 1 := by omega
  rcases e01 with rfl | rfl <;> rcases f01 with f0 | f1
  · -- no change of either kind outside the switching directions
    have X := place_count l true true hA
    rw [cn, cn, cn, ho _ rfl rfl rfl, hs f0 _ rfl rfl] at X
    refine go len ?_ ⟨_, X, st _ _⟩; subst f0; simp [Co.kind, Kind.isA, Kind.isB, Kind.isC, bn]
  · have X := place_count l true false hA
    rw [cn, cn, cn, ho _ rfl rfl rfl, ht _ (by decide)] at X
    refine go len ?_ ⟨_, X, st _ _⟩; subst f1; simp [Co.kind, Kind.isA, Kind.isB, Kind.isC, bn, Nat.pow_add]; ac_rfl
  · have X := place_count l false false hA
    rw [cn, cn, cn, ht _ (by decide), hs f0 _ rfl rfl] at X
    refine go len ?_ ⟨_, X, st _ _⟩; subst f0; simp [Co.kind, Kind.isA, Kind.isB, Kind.isC, bn]
  · have X := place_count l false true hA
    rw [cn, cn, cn, ht _ (by decide), ht _ (by decide)] at X
    refine go len ?_ ⟨_, X, st _ _⟩; subst f1; simp [Co.kind, Kind.isA, Kind.isB, Kind.isC, bn]

theorem law_occurs {D k} (h : law D k) : ∃ w : Road D, exactly none w k := by
  obtain ⟨w, E, _⟩ := law_occurs' h; exact ⟨w, E⟩

/-- 1 road, in every dimension from 1 up: the corner (1, 1, ..., 1). -/
theorem one_occurs' {D} (h : 1 ≤ D) : ∃ w : Road D, exactly none w 1 ∧ ∀ p, meet w p → p 0 = fun _ => true := by
  let w : Road D := mk fun _ _ => true
  refine ⟨w, ⟨[w], by simp, fun p => ?_, rfl⟩, starts_at_ones (fun _ => single_one) (fun _ => ⟨rfl, rfl⟩)⟩
  have O : meet w p → p = w := by
    intro M; have M := (meet_dir w p).1 M
    have e : dir p = fun _ _ => true := funext fun i => by
      have := M i; rw [dir_mk] at this
      obtain ⟨_, _, u⟩ | ⟨q, _⟩ := single_one
      · exact u _ this
      · cases q
    rw [← mk_dir p, e]
  rw [List.mem_singleton]
  refine ⟨fun e => ?_, fun ⟨_, M⟩ => O M⟩
  rw [e, legal_dir, meet_dir]
  refine ⟨⟨fun _ h => (nomatch h), fun n c => ?_⟩, fun i => same_refl _⟩
  have := c ⟨0, h⟩; rw [dir_mk] at this; exact this rfl
theorem one_occurs {D} (h : 1 ≤ D) : ∃ w : Road D, exactly none w 1 := by
  obtain ⟨w, E, _⟩ := one_occurs' h; exact ⟨w, E⟩
theorem zero_occurs (D) : ∃ w : Road D, exactly none w 0 :=
  ⟨centre D, [], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨L, M⟩ => (centre_is_empty p none L M).elim⟩, rfl⟩

/-- THE WHOLE ANSWER for every dimension, all doors open at home. -/
theorem complete_law (D k : Nat) : (∃ w : Road D, exactly none w k) ↔ k = 0 ∨ (k = 1 ∧ 1 ≤ D) ∨ law D k := by
  constructor
  · intro ⟨w, E⟩; obtain ⟨k', E', m⟩ := product_law none w; exact exactly_unique E E' ▸ m
  · rintro (rfl | ⟨rfl, h⟩ | h)
    · exact zero_occurs D
    · exact one_occurs h
    · exact law_occurs h

/-! ## what follows -/
/-- the numbers in the law are not larger than the count allows -/
theorem law_small {r s c e f k : Nat} (hr : 1 ≤ r) (he : e ≤ 1) (hf : f ≤ 1) (sf : s = 0 → f = 0) (hk : k = 2 ^ c * (2 ^ r - e) * (2 ^ s - f)) :
    2 ^ c ≤ k ∧ 2 ^ r ≤ k + 1 ∧ 2 ^ s ≤ k + 1 := by
  have pc := Nat.two_pow_pos c
  have pr : 2 ≤ 2 ^ r := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hr; simpa using this
  have ps : 1 ≤ 2 ^ s - f := by
    by_cases h : s = 0
    · rw [sf h, h]; decide
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ s by omega); simp at this; omega
  have pr' : 1 ≤ 2 ^ r - e := by omega
  have a : 2 ^ c * (2 ^ r - e) ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right _ ps
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ pr') a, ?_, ?_⟩
  · have := Nat.le_trans (Nat.le_mul_of_pos_left (2 ^ r - e) pc) a; omega
  · have : 2 ^ s - f ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos pc pr')
    omega
theorem pow_lt {n m : Nat} (h : 2 ^ n < 2 ^ m) : n < m := (Nat.pow_lt_pow_iff_right (by decide)).1 h

theorem not_law_5 {D} : ¬ law D 5 := by
  rintro ⟨r, s, c, e, f, r1, _, he, hf, sf, _, hk⟩
  obtain ⟨a, b, d⟩ := law_small r1 he hf sf hk
  have F : ∀ r, r < 3 → ∀ s, s < 3 → ∀ c, c < 3 → ∀ e, e < 2 → ∀ f, f < 2 → 5 ≠ 2 ^ c * (2 ^ r - e) * (2 ^ s - f) := by decide
  exact F r (pow_lt (by omega)) s (pow_lt (by omega)) c (pow_lt (by omega)) e (by omega) f (by omega) hk
theorem not_law_27 {D} : ¬ law D 27 := by
  rintro ⟨r, s, c, e, f, r1, _, he, hf, sf, _, hk⟩
  obtain ⟨a, b, d⟩ := law_small r1 he hf sf hk
  have F : ∀ r, r < 5 → ∀ s, s < 5 → ∀ c, c < 5 → ∀ e, e < 2 → ∀ f, f < 2 → 27 ≠ 2 ^ c * (2 ^ r - e) * (2 ^ s - f) := by decide +kernel
  exact F r (pow_lt (by omega)) s (pow_lt (by omega)) c (pow_lt (by omega)) e (by omega) f (by omega) hk

/-- Exactly five roads never meet, in any dimension, with or without a closed door at home. -/
theorem never_five {D} (h : Option (Door D)) (w : Road D) : ¬ exactly h w 5 := by
  intro E; obtain ⟨k, E', m⟩ := product_law h w; obtain rfl := exactly_unique E E'
  rcases m with m | ⟨m, _⟩ | m
  · cases m
  · cases m
  · exact not_law_5 m
/-- Exactly twenty-seven never meet either (open garden). -/
theorem never_twenty_seven {D} (h : Option (Door D)) (w : Road D) : ¬ exactly h w 27 := by
  intro E; obtain ⟨k, E', m⟩ := product_law h w; obtain rfl := exactly_unique E E'
  rcases m with m | ⟨m, _⟩ | m
  · cases m
  · cases m
  · exact not_law_27 m

/-- 2^n - 1 roads can meet as soon as there are n + 1 dimensions. -/
theorem mersenne {D n} (h1 : 1 ≤ n) (h : n < D) : ∃ w : Road D, exactly none w (2 ^ n - 1) :=
  law_occurs ⟨n, 0, 0, 1, 0, h1, by omega, by decide, by decide, fun _ => rfl, fun _ => by omega, by simp⟩
/-- Three roads can meet exactly when there are at least three dimensions. -/
theorem three_iff (D) : (∃ w : Road D, exactly none w 3) ↔ 3 ≤ D := by
  constructor
  · intro h; rcases (complete_law D 3).1 h with m | ⟨m, _⟩ | ⟨r, s, c, e, f, r1, hD, he, hf, sf, fr, hk⟩
    · cases m
    · cases m
    · obtain ⟨a, b, d⟩ := law_small r1 he hf sf hk
      have F : ∀ r, r < 3 → ∀ s, s < 3 → ∀ c, c < 3 → ∀ e, e < 2 → ∀ f, f < 2 → (!(decide (1 ≤ r) && 3 == 2 ^ c * (2 ^ r - e) * (2 ^ s - f)) || decide (3 ≤ r + s + c) || (f == 0 && decide (2 ≤ r + s))) = true := by decide
      have F' := F r (pow_lt (by omega)) s (pow_lt (by omega)) c (pow_lt (by omega)) e (by omega) f (by omega)
      rw [← hk] at F'; simp [r1] at F'
      rcases F' with q | ⟨q, q'⟩
      · omega
      · have := fr q; omega
  · intro h; exact mersenne (n := 2) (by decide) (by omega)
/-- Seven roads can meet exactly when there are at least four dimensions. -/
theorem seven_iff (D) : (∃ w : Road D, exactly none w 7) ↔ 4 ≤ D := by
  constructor
  · intro h; rcases (complete_law D 7).1 h with m | ⟨m, _⟩ | ⟨r, s, c, e, f, r1, hD, he, hf, sf, fr, hk⟩
    · cases m
    · cases m
    · obtain ⟨a, b, d⟩ := law_small r1 he hf sf hk
      have F : ∀ r, r < 4 → ∀ s, s < 4 → ∀ c, c < 4 → ∀ e, e < 2 → ∀ f, f < 2 → (!(decide (1 ≤ r) && 7 == 2 ^ c * (2 ^ r - e) * (2 ^ s - f)) || decide (4 ≤ r + s + c) || (f == 0 && decide (3 ≤ r + s))) = true := by decide +kernel
      have F' := F r (pow_lt (by omega)) s (pow_lt (by omega)) c (pow_lt (by omega)) e (by omega) f (by omega)
      rw [← hk] at F'; simp [r1] at F'
      rcases F' with q | ⟨q, q'⟩
      · omega
      · have := fr q; omega
  · intro h; exact mersenne (n := 3) (by decide) (by omega)

/-- the law's numbers for a given dimension, as a list a computer can print -/
def allowed (D : Nat) : List Nat := (List.range (D+1)).flatMap fun r => (List.range (D+1)).flatMap fun s => (List.range (D+1)).flatMap fun c =>
  (List.range 2).flatMap fun e => (List.range 2).filterMap fun f =>
    if 1 ≤ r ∧ r + s + c ≤ D ∧ (s = 0 → f = 0) ∧ (f = 0 → r + s < D) then some (2 ^ c * (2 ^ r - e) * (2 ^ s - f)) else none
theorem allowed_iff (D k) : k ∈ allowed D ↔ law D k := by
  simp only [allowed, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some, Option.some.injEq, law]
  constructor
  · rintro ⟨r, hr, s, hs, c, hc, e, he, f, hf, ⟨a, b, d, g⟩, q⟩
    exact ⟨r, s, c, e, f, a, b, by omega, by omega, d, g, q.symm⟩
  · rintro ⟨r, s, c, e, f, a, b, he, hf, d, g, q⟩
    exact ⟨r, by omega, s, by omega, c, by omega, e, by omega, f, by omega, ⟨a, b, d, g⟩, q.symm⟩
/-- Every road count of a given dimension, read off from the law. -/
theorem answer {D} (L : List Nat) (a : (0 :: 1 :: allowed D).all (L.contains ·) = true) (b : L.all ((0 :: 1 :: allowed D).contains ·) = true) (hD : 1 ≤ D) (k) :
    (∃ w : Road D, exactly none w k) ↔ k ∈ L := by
  rw [complete_law, ← allowed_iff]
  simp only [List.all_eq_true, List.contains_iff_mem] at a b
  constructor
  · rintro (h | ⟨h, _⟩ | h)
    · exact a k (by simp [h])
    · exact a k (by simp [h])
    · exact a k (by simp [h])
  · intro h; have := b k h; simp only [List.mem_cons] at this
    rcases this with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨h, hD⟩)
    · exact .inr (.inr h)
theorem line_answer (k) : (∃ w : Road 1, exactly none w k) ↔ k ∈ [0, 1] := answer _ (by decide +kernel) (by decide +kernel) (by decide) k
theorem square_answer (k) : (∃ w : Road 2, exactly none w k) ↔ k ∈ [0, 1, 2, 4] := answer _ (by decide +kernel) (by decide +kernel) (by decide) k
theorem cube_answer (k) : (∃ w : Road 3, exactly none w k) ↔ k ∈ [0, 1, 2, 3, 4, 5, 6, 8] := answer _ (by decide +kernel) (by decide +kernel) (by decide) k
/-- the four-dimensional list again, this time from the law, not from the big table -/
theorem four_answer (k) : (∃ w : Road 4, exactly none w k) ↔ k ∈ spectrum := answer _ (by decide +kernel) (by decide +kernel) (by decide) k
theorem five_dimensions (k) : (∃ w : Road 5, exactly none w k) ↔ k ∈ [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 16, 18, 21, 24, 28, 30, 32] :=
  answer _ (by decide +kernel) (by decide +kernel) (by decide) k

/-! ## a closed door at home changes nothing (question and argument by ChatGPT) -/
/-- the mirror image of a road in the chosen directions -/
def flip {D} (m : Fin D → Bool) (w : Road D) : Road D := fun n i => (w n i ^^ m i)
theorem flip_flip {D} (m) (w : Road D) : flip m (flip m w) = w := by
  funext n i; simp only [flip]; cases w n i <;> cases m i <;> rfl
theorem pos_flip {D} (m) (w : Road D) (i n) : pos (flip m w) i n = if m i then - pos w i n else pos w i n := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    simp only [pos, ih, flip]
    cases m i <;> cases w n i <;> cases frame n <;> simp [sg] <;> omega
theorem meet_flip {D} (m) {p q : Road D} (h : meet p q) : meet (flip m p) (flip m q) := by
  intro i n; have := h i n; rw [pos_flip, pos_flip]; cases m i <;> simp <;> omega
theorem legal_flip {D} (m) {e : Door D} {w : Road D} (L : legal (some e) w) : legal (some fun i => (e i ^^ m i)) (flip m w) := by
  have inj : ∀ {x y : Door D}, (fun i => (x i ^^ m i)) = (fun i => (y i ^^ m i)) → x = y := by
    intro x y h; funext i; have := congrFun h i; revert this; cases x i <;> cases y i <;> cases m i <;> decide
  refine ⟨fun e' he c => ?_, fun n c => L.2 n (inj c)⟩
  cases he; exact L.1 e rfl (inj c)
theorem exactly_flip {D} (m) {e : Door D} {w : Road D} {k} (E : exactly (some e) w k) : exactly (some fun i => (e i ^^ m i)) (flip m w) k := by
  obtain ⟨L, N, C, rfl⟩ := E
  refine ⟨L.map (flip m), ?_, fun p => ?_, by simp⟩
  · rw [List.Nodup, List.pairwise_map]
    exact N.imp fun ne e => ne (by have := congrArg (flip m) e; rwa [flip_flip, flip_flip] at this)
  · rw [List.mem_map]; constructor
    · rintro ⟨q, hq, rfl⟩; have := (C q).1 hq; exact ⟨legal_flip m this.1, meet_flip m this.2⟩
    · intro ⟨l, M⟩
      refine ⟨flip m p, (C _).2 ⟨?_, ?_⟩, flip_flip m p⟩
      · have := legal_flip m l
        have e2 : (fun i => ((e i ^^ m i) ^^ m i)) = e := by funext i; cases e i <;> cases m i <;> rfl
        rw [e2] at this; exact this
      · have := meet_flip m M; rw [flip_flip] at this; exact this

/-- If every road to a place starts at one corner, closing another corner at home changes nothing there. -/
theorem close_other {D} {w : Road D} {k} (E : exactly none w k) {c e : Door D} (s : ∀ p, meet w p → p 0 = c) (ne : c ≠ e) : exactly (some e) w k := by
  obtain ⟨L, N, C, h⟩ := E
  refine ⟨L, N, fun p => ?_, h⟩
  rw [C]; constructor
  · intro ⟨l, M⟩; exact ⟨⟨fun e' he c' => by cases he; exact ne ((s p M).symm.trans c'), l.2⟩, M⟩
  · intro ⟨l, M⟩; exact ⟨⟨fun _ h => (nomatch h), l.2⟩, M⟩
theorem close_any {D k} (hD : 1 ≤ D) {w : Road D} (E : exactly none w k) (s : ∀ p, meet w p → p 0 = fun _ => true) (e : Door D) :
    ∃ w : Road D, exactly (some e) w k := by
  by_cases h : (fun _ => true) = e
  · -- the closed door is that very corner: use the mirror image in the first direction
    subst h
    let m : Fin D → Bool := fun i => decide (i = ⟨0, hD⟩)
    have E' := close_other E s (e := fun i => (true ^^ m i)) (fun c => by have := congrFun c ⟨0, hD⟩; simp [m] at this)
    have := exactly_flip m E'
    have e2 : (fun i => ((true ^^ m i) ^^ m i)) = fun _ : Fin D => true := by funext i; cases m i <;> rfl
    rw [e2] at this; exact ⟨_, this⟩
  · exact ⟨w, close_other E s h⟩

/-- THE WHOLE ANSWER for every dimension and every choice of closed door: the list of possible numbers is always the same. -/
theorem complete_law_any_door {D} (hD : 1 ≤ D) (h : Option (Door D)) (k : Nat) :
    (∃ w : Road D, exactly h w k) ↔ k = 0 ∨ k = 1 ∨ law D k := by
  constructor
  · intro ⟨w, E⟩; obtain ⟨k', E', m⟩ := product_law h w; have := exactly_unique E E' ▸ m; exact this.imp id fun q => q.imp And.left id
  · intro q
    cases h with
    | none => exact (complete_law D k).2 (q.imp id fun q => q.imp (fun x => ⟨x, hD⟩) id)
    | some e =>
      rcases q with rfl | rfl | q
      · exact ⟨centre D, [], List.nodup_nil, fun p => ⟨(fun m => nomatch m), fun ⟨L, M⟩ => (centre_is_empty p _ L M).elim⟩, rfl⟩
      · obtain ⟨w, E, s⟩ := one_occurs' hD; exact close_any hD E s e
      · obtain ⟨w, E, s⟩ := law_occurs' q; exact close_any hD E s e

/-! ## ChatGPT's tidy form: The Hypercube Multiplicity Theorem -/
/-- ChatGPT's four rows, with the exact dimension each one needs. -/
def admissible (D M : Nat) : Prop := M = 0 ∨ M = 1 ∨
  (∃ p, 1 ≤ p ∧ M = 2 ^ p ∧ max 2 p ≤ D) ∨
  (∃ p r, 2 ≤ r ∧ M = 2 ^ p * (2 ^ r - 1) ∧ r + max p 1 ≤ D) ∨
  (∃ p r s, 2 ≤ r ∧ r ≤ s ∧ M = 2 ^ p * (2 ^ r - 1) * (2 ^ s - 1) ∧ p + r + s ≤ D)
theorem law_admissible {D M} (h : law D M) : admissible D M := by
  obtain ⟨r, s, c, e, f, r1, hD, he, hf, sf, fr, rfl⟩ := h
  have e01 : e = 0 ∨ e = 1 := by omega
  have f01 : f = 0 ∨ f = 1 := by omega
  rcases e01 with rfl | rfl <;> rcases f01 with rfl | rfl
  · exact .inr (.inr (.inl ⟨c + r + s, by omega, by simp [Nat.pow_add], by have := fr rfl; omega⟩))
  · have s0 : s ≠ 0 := fun q => by have := sf q; omega
    by_cases s1 : s = 1
    · subst s1; exact .inr (.inr (.inl ⟨c + r, by omega, by simp [Nat.pow_add], by omega⟩))
    · exact .inr (.inr (.inr (.inl ⟨c + r, s, by omega, by simp [Nat.pow_add], by omega⟩)))
  · have := fr rfl
    by_cases r2 : r = 1
    · subst r2
      by_cases z : c + s = 0
      · obtain ⟨rfl, rfl⟩ : c = 0 ∧ s = 0 := by omega
        exact .inr (.inl (by decide))
      · exact .inr (.inr (.inl ⟨c + s, by omega, by simp [Nat.pow_add], by omega⟩))
    · exact .inr (.inr (.inr (.inl ⟨c + s, r, by omega, by simp [Nat.pow_add]; ac_rfl, by omega⟩)))
  · have s0 : s ≠ 0 := fun q => by have := sf q; omega
    by_cases r2 : r = 1 <;> by_cases s1 : s = 1
    · subst r2; subst s1
      by_cases z : c = 0
      · subst z; exact .inr (.inl (by decide))
      · exact .inr (.inr (.inl ⟨c, by omega, by simp, by omega⟩))
    · subst r2; exact .inr (.inr (.inr (.inl ⟨c, s, by omega, by simp, by omega⟩)))
    · subst s1; exact .inr (.inr (.inr (.inl ⟨c, r, by omega, by simp, by omega⟩)))
    · by_cases o : r ≤ s
      · exact .inr (.inr (.inr (.inr ⟨c, r, s, by omega, o, rfl, by omega⟩)))
      · exact .inr (.inr (.inr (.inr ⟨c, s, r, by omega, by omega, by ac_rfl, by omega⟩)))
theorem admissible_law {D M} (h : admissible D M) : M = 0 ∨ M = 1 ∨ law D M := by
  rcases h with h | h | ⟨p, p1, rfl, h⟩ | ⟨p, r, r2, rfl, h⟩ | ⟨p, r, s, r2, o, rfl, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨1, 0, p - 1, 0, 0, by omega, by omega, by omega, by omega, fun _ => rfl, fun _ => by omega, ?_⟩)
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp [Nat.pow_succ]
  · exact .inr (.inr ⟨r, 0, p, 1, 0, by omega, by omega, by omega, by omega, fun _ => rfl, fun _ => by omega, by simp⟩)
  · exact .inr (.inr ⟨r, s, p, 1, 1, by omega, by omega, by omega, by omega, fun q => by omega, fun q => by omega, rfl⟩)

/-- THE HYPERCUBE MULTIPLICITY THEOREM, as ChatGPT stated it: in every dimension, and whichever door (or none) is closed at home,
    M roads can meet exactly when M is admissible. -/
theorem general_spectrum {D} (hD : 1 ≤ D) (h : Option (Door D)) (M : Nat) : (∃ w : Road D, exactly h w M) ↔ admissible D M := by
  rw [complete_law_any_door hD]
  exact ⟨fun q => q.elim .inl fun q => q.elim (fun x => .inr (.inl x)) law_admissible, admissible_law⟩
/-- and every place has some number of roads, never an endless crowd -/
theorem every_place_counts {D} (h : Option (Door D)) (w : Road D) : ∃ M, exactly h w M := by
  obtain ⟨k, E, _⟩ := product_law h w; exact ⟨k, E⟩
theorem general_bound {D} (hD : 1 ≤ D) (h : Option (Door D)) (w : Road D) (M) (E : exactly h w M) : admissible D M := (general_spectrum hD h M).1 ⟨w, E⟩
theorem general_realize {D} (hD : 1 ≤ D) (h : Option (Door D)) (M) (a : admissible D M) : ∃ w : Road D, exactly h w M := (general_spectrum hD h M).2 a
end Law
end Cube
