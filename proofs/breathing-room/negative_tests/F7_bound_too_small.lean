/- The Breathing Hypercube, part 2: the exact statement, and a bridge to the Hypercube Multiplicity Theorem.
   Both suggested by ChatGPT, 29 December 2026 (UTC). Machine-checked version by Claude. The four files imported here are unchanged. -/
import BreathingHypercube
import HypercubeLaw

namespace Breath

/-! ## The exact statement -/
/-- a road whose digits never change -/
def steady {D} (c : Door D) : Road D := fun i k => flip i (c k)
theorem dir_steady {D} (c : Door D) (i k) : dir (steady c) i k = sg (c k) := sg_flip _ _
theorem steady_legal {D} {b : Fin D} (h : Option (Door D)) (c : Door D) (hc : ∀ x, h = some x → c b ≠ x b) : Legal h (steady c) := by
  refine ⟨fun i e => ?_, fun x hx e => hc x hx ?_⟩
  · have := congrFun e b
    simp only [steady, flip] at this
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · have n : (i+1) % 2 = 1 := by omega
      cases hb : c b <;> simp [m, n, hb] at this
    · have n : (i+1) % 2 = 0 := by omega
      cases hb : c b <;> simp [m, n, hb] at this
  · have := congrFun e b
    simpa [steady, flip] using this
theorem half_sum : ∑' i : ℕ, ((1:ℝ)/2) ^ (i+1) = 1 := by
  have := (geo (K := 1/2) (by norm_num) (by norm_num) 1 1).tsum_eq
  simp only [one_mul] at this; rw [this]; norm_num
theorem steady_arrives {D} (c : Door D) (k) : arrive (half D) (steady c) k = sg (c k) := by
  simp only [arrive, half, dir_steady, tsum_mul_right, half_sum, one_mul]

/-- no meeting is lost and none is made -/
def Exact {D} (h : Option (Door D)) (w : ℕ → Fin D → ℝ) : Prop :=
  ∀ u v : Road D, Legal h u → Legal h v → (arrive w u = arrive w v ↔ arrive (half D) u = arrive (half D) v)
/-- own size in every direction, none of them zero: no meeting is lost and none is made, for all roads, in every dimension -/
theorem own_sizes {D} {c : Fin D → ℝ} (hc : ∀ k, c k ≠ 0) (u v : Road D) :
    arrive (fun i k => c k * (1/2) ^ (i+1)) u = arrive (fun i k => c k * (1/2) ^ (i+1)) v ↔ arrive (half D) u = arrive (half D) v := by
  constructor
  · intro e; funext k; have := congrFun e k
    rw [scaled, scaled] at this; exact mul_left_cancel₀ (hc k) this
  · intro e; funext k; rw [scaled, scaled, e]
/-- THE EXACT STATEMENT. Two or more dimensions, any closed first door or none, step lengths with a finite sum in every direction.
    The meetings stay exactly the same if and only if every direction halves, with its own size, and no size is zero. -/
theorem exact_iff {D} (hD : 2 ≤ D) (h : Option (Door D)) {w : ℕ → Fin D → ℝ} (hw : ∀ k, Summable fun i => w i k) :
    Exact h w ↔ ∃ c : Fin D → ℝ, (∀ k, c k ≠ 0) ∧ ∀ i k, w i k = c k * (1/2) ^ (i+1) := by
  constructor
  · intro E
    have H := rigid_each_direction hD h hw (fun u v U V m => (E u v U V).2 m)
    refine ⟨fun k => 2 * w 0 k, fun a z => ?_, H⟩
    have wz : ∀ i, w i a = 0 := fun i => by rw [H i a, show 2 * w 0 a = 0 from z, zero_mul]
    obtain ⟨b, ab⟩ : ∃ b : Fin D, b ≠ a := by
      by_cases q : a = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [q]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun e => q e.symm⟩
    let o : Door D := match h with | none => fun _ => true | some x => fun k => !x k
    have ho : ∀ x, h = some x → o b ≠ x b := by rintro x rfl; simp [o]
    let c (s : Bool) : Door D := fun k => if k = a then s else o k
    have hc : ∀ s x, h = some x → c s b ≠ x b := by intro s x hx; simp only [c, ab, ite_false]; exact ho x hx
    have same : arrive w (steady (c true)) = arrive w (steady (c false)) := by
      funext k
      by_cases ka : k = a
      · subst ka; simp [arrive, wz]
      · simp [arrive, dir_steady, c, ka]
    have := congrFun ((E _ _ (steady_legal h _ (hc true)) (steady_legal h _ (hc false))).1 same) a
    rw [steady_arrives, steady_arrives] at this
    simp only [c, ite_true, sg] at this; norm_num at this
  · rintro ⟨c, hc, e⟩ u v _ _
    have : w = fun i k => c k * (1/2) ^ (i+1) := by funext i k; exact e i k
    rw [this]; exact own_sizes hc u v
/-- If one size is zero, two different legal roads that did not meet now do. -/
theorem zero_joins {D} (hD : 2 ≤ D) (h : Option (Door D)) {w : ℕ → Fin D → ℝ} (hw : ∀ k, Summable fun i => w i k) {a : Fin D} (z : ∀ i, w i a = 0) : ¬ Exact h w := by
  intro E
  obtain ⟨c, hc, e⟩ := (exact_iff hD h hw).1 E
  have := e 0 a; rw [z] at this
  exact mul_ne_zero (hc a) (by norm_num) this.symm

/-! ## The bridge: the whole-number definitions of the earlier files say the same as the real points here -/
theorem legal_bridge {D} (h : Option (Door D)) (w : Road D) : Cube.legal h w ↔ Legal h w :=
  ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
theorem frame_sign (i : ℕ) : ((Garden.sg (Cube.frame i) : ℤ) : ℝ) = (-1) ^ i := by
  induction i with
  | zero => simp [Cube.frame, Garden.sg]
  | succ n ih => rw [pow_succ, ← ih]; cases h : Cube.frame n <;> simp [Cube.frame, Garden.sg, h]
theorem sg_cast (b : Bool) : ((Garden.sg b : ℤ) : ℝ) = sg b := by cases b <;> simp [Garden.sg, sg]
/-- the whole-number position after n steps, brought to scale, is the first n steps of the real sum -/
theorem pos_bridge {D} (l : Road D) (k : Fin D) (n : ℕ) :
    ((Cube.pos l k n : ℤ) : ℝ) * (1/2) ^ n = ∑ i ∈ Finset.range n, half D i k * dir l i k := by
  induction n with
  | zero => simp [Cube.pos]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [Cube.pos, Int.cast_add, Int.cast_mul, sg_cast, half, dir, pow_succ, ← frame_sign]
    push_cast; ring
/-- after n steps, a road is within 1/2^n of where it arrives -/
theorem near {D} (l : Road D) (k : Fin D) (n : ℕ) : |arrive (half D) l k - ((Cube.pos l k n : ℤ) : ℝ) * (1/2) ^ n| ≤ (1/2) ^ (n+1) := by
  have S : Summable fun i => half D i k * dir l i k := summ half_summable (fun i => dir_abs l i k)
  have G : HasSum (fun i : ℕ => ((1:ℝ)/2) ^ (i + (n+1))) ((1/2) ^ n) := by
    have := geo (K := 1/2) (by norm_num) (by norm_num) 1 (n+1)
    simp only [one_mul] at this
    convert this using 1; rw [pow_succ]; ring
  rw [pos_bridge, arrive, ← S.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have := tsum_of_norm_bounded (f := fun i => half D (i+n) k * dir l (i+n) k) G (fun i => by
    rw [Real.norm_eq_abs, abs_mul, dir_abs, mul_one, half, abs_of_pos (by positivity)]
    exact le_of_eq (congrArg _ (by omega)))
  rwa [Real.norm_eq_abs] at this
/-- THE BRIDGE. "Meet" in the Hypercube Multiplicity Theorem says exactly that the two roads arrive at the same real point. -/
theorem meet_bridge {D} (p q : Road D) : Cube.meet p q ↔ arrive (half D) p = arrive (half D) q := by
  constructor
  · intro m; funext k
    by_contra ne
    have P : 0 < |arrive (half D) p k - arrive (half D) q k| := abs_pos.2 (sub_ne_zero.2 ne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < |arrive (half D) p k - arrive (half D) q k| / 4 by linarith) (show (1:ℝ)/2 < 1 by norm_num)
    have a := near p k n; have b := near q k n
    have T : (0:ℝ) < (1/2) ^ n := by positivity
    have m1 : (-2:ℝ) ≤ (Cube.pos p k n : ℤ) - (Cube.pos q k n : ℤ) := by exact_mod_cast (m k n).1
    have m2 : ((Cube.pos p k n : ℤ) : ℝ) - (Cube.pos q k n : ℤ) ≤ 2 := by exact_mod_cast (m k n).2
    have c1 := mul_le_mul_of_nonneg_right m1 T.le
    have c2 := mul_le_mul_of_nonneg_right m2 T.le
    rw [sub_mul] at c1 c2
    rw [abs_le] at a b
    have : |arrive (half D) p k - arrive (half D) q k| ≤ 4 * (1/2) ^ n := by rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    linarith
  · intro e k n
    have a := near p k n; have b := near q k n
    have T : (0:ℝ) < (1/2) ^ n := by positivity
    rw [e] at a; rw [abs_le] at a b
    have c1 : (-2:ℝ) * (1/2) ^ n ≤ (((Cube.pos p k n : ℤ) : ℝ) - (Cube.pos q k n : ℤ)) * (1/2) ^ n := by rw [sub_mul]; linarith [a.1, a.2, b.1, b.2]
    have c2 : (((Cube.pos p k n : ℤ) : ℝ) - (Cube.pos q k n : ℤ)) * (1/2) ^ n ≤ 2 * (1/2) ^ n := by rw [sub_mul]; linarith [a.1, a.2, b.1, b.2]
    exact ⟨by exact_mod_cast le_of_mul_le_mul_right c1 T, by exact_mod_cast le_of_mul_le_mul_right c2 T⟩

/-- a complete list, without repeats, of the legal roads that arrive where w does has length M -/
def Roads {D} (h : Option (Door D)) (s : ℕ → Fin D → ℝ) (w : Road D) (M : ℕ) : Prop :=
  ∃ L : List (Road D), L.Nodup ∧ (∀ p, p ∈ L ↔ Legal h p ∧ arrive s p = arrive s w) ∧ L.length = M
theorem roads_bridge {D} (h : Option (Door D)) (w : Road D) (M : ℕ) : Cube.exactly h w M ↔ Roads h (half D) w M := by
  have : ∀ p, (Cube.legal h p ∧ Cube.meet w p) ↔ (Legal h p ∧ arrive (half D) p = arrive (half D) w) := fun p => by rw [legal_bridge, meet_bridge, eq_comm]
  simp only [Cube.exactly, Roads, this]
/-- THE HYPERCUBE MULTIPLICITY THEOREM FOR REAL POINTS, breathing included: whatever own sizes the directions have, as long as none is zero,
    the possible numbers of legal roads to one point are the same as before. -/
theorem breathing_spectrum {D} (hD : 1 ≤ D) (h : Option (Door D)) {c : Fin D → ℝ} (hc : ∀ k, c k ≠ 0) (M : ℕ) :
    (∃ w : Road D, Roads h (fun i k => c k * (1/2) ^ (i+1)) w M) ↔ Cube.Law.admissible D M := by
  rw [← Cube.Law.general_spectrum hD h M]
  simp only [roads_bridge, Roads, own_sizes hc]

end Breath
