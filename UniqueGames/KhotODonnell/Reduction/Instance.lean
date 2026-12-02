import Probability.Average.Lemmas
import UniqueGames.KhotODonnell.Reduction.Outer
import UniqueGames.KhotODonnell.Reduction.Pushforward

/-!
# The reduction: from a Unique Games instance to a Max-Cut-Gain instance

Khot–O'Donnell §5.5 runs the Max-Cut reduction of Khot–Kindler–Mossel–O'Donnell (KKMO) with the
negative probability operator `A_ε` in place of the noise operator.  Given a left-regular outer
unique game `G`, the Max-Cut instance has a copy of the cube `{±1}^R` at every right vertex, and
its edge distribution is:

* pick a left vertex `u` uniformly;
* pick two of its `D` edges, `k` and `k'`, independently and uniformly;
* pick `(x, y)` from the `A_ε` pair distribution `koKernel`;
* join `(v_k, π_k · x)` to `(v_{k'}, π_{k'} · y)`.

Because `koKernel` is a probability distribution (`UniqueGames.KhotODonnell.Analytic.Kernel`),
this is a Max-Cut-Gain instance, and `koOperator` packages it as a `NegProbOp`.

Completeness, soundness and decoding are all proved for the **cloud** functions `koCloud`;
`koOperator_gain_eq_cloud` expresses the gain of a cut through them, so no later proof works with
the matrix itself.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {R D : ℕ}

/-- `Probability.avg` as a sum divided by the cardinality. -/
lemma avg_eq_sum_div {α : Type*} [Fintype α] (f : α → ℝ) :
    Probability.avg f = (∑ x : α, f x) / (Fintype.card α : ℝ) := rfl

/-- The graph vertices: a copy of the cube at every right vertex of the outer game. -/
abbrev KOVertex (G : LongCodeOuter R D) := G.V × Ω (Fin R)

/-- The sample space of the edge distribution. -/
abbrev KOSample (G : LongCodeOuter R D) :=
  G.U × (Fin D × Fin D) × (Ω (Fin R) × Ω (Fin R))

variable (eps : ℝ) (G : LongCodeOuter R D)

/-- The weight of one sample: uniform over left vertices and edge pairs, `koKernel` on the cube. -/
def koSampleWeight (s : KOSample G) : ℝ :=
  koKernel eps s.2.2.1 s.2.2.2
    / ((Fintype.card G.U : ℝ) * (Fintype.card (Fin D × Fin D) : ℝ))

/-- The pair of graph vertices a sample touches. -/
def koSampleEnds (s : KOSample G) : KOVertex G × KOVertex G :=
  ((G.edgeVertex s.1 s.2.1.1, permCube (G.edgePerm s.1 s.2.1.1) s.2.2.1),
   (G.edgeVertex s.1 s.2.1.2, permCube (G.edgePerm s.1 s.2.1.2) s.2.2.2))

/-! ## Unfolding sums over the sample space -/

lemma sum_KOSample (F : KOSample G → ℝ) :
    ∑ s : KOSample G, F s
      = ∑ u : G.U, ∑ kk : Fin D × Fin D, ∑ x : Ω (Fin R), ∑ y : Ω (Fin R),
          F (u, kk, (x, y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun kk _ => ?_
  rw [Fintype.sum_prod_type]

lemma cardU_ne_zero [Nonempty G.U] : (Fintype.card G.U : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card G.U ≠ 0)

lemma cardKK_ne_zero {D : ℕ} [NeZero D] : (Fintype.card (Fin D × Fin D) : ℝ) ≠ 0 := by
  have hD : D ≠ 0 := NeZero.ne D
  have h : Fintype.card (Fin D × Fin D) ≠ 0 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_ne_zero hD hD
  exact_mod_cast h

variable [Nonempty G.U] [NeZero D]

instance : Nonempty (Fin D) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩⟩

/-- **Sums against the sample weight are nested averages**: over left vertices `u`, over edge
pairs, and then the `koKernel`-weighted sum over cube pairs.  Later proofs use this instead of the
normalizing constants. -/
lemma sum_koSampleWeight_mul (Φ : KOSample G → ℝ) :
    ∑ s : KOSample G, koSampleWeight eps G s * Φ s
      = Probability.avg (fun u : G.U => Probability.avg (fun kk : Fin D × Fin D =>
          ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * Φ (u, kk, (x, y)))) := by
  classical
  have hU := cardU_ne_zero G
  have hK := cardKK_ne_zero (D := D)
  rw [sum_KOSample]
  simp only [avg_eq_sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun kk _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold koSampleWeight
  field_simp

/-- The sample weights form a probability distribution. -/
lemma sum_koSampleWeight : ∑ s : KOSample G, koSampleWeight eps G s = 1 := by
  have h := sum_koSampleWeight_mul eps G (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hkk : (fun _ : Fin D × Fin D => ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y)
      = fun _ => (1 : ℝ) := funext fun _ => sum_sum_koKernel eps
  simp only [hkk, Probability.avg_const]

lemma koSampleWeight_nonneg (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) (s : KOSample G) :
    0 ≤ koSampleWeight eps G s := by
  refine div_nonneg (koKernel_nonneg heps0 heps1 _ _) ?_
  positivity

/-! ## The instance -/

variable [DecidableEq G.V]

/-- Swapping the two endpoints of a sample: exchange the two edges and the two cube points. -/
def koSwap : KOSample G ≃ KOSample G where
  toFun s := (s.1, (s.2.1.2, s.2.1.1), (s.2.2.2, s.2.2.1))
  invFun s := (s.1, (s.2.1.2, s.2.1.1), (s.2.2.2, s.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The **Max-Cut-Gain instance** produced by the reduction. -/
def koOperator (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) : NegProbOp (KOVertex G) where
  A a b := -pushforward (koSampleWeight eps G) (koSampleEnds G) a b
  nonpos a b := by
    have := pushforward_nonneg (μ := koSampleWeight eps G) (e := koSampleEnds G)
      (koSampleWeight_nonneg eps G heps0 heps1) a b
    linarith
  symm a b := by
    rw [pushforward_comm (μ := koSampleWeight eps G) (e := koSampleEnds G)
      (koSwap G) (fun s => by simp [koSampleWeight, koSwap, koKernel_comm]) (fun _ => rfl) a b]
  total_abs := by
    have habs : ∀ a b : KOVertex G,
        |(-pushforward (koSampleWeight eps G) (koSampleEnds G) a b)|
          = pushforward (koSampleWeight eps G) (koSampleEnds G) a b := by
      intro a b
      rw [abs_neg, abs_of_nonneg
        (pushforward_nonneg (koSampleWeight_nonneg eps G heps0 heps1) a b)]
    calc ∑ a : KOVertex G, ∑ b : KOVertex G,
            |(-pushforward (koSampleWeight eps G) (koSampleEnds G) a b)|
        = ∑ a : KOVertex G, ∑ b : KOVertex G,
            pushforward (koSampleWeight eps G) (koSampleEnds G) a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => habs a b
      _ = ∑ s : KOSample G, koSampleWeight eps G s := sum_sum_pushforward
      _ = 1 := sum_koSampleWeight eps G

/-! ## Clouds -/

omit [Nonempty G.U] [NeZero D] [DecidableEq G.V] in
/-- The `±1` reading of a cut at a right vertex. -/
def cutFun (s : KOVertex G → Bool) (v : G.V) : Ω (Fin R) → ℝ := fun z => sgn (s (v, z))

/-- The **cloud** at a left vertex `u`: the average over `u`'s edges of the cut's restriction to
the neighbouring cube, read through the edge permutation. -/
def koCloud (s : KOVertex G → Bool) (u : G.U) : Ω (Fin R) → ℝ :=
  fun x => Probability.avg (fun k : Fin D =>
    koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x)

omit [Nonempty G.U] [NeZero D] [DecidableEq G.V] in
lemma cutFun_abs_le (s : KOVertex G → Bool) (v : G.V) (z : Ω (Fin R)) :
    |cutFun G s v z| ≤ 1 := by
  unfold cutFun
  cases s (v, z) <;> norm_num

omit [Nonempty G.U] [DecidableEq G.V] in
lemma koCloud_abs_le (s : KOVertex G → Bool) (u : G.U) (x : Ω (Fin R)) :
    |koCloud G s u x| ≤ 1 := by
  have hb : ∀ k : Fin D,
      |koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x| ≤ 1 :=
    fun k => cutFun_abs_le G s _ _
  rw [abs_le]
  constructor
  · have h := Probability.avg_le_avg (f := fun _ : Fin D => (-1 : ℝ))
      (g := fun k => koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x)
      (fun k => (abs_le.mp (hb k)).1)
    rwa [Probability.avg_const] at h
  · have h := Probability.avg_le_avg
      (f := fun k => koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x)
      (g := fun _ : Fin D => (1 : ℝ))
      (fun k => (abs_le.mp (hb k)).2)
    rwa [Probability.avg_const] at h

/-! ## The gain is the average cloud gain -/

/-- Averaging commutes with finite sums. -/
lemma avg_sum' {α β : Type*} [Fintype α] [Fintype β] (F : β → α → ℝ) :
    Probability.avg (fun a => ∑ b : β, F b a) = ∑ b : β, Probability.avg (fun a => F b a) := by
  simp only [avg_eq_sum_div, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- A product over a product type splits into a product of averages. -/
lemma avg_prod_mul {β γ : Type*} [Fintype β] [Fintype γ] (c : ℝ) (f : β → ℝ) (g : γ → ℝ) :
    Probability.avg (fun p : β × γ => c * f p.1 * g p.2) = c * Probability.avg f * Probability.avg g := by
  simp only [avg_eq_sum_div]
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  have hstep : ∀ k : β, (∑ k' : γ, c * f (k, k').1 * g (k, k').2)
      = (c * f k) * ∑ k' : γ, g k' := by
    intro k
    show (∑ k' : γ, c * f k * g k') = (c * f k) * ∑ k' : γ, g k'
    exact (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hstep k,
    ← Finset.sum_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- **The gain of a cut is the average over left vertices of the cloud's `A_ε`-gain.**

This is the identity the whole reduction turns on: it converts a statement about a graph cut into
a statement about `⟨g_u, A_ε g_u⟩` for the family of cloud functions `g_u`, where the Long Code
test of Khot–O'Donnell Theorem 2 (`exists_isLongCodeTest_koGain`) applies. -/
theorem koOperator_gain_eq_cloud (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2)
    (s : KOVertex G → Bool) :
    (koOperator eps G heps0 heps1).gain s
      = Probability.avg (fun u : G.U => koGain eps (koCloud G s u)) := by
  classical
  set F : KOVertex G → ℝ := fun p => sgn (s p) with hF
  -- the matrix side collapses to a sum over samples
  have hgain : (koOperator eps G heps0 heps1).gain s
      = -∑ t : KOSample G, koSampleWeight eps G t
          * F (koSampleEnds G t).1 * F (koSampleEnds G t).2 := by
    rw [← sum_sum_pushforward_mul (μ := koSampleWeight eps G) (e := koSampleEnds G) F]
    show ∑ a : KOVertex G, ∑ b : KOVertex G,
        (-pushforward (koSampleWeight eps G) (koSampleEnds G) a b) * F a * F b = _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hgain]
  rw [Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) =>
    mul_assoc (koSampleWeight eps G t) (F (koSampleEnds G t).1) (F (koSampleEnds G t).2)]
  rw [sum_koSampleWeight_mul]
  -- identify the sample-side summand with the pulled-back cut functions
  have hΦ : ∀ (u : G.U) (kk : Fin D × Fin D) (x y : Ω (Fin R)),
      koKernel eps x y * (F (koSampleEnds G (u, kk, (x, y))).1
          * F (koSampleEnds G (u, kk, (x, y))).2)
        = koKernel eps x y
            * koPullback (G.edgePerm u kk.1) (cutFun G s (G.edgeVertex u kk.1)) x
            * koPullback (G.edgePerm u kk.2) (cutFun G s (G.edgeVertex u kk.2)) y := by
    intro u kk x y
    simp only [hF, koSampleEnds, koPullback, cutFun]
    ring
  -- for each `u`, average over the pair of edges and use bilinearity
  have hu : ∀ u : G.U,
      Probability.avg (fun kk : Fin D × Fin D =>
          ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y
            * (F (koSampleEnds G (u, kk, (x, y))).1 * F (koSampleEnds G (u, kk, (x, y))).2))
        = -koGain eps (koCloud G s u) := by
    intro u
    have hstep : ∀ kk : Fin D × Fin D,
        (∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y
            * (F (koSampleEnds G (u, kk, (x, y))).1 * F (koSampleEnds G (u, kk, (x, y))).2))
          = ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y
              * koPullback (G.edgePerm u kk.1) (cutFun G s (G.edgeVertex u kk.1)) x
              * koPullback (G.edgePerm u kk.2) (cutFun G s (G.edgeVertex u kk.2)) y :=
      fun kk => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hΦ u kk x y
    simp only [hstep]
    rw [avg_sum']
    have hinner : ∀ x : Ω (Fin R),
        Probability.avg (fun kk : Fin D × Fin D => ∑ y : Ω (Fin R), koKernel eps x y
            * koPullback (G.edgePerm u kk.1) (cutFun G s (G.edgeVertex u kk.1)) x
            * koPullback (G.edgePerm u kk.2) (cutFun G s (G.edgeVertex u kk.2)) y)
          = ∑ y : Ω (Fin R), koKernel eps x y * koCloud G s u x * koCloud G s u y := by
      intro x
      rw [avg_sum']
      refine Finset.sum_congr rfl fun y _ => ?_
      exact avg_prod_mul (koKernel eps x y)
        (fun k => koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x)
        (fun k => koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) y)
    simp only [hinner]
    rw [sum_sum_koKernel_mul]
    rfl
  simp only [hu]
  have hneg : Probability.avg (fun u : G.U => -koGain eps (koCloud G s u))
      = -Probability.avg (fun u : G.U => koGain eps (koCloud G s u)) := by
    simpa using Probability.avg_mul_left (-1 : ℝ) (fun u : G.U => koGain eps (koCloud G s u))
  rw [hneg]
  ring

end

end UniqueGames.KhotODonnell
