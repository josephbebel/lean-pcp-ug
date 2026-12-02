import Games.Fortification.Concatenation
import Games.Fortification.NearUniform
import Games.Fortification.ValueStability

/-!
# Fortifiers imply robustness

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Theorem 1.6 (fortifiers imply robustness) and Theorem 1.8.

The two halves of the argument are proved in:

* `Games.Fortification.NearUniform`: the law (BSVV equation (3.1)) that a large rectangle
  induces on the constraints of `G` is `ℓ¹`-close to uniform (`l1_rectEdge_sub_unifEdge_le`);
* `Games.Fortification.ValueStability`: values move by at most the `ℓ¹` distance of the laws.

Composing them gives `value_rectLaw_le`: playing `G` against the rectangle-induced law of
constraints is worth at most `val(G) + 2ε₁ + ε₁² + 2λ₀ε₂`, where `λ₀` is the expansion of `G`.
For two `(δ, ε, ε)`-fortifiers this becomes `val(G) + 4ε + ε²`
(`value_rectLaw_le_of_fortifiers`).  That is the analytic content of Theorem 1.6; identifying
the law of constraints in `(H₁ ∘ G ∘ H₂)_{S × T}` with `rectEdge` for the two fortifier outputs
is done in `Games.Fortification.ConcatRobust`.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## Turning a nonnegative weighting into a distribution -/

/-- A nonnegative real weighting of total mass one, packaged as an `FDist`. -/
def fdistOfNonneg {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hsum : (∑ a, f a) = 1) : FDist α where
  p := fun a => Real.toNNReal (f a)
  mass_one := by
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_sum]
    simp only [Real.coe_toNNReal _ (hf _)]
    simpa using hsum

@[simp]
theorem fdistOfNonneg_apply {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hsum : (∑ a, f a) = 1) (a : α) :
    (((fdistOfNonneg f hf hsum).p a : NNReal) : ℝ) = f a :=
  Real.coe_toNNReal _ (hf a)

namespace WalkKernel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The uniform law on the edges of `Gk`, as a distribution on question pairs. -/
def unifLaw (Gk : WalkKernel X Y) [Nonempty X] : FDist (X × Y) :=
  fdistOfNonneg (fun z => Gk.unifEdge z.1 z.2)
    (fun z => Gk.unifEdge_nonneg z.1 z.2)
    (by rw [Fintype.sum_prod_type]; exact Gk.sum_sum_unifEdge)

/-- The law (BSVV equation (3.1)) induced by a large rectangle, as a distribution on question
pairs. -/
def rectLaw (Gk : WalkKernel X Y) (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y) (hpos : 0 < Gk.ipPush μS μT) :
    FDist (X × Y) :=
  fdistOfNonneg (fun z => Gk.rectEdge μS μT z.1 z.2)
    (fun z => Gk.rectEdge_nonneg μS μT hS0 hT0 hpos z.1 z.2)
    (by rw [Fintype.sum_prod_type]; exact Gk.sum_sum_rectEdge μS μT hpos)

theorem l1Dist_rectLaw_unifLaw (Gk : WalkKernel X Y) [Nonempty X] (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y) (hpos : 0 < Gk.ipPush μS μT) :
    l1Dist (Gk.rectLaw μS μT hS0 hT0 hpos) Gk.unifLaw =
      ∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.unifEdge x y| := by
  unfold l1Dist rectLaw unifLaw
  rw [Fintype.sum_prod_type]
  simp only [fdistOfNonneg_apply]

end WalkKernel

/-! ## The analytic form of BSVV Theorem 1.6 -/

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **BSVV Theorem 1.6, analytic form.**

Let `G` be a two-prover game played on the bi-regular graph `Gk` with the uniform law on edges,
and let `Gk` be a `λ₀`-expander.  Let `μ_S`, `μ_T` be probability distributions on `X` and `Y`
whose centred parts have `ℓ¹` norm at most `ε₁` and squared `ℓ²` norms at most `ε₂/|X|`,
`ε₂/|Y|` (in the application, the outputs of two `(δ, ε₁, ε₂)`-fortifiers on the sides of a
large rectangle), with positive normalizing constant.  Then playing `G` against the
rectangle-induced law of constraints (3.1) is worth at most

`val(G) + 2ε₁ + ε₁² + 2λ₀ε₂`.

This is BSVV Lemma 4.1 converted from a statistical-distance statement into a statement about
values, which is what robustness asserts. -/
theorem value_rectLaw_le (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    [Nonempty A] [Nonempty B] (accept : X → Y → A → B → Prop)
    {lam0 eps1 eps2 : ℝ} (hlam : 0 ≤ lam0) (heps2 : 0 ≤ eps2)
    (hexp : Gk.HasExpansion lam0)
    (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y)
    (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1)
    (hS1 : (∑ x, |WalkKernel.centre μS x|) ≤ eps1)
    (hT1 : (∑ y, |WalkKernel.centre μT y|) ≤ eps1)
    (hS2 : (∑ x, (WalkKernel.centre μS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hT2 : (∑ y, (WalkKernel.centre μT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ))
    (hpos : 0 < Gk.ipPush μS μT) :
    (Game.mk (Gk.rectLaw μS μT hS0 hT0 hpos) accept).value ≤
      (Game.mk Gk.unifLaw accept).value + (2 * eps1 + eps1 ^ 2 + 2 * (lam0 * eps2)) := by
  have hstab := Game.value_le_value_add_l1Dist
    (Gk.rectLaw μS μT hS0 hT0 hpos) Gk.unifLaw accept
  have hl1 := Gk.l1_rectEdge_sub_unifEdge_le hlam heps2 hexp μS μT hS0 hT0 hS hT
    hS1 hT1 hS2 hT2 hpos
  rw [Gk.l1Dist_rectLaw_unifLaw μS μT hS0 hT0 hpos] at hstab
  linarith

/-! ## What a fortifier supplies

`IsFortifier` is stated in terms of `H.fromSet S` and `unifDist`; `value_rectLaw_le` wants the
same data phrased through `WalkKernel.centre`.  The two agree because `H.fromSet S` is a
probability distribution, so its mean is `1/|X|`. -/

namespace WalkKernel

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem fromSet_nonneg (H : WalkKernel W X) (S : Finset W) (x : X) : 0 ≤ H.fromSet S x := by
  unfold fromSet push
  refine Finset.sum_nonneg fun w _ => ?_
  refine mul_nonneg ?_ (H.nonneg w x)
  by_cases h : w ∈ S <;> simp [h]

/-- The walk from a set is a probability distribution: the walk preserves total mass. -/
theorem sum_fromSet (H : WalkKernel W X) (S : Finset W) (hS : S.Nonempty) :
    (∑ x, H.fromSet S x) = 1 := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  unfold fromSet
  rw [H.sum_push]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Centring `H.fromSet S` is the same as subtracting the uniform distribution. -/
theorem centre_fromSet (H : WalkKernel W X) [Nonempty X] (S : Finset W) (hS : S.Nonempty)
    (x : X) : centre (H.fromSet S) x = H.fromSet S x - unifDist X x := by
  unfold centre unifDist
  rw [H.sum_fromSet S hS]

end WalkKernel

section Fortifiers

variable {W Z : Type*} [Fintype W] [Fintype Z] [DecidableEq W] [DecidableEq Z]

/-- The `ℓ¹` guarantee of a fortifier, in centred form. -/
theorem sum_abs_centre_fromSet_le (K : WalkKernel W X) [Nonempty X] {δ eps1 eps2 : ℝ}
    (hK : IsFortifier K δ eps1 eps2) (S : Finset W) (hSne : S.Nonempty)
    (hSd : δ * (Fintype.card W : ℝ) ≤ (S.card : ℝ)) :
    (∑ x, |WalkKernel.centre (K.fromSet S) x|) ≤ eps1 := by
  have h := (hK S hSne hSd).1
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun x _ => by rw [K.centre_fromSet S hSne x]

/-- The `ℓ²` guarantee of a fortifier, in centred form.  This clause is the one that has no
extractor analogue, and the one the proof of BSVV Claim 4.2 uses. -/
theorem sum_sq_centre_fromSet_le (K : WalkKernel W X) [Nonempty X] {δ eps1 eps2 : ℝ}
    (hK : IsFortifier K δ eps1 eps2) (S : Finset W) (hSne : S.Nonempty)
    (hSd : δ * (Fintype.card W : ℝ) ≤ (S.card : ℝ)) :
    (∑ x, (WalkKernel.centre (K.fromSet S) x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ) := by
  have h := (hK S hSne hSd).2
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun x _ => by rw [K.centre_fromSet S hSne x]

variable [Nonempty X] [Nonempty Y]

/-- The normalizing constant of the law (3.1) is positive when the two sides come from
`(δ, ε, ε)`-fortifiers with `ε < 1`. -/
theorem ipPush_fromSet_pos (Gk : WalkKernel X Y) (K₁ : WalkKernel W X) (K₂ : WalkKernel Z Y)
    {δ eps : ℝ} (heps : 0 ≤ eps) (hsmall : eps < 1)
    (hK₁ : IsFortifier K₁ δ eps eps) (hK₂ : IsFortifier K₂ δ eps eps)
    {S : Finset W} {T : Finset Z} (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSd : δ * (Fintype.card W : ℝ) ≤ (S.card : ℝ))
    (hTd : δ * (Fintype.card Z : ℝ) ≤ (T.card : ℝ)) :
    0 < Gk.ipPush (K₁.fromSet S) (K₂.fromSet T) :=
  Gk.ipPush_pos zero_le_one heps Gk.hasExpansion_one _ _
    (K₁.sum_fromSet S hSne) (K₂.sum_fromSet T hTne)
    (sum_sq_centre_fromSet_le K₁ hK₁ S hSne hSd)
    (sum_sq_centre_fromSet_le K₂ hK₂ T hTne hTd)
    (by simpa using hsmall)

/-- **BSVV Theorem 1.6, fortifier form.**

Two `(δ, ε, ε)`-fortifiers with `0 ≤ ε < 1` turn every rectangle `S × T` with nonempty sides of
density at least `δ` into a law of constraints against which `G` is worth at most
`val(G) + 4ε + ε²`.  No expansion hypothesis on `G` is needed: every bi-regular graph is a
`1`-expander (`WalkKernel.hasExpansion_one`).

This is the value statement that `EGame.IsRobust` asks for.  To obtain Theorem 1.6 as stated
for `concatGame`, the concatenated sub-game's law of constraints is identified with `rectLaw` in
`Games.Fortification.ConcatRobust` (`value_onRect_concatGame_le`). -/
theorem value_rectLaw_le_of_fortifiers (Gk : WalkKernel X Y)
    (K₁ : WalkKernel W X) (K₂ : WalkKernel Z Y) [Nonempty A] [Nonempty B]
    (accept : X → Y → A → B → Prop) {δ eps : ℝ} (heps : 0 ≤ eps) (hsmall : eps < 1)
    (hK₁ : IsFortifier K₁ δ eps eps) (hK₂ : IsFortifier K₂ δ eps eps)
    {S : Finset W} {T : Finset Z} (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSd : δ * (Fintype.card W : ℝ) ≤ (S.card : ℝ))
    (hTd : δ * (Fintype.card Z : ℝ) ≤ (T.card : ℝ)) :
    (Game.mk (Gk.rectLaw (K₁.fromSet S) (K₂.fromSet T)
        (fun x => K₁.fromSet_nonneg S x) (fun y => K₂.fromSet_nonneg T y)
        (ipPush_fromSet_pos Gk K₁ K₂ heps hsmall hK₁ hK₂ hSne hTne hSd hTd)) accept).value ≤
      (Game.mk Gk.unifLaw accept).value + (4 * eps + eps ^ 2) := by
  have h := value_rectLaw_le Gk accept zero_le_one heps Gk.hasExpansion_one
    (K₁.fromSet S) (K₂.fromSet T)
    (fun x => K₁.fromSet_nonneg S x) (fun y => K₂.fromSet_nonneg T y)
    (K₁.sum_fromSet S hSne) (K₂.sum_fromSet T hTne)
    (sum_abs_centre_fromSet_le K₁ hK₁ S hSne hSd)
    (sum_abs_centre_fromSet_le K₂ hK₂ T hTne hTd)
    (sum_sq_centre_fromSet_le K₁ hK₁ S hSne hSd)
    (sum_sq_centre_fromSet_le K₂ hK₂ T hTne hTd)
    (ipPush_fromSet_pos Gk K₁ K₂ heps hsmall hK₁ hK₂ hSne hTne hSd hTd)
  have harith : 2 * eps + eps ^ 2 + 2 * (1 * eps) = 4 * eps + eps ^ 2 := by ring
  rw [harith] at h
  exact h

end Fortifiers

end

end Games.Fortification
