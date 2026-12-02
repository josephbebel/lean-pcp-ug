import Gaussian.Entropy.Functional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy as relative entropy

The relative entropy (Kullback–Leibler functional) `∫ f log (f/g) dμ`, and the reduction of
convexity of the entropy functional under averaging (`EntropyFunctionalConvexAverageGeneric`)
to statements about relative entropy:

1. on a probability space, the entropy of `f > 0` equals its relative entropy to the constant
   function `∫ f dμ` (`entropyFunctionalGeneric_eq_relativeEntropy_of_pos_integrable`);
2. the convex-average property then follows from integrability of the relevant sections and
   marginals together with joint convexity of relative entropy under averaging
   (`entropyFunctionalConvexAverageGeneric_of_integrability_and_relativeEntropy`).
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- The relative entropy (Kullback–Leibler functional) `∫ f log (f/g) dμ`. -/
def relativeEntropyGeneric
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x / g x) ∂μ

/-- The constant function with value `∫ f dμ`. -/
def entropyReferenceGeneric
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : α → ℝ :=
  fun _ => ∫ x, f x ∂μ

lemma integral_pos_of_forall_pos_prob
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hpos : ∀ x, 0 < f x) (hfi : Integrable f μ) :
    0 < ∫ x, f x ∂μ := by
  have hsupp : Function.support f = Set.univ := by
    ext x
    simp [Function.mem_support, (hpos x).ne']
  have h_nonneg : ∀ x, 0 ≤ f x := fun x => le_of_lt (hpos x)
  have hμuniv : (0 : ENNReal) < μ Set.univ := by
    simp
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg h_nonneg hfi]
  simp [hsupp] at hμuniv ⊢

/-- On a probability space, the entropy of a positive `f` with `f` and `f log f` integrable
equals its relative entropy to the constant function `∫ f dμ`. -/
theorem entropyFunctionalGeneric_eq_relativeEntropy_of_pos_integrable
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ}
    (hpos : ∀ x, 0 < f x) (hfi : Integrable f μ)
    (hflog : Integrable (fun x => f x * Real.log (f x)) μ) :
    entropyFunctionalGeneric μ f =
      relativeEntropyGeneric μ f (entropyReferenceGeneric μ f) := by
  let m : ℝ := ∫ x, f x ∂μ
  have hm_pos : 0 < m := integral_pos_of_forall_pos_prob hpos hfi
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hconst_int : Integrable (fun x => f x * Real.log m) μ := by
    simpa [m, mul_comm, mul_left_comm, mul_assoc] using hfi.const_mul (Real.log m)
  calc
    entropyFunctionalGeneric μ f
        = ∫ x, f x * Real.log (f x) ∂μ - ∫ x, f x * Real.log m ∂μ := by
            rw [entropyFunctionalGeneric]
            congr 1
            simpa [m, mul_comm, mul_left_comm, mul_assoc] using
              (MeasureTheory.integral_const_mul (μ := μ) (r := Real.log m) (f := f)).symm
    _ = ∫ x, (f x * Real.log (f x) - f x * Real.log m) ∂μ := by
          rw [← MeasureTheory.integral_sub hflog hconst_int]
    _ = ∫ x, f x * Real.log (f x / m) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with x
          rw [Real.log_div (hpos x).ne' hm_ne]
          ring
    _ = relativeEntropyGeneric μ f (entropyReferenceGeneric μ f) := by
          simp [relativeEntropyGeneric, entropyReferenceGeneric, m]

/-- Joint convexity of relative entropy under averaging over a second probability space: for
all positive measurable `F G : β → α → ℝ` whose sections and averages are integrable,
`KL_μ(∫ F(y, ·) dν(y) ‖ ∫ G(y, ·) dν(y)) ≤ ∫ KL_μ(F(y, ·) ‖ G(y, ·)) dν(y)`. Integrability of
the integrands `f log (f/g)` is not assumed, so the claim fails in general: when the integrand
of some `KL_μ(F(y, ·) ‖ G(y, ·))` is not integrable, the Bochner integral counts that term as
`0`. This is a universal claim used as a hypothesis. -/
def RelativeEntropyJointConvexAverageIntegrableGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Prop :=
  ∀ (F G : β → α → ℝ),
    (∀ y x, 0 < F y x) →
    (∀ y x, 0 < G y x) →
    Measurable (Function.uncurry F) →
    Measurable (Function.uncurry G) →
    (∀ y, Integrable (F y) μ) →
    (∀ y, Integrable (G y) μ) →
    (∀ x, Integrable (fun y => F y x) ν) →
    (∀ x, Integrable (fun y => G y x) ν) →
    Integrable (fun x => ∫ y, F y x ∂ν) μ →
    Integrable (fun x => ∫ y, G y x ∂ν) μ →
    relativeEntropyGeneric μ (fun x => ∫ y, F y x ∂ν) (fun x => ∫ y, G y x ∂ν) ≤
      ∫ y, relativeEntropyGeneric μ (F y) (G y) ∂ν

/-- The proposition that every positive measurable `F` on `α × β` satisfies the integrability
conditions of the relative-entropy reduction: `F` is integrable on the product, its sections and
right marginal `m` are integrable, and `m log m` and the left sections of `F log F` are
integrable. This is a strong universal claim, used as a hypothesis; it fails as soon as some
positive measurable `F` is not integrable, for instance for standard Gaussian `μ, ν`. -/
def EntropyFunctionalConvexAverageIntegrabilityGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    Integrable F (μ.prod ν) ∧
    (∀ y, Integrable (fun x => F (x, y)) μ) ∧
    (∀ x, Integrable (fun y => F (x, y)) ν) ∧
    Integrable (productMarginalRightGeneric ν F) μ ∧
    Integrable
      (fun x => productMarginalRightGeneric ν F x * Real.log (productMarginalRightGeneric ν F x)) μ ∧
    (∀ y, Integrable (fun x => F (x, y) * Real.log (F (x, y))) μ)

/-- The relative-entropy reduction for one positive measurable `F`: under the section and
marginal integrability hypotheses, joint convexity of relative entropy gives
`Ent_μ(x ↦ ∫ F(x, y) dν(y)) ≤ ∫ Ent_μ(F(·, y)) dν(y)`. -/
theorem entropyFunctionalConvexAverageIntegrable_of_relativeEntropy
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : RelativeEntropyJointConvexAverageIntegrableGeneric μ ν)
    {F : α × β → ℝ}
    (hFpos : ∀ p, 0 < F p) (hFmeas : Measurable F)
    (hF_prod : Integrable F (μ.prod ν))
    (hsec_left : ∀ y, Integrable (fun x => F (x, y)) μ)
    (hsec_right : ∀ x, Integrable (fun y => F (x, y)) ν)
    (havg_int : Integrable (productMarginalRightGeneric ν F) μ)
    (havg_log_int :
      Integrable
        (fun x => productMarginalRightGeneric ν F x * Real.log (productMarginalRightGeneric ν F x)) μ)
    (hsec_left_log : ∀ y, Integrable (fun x => F (x, y) * Real.log (F (x, y))) μ) :
    entropyFunctionalGeneric μ (productMarginalRightGeneric ν F) ≤
      ∫ y, entropyFunctionalGeneric μ (fun x => F (x, y)) ∂ν := by
  let FY : β → α → ℝ := fun y x => F (x, y)
  let GY : β → α → ℝ := fun y _ => ∫ z, FY y z ∂μ
  have hFY_pos : ∀ y x, 0 < FY y x := by
    intro y x
    exact hFpos (x, y)
  have hFY_uncurry : Measurable (Function.uncurry FY) := by
    change Measurable (fun p : β × α => F (p.2, p.1))
    exact (by fun_prop : Measurable fun p : β × α => F (p.2, p.1))
  have hGY_pos : ∀ y x, 0 < GY y x := by
    intro y x
    dsimp [GY]
    exact integral_pos_of_forall_pos_prob (hFY_pos y) (hsec_left y)
  have hGY_base_meas : Measurable (fun y : β => ∫ z, FY y z ∂μ) := by
    exact
      (MeasureTheory.StronglyMeasurable.integral_prod_right'
        hFY_uncurry.stronglyMeasurable).measurable
  have hGY_uncurry : Measurable (Function.uncurry GY) := by
    change Measurable ((fun y : β => ∫ z, FY y z ∂μ) ∘ Prod.fst)
    exact hGY_base_meas.comp measurable_fst
  have hGY_int : ∀ y, Integrable (GY y) μ := by
    intro y
    exact integrable_const (∫ z, FY y z ∂μ)
  have hGY_right_base : Integrable (fun y => ∫ z, FY y z ∂μ) ν := by
    have hFY_swap_prod : Integrable (fun p : β × α => FY p.1 p.2) (ν.prod μ) := by
      change Integrable (F ∘ Prod.swap) (ν.prod μ)
      exact hF_prod.swap
    simpa using hFY_swap_prod.integral_prod_left
  have hGY_right : ∀ x, Integrable (fun y => GY y x) ν := by
    intro x
    simpa [GY] using hGY_right_base
  have havg_pos : ∀ x, 0 < productMarginalRightGeneric ν F x := by
    intro x
    exact integral_pos_of_forall_pos_prob (fun y => hFpos (x, y)) (hsec_right x)
  have hMarg_meas : Measurable (productMarginalRightGeneric ν F) := by
    exact
      (MeasureTheory.StronglyMeasurable.integral_prod_right'
        hFmeas.stronglyMeasurable).measurable
  have hGY_avg_eq :
      (fun x => ∫ y, GY y x ∂ν) = entropyReferenceGeneric μ (productMarginalRightGeneric ν F) := by
    funext x
    dsimp [GY, entropyReferenceGeneric, productMarginalRightGeneric, FY]
    have hswap :
        ∫ y, ∫ z, F (z, y) ∂μ ∂ν =
          ∫ z, ∫ y, F (z, y) ∂ν ∂μ := by
      calc
        ∫ y, ∫ z, F (z, y) ∂μ ∂ν = ∫ p, F p ∂(μ.prod ν) := by
          simpa [MeasureTheory.integral_prod] using
            (MeasureTheory.integral_prod_symm (μ := μ) (ν := ν) (f := F) hF_prod).symm
        _ = ∫ z, ∫ y, F (z, y) ∂ν ∂μ := by
          simpa [MeasureTheory.integral_prod] using
            (MeasureTheory.integral_prod (μ := μ) (ν := ν) (f := F) hF_prod)
    simpa [entropyReferenceGeneric, productMarginalRightGeneric] using hswap
  have hGY_avg_int :
      Integrable (fun x => ∫ y, GY y x ∂ν) μ := by
    rw [hGY_avg_eq]
    exact integrable_const (μ := μ) _
  have hleft :
      entropyFunctionalGeneric μ (productMarginalRightGeneric ν F) =
        relativeEntropyGeneric μ
          (fun x => ∫ y, FY y x ∂ν)
          (fun x => ∫ y, GY y x ∂ν) := by
    rw [hGY_avg_eq]
    rw [show (fun x => ∫ y, FY y x ∂ν) = productMarginalRightGeneric ν F by
      funext x
      rfl]
    exact entropyFunctionalGeneric_eq_relativeEntropy_of_pos_integrable
      havg_pos havg_int havg_log_int
  have hright :
      (∫ y, entropyFunctionalGeneric μ (FY y) ∂ν) =
        ∫ y, relativeEntropyGeneric μ (FY y) (GY y) ∂ν := by
    apply integral_congr_ae
    filter_upwards with y
    change entropyFunctionalGeneric μ (FY y) =
      relativeEntropyGeneric μ (FY y) (entropyReferenceGeneric μ (FY y))
    exact entropyFunctionalGeneric_eq_relativeEntropy_of_pos_integrable
      (hFY_pos y) (hsec_left y) (hsec_left_log y)
  rw [hleft, hright]
  exact
    hkl FY GY hFY_pos hGY_pos hFY_uncurry hGY_uncurry hsec_left hGY_int hsec_right hGY_right
      havg_int hGY_avg_int

/-- `EntropyFunctionalConvexAverageGeneric` follows from the integrability proposition
`EntropyFunctionalConvexAverageIntegrabilityGeneric` and joint convexity of relative
entropy. -/
theorem entropyFunctionalConvexAverageGeneric_of_integrability_and_relativeEntropy
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint : EntropyFunctionalConvexAverageIntegrabilityGeneric μ ν)
    (hkl : RelativeEntropyJointConvexAverageIntegrableGeneric μ ν) :
    EntropyFunctionalConvexAverageGeneric μ ν := by
  intro F hFpos hFmeas
  rcases hint F hFpos hFmeas with
    ⟨hF_prod, hsec_left, hsec_right, havg_int, havg_log_int, hsec_left_log⟩
  exact
    entropyFunctionalConvexAverageIntegrable_of_relativeEntropy hkl hFpos hFmeas
      hF_prod hsec_left hsec_right havg_int havg_log_int hsec_left_log

end

end Gaussian
