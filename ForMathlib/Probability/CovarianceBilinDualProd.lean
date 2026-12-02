import Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# Covariance forms of measures on a product

For a measure on `E × F`, the covariance bilinear form on the dual (`covarianceBilinDual`) is
determined by its four blocks: the forms evaluated on pairs of functionals that each depend on
one coordinate only (`covarianceBilinDual_prod_ext`). The two diagonal blocks are the covariance
forms of the marginals (`covarianceBilinDual_leftProductDual_eq_map_fst`,
`covarianceBilinDual_rightProductDual_eq_map_snd`). This is used to identify the joint law of a
pair of Gaussian vectors from its marginal and cross covariances.
-/

namespace ForMathlib

open MeasureTheory ProbabilityTheory

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace (E × F)]

/-- The functional `(x, y) ↦ L x` on `E × F` induced by `L : StrongDual ℝ E`. -/
def leftProductDual (L : StrongDual ℝ E) : StrongDual ℝ (E × F) :=
  L.comp (ContinuousLinearMap.fst ℝ E F)

/-- The functional `(x, y) ↦ L y` on `E × F` induced by `L : StrongDual ℝ F`. -/
def rightProductDual (L : StrongDual ℝ F) : StrongDual ℝ (E × F) :=
  L.comp (ContinuousLinearMap.snd ℝ E F)

/--
Two measures on `E × F` have the same covariance bilinear form on the dual if the forms agree on
all pairs `(L ∘ fst or L ∘ snd, M ∘ fst or M ∘ snd)` of functionals depending on one coordinate.
-/
theorem covarianceBilinDual_prod_ext
    {μ ν : Measure (E × F)}
    (hLL : ∀ L M : StrongDual ℝ E,
      ProbabilityTheory.covarianceBilinDual μ (leftProductDual (F := F) L)
          (leftProductDual (F := F) M) =
        ProbabilityTheory.covarianceBilinDual ν (leftProductDual (F := F) L)
          (leftProductDual (F := F) M))
    (hLR : ∀ L : StrongDual ℝ E, ∀ M : StrongDual ℝ F,
      ProbabilityTheory.covarianceBilinDual μ (leftProductDual (F := F) L)
          (rightProductDual (E := E) M) =
        ProbabilityTheory.covarianceBilinDual ν (leftProductDual (F := F) L)
          (rightProductDual (E := E) M))
    (hRL : ∀ L : StrongDual ℝ F, ∀ M : StrongDual ℝ E,
      ProbabilityTheory.covarianceBilinDual μ (rightProductDual (E := E) L)
          (leftProductDual (F := F) M) =
        ProbabilityTheory.covarianceBilinDual ν (rightProductDual (E := E) L)
          (leftProductDual (F := F) M))
    (hRR : ∀ L M : StrongDual ℝ F,
      ProbabilityTheory.covarianceBilinDual μ (rightProductDual (E := E) L)
          (rightProductDual (E := E) M) =
        ProbabilityTheory.covarianceBilinDual ν (rightProductDual (E := E) L)
          (rightProductDual (E := E) M)) :
    ProbabilityTheory.covarianceBilinDual μ =
      ProbabilityTheory.covarianceBilinDual ν := by
  ext A B
  let A₁ : StrongDual ℝ E := A.comp (ContinuousLinearMap.inl ℝ E F)
  let A₂ : StrongDual ℝ F := A.comp (ContinuousLinearMap.inr ℝ E F)
  let B₁ : StrongDual ℝ E := B.comp (ContinuousLinearMap.inl ℝ E F)
  let B₂ : StrongDual ℝ F := B.comp (ContinuousLinearMap.inr ℝ E F)
  have hA : A₁.coprod A₂ = A := by
    simp [A₁, A₂]
  have hB : B₁.coprod B₂ = B := by
    simp [B₁, B₂]
  have hLL' := hLL A₁ B₁
  have hLR' := hLR A₁ B₂
  have hRL' := hRL A₂ B₁
  have hRR' := hRR A₂ B₂
  simp only [leftProductDual, rightProductDual] at hLL' hLR' hRL' hRR'
  rw [← hA, ← hB]
  rw [← ContinuousLinearMap.comp_fst_add_comp_snd A₁ A₂,
    ← ContinuousLinearMap.comp_fst_add_comp_snd B₁ B₂]
  simp only [map_add, add_apply]
  rw [hLL', hLR', hRL', hRR']

/-- For a finite measure `μ` on `E × F` with finite second moment, the covariance form of `μ` on
`L ∘ fst`, `M ∘ fst` is the covariance form of the first marginal `μ.map Prod.fst` on `L`, `M`. -/
theorem covarianceBilinDual_leftProductDual_eq_map_fst
    [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] [CompleteSpace (E × F)]
    {μ : Measure (E × F)} [IsFiniteMeasure μ]
    (hμ : MemLp (fun x : E × F => x) 2 μ)
    (L M : StrongDual ℝ E) :
    ProbabilityTheory.covarianceBilinDual μ (leftProductDual (F := F) L)
        (leftProductDual (F := F) M) =
      ProbabilityTheory.covarianceBilinDual (μ.map Prod.fst) L M := by
  have hfst_ae : AEMeasurable (fun x : E × F => x.1) μ :=
    (show Measurable (fun x : E × F => x.1) from measurable_fst).aemeasurable
  have hfst :
      MemLp (fun x : E => x) 2 (μ.map Prod.fst) := by
    exact (memLp_map_measure_iff
      (μ := μ) (f := Prod.fst) (g := id)
      aestronglyMeasurable_id
      hfst_ae).2
      ((ContinuousLinearMap.fst ℝ E F).comp_memLp' hμ)
  rw [ProbabilityTheory.covarianceBilinDual_eq_covariance hμ,
    ProbabilityTheory.covarianceBilinDual_eq_covariance hfst]
  have hmap :=
    ProbabilityTheory.covariance_map_fun
      (μ := μ) (Z := Prod.fst) (X := L) (Y := M)
      (by fun_prop) (by fun_prop)
      hfst_ae
  rw [hmap]
  rfl

/-- For a finite measure `μ` on `E × F` with finite second moment, the covariance form of `μ` on
`L ∘ snd`, `M ∘ snd` is the covariance form of the second marginal `μ.map Prod.snd` on `L`, `M`. -/
theorem covarianceBilinDual_rightProductDual_eq_map_snd
    [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] [CompleteSpace (E × F)]
    {μ : Measure (E × F)} [IsFiniteMeasure μ]
    (hμ : MemLp (fun x : E × F => x) 2 μ)
    (L M : StrongDual ℝ F) :
    ProbabilityTheory.covarianceBilinDual μ (rightProductDual (E := E) L)
        (rightProductDual (E := E) M) =
      ProbabilityTheory.covarianceBilinDual (μ.map Prod.snd) L M := by
  have hsnd_ae : AEMeasurable (fun x : E × F => x.2) μ :=
    (show Measurable (fun x : E × F => x.2) from measurable_snd).aemeasurable
  have hsnd :
      MemLp (fun x : F => x) 2 (μ.map Prod.snd) := by
    exact (memLp_map_measure_iff
      (μ := μ) (f := Prod.snd) (g := id)
      aestronglyMeasurable_id
      hsnd_ae).2
      ((ContinuousLinearMap.snd ℝ E F).comp_memLp' hμ)
  rw [ProbabilityTheory.covarianceBilinDual_eq_covariance hμ,
    ProbabilityTheory.covarianceBilinDual_eq_covariance hsnd]
  have hmap :=
    ProbabilityTheory.covariance_map_fun
      (μ := μ) (Z := Prod.snd) (X := L) (Y := M)
      (by fun_prop) (by fun_prop)
      hsnd_ae
  rw [hmap]
  rfl

end

end ForMathlib
