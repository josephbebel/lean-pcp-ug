import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseStitching

/-!
# Mixed Grassmann sampler budget layer

This file formalizes the scalar sampler accounting for the mixed-Grassmann route.
The concrete Grassmann edge generators are represented by typed edge wrappers; the mathematically
important content here is the fully proved budget calculus for low-consistency and
high-consistency/projection-stitching cases.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Projection-check edges of the mixed Grassmann sampler. -/
structure ProjectionEdge (E : Type*) where
  edge : E
deriving DecidableEq

/-- Right-vertex consistency edges of the mixed Grassmann sampler. -/
structure RightConsistencyEdge (E : Type*) where
  edge : E
deriving DecidableEq

/-- Left-vertex consistency edges of the mixed Grassmann sampler. -/
structure LeftConsistencyEdge (E : Type*) where
  edge : E
deriving DecidableEq

/-- Disjoint union of the three edge families in the mixed Grassmann verifier. -/
abbrev MixedGrassmannEdge (Left Right Projection : Type*) :=
  Sum (LeftConsistencyEdge Left) (Sum (RightConsistencyEdge Right) (ProjectionEdge Projection))

/-- Scalar mixed verifier value. -/
def mixedGrassmannValue
    (wL wR wP leftValue rightValue projectionValue : ℝ) : ℝ :=
  wL * leftValue + wR * rightValue + wP * projectionValue

/--
Abstract mixed Grassmann verifier object.

Concrete instances will define the three component values by averaging over left-consistency,
right-consistency, and projection edges.  The scalar budget lemmas below are stated for this
object so downstream files can use the named `value` surface instead of unpacked arithmetic.
-/
structure MixedGrassmannUG (Labeling : Type*) where
  wL : ℝ
  wR : ℝ
  wP : ℝ
  leftConsistencyValue : Labeling → ℝ
  rightConsistencyValue : Labeling → ℝ
  projectionValue : Labeling → ℝ

/-- Lower-case alias for `MixedGrassmannUG`. -/
abbrev mixedGrassmannUG (Labeling : Type*) :=
  MixedGrassmannUG Labeling

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/-- Total mixed value of a labeling. -/
def value (ℓ : Labeling) : ℝ :=
  M.wL * M.leftConsistencyValue ℓ +
    M.wR * M.rightConsistencyValue ℓ +
      M.wP * M.projectionValue ℓ

@[simp]
theorem value_eq_mixedGrassmannValue (ℓ : Labeling) :
    M.value ℓ =
      mixedGrassmannValue M.wL M.wR M.wP
        (M.leftConsistencyValue ℓ)
        (M.rightConsistencyValue ℓ)
        (M.projectionValue ℓ) := by
  rfl

end MixedGrassmannUG

/-- Large-`q` closes the local decoder budget once the remaining stitching error is small. -/
theorem largeQ_crossDecoder_budget_closes
    {δ τ η ν : ℝ}
    (hτ : τ ≤ 3 * δ / 10)
    (hrest : η + ν ≤ δ / 2)
    (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1)
    (hδ0 : 0 ≤ δ) :
    τ + (1 - τ) * (η + ν) ≤ δ := by
  have hcoef_nonneg : 0 ≤ 1 - τ := by
    linarith
  have hcoef_le_one : 1 - τ ≤ 1 := by
    linarith
  have hdelta_half_nonneg : 0 ≤ δ / 2 := by
    exact div_nonneg hδ0 (by norm_num)
  have hmul_rest :
      (1 - τ) * (η + ν) ≤ (1 - τ) * (δ / 2) :=
    mul_le_mul_of_nonneg_left hrest hcoef_nonneg
  have hmul_half :
      (1 - τ) * (δ / 2) ≤ 1 * (δ / 2) :=
    mul_le_mul_of_nonneg_right hcoef_le_one hdelta_half_nonneg
  nlinarith

/--
Projection-weight budget: if the projection component has soundness `σ`, then a mixed verifier
whose other components are bounded by `1` has gap `wP * (1 - σ)`.
-/
theorem mixedSampler_constantGap_budget
    {wP projSound σ : ℝ}
    (hwP0 : 0 ≤ wP)
    (hproj : projSound ≤ σ) :
    wP * projSound + (1 - wP) ≤ 1 - wP * (1 - σ) := by
  have hmul := mul_le_mul_of_nonneg_left hproj hwP0
  nlinarith

/-- Projection stitching substituted into a mixed verifier with projection weight `wP`. -/
theorem mixedGrassmannSampler_soundness_of_projectionStitching
    {wP projectionValue mixedValue τ η ν : ℝ}
    (hwP0 : 0 ≤ wP)
    (hmixed : mixedValue ≤ wP * projectionValue + (1 - wP))
    (hProjection :
      projectionValue ≤ τ + (1 - τ) * (η + ν)) :
    mixedValue ≤ wP * (τ + (1 - τ) * (η + ν)) + (1 - wP) := by
  have hmul := mul_le_mul_of_nonneg_left hProjection hwP0
  nlinarith

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level projection-stitching soundness.  If the two consistency components are bounded by
`1`, then the total mixed value is controlled by the projection component plus the non-projection
weight, and projection stitching supplies the final bound.
-/
theorem value_soundness_of_projectionStitching
    (ℓ : Labeling)
    {τ η ν : ℝ}
    (hwL0 : 0 ≤ M.wL)
    (hwR0 : 0 ≤ M.wR)
    (hwP0 : 0 ≤ M.wP)
    (hsum : M.wL + M.wR + M.wP = 1)
    (hleftOne : M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : M.rightConsistencyValue ℓ ≤ 1)
    (hProjection :
      M.projectionValue ℓ ≤ τ + (1 - τ) * (η + ν)) :
    M.value ℓ ≤ M.wP * (τ + (1 - τ) * (η + ν)) + (1 - M.wP) := by
  have hleft_mul := mul_le_mul_of_nonneg_left hleftOne hwL0
  have hright_mul := mul_le_mul_of_nonneg_left hrightOne hwR0
  have hmixed :
      M.value ℓ ≤ M.wP * M.projectionValue ℓ + (1 - M.wP) := by
    unfold value
    nlinarith
  exact mixedGrassmannSampler_soundness_of_projectionStitching
    hwP0 hmixed hProjection

end MixedGrassmannUG

/--
Completeness accounting for the mixed sampler: if every component is complete up to its own
error, then the mixed value is complete up to the weighted error.
-/
theorem mixedGrassmannSampler_completeness
    {wL wR wP εL εR εP leftValue rightValue projectionValue : ℝ}
    (hwL0 : 0 ≤ wL)
    (hwR0 : 0 ≤ wR)
    (hwP0 : 0 ≤ wP)
    (hsum : wL + wR + wP = 1)
    (hleft : 1 - εL ≤ leftValue)
    (hright : 1 - εR ≤ rightValue)
    (hprojection : 1 - εP ≤ projectionValue) :
    1 - (wL * εL + wR * εR + wP * εP) ≤
      mixedGrassmannValue wL wR wP leftValue rightValue projectionValue := by
  have hleft_mul := mul_le_mul_of_nonneg_left hleft hwL0
  have hright_mul := mul_le_mul_of_nonneg_left hright hwR0
  have hprojection_mul := mul_le_mul_of_nonneg_left hprojection hwP0
  unfold mixedGrassmannValue
  nlinarith

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/-- Object-level completeness accounting for the mixed verifier. -/
theorem value_completeness
    (ℓ : Labeling)
    {εL εR εP : ℝ}
    (hwL0 : 0 ≤ M.wL)
    (hwR0 : 0 ≤ M.wR)
    (hwP0 : 0 ≤ M.wP)
    (hsum : M.wL + M.wR + M.wP = 1)
    (hleft : 1 - εL ≤ M.leftConsistencyValue ℓ)
    (hright : 1 - εR ≤ M.rightConsistencyValue ℓ)
    (hprojection : 1 - εP ≤ M.projectionValue ℓ) :
    1 - (M.wL * εL + M.wR * εR + M.wP * εP) ≤ M.value ℓ := by
  simpa [value_eq_mixedGrassmannValue] using
    mixedGrassmannSampler_completeness
      hwL0 hwR0 hwP0 hsum hleft hright hprojection

end MixedGrassmannUG

/--
Low-consistency case: if either consistency component is below `1 - ξ`, while all components are
at most `1`, the mixed value loses at least `min wL wR * ξ`.
-/
theorem mixedSoundness_lowConsistency_case
    {wL wR wP ξ leftValue rightValue projectionValue : ℝ}
    (hwL0 : 0 ≤ wL)
    (hwR0 : 0 ≤ wR)
    (hwP0 : 0 ≤ wP)
    (hξ0 : 0 ≤ ξ)
    (hsum : wL + wR + wP = 1)
    (hleftOne : leftValue ≤ 1)
    (hrightOne : rightValue ≤ 1)
    (hprojectionOne : projectionValue ≤ 1)
    (hlow : leftValue ≤ 1 - ξ ∨ rightValue ≤ 1 - ξ) :
    mixedGrassmannValue wL wR wP leftValue rightValue projectionValue ≤
      1 - min wL wR * ξ := by
  rcases hlow with hleftLow | hrightLow
  · have hleft_mul := mul_le_mul_of_nonneg_left hleftLow hwL0
    have hright_mul := mul_le_mul_of_nonneg_left hrightOne hwR0
    have hprojection_mul := mul_le_mul_of_nonneg_left hprojectionOne hwP0
    have hmin_mul : min wL wR * ξ ≤ wL * ξ :=
      mul_le_mul_of_nonneg_right (min_le_left wL wR) hξ0
    unfold mixedGrassmannValue
    nlinarith
  · have hleft_mul := mul_le_mul_of_nonneg_left hleftOne hwL0
    have hright_mul := mul_le_mul_of_nonneg_left hrightLow hwR0
    have hprojection_mul := mul_le_mul_of_nonneg_left hprojectionOne hwP0
    have hmin_mul : min wL wR * ξ ≤ wR * ξ :=
      mul_le_mul_of_nonneg_right (min_le_right wL wR) hξ0
    unfold mixedGrassmannValue
    nlinarith

/--
Projection value bound from vertexwise stitching, false-collision control, and outer list
soundness.  This is the high-consistency projection component estimate in the note.
-/
theorem projectionValue_le_of_vertexwiseStitching
    {projectionValue compatibleMass τ η L χ s outerListValue : ℝ}
    (hτ1 : τ ≤ 1)
    (hlocal :
      projectionValue ≤ τ + (1 - τ) * compatibleMass)
    (hstitch :
      compatibleMass ≤ 2 * η + L ^ 2 * χ + outerListValue)
    (houter :
      outerListValue ≤ L ^ 2 * s) :
    projectionValue ≤ τ + (1 - τ) * (2 * η + L ^ 2 * (χ + s)) := by
  have hcoef : 0 ≤ 1 - τ := by
    linarith
  have hmass : compatibleMass ≤ 2 * η + L ^ 2 * (χ + s) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmass hcoef
  nlinarith

/--
High-consistency mixed-sampler soundness after vertexwise stitching and ordinary outer/list
soundness have bounded the projection component.
-/
theorem mixedSoundness_highConsistency_case
    {wP mixedValue projectionValue projectionSound : ℝ}
    (hwP0 : 0 ≤ wP)
    (hmixed : mixedValue ≤ wP * projectionValue + (1 - wP))
    (hprojection : projectionValue ≤ projectionSound) :
    mixedValue ≤ 1 - wP * (1 - projectionSound) := by
  have hmul := mul_le_mul_of_nonneg_left hprojection hwP0
  nlinarith

/--
Packaged high-consistency case with the concrete projection-soundness expression from the
vertexwise stitching/collision route.
-/
theorem mixedGrassmannSampler_soundness_of_vertexwiseStitching
    {wP mixedValue projectionValue τ η L χ s : ℝ}
    (hwP0 : 0 ≤ wP)
    (hmixed : mixedValue ≤ wP * projectionValue + (1 - wP))
    (hprojection :
      projectionValue ≤ τ + (1 - τ) * (2 * η + L ^ 2 * (χ + s))) :
    mixedValue ≤
      1 - wP *
        (1 - (τ + (1 - τ) * (2 * η + L ^ 2 * (χ + s)))) := by
  exact mixedSoundness_highConsistency_case hwP0 hmixed hprojection

end

end UniqueGames.ConstantRegime
