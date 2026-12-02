import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The uniform probability measure on the unit sphere `S^{n-1}`

Mathlib has `MeasureTheory.Measure.toSphere`, obtained by disintegrating an additive Haar
measure in polar coordinates, but it has almost no API: it is not normalized, and nothing says
it is rotation invariant. Both properties are needed to make sense of the phrase "`θ` is a
uniformly random unit vector", which is how §6 of Eldan–Moshkovitz, *Reduction From Non-Unique
Games To Boolean Unique Games* (ECCC TR20-093), quantifies over hyperplanes.

This file builds the uniform measure the probabilistic way instead: push the standard Gaussian
forward along radial normalization `x ↦ ‖x‖⁻¹ • x`. With that definition

* it is a probability measure by construction (no normalizing constant to compute), and
* rotation invariance follows from the rotation invariance of `stdGaussian`, because
  normalization commutes with any linear isometry.

## Main declarations

* `Gaussian.normalizeVec`: radial normalization, with junk value `0` at the origin
* `Gaussian.sphereUniform E`: the uniform probability measure on the unit sphere of `E`,
  presented as a measure on the ambient space `E` rather than on the subtype
  `Metric.sphere 0 1`, so that it can be used directly in integrals such as
  `∫ θ, F θ ∂(sphereUniform E)`
* `Gaussian.sphereUniform_apply_sphere` / `Gaussian.ae_norm_eq_one`: it is carried by the unit
  sphere, provided `E` is nontrivial (for `E = 0` the sphere is empty and the measure is `δ₀`,
  `Gaussian.sphereUniform_of_subsingleton`)
* `Gaussian.sphereUniform_map_linearIsometryEquiv`: rotation invariance
* `Gaussian.sphereUniform_map_neg`: invariance under the antipodal map
* `Gaussian.integral_sphereUniform` / `Gaussian.lintegral_sphereUniform`: change of variables
-/

namespace Gaussian

open MeasureTheory ProbabilityTheory

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-! ## Radial normalization -/

/-- Radial normalization `x ↦ ‖x‖⁻¹ • x`.  At the origin this is `0` (junk value); the origin is
`stdGaussian`-null in any nontrivial space, so the junk value never matters below. -/
def normalizeVec (x : E) : E := ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma normalizeVec_zero : normalizeVec (0 : E) = 0 := by
  simp [normalizeVec]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Away from the origin, normalization lands on the unit sphere. -/
lemma norm_normalizeVec_of_ne_zero {x : E} (hx : x ≠ 0) : ‖normalizeVec x‖ = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [normalizeVec, norm_smul, norm_inv, norm_norm]
  field_simp

lemma measurable_normalizeVec : Measurable (normalizeVec : E → E) :=
  (measurable_norm.inv).smul measurable_id

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- **Normalization commutes with linear isometries.** This is what rotation invariance of
`sphereUniform` reduces to. -/
lemma normalizeVec_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) (x : E) :
    normalizeVec (L x) = L (normalizeVec x) := by
  simp [normalizeVec, L.norm_map]

/-! ## The uniform measure on the sphere -/

/-- **The uniform probability measure on the unit sphere of `E`**, defined as the pushforward of
the standard Gaussian along radial normalization.  It is presented as a measure on the *ambient*
space `E`; `sphereUniform_apply_sphere` says it is carried by the unit sphere. -/
def sphereUniform (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (stdGaussian E).map normalizeVec

instance isProbabilityMeasure_sphereUniform : IsProbabilityMeasure (sphereUniform E) := by
  rw [sphereUniform]
  infer_instance

/-! ## The origin is null

A one-dimensional projection of `stdGaussian` is a nondegenerate real Gaussian, which has no
atoms; that is enough to see the origin is null as soon as `E ≠ 0`. -/

/-- The pushforward of `stdGaussian E` along a continuous linear functional `L` is the centered
real Gaussian of variance `‖L‖²` (nondegenerate when `L ≠ 0`). -/
lemma map_strongDual_stdGaussian (L : StrongDual ℝ E) :
    (stdGaussian E).map L = gaussianReal 0 ((‖L‖ ^ 2).toNNReal) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [h, integral_strongDual_stdGaussian, variance_dual_stdGaussian]

/-- **The origin is `stdGaussian`-null** in any nontrivial space. -/
theorem stdGaussian_singleton_zero [Nontrivial E] : stdGaussian E {(0 : E)} = 0 := by
  -- project onto a unit vector
  obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = 1 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact ⟨normalizeVec w, norm_normalizeVec_of_ne_zero hw⟩
  set L : StrongDual ℝ E := innerSL ℝ v with hL
  have hLnorm : ‖L‖ = 1 := by
    rw [hL, innerSL_apply_norm, hv]
  have hmap : (stdGaussian E).map L = gaussianReal 0 1 := by
    rw [map_strongDual_stdGaussian, hLnorm]
    norm_num
  have hsub : ({0} : Set E) ⊆ L ⁻¹' {0} := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp [hx]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap]
  refine gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero ?_
  simp

/-- Almost every Gaussian vector is nonzero. -/
theorem ae_ne_zero_stdGaussian [Nontrivial E] : ∀ᵐ x ∂(stdGaussian E), x ≠ 0 := by
  have := stdGaussian_singleton_zero (E := E)
  rw [MeasureTheory.ae_iff]
  simpa using this

/-! ## The measure is carried by the unit sphere -/

/-- **`sphereUniform` lives on the unit sphere** (for nontrivial `E`). -/
theorem ae_norm_eq_one [Nontrivial E] : ∀ᵐ θ ∂(sphereUniform E), ‖θ‖ = 1 := by
  rw [sphereUniform, ae_map_iff measurable_normalizeVec.aemeasurable]
  · filter_upwards [ae_ne_zero_stdGaussian (E := E)] with x hx
    exact norm_normalizeVec_of_ne_zero hx
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- **`sphereUniform` assigns full mass to the unit sphere** (for nontrivial `E`). -/
theorem sphereUniform_apply_sphere [Nontrivial E] :
    sphereUniform E (Metric.sphere (0 : E) 1) = 1 := by
  have hmeas : MeasurableSet (Metric.sphere (0 : E) 1) := Metric.isClosed_sphere.measurableSet
  have hae : ∀ᵐ θ ∂(sphereUniform E), θ ∈ Metric.sphere (0 : E) 1 := by
    filter_upwards [ae_norm_eq_one (E := E)] with θ hθ
    simpa [mem_sphere_iff_norm] using hθ
  have hcompl : sphereUniform E (Metric.sphere (0 : E) 1)ᶜ = 0 :=
    (MeasureTheory.ae_iff).1 hae
  have htot : sphereUniform E Set.univ = 1 := measure_univ
  rw [← htot, ← MeasureTheory.measure_add_measure_compl hmeas, hcompl, add_zero]

/-- The degenerate case: in the zero space the unit sphere is empty, and `sphereUniform` is the
Dirac mass at the origin. So the `Nontrivial` hypothesis above is needed. -/
theorem sphereUniform_of_subsingleton [Subsingleton E] :
    sphereUniform E = Measure.dirac 0 := by
  have h : (normalizeVec : E → E) = fun _ => 0 := by
    funext x
    have : x = 0 := Subsingleton.elim _ _
    simp [this]
  rw [sphereUniform, h, Measure.map_const]
  simp

/-! ## Rotation invariance -/

/-- **Rotation invariance of the uniform measure on the sphere.**  Any linear isometry
equivalence — in particular any element of `O(n)` — preserves `sphereUniform`. -/
theorem sphereUniform_map_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) :
    (sphereUniform E).map L = sphereUniform F := by
  have hLmeas : Measurable (L : E → F) := L.continuous.measurable
  rw [sphereUniform, sphereUniform, Measure.map_map hLmeas measurable_normalizeVec]
  have hcomp : (L : E → F) ∘ (normalizeVec : E → E) = (normalizeVec : F → F) ∘ (L : E → F) := by
    funext x
    exact (normalizeVec_linearIsometryEquiv L x).symm
  rw [hcomp, ← Measure.map_map measurable_normalizeVec hLmeas, stdGaussian_map L]

/-- Invariance under the antipodal map `θ ↦ -θ`, the case `L = -id` of rotation invariance.
(The same symmetry of Gaussian space is `UniqueGames.EldanMoshkovitz.gaussianPi_map_neg`.) -/
theorem sphereUniform_map_neg : (sphereUniform E).map (fun θ => -θ) = sphereUniform E := by
  have h := sphereUniform_map_linearIsometryEquiv (E := E) (F := E) (LinearIsometryEquiv.neg ℝ)
  simpa using h

/-! ## Change of variables -/

/-- Change of variables: a lower integral against `sphereUniform E` is the Gaussian lower integral
of `g ∘ normalizeVec`. -/
theorem lintegral_sphereUniform (g : E → ENNReal) (hg : Measurable g) :
    ∫⁻ θ, g θ ∂(sphereUniform E) = ∫⁻ x, g (normalizeVec x) ∂(stdGaussian E) := by
  rw [sphereUniform, lintegral_map hg measurable_normalizeVec]

/-- Change of variables: a Bochner integral against `sphereUniform E` is the Gaussian integral of
`g ∘ normalizeVec`. -/
theorem integral_sphereUniform {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E → G) (hg : AEStronglyMeasurable g (sphereUniform E)) :
    ∫ θ, g θ ∂(sphereUniform E) = ∫ x, g (normalizeVec x) ∂(stdGaussian E) := by
  rw [sphereUniform] at hg ⊢
  exact integral_map measurable_normalizeVec.aemeasurable hg

/-! ## Rotation invariance in integral form

An integral against `sphereUniform` is unchanged by precomposing the integrand with a rotation. -/

theorem lintegral_comp_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) (g : F → ENNReal)
    (hg : Measurable g) :
    ∫⁻ θ, g (L θ) ∂(sphereUniform E) = ∫⁻ θ, g θ ∂(sphereUniform F) := by
  rw [← sphereUniform_map_linearIsometryEquiv L,
    lintegral_map hg L.continuous.measurable]

theorem integral_comp_linearIsometryEquiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] F) (g : F → G) (hg : AEStronglyMeasurable g (sphereUniform F)) :
    ∫ θ, g (L θ) ∂(sphereUniform E) = ∫ θ, g θ ∂(sphereUniform F) := by
  conv_rhs => rw [← sphereUniform_map_linearIsometryEquiv L]
  rw [integral_map L.continuous.measurable.aemeasurable]
  rwa [sphereUniform_map_linearIsometryEquiv L]

end

end Gaussian
