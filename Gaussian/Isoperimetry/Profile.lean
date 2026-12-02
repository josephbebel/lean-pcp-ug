import Gaussian.Bivariate.LogConcavity
import Gaussian.CDF.Quantile

/-!
# The Gaussian isoperimetric profile

The profile `gaussianIsoProfile u = φ(Φ⁻¹(u))` on `(0,1)`, extended by `0`, with its basic
properties: positivity on `(0,1)`, vanishing outside, and the symmetry `I(1 - u) = I(u)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical


/-! #### Gaussian isoperimetric profile `I(u) = φ(Φ⁻¹(u))` -/

/-- The Gaussian isoperimetric profile `I : [0,1] → ℝ` defined by

`I(u) = φ(Φ⁻¹(u))`, extended by `0` outside `(0,1)` so that `I(0)=I(1)=0`.

This is the “surface area of the halfspace of measure `u`”.
-/
noncomputable def gaussianIsoProfile (u : ℝ) : ℝ :=
  if _ : 0 < u ∧ u < 1 then stdNormalPDF (stdNormalQuantile u) else 0

lemma gaussianIsoProfile_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianIsoProfile u = stdNormalPDF (stdNormalQuantile u) := by
  unfold gaussianIsoProfile
  simp only [hu.1, hu.2, and_self, dite_true]

lemma gaussianIsoProfile_eq_zero_of_le {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) :
    gaussianIsoProfile u = 0 := by
  unfold gaussianIsoProfile
  rw [dite_eq_right]
  push Not
  rcases hu with hu_le | hu_ge
  · intro h; exact absurd h (not_lt.mpr hu_le)
  · intro _; exact hu_ge

lemma gaussianIsoProfile_nonneg (u : ℝ) : 0 ≤ gaussianIsoProfile u := by
  unfold gaussianIsoProfile
  split_ifs with h
  · exact stdNormalPDF_nonneg _
  · rfl

lemma gaussianIsoProfile_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianIsoProfile u := by
  rw [gaussianIsoProfile_of_mem_Ioo hu]
  exact stdNormalPDF_pos _

lemma gaussianIsoProfile_symm {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianIsoProfile (1 - u) = gaussianIsoProfile u := by
  -- Both u and 1 - u lie in (0, 1)
  have h1mu : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · linarith [hu.2]
    · linarith [hu.1]
  rw [gaussianIsoProfile_of_mem_Ioo h1mu, gaussianIsoProfile_of_mem_Ioo hu]
  -- Use quantile symmetry: Φ⁻¹(1 - u) = -Φ⁻¹(u)
  rw [stdNormalQuantile_one_sub u hu.1 hu.2]
  -- Use PDF symmetry: φ(-x) = φ(x) (since φ(x) = c * exp(-x²/2) and (-x)² = x²)
  unfold stdNormalPDF
  ring_nf

end Gaussian
