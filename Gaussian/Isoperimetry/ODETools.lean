import Gaussian.Isoperimetry.ProfileLemmas
import Gaussian.Borell.BivariateIBP.DensityIdentity

namespace Gaussian

open Real _root_.MeasureTheory

/-!
# The half-space model curve `Φ(Φ⁻¹(a) + r)`

These lemmas collect the elementary calculus facts about the “halfspace model curve”

`G(r) := Φ(Φ⁻¹(a) + r)`,

used in the surface-area ⇒ thickening part of Gaussian isoperimetry.
-/

lemma stdNormalCDF_add_quantile_mem_Ioo (a r : ℝ) :
    stdNormalCDF (stdNormalQuantile a + r) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simpa using stdNormalCDF_pos (stdNormalQuantile a + r)
  · simpa using stdNormalCDF_lt_one (stdNormalQuantile a + r)

lemma hasDerivAt_stdNormalCDF_add_quantile (a r : ℝ) :
    HasDerivAt (fun s : ℝ => stdNormalCDF (stdNormalQuantile a + s)) (stdNormalPDF (stdNormalQuantile a + r)) r := by
  -- Chain rule: derivative of `s ↦ stdNormalQuantile a + s` is 1.
  have h_inner : HasDerivAt (fun s : ℝ => stdNormalQuantile a + s) (1 : ℝ) r := by
    simpa [add_comm] using (hasDerivAt_id r).const_add (stdNormalQuantile a)
  -- Derivative of `stdNormalCDF` is `gaussianPDF01`, rewrite to `stdNormalPDF`.
  have h_outer : HasDerivAt stdNormalCDF (gaussianPDF01 (stdNormalQuantile a + r)) (stdNormalQuantile a + r) :=
    stdNormalCDF_hasDerivAt (stdNormalQuantile a + r)
  have h_comp := h_outer.comp r h_inner
  change HasDerivAt (stdNormalCDF ∘ HAdd.hAdd (stdNormalQuantile a))
    (stdNormalPDF (stdNormalQuantile a + r)) r
  simpa [gaussianPDF01_eq_stdNormalPDF] using h_comp

/-- The halfspace model curve `G(s) = Φ(Φ⁻¹(a) + s)` solves the isoperimetric ODE
`G'(r) = I(G(r))`, where `I = gaussianIsoProfile`. -/
lemma hasDerivAt_modelSolution_gaussianIsoProfile (a r : ℝ) :
    HasDerivAt (fun s : ℝ => stdNormalCDF (stdNormalQuantile a + s))
      (gaussianIsoProfile (stdNormalCDF (stdNormalQuantile a + r))) r := by
  have hmem : stdNormalCDF (stdNormalQuantile a + r) ∈ Set.Ioo (0 : ℝ) 1 :=
    stdNormalCDF_add_quantile_mem_Ioo a r
  -- On (0,1), `gaussianIsoProfile u = stdNormalPDF (stdNormalQuantile u)`.
  have hI :
      gaussianIsoProfile (stdNormalCDF (stdNormalQuantile a + r)) =
        stdNormalPDF (stdNormalQuantile (stdNormalCDF (stdNormalQuantile a + r))) := by
    simp [gaussianIsoProfile_of_mem_Ioo hmem]
  -- And `stdNormalQuantile (stdNormalCDF x) = x`.
  have hq : stdNormalQuantile (stdNormalCDF (stdNormalQuantile a + r)) = stdNormalQuantile a + r := by
    simpa using stdNormalCDF_quantile (stdNormalQuantile a + r)
  simpa [hI, hq] using (hasDerivAt_stdNormalCDF_add_quantile a r)

end Gaussian
