import UniqueGames.LongCodeMOO.RealChain.Gaussian.Invariance

/-!
# Splitting a product Gaussian integral along a subset of coordinates

For an integrable `F`, the integral of `F` against the standard Gaussian measure on `ι → ℝ` is
the iterated integral over the coordinates in a decidable subset `p` and over its complement,
via `MeasurableEquiv.piEquivPiSubtypeProd`. The split into active and inactive coordinates used
for Gaussian resampling in the real-basis chain is the case `p s ↔ s.1 = k`.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Fubini for the standard Gaussian on `ι → ℝ`: for integrable `F`, the integral of `F` is the
iterated integral over the coordinates in `p` and over the remaining coordinates. -/
theorem integral_gaussianPi_piEquivPiSubtypeProd
    {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    (F : (ι → ℝ) → ℝ)
    (hF_int :
      Integrable F (Measure.pi (fun _ : ι => gaussianReal 0 1))) :
    ∫ z, F z ∂(Measure.pi (fun _ : ι => gaussianReal 0 1))
      =
    ∫ a, ∫ b,
        F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (a, b))
          ∂(Measure.pi (fun _ : {i // ¬p i} => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : Subtype p => gaussianReal 0 1)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let μp : Measure ((Subtype p) → ℝ) := Measure.pi (fun _ : Subtype p => gaussianReal 0 1)
  let μc : Measure ({i // ¬p i} → ℝ) := Measure.pi (fun _ : {i // ¬p i} => gaussianReal 0 1)
  have hmp : MeasurePreserving e μ (μp.prod μc) := by
    simpa [e, μ, μp, μc] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : ι => gaussianReal 0 1) p)
  have h_int_prod : Integrable (fun w : ((Subtype p) → ℝ) × ({i // ¬p i} → ℝ) => F (e.symm w))
      (μp.prod μc) := by
    have hmp_symm : MeasurePreserving e.symm (μp.prod μc) μ := by
      simpa [e, μ, μp, μc] using
        (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (μ := fun _ : ι => gaussianReal 0 1) p).symm
    exact MeasurePreserving.integrable_comp_of_integrable hmp_symm hF_int
  calc
    ∫ z, F z ∂μ
      =
    ∫ w : ((Subtype p) → ℝ) × ({i // ¬p i} → ℝ), F (e.symm w) ∂(μp.prod μc) := by
        simpa [e, μ, μp, μc] using
          (hmp.integral_comp' (g := fun w : ((Subtype p) → ℝ) × ({i // ¬p i} → ℝ) => F (e.symm w)))
    _ =
    ∫ a, ∫ b, F (e.symm (a, b)) ∂μc ∂μp := by
        exact MeasureTheory.integral_prod _ h_int_prod

end

end
end UniqueGames
