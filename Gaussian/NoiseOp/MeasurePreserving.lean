import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Gaussian.Linear.Combination
import Gaussian.Measure.Basic

/-!
# The Gaussian noise coupling preserves `γⁿ`

For independent standard Gaussians `X, Z ~ γⁿ` and `ρ² ≤ 1`, the linear combination
`ρ • X + √(1-ρ²) • Z` has law `γⁿ`: the map `stdCouplingVec ρ` pushes `γⁿ × γⁿ` forward to
`γⁿ`. This turns integrals over the product measure into integrals over `γⁿ`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- The standard coupling map `(x,z) ↦ ρx + √(1-ρ²)z` on `Fin n → ℝ`. -/
def stdCouplingVec (ρ : ℝ) : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
  fun xz i => ρ * xz.1 i + Real.sqrt (1 - ρ ^ 2) * xz.2 i

lemma measurable_stdCouplingVec (ρ : ℝ) : Measurable (stdCouplingVec (n := n) ρ) :=
  Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
      (measurable_const.mul (measurable_pi_apply i |>.comp measurable_snd))

/-- Pushforward of `μg × μg` under the standard coupling map is again `μg`, assuming `ρ² ≤ 1`. -/
lemma gaussianPi_prod_map_stdCouplingVec (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1) :
    ((μg).prod μg).map (stdCouplingVec (n := n) ρ) = μg := by
  classical
  -- Work on `Fin n → ℝ × ℝ` using `arrowProdEquivProdArrow`.
  let γ := ProbabilityTheory.gaussianReal 0 1
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let μpair : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => γ.prod γ)
  have hE :
      MeasurePreserving E μpair ((μg).prod μg) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)
  -- On `Fin n → ℝ × ℝ`, apply the 1D linear-combination lemma coordinatewise.
  let L : ℝ × ℝ → ℝ := fun xz => ρ * xz.1 + Real.sqrt (1 - ρ ^ 2) * xz.2
  have hL : (γ.prod γ).map L = γ := by
    simpa [L] using (gaussianReal_linear_combination ρ hρ_sq)
  let Lpi : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xz i => L (xz i)
  have hLpi_meas : Measurable Lpi :=
    Measurable.of_eval (fun i => (measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd) |>.comp (measurable_pi_apply i))
  have hfactor :
      stdCouplingVec (n := n) ρ = Lpi ∘ E.symm := by
    ext xz i
    rcases xz with ⟨x, z⟩
    -- `E.symm (x,z) i = (x i, z i)`.
    rfl
  calc
    ((μg).prod μg).map (stdCouplingVec (n := n) ρ)
        = ((μg).prod μg).map (Lpi ∘ E.symm) := by simp [hfactor]
    _ = ((((μg).prod μg).map E.symm).map Lpi) := by
          rw [MeasureTheory.Measure.map_map hLpi_meas (E.symm.measurable)]
    _ = μpair.map Lpi := by
          -- `E.symm` is measure-preserving from `μg.prod μg` to `μpair`.
          have hEsymm : MeasurePreserving E.symm ((μg).prod μg) μpair := by
            simpa using (hE.symm E)
          simp [hEsymm.map_eq]
    _ = Measure.pi (fun _ : Fin n => (γ.prod γ).map L) := by
          -- Pushforward under a coordinatewise map.
          have hL_meas : Measurable L := by
            change Measurable
              ((fun xz : ℝ × ℝ => ρ * xz.1) +
                fun xz => Real.sqrt (1 - ρ ^ 2) * xz.2)
            exact (measurable_const.mul measurable_fst).add
              (measurable_const.mul measurable_snd)
          rw [MeasureTheory.Measure.pi_map_pi (fun _ : Fin n => hL_meas.aemeasurable)]
    _ = Measure.pi (fun _ : Fin n => γ) := by
          congr 1
          funext _i
          exact hL
    _ = μg := rfl

/-- The standard coupling map is measure-preserving from `μg × μg` to `μg`, assuming `ρ² ≤ 1`. -/
lemma measurePreserving_stdCouplingVec (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1) :
    MeasurePreserving (stdCouplingVec (n := n) ρ) ((μg).prod μg) μg := by
  refine ⟨measurable_stdCouplingVec (n := n) ρ, ?_⟩
  simpa using (gaussianPi_prod_map_stdCouplingVec (n := n) ρ hρ_sq)

end

end
