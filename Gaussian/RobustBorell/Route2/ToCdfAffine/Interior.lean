import Gaussian.RobustBorell.Route2.ToEpigraph.Paper
import Gaussian.RobustBorell.Route2.ToCdfAffine.TimeRevShiftZero

/-!
# The `1/4 - ε` bound under a uniform interior margin

The one-function robust Borell inequality with exponent `1/4 - ε` (Theorem 1.5 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*) for `f` with values in `[ε0, 1-ε0]`:

* the robust set inequality with uniform constant applied to the epigraph set
  (`robust_epigraphSet_halfspace_borellTex_aux`) gives a halfspace of Gaussian mass `1/2` close
  to it;
* if the symmetric-difference bound is smaller than `ε0`,
  `gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_timeRev_shiftZero_of_interior_small`
  converts it into the same `L¹` bound for some `cdfAffine a 0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- One-function robust Borell inequality with exponent `1/4 - ε` and margin `ε0 > 0`: for
`0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such that for all `n`, measurable `f` with values in
`[ε0, 1-ε0]` and mean `1/2`, `ρ ∈ (max ρ0 0, 1)` and `δ > 0` with noise stability of `f` at `ρ`
within `δ` of `borellJ (1/2) (1/2) ρ`: if `E := C·(δ/√(1-ρ))^(1/4-ε) < ε0`, some
`cdfAffine a 0` is within `L¹` distance `E` of `f`. -/
theorem robust_gaussian_stability_1_func_borellTex_strict_interior_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (ε0 : ℝ) (hε0_pos : 0 < ε0) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
        Measurable f →
          (∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < δ →
                    gaussianNoiseStabilityJ' n ρ f f ≥
                        borellJ (1 / 2) (1 / 2) ρ - δ →
                      C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) < ε0 →
                        ∃ a : Fin n → ℝ,
                          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                            C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  rcases robust_epigraphSet_halfspace_borellTex_aux (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, htransport⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ δ hf_meas hf_interior h_mean hρ0 hρ hδ hnear hsmall
  rcases htransport (n := n) (f := f) (ρ := ρ) (δ := δ)
      hf_meas
      (by
        intro x
        have hx := hf_interior x
        constructor <;> linarith [hε0_pos, hx.1, hx.2])
      h_mean hρ0 hρ hδ hnear with
    ⟨w, c, hμH, hclose⟩
  refine ⟨epigraphA_ofHalfspace (n := n) w, ?_⟩
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_timeRev_shiftZero_of_interior_small
    (n := n) (ε0 := ε0) hε0_pos (f := f) (hf_meas := hf_meas)
    (hf_interior := hf_interior) (w := w) (c := c) (hμ := hμH)
    (ε := C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε))
    (hε := hsmall) (hclose := hclose)

end OneFunc

end

end Gaussian.RobustBorell
