import Gaussian.RobustBorell.Epigraph.L1Bridge
import Gaussian.RobustBorell.Halfspace.ToCDF

/-!
# Epigraph symmetric difference bounds `L¹` distance to `Φ(affine)`

If the epigraph `E(f) ⊆ ℝⁿ⁺¹` of `0 < f < 1` is within Gaussian symmetric difference `ε` of a
halfspace `{y | ⟨w,y⟩ ≥ c}` whose head coefficient `w 0` is negative, then `f` is within Gaussian
`L¹` distance `ε` of an affine CDF `Φ(⟨a,x⟩ - b)`. When `w 0 < 0` the halfspace is itself the
epigraph of such a function, and the identity `γ(E(f) △ E(g)) = ‖f-g‖₁`
(`gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'`) converts the measure bound into an
`L¹` bound.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- Let `0 < f < 1` be measurable and let `w 0 < 0`. If the epigraph `E(f)` and the halfspace
`{y | ⟨w,y⟩ ≥ c}` have symmetric difference of Gaussian measure at most `ε`, then `f` is within
Gaussian `L¹` distance `ε` of `cdfAffine a b`, where `a = epigraphA_ofHalfspace w` and
`b = epigraphB_ofHalfspace w c = c / (-w 0)`. -/
theorem gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 < 0)
    (ε : ℝ)
    (h_symm :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c)) ≤ ε := by
  classical
  -- Rewrite the halfspace in `n+1` as an epigraph halfspace (solve for the head coordinate).
  have hH :
      halfspaceSet (n := n + 1) w c =
        epigraphHalfspace (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c) := by
    simpa using (halfspaceSet_eq_epigraphHalfspace_of_head_neg (n := n) (w := w) (c := c) hw0)

  -- Identify that epigraph halfspace as the epigraph set of `cdfAffine`.
  have hE :
      epigraphHalfspace (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c) =
        epigraphSet (n := n)
          (cdfAffine (n := n)
            (epigraphA_ofHalfspace (n := n) w)
            (epigraphB_ofHalfspace (n := n) w c)) := by
    symm
    simpa using
      (epigraphSet_cdfAffine_eq_epigraphHalfspace (n := n)
        (a := epigraphA_ofHalfspace (n := n) w) (b := epigraphB_ofHalfspace (n := n) w c))

  -- Convert symmetric difference of epigraphs to `L¹` distance.
  have hg_meas :
      Measurable
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c)) := by
    -- `cdfAffine` is measurable: `stdNormalCDF` is continuous and the affine form is measurable.
    have hterm : ∀ i : Fin n, Measurable fun x : Fin n → ℝ =>
        (epigraphA_ofHalfspace (n := n) w i) * x i :=
      fun i => (measurable_const.mul (measurable_pi_apply i))
    have hsum : Measurable fun x : Fin n → ℝ =>
        (∑ i : Fin n, (epigraphA_ofHalfspace (n := n) w i) * x i) - (epigraphB_ofHalfspace (n := n) w c) := by
      classical
      have hsum' : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, (epigraphA_ofHalfspace (n := n) w i) * x i := by
        classical
        refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
        · simp
        · intro i s his hmeas
          convert (hterm i).add hmeas using 1
          funext x
          simp [his]
      change Measurable
        ((fun x : Fin n → ℝ =>
            ∑ i : Fin n, epigraphA_ofHalfspace (n := n) w i * x i) +
          fun _ => -epigraphB_ofHalfspace (n := n) w c)
      exact hsum'.add measurable_const
    have hCDF : Measurable stdNormalCDF := stdNormalCDF_continuous.measurable
    change Measurable (stdNormalCDF ∘ fun x : Fin n → ℝ =>
      ∑ i, epigraphA_ofHalfspace (n := n) w i * x i - epigraphB_ofHalfspace (n := n) w c)
    exact hCDF.comp hsum

  have hg_strict :
      ∀ x, 0 < cdfAffine (n := n)
            (epigraphA_ofHalfspace (n := n) w)
            (epigraphB_ofHalfspace (n := n) w c) x ∧
        cdfAffine (n := n)
            (epigraphA_ofHalfspace (n := n) w)
            (epigraphB_ofHalfspace (n := n) w c) x < 1 := by
    intro x
    refine ⟨stdNormalCDF_pos _, stdNormalCDF_lt_one _⟩

  have hEq :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f)
            (epigraphSet (n := n)
              (cdfAffine (n := n)
                (epigraphA_ofHalfspace (n := n) w)
                (epigraphB_ofHalfspace (n := n) w c)))) =
        gaussianL1Distance' n f
          (cdfAffine (n := n)
            (epigraphA_ofHalfspace (n := n) w)
            (epigraphB_ofHalfspace (n := n) w c)) := by
    simpa using
      (gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance' (n := n)
        (f := f) (g := cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c))
        hf hg_meas hf_strict hg_strict)

  -- Rewrite `h_symm` as a bound on the symmetric difference of two epigraphs.
  have h_symm' :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f)
            (epigraphSet (n := n)
              (cdfAffine (n := n)
                (epigraphA_ofHalfspace (n := n) w)
                (epigraphB_ofHalfspace (n := n) w c)))) ≤ ε := by
    simpa [hH, hE] using h_symm

  simpa [hEq] using h_symm'

end

end Gaussian.RobustBorell
