import Gaussian.RobustBorell.Epigraph.Reduction
import Gaussian.RobustBorell.Epigraph.L1Bridge
import Gaussian.RobustBorell.CdfAffine.Defs
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize

/-!
# Epigraph argument: epigraph halfspace ↔ CDF of an affine function

This file is part of the epigraph argument of Mossel–Neeman, which deduces the function version
of robust noise stability from the set version:

* the robust set statement in dimension `n+1` gives a halfspace `H ⊆ ℝⁿ⁺¹` close to the epigraph
  set `E(f)`;
* a "vertical" halfspace `{(z,x) | z ≤ ⟪a, x⟫ - b}` is the epigraph of `Φ(⟪a, x⟫ - b)`
  (`epigraphSet_cdfAffine_eq_epigraphHalfspace`);
* `γ(E(f) △ E(g)) = ∫ |f-g| dγ` (`gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'`).

Together these show that `f` is close in Gaussian `L¹` to the CDF of an affine form.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-! ## A halfspace in dimension `n+1` representing the epigraph -/

/-- The halfspace `{y ∈ ℝⁿ⁺¹ | ∑ᵢ aᵢ yᵢ₊₁ - y₀ ≥ b}`, i.e. `{(z, x) | z ≤ ⟪a, x⟫ - b}`. -/
def epigraphHalfspace (a : Fin n → ℝ) (b : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | (∑ i : Fin n, a i * y (Fin.succ i)) - y 0 ≥ b}

lemma epigraphHalfspace_isHalfspace (a : Fin n → ℝ) (b : ℝ) :
    IsHalfspace (epigraphHalfspace (n := n) a b) := by
  classical
  -- Represent as `{y | ∑ j, a' j * y j ≥ b}` with `a' 0 = -1`, `a' (succ i) = a i`.
  let a' : Fin (n + 1) → ℝ := Fin.cases (-1) a
  refine ⟨a', b, ?_⟩
  ext y
  -- Reduce the sum over `Fin (n+1)` to head+tail.
  have hs :
      (∑ j : Fin (n + 1), a' j * y j) =
        (-1) * y 0 + ∑ i : Fin n, a i * y (Fin.succ i) := by
    simp [a', Fin.sum_univ_succ]
  simp [epigraphHalfspace, hs, sub_eq_add_neg, add_comm]

/-! ## Epigraph identification: `E(Φ(affine))` is a halfspace -/

lemma epigraphSet_cdfAffine_eq_epigraphHalfspace (a : Fin n → ℝ) (b : ℝ) :
    epigraphSet (n := n) (cdfAffine (n := n) a b) = epigraphHalfspace (n := n) a b := by
  classical
  ext y
  -- Expand `epigraphSet` and the definitions; use `Φ⁻¹(Φ(u)) = u`.
  simp [epigraphSet, tail0, cdfAffine, epigraphHalfspace, stdNormalCDF_quantile, sub_eq_add_neg,
    add_comm]

/-! ## The conversion lemma -/

/-- If `f : ℝⁿ → (0,1)` is measurable and `γⁿ⁺¹(E(f) △ H) ≤ 1` for the epigraph halfspace
`H = epigraphHalfspace a b`, then `‖f - Φ(⟪a, ·⟫ - b)‖_{L¹(γ)} ≤ 1`. The proof identifies the
two quantities: `γⁿ⁺¹(E(f) △ H)` equals the `L¹` distance. -/
theorem gaussianL1Distance'_cdfAffine_of_epigraph_symmDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (a : Fin n → ℝ) (b : ℝ)
    (h_symm :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (epigraphHalfspace (n := n) a b))
        ≤ (1 : ℝ)) :
    gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ (1 : ℝ) := by
  -- Rewrite the halfspace as an epigraph set and apply
  -- `gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'`.
  have hg_meas : Measurable (cdfAffine (n := n) a b) := by
    -- `x ↦ ∑ a_i*x_i - b` is measurable, then compose with `stdNormalCDF`.
    have hsum : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i - b := by
      classical
      have hterm : ∀ i : Fin n, Measurable fun x : Fin n → ℝ => a i * x i :=
        fun i => (measurable_const.mul (measurable_pi_apply i))
      have hsum' : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i := by
        classical
        refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
        · simp
        · intro i s his hmeas
          convert (hterm i).add hmeas using 1
          funext x
          simp [his]
      change Measurable
        ((fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i) + fun _ => -b)
      exact hsum'.add measurable_const
    -- `stdNormalCDF` is measurable as a (continuous) real function.
    have hCDF : Measurable stdNormalCDF := (stdNormalCDF_continuous.measurable)
    change Measurable (stdNormalCDF ∘ fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i - b)
    exact hCDF.comp hsum

  -- Strictness of the model function follows since `stdNormalCDF x ∈ (0,1)` for all `x`.
  have hg_strict : ∀ x, 0 < cdfAffine (n := n) a b x ∧ cdfAffine (n := n) a b x < 1 := by
    intro x
    refine ⟨stdNormalCDF_pos _, stdNormalCDF_lt_one _⟩

  have hEq :
      epigraphHalfspace (n := n) a b = epigraphSet (n := n) (cdfAffine (n := n) a b) := by
    simp [epigraphSet_cdfAffine_eq_epigraphHalfspace (n := n) a b]

  have hL1 :
      gaussianL1Distance' n f (cdfAffine (n := n) a b) =
        gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) (cdfAffine (n := n) a b))) := by
    symm
    simpa using
      (gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance' (n := n)
        (f := f) (g := cdfAffine (n := n) a b) hf hg_meas hf_strict hg_strict)

  have h_symm' :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (epigraphSet (n := n) (cdfAffine (n := n) a b))) ≤ 1 := by
    simpa [hEq] using h_symm
  simpa [hL1] using h_symm'

end

end Gaussian.RobustBorell
