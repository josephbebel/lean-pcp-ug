import Gaussian.RobustBorell.Section6.SymmDiffSharpCore
import Gaussian.RobustBorell.Section6.SharpHypothesisDefs
import Gaussian.RobustBorell.PerLevel.PoincareGMT
import Gaussian.RobustBorell.PerLevel.SetLevelFromGMT

/-!
# Sufficient conditions for the sharp Section 6 symmetric-difference hypothesis

Each theorem derives `Section6SharpSymmDiffHypothesis f ρ δ r` (Section 6 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*) from a per-level Poincaré-type inequality
`γ({f > u} △ B) ≤ (1/(1-ρ)) · (boundary term of {f > u})` for halfspaces `B`, together with a
bound by `(1 - ρ) * section6Eta²` on the integral over levels of the boundary term (for the coarea
form) or on `E‖∇f‖` (for the other forms). The per-level inequality is taken in one of several
forms: with an arbitrary perimeter term, with the Gaussian perimeter, or with the boundary
functional of a Gaussian test field (pointwise in `u`, almost everywhere in `u`, or with a field
depending on the halfspace), or from a set-level inequality.

The set-level forms used in the last two theorems are refuted in
`Gaussian.RobustBorell.not_setLevelPoincareGMTBoundaryFunctional` and
`Gaussian.RobustBorell.not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range`,
so those two theorems are vacuous.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- `Section6SharpSymmDiffHypothesis` from an integrable perimeter term `P(u)` with
`γ({f > u} △ B) ≤ P(u) / (1 - ρ)` for almost every level `u ∈ (0,1]` and every halfspace `B`, and
`∫_{(0,1]} P ≤ (1 - ρ) * section6Eta²`. -/
theorem section6SharpSymmDiffHypothesis_of_gmt_coarea
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (perimeterTerm : ℝ → ℝ)
    (hper_intg :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        MeasureTheory.IntegrableOn perimeterTerm (Set.Ioc (0 : ℝ) 1))
    (hperlevel_poincare_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ => (1 / (1 - ρ)) * perimeterTerm u))
    (hcoarea_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in Set.Ioc (0 : ℝ) 1, perimeterTerm u) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  intro t ht a b
  exact section6_hsymm_sharp_from_gmt_coarea (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (hρ := hρ)
    (perimeterTerm := perimeterTerm)
    (hper_intg := hper_intg)
    (hperlevel_poincare_ae := hperlevel_poincare_ae)
    (hcoarea_budget := hcoarea_budget)
    t ht a b

/-- `Section6SharpSymmDiffHypothesis` for a `C³` function `f` with values in `[0,1]`, from the
per-level bound `γ({f > u} △ B) ≤ Per_γ({f > u}) / (1 - ρ)` for almost every `u ∈ (0,1]` and the
bound `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`, via the coarea formula. -/
theorem section6SharpSymmDiffHypothesis_of_strictCoarea_profile
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hperlevel_poincare_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - ρ)) *
              (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal))
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  intro t ht a b
  exact section6_hsymm_sharp_from_strictCoarea_profile (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas)
    (hf_smooth := hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞)))
    (hf01 := hf_range)
    (hf_grad_int := hf_grad_int)
    (hperlevel_poincare_ae := hperlevel_poincare_ae t ht)
    (hgrad_budget := hgrad_budget t ht)
    a b

/-- `Section6SharpSymmDiffHypothesis` from the pointwise per-level inequality
`PerLevelPoincareGMTBoundaryFunctional f ρ F` for one Gaussian test field `F`, and the gradient
bound `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`. -/
theorem section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hperlevel :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctional (n := n) f ρ F)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  intro t ht a b
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctional
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas)
    (hf_smooth := hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞)))
    (hf01 := hf_range)
    (hf_grad_int := hf_grad_int)
    (F := F)
    (hperlevel := hperlevel t ht)
    (hgrad_budget := hgrad_budget t ht)
    a b

/-- As `section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctional`, with the
per-level inequality required only for almost every level
(`PerLevelPoincareGMTBoundaryFunctionalAE`). -/
theorem section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAE
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hperlevel_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctionalAE (n := n) f ρ F)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  intro t ht a b
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAE
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas)
    (hf_smooth := hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞)))
    (hf01 := hf_range)
    (hf_grad_int := hf_grad_int)
    (F := F)
    (hperlevel_ae := hperlevel_ae t ht)
    (hgrad_budget := hgrad_budget t ht)
    a b

/-- As `section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAE`, with the
test field allowed to depend on the halfspace
(`PerLevelPoincareGMTBoundaryFunctionalAEExistsField`). -/
theorem section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hperlevel_ae_exists :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctionalAEExistsField (n := n) f ρ)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  intro t ht a b
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas)
    (hf_smooth := hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞)))
    (hf01 := hf_range)
    (hf_grad_int := hf_grad_int)
    (hperlevel_ae_exists := hperlevel_ae_exists t ht)
    (hgrad_budget := hgrad_budget t ht)
    a b

/-- `Section6SharpSymmDiffHypothesis` from the set-level inequality
`SetLevelPoincareGMTBoundaryFunctional ρ F`. That hypothesis is false
(`not_setLevelPoincareGMTBoundaryFunctional`), so this theorem is vacuous. -/
theorem section6SharpSymmDiffHypothesis_of_setLevelPoincareGMTBoundaryFunctional
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (F : GaussianTestField n)
    (hset : SetLevelPoincareGMTBoundaryFunctional (n := n) ρ F)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  refine section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAE
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_range := hf_range)
    (hf_grad_int := hf_grad_int) (F := F) ?_ hgrad_budget
  · intro t ht
    exact perLevelPoincareGMTBoundaryFunctionalAE_of_setLevel
      (n := n) (f := f) (ρ := ρ) (F := F) (hf_meas := hf_meas) hset

/-- `Section6SharpSymmDiffHypothesis` from the set-level inequality on the superlevel sets of `f`,
`SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels f ρ`. That hypothesis is false for
`[0,1]`-valued `f`
(`not_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels_of_range`), so this theorem is
vacuous. -/
theorem section6SharpSymmDiffHypothesis_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hset_super :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels (n := n) f ρ)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffHypothesis (n := n) f ρ δ r := by
  refine section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
    (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf_range := hf_range)
    (hf_grad_int := hf_grad_int) ?_ hgrad_budget
  · intro t ht
    exact perLevelPoincareGMTBoundaryFunctionalAEExistsField_of_setLevelOnSuperlevels
      (n := n) (f := f) (ρ := ρ) (hset := hset_super t ht)

end Gaussian.RobustBorell
