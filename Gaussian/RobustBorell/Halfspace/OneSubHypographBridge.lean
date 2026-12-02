import Gaussian.RobustBorell.Halfspace.HypographShiftZero
import Gaussian.RobustBorell.Halfspace.FlipHead
import Gaussian.RobustBorell.Epigraph.FlipHead

/-!
# From the epigraph of `1 - f` to an affine CDF close to `f`

If the epigraph `E(1 - f) = {x | x₀ ≤ Φ⁻¹(1 - f(x₁, …, xₙ))}` is close in Gaussian measure to a
median halfspace whose head coefficient `w 0` is nonpositive, then flipping the head coordinate
gives a halfspace with nonnegative head coefficient that is equally close to the hypograph
`hypographSet f`. The hypograph case,
`exists_cdfAffine_shiftZero_of_hypograph_halfspace_symmDiff_slack_of_head_nonneg`, then gives an
affine CDF `x ↦ Φ(⟨a,x⟩)` close to `f` in `L¹`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

private lemma flipHeadNormal_involutive'
    (w : Fin (n + 1) → ℝ) :
    flipHeadNormal (n := n) (flipHeadNormal (n := n) w) = w := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [flipHeadNormal]
  · simp [flipHeadNormal, hi]

/-- Let `0 < f < 1` be measurable and let `{⟨w, y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian
measure `1/2` with `w 0 ≤ 0`. If its symmetric difference with the epigraph `E(1 - f)` has
Gaussian measure at most `ε`, then for every `τ > 0` there is `a` with
`‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ ε + τ`. -/
theorem exists_cdfAffine_shiftZero_of_epigraph_one_sub_halfspace_symmDiff_slack_of_head_nonpos
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 ≤ 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε τ : ℝ) (hτ : 0 < τ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
            (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε + τ := by
  let w' : Fin (n + 1) → ℝ := flipHeadNormal (n := n) w
  have hw'0 : 0 ≤ w' 0 := by
    simpa [w', flipHeadNormal] using neg_nonneg.mpr hw0
  have hμ' : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w' c) = (1 / 2 : ℝ) := by
    have hpre :
        (flipHead (n := n)) ⁻¹' (halfspaceSet (n := n + 1) w c) =
          halfspaceSet (n := n + 1) w' c := by
      simpa [w'] using
        (preimage_flipHead_halfspaceSet (n := n) (w := w) (c := c))
    have hmeas : MeasurableSet (halfspaceSet (n := n + 1) w c) := by
      classical
      unfold halfspaceSet
      refine measurableSet_le measurable_const ?_
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact measurable_const.mul (measurable_pi_apply i)
    have hflip :=
      gaussianMeasure'_preimage_flipHead
        (n := n) (S := halfspaceSet (n := n + 1) w c) hmeas
    simpa [hpre] using hflip.trans hμ
  have hflipE :
      (flipHead (n := n)) ⁻¹' (epigraphSet (n := n) (fun x => 1 - f x)) =
        hypographSet (n := n) f := by
    simpa using
      (flipHead_preimage_epigraphSet_one_sub_eq_hypographSet
        (n := n) (f := f) hf_strict)
  have hpreH :
      (flipHead (n := n)) ⁻¹' (halfspaceSet (n := n + 1) w c) =
        halfspaceSet (n := n + 1) w' c := by
    simpa [w'] using
      (preimage_flipHead_halfspaceSet (n := n) (w := w) (c := c))
  have hsymm' :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w' c)) ≤ ε := by
    have hpre_symm :
        (flipHead (n := n)) ⁻¹'
            (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
              (halfspaceSet (n := n + 1) w c)) =
          symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w' c) := by
      ext y
      simp [hflipE, hpreH]
    have hmeas :
        MeasurableSet
          (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
            (halfspaceSet (n := n + 1) w c)) := by
      refine
        (measurableSet_epigraphSet (n := n) (f := fun x => 1 - f x)
          (measurable_const.sub hf_meas)).symmDiff ?_
      classical
      unfold halfspaceSet
      refine measurableSet_le measurable_const ?_
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact measurable_const.mul (measurable_pi_apply i)
    have hflip :=
      gaussianMeasure'_preimage_flipHead
        (n := n)
        (S := symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
          (halfspaceSet (n := n + 1) w c))
        hmeas
    simpa [hpre_symm] using hflip.trans_le h_symm
  exact
    exists_cdfAffine_shiftZero_of_hypograph_halfspace_symmDiff_slack_of_head_nonneg
      (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
      (w := w') (c := c) hw'0 (hμ := hμ') (ε := ε) (τ := τ) hτ hsymm'

end OneFunc

end

end Gaussian.RobustBorell
