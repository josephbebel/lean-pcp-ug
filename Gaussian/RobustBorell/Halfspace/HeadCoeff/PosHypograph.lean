import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.Halfspace.FlipHead
import Gaussian.RobustBorell.Halfspace.HeadCoeff.Neg

/-!
# Hypograph analogue of the head-sign lemma

For the hypograph set `H(f) = {(z, x) : Φ⁻¹(f(x)) ≤ z}`, a half-space close enough to `H(f)` in
Gaussian symmetric difference has positive head coefficient
(`head_coeff_pos_of_hypograph_symmDiff_small`). The proof flips the head coordinate and replaces
`f` by `1 - f`, which reduces it to the epigraph lemma
`head_coeff_neg_of_epigraph_symmDiff_small`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- Flipping the head coefficient twice gives back the normal. -/
lemma flipHeadNormal_involutive
    (w : Fin (n + 1) → ℝ) :
    flipHeadNormal (n := n) (flipHeadNormal (n := n) w) = w := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [flipHeadNormal]
  · simp [flipHeadNormal, hi]

/-- If `f` takes values in `[ε0, 1 - ε0]` and `γ(H(f) △ H(w,c)) ≤ ε < ε0` for the hypograph
`H(f)` and a half-space `H(w,c)`, then `0 < w 0`. -/
theorem head_coeff_pos_of_hypograph_symmDiff_small
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ) (hε : ε < ε0)
    (hclose :
      gaussianMeasure' (n + 1)
        (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    0 < w 0 := by
  have hf_one_interior : ∀ x, ε0 ≤ (1 - f x) ∧ 1 - f x ≤ 1 - ε0 := by
    intro x
    have hx := hf_interior x
    constructor <;> linarith
  have hpreE :
      (flipHead (n := n)) ⁻¹' (epigraphSet (n := n) (fun x => 1 - f x)) =
        hypographSet (n := n) f := by
    simpa using
      flipHead_preimage_epigraphSet_one_sub_eq_hypographSet
        (n := n) (f := f) (fun x => by
          have hx := hf_interior x
          constructor <;> linarith [hε0_pos, hx.1, hx.2])
  have hpreH :
      (flipHead (n := n)) ⁻¹' (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c) =
        halfspaceSet (n := n + 1) w c := by
    calc
      (flipHead (n := n)) ⁻¹' (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c)
          =
        halfspaceSet (n := n + 1)
          (flipHeadNormal (n := n) (flipHeadNormal (n := n) w)) c := by
            simpa using
              preimage_flipHead_halfspaceSet
                (n := n) (w := flipHeadNormal (n := n) w) (c := c)
      _ = halfspaceSet (n := n + 1) w c := by
            simp [flipHeadNormal_involutive]
  have hpre_symm :
      (flipHead (n := n)) ⁻¹'
          (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
            (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c)) =
        symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w c) := by
    ext y
    simp [hpreE, hpreH]
  have hmeas_symm :
      MeasurableSet
        (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
          (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c)) := by
    refine (measurableSet_epigraphSet (n := n) (f := fun x => 1 - f x) ?_).symmDiff ?_
    · exact measurable_const.sub hf_meas
    · unfold halfspaceSet
      have hlin : Measurable fun x : Fin (n + 1) → ℝ =>
          ∑ i : Fin (n + 1), flipHeadNormal (n := n) w i * x i := by
        refine Finset.measurable_sum _ (fun i _ => ?_)
        exact measurable_const.mul (measurable_pi_apply i)
      exact measurableSet_Ici.preimage hlin
  have hclose_pre :
      gaussianMeasure' (n + 1)
        ((flipHead (n := n)) ⁻¹'
          (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
            (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c))) ≤ ε := by
    simpa [hpre_symm] using hclose
  have hflip :
      gaussianMeasure' (n + 1)
        ((flipHead (n := n)) ⁻¹'
          (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
            (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c))) =
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
          (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c)) := by
    exact
      gaussianMeasure'_preimage_flipHead
        (n := n)
        (S := symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
          (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c))
        hmeas_symm
  have hclose_epi :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
          (halfspaceSet (n := n + 1) (flipHeadNormal (n := n) w) c)) ≤ ε := by
    rw [← hflip]
    exact hclose_pre
  have hhead_neg :
      flipHeadNormal (n := n) w 0 < 0 :=
    head_coeff_neg_of_epigraph_symmDiff_small
      (n := n) (ε0 := ε0) hε0_pos
      (f := fun x => 1 - f x)
      (hf_meas := measurable_const.sub hf_meas)
      (hf_interior := hf_one_interior)
      (w := flipHeadNormal (n := n) w) (c := c)
      (ε := ε) hε hclose_epi
  have : 0 < w 0 := by
    simpa [flipHeadNormal] using hhead_neg
  exact this

end OneFunc

end

end Gaussian.RobustBorell
