import Grassmann.BilinearForms.PhaseKernel.IncidenceTarget
import Grassmann.BilinearForms.PhaseKernel.RobustIncidence
import Grassmann.BilinearForms.ConditionalRulingIdentification
import Grassmann.BilinearForms.Phase.SystemFromTail

/-!
# Incidence rigidity for the row-ruling marginals of a sign function

This file specializes the robust incidence-rigidity estimate (Phase J in the outline of
`Grassmann.BilinearForms.MainTheorem`) to the real row-ruling marginals of a sign function `g`.
The sign-translation incidence estimate bounds the incidence-readout error by
`phaseJSignIncidenceBound`, and the result is an explicit bound on the smaller of the
derivative energies of two distinct rulings in any direction where the rounded phases are
trivial (`min_signRowRulingDerivativeEnergy_le_of_compatiblePhaseKernel`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The family of real row-ruling marginals `u ↦ rowRulingMarginal g u` of a sign function `g`. -/
def signRowRulingMarginal {p q : ℕ} (g : MatrixSpace p q → Sign) :
    NonzeroVector p → (Fin q → F2) → ℝ :=
  fun u => rowRulingMarginal (fun T => (g T : ℝ)) u

/-- The integer family `phaseJIntegerFamily` (integer corrections of the derivatives read off
from the phases `ψ`) for the row-ruling marginals of `g` in direction `t`. -/
def phaseJSignIntegerFamily {p q : ℕ} (g : MatrixSpace p q → Sign)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle) (t : Fin q → F2) :
    NonzeroVector p → (Fin q → F2) → ℤ :=
  phaseJIntegerFamily (signRowRulingMarginal g) ψ t

/-- The incidence-error bound `|F₂ᵖ| · (N²/2 · ε + 2 · tail(g))`, where `N` is the number of
nonzero row directions, `ε` bounds the phase-model error and `tail(g)` is the
rank-at-least-two Fourier tail of `g`. -/
def phaseJSignIncidenceBound {p q : ℕ} (g : MatrixSpace p q → Sign) (ε : ℝ) : ℝ :=
  (Fintype.card (Fin p → F2) : ℝ) *
    ((Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 * ε +
      2 * highRankTail (fun T => (g T : ℝ)))

/-- If every row ruling has phase-model error at most `ε`, the incidence-readout error of the
integer family against the sign-translation target is at most `phaseJSignIncidenceBound g ε`. -/
theorem phaseJSignIncidenceReadoutError_le
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle)
    (t : Fin q → F2) (ε : ℝ)
    (hmodel : ∀ u, phaseJModelError (signRowRulingMarginal g) ψ t u ≤ ε) :
    phaseJIncidenceReadoutError (signRowRulingMarginal g) ψ t
        (signTranslationTritTarget g t) ≤
      phaseJSignIncidenceBound g ε := by
  have happrox : ∀ u, Probability.avg (fun z =>
      (additiveDerivative t (signRowRulingMarginal g u) z -
        2 * (phaseJSignIntegerFamily g ψ t u z : ℝ)) ^ 2) ≤ ε := by
    intro u
    apply le_trans
      (avg_sq_antisymmetricPhaseDerivativeIntegerCorrection_error_le
        (signRowRulingMarginal g u) (ψ u) t)
    exact hmodel u
  unfold phaseJIncidenceReadoutError phaseJSignIncidenceBound
  exact incidenceReadoutError_signTranslationTarget_le
    g (phaseJIntegerFamily (signRowRulingMarginal g) ψ t) t ε happrox

/-- Pairwise incidence rigidity for sign row-ruling marginals (Phase J). If `t ≠ 0` and every
row ruling has phase-model error at most `ε`, then for distinct rulings `u ≠ u'` the smaller of
the two derivative energies in direction `t` is at most `2ε + 8√(2B) + 72B`, where
`B = phaseJSignIncidenceBound g ε`. -/
theorem min_signRowRulingDerivativeEnergy_le_of_phaseModels
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle)
    (t : Fin q → F2) (ht : t ≠ 0) (ε : ℝ)
    (hmodel : ∀ u, phaseJModelError (signRowRulingMarginal g) ψ t u ≤ ε)
    (u u' : NonzeroVector p) (hne : u ≠ u') :
    min
        (additiveDerivativeEnergy (signRowRulingMarginal g u) t)
        (additiveDerivativeEnergy (signRowRulingMarginal g u') t) ≤
      2 * ε + 8 * Real.sqrt (2 * phaseJSignIncidenceBound g ε) +
        72 * phaseJSignIncidenceBound g ε := by
  have htarget : ∀ T s,
      signTranslationTritTarget g t T s = -1 ∨
        signTranslationTritTarget g t T s = 0 ∨
        signTranslationTritTarget g t T s = 1 := by
    intro T s
    exact signTranslationTritTarget_eq_neg_one_or_zero_or_one g t T s
  have hbounded : ∀ r z, |signRowRulingMarginal g r z| ≤ (2 : ℝ) := by
    intro r z
    exact abs_rowRulingMarginal_le_two g r z
  have henergy := min_rulingDerivativeEnergy_le_of_phaseJIncidenceError
    (signRowRulingMarginal g) ψ t ht (signTranslationTritTarget g t) htarget 2 ε
      hbounded hmodel u u' hne
  have hincidence := phaseJSignIncidenceReadoutError_le g ψ t ε hmodel
  have hincidenceNonneg :
      0 ≤ phaseJIncidenceReadoutError (signRowRulingMarginal g) ψ t
        (signTranslationTritTarget g t) := by
    unfold phaseJIncidenceReadoutError incidenceReadoutError
    apply Probability.avg_nonneg
    intro T
    exact Finset.sum_nonneg fun s _ => sq_nonneg _
  apply le_trans henergy
  gcongr
  norm_num

/-- If the derivative phases of `g` are `ρ`-close to a phase system `Ψ` and `Ψ u t = 1` for every
ruling `u`, then for `t ≠ 0` and distinct rulings `u ≠ u'` the smaller of the two derivative
energies in direction `t` is at most `2ρ + 8√(2B) + 72B`, where
`B = phaseJSignIncidenceBound g ρ`. -/
theorem min_signRowRulingDerivativeEnergy_le_of_compatiblePhaseKernel
    {p q : ℕ} (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q)
    (ρ : ℝ)
    (hclose : ∀ u t,
      phaseL2DistanceSq (signDerivativePhaseSystem g u t) (Ψ u t) < ρ)
    (t : Fin q → F2) (ht : t ≠ 0) (htKernel : ∀ u z, Ψ u t z = 1)
    (u u' : NonzeroVector p) (hne : u ≠ u') :
    min
        (additiveDerivativeEnergy (signRowRulingMarginal g u) t)
        (additiveDerivativeEnergy (signRowRulingMarginal g u') t) ≤
      2 * ρ + 8 * Real.sqrt (2 * phaseJSignIncidenceBound g ρ) +
        72 * phaseJSignIncidenceBound g ρ := by
  let ψ : NonzeroVector p → (Fin q → F2) → Circle := fun r => Ψ r t
  have hmodel : ∀ r, phaseJModelError (signRowRulingMarginal g) ψ t r ≤ ρ := by
    intro r
    have hphase :
        (fun z => Circle.exp (Real.pi *
          additiveDerivative t (signRowRulingMarginal g r) z)) =
          signDerivativePhaseSystem g r t := by
      funext z
      exact (signDerivativePhaseSystem_eq_circleExp g r t z).symm
    have hone : Ψ r t = fun _ => 1 := by
      funext z
      exact htKernel r z
    have hcloseKernel := hclose r t
    rw [hone] at hcloseKernel
    unfold phaseJModelError
    rw [hphase]
    change phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Ψ r t) +
      phaseL2DistanceSq (Ψ r t) (fun _ => 1) ≤ ρ
    rw [hone, phaseL2DistanceSq_self, add_zero]
    exact hcloseKernel.le
  exact min_signRowRulingDerivativeEnergy_le_of_phaseModels
    g ψ t ht ρ hmodel u u' hne

end
end Grassmann.BilinearForms
