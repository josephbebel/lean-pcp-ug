import Grassmann.BilinearForms.PhaseKernel.ActiveRuling
import Grassmann.BilinearForms.PhaseKernel.IntegerLifting

/-!
# Pairwise derivative-energy bound from incidence rigidity

This file combines integer lifting of circle phases, antisymmetrization along the translation
direction, and stable incidence rigidity (Phase J in the outline of
`Grassmann.BilinearForms.MainTheorem`). The result,
`min_rulingDerivativeEnergy_le_of_phaseJIncidenceError`, turns circle-phase model errors for the
derivatives of real ruling phases into a bound on the smaller of the derivative energies of any
two distinct rulings.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The integer family `r ↦ antisymmetricPhaseDerivativeIntegerCorrection (a r) (ψ r) t`: for each
ruling `r`, the antisymmetrized integer corrections of the derivative `Δ_t (a r)` against the model
phases `ψ r`. -/
def phaseJIntegerFamily {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle)
    (t : Fin q → F2) (r : NonzeroVector p) (z : Fin q → F2) : ℤ :=
  antisymmetricPhaseDerivativeIntegerCorrection (a r) (ψ r) t z

/-- The model error of ruling `r`: the squared phase distance between `e^{iπ Δ_t (a r)}` and the
model `ψ r`, plus the squared phase distance between `ψ r` and `1`. It bounds the squared error
of the integer lift (`avg_sq_antisymmetricPhaseDerivativeIntegerCorrection_error_le`). -/
def phaseJModelError {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle)
    (t : Fin q → F2) (r : NonzeroVector p) : ℝ :=
  phaseL2DistanceSq
      (fun z => Circle.exp (Real.pi *
        additiveDerivative t (a r) z)) (ψ r) +
    phaseL2DistanceSq (ψ r) (fun _ => 1)

/-- The incidence-readout error (`incidenceReadoutError`) of the integer family
`phaseJIntegerFamily a ψ t` against a target readout. -/
def phaseJIncidenceReadoutError {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle)
    (t : Fin q → F2)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ) : ℝ :=
  incidenceReadoutError (phaseJIntegerFamily a ψ t) target

/-- Pairwise incidence rigidity for real ruling phases. Let `t ≠ 0`, let `|a r z| ≤ A`, let every
ruling have model error at most `ε`, and let the target take values in `{-1, 0, 1}`. Then for
distinct rulings `u ≠ u'`, the smaller of the two derivative energies in direction `t` is at most
`2ε + 8√(2B) + 8(A + 1)² B`, where `B` is the incidence-readout error of the integer family. -/
theorem min_rulingDerivativeEnergy_le_of_phaseJIncidenceError
    {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (ψ : NonzeroVector p → (Fin q → F2) → Circle)
    (t : Fin q → F2) (ht : t ≠ 0)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ)
    (htarget : ∀ T s, target T s = -1 ∨ target T s = 0 ∨ target T s = 1)
    (A ε : ℝ) (hbounded : ∀ r z, |a r z| ≤ A)
    (hmodel : ∀ r, phaseJModelError a ψ t r ≤ ε)
    (u u' : NonzeroVector p) (hne : u ≠ u') :
    min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
      2 * ε + 8 * Real.sqrt (2 * phaseJIncidenceReadoutError a ψ t target) +
        8 * (A + 1) ^ 2 * phaseJIncidenceReadoutError a ψ t target := by
  have hantisymmetric : ∀ r z,
      phaseJIntegerFamily a ψ t r (z + t) = -phaseJIntegerFamily a ψ t r z := by
    intro r z
    exact antisymmetricPhaseDerivativeIntegerCorrection_translate_self
      (a r) (ψ r) t ht z
  have hbound : ∀ r z, |(phaseJIntegerFamily a ψ t r z : ℝ)| ≤ A + 1 := by
    intro r z
    exact abs_antisymmetricPhaseDerivativeIntegerCorrection_le
      (a r) (ψ r) A (hbounded r) t z
  have happrox : ∀ r, Probability.avg (fun z =>
      (additiveDerivative t (a r) z -
        2 * (phaseJIntegerFamily a ψ t r z : ℝ)) ^ 2) ≤ ε := by
    intro r
    apply le_trans
      (avg_sq_antisymmetricPhaseDerivativeIntegerCorrection_error_le (a r) (ψ r) t)
    exact hmodel r
  have henergy := min_additiveDerivativeEnergy_le_of_bounded_incidenceReadoutError
    a (phaseJIntegerFamily a ψ t) t hantisymmetric target htarget (A + 1) ε hbound
      happrox u u' hne
  unfold phaseJIncidenceReadoutError
  exact henergy

end
end Grassmann.BilinearForms
