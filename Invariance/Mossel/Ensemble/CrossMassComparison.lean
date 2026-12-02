import Invariance.Mossel.Ensemble.Complete
import ForMathlib.LinearAlgebra.FiniteMatrixEnergy

/-!
# Coefficients in bases for two different masses

This file compares coefficients of a function `f` on a finite type taken with respect to two
probability masses: a target mass `P` (for example a correlated block marginal) with complete
basis `E`, and a reference mass `Q` (for example a product mass) with complete basis `F`. By
completeness of `F`, the `E`-coefficients of `f` are the matrix `crossCoeffMatrix E F` applied to
its `F`-coefficients; Cauchy–Schwarz then bounds the energy of the `E`-coefficients by the
squared Frobenius norm of that matrix times `E_Q[f²]`, or times the energy of the
`F`-coefficients on a set that contains their support.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P Q : FiniteProbabilityMass Ω}

/--
The cross coefficient matrix from a complete reference basis `F` for `Q` to a complete target
basis `E` for `P`.

The entry `(a,b)` is the `P`-inner product `E_P[F_b · E_a]`.
-/
def crossCoeffMatrix
    (E : CompleteFiniteOrthonormalEnsemble P m)
    (F : CompleteFiniteOrthonormalEnsemble Q m) :
    Fin (m + 1) → Fin (m + 1) → ℝ :=
  fun a b : Fin (m + 1) =>
    P.avg fun ω : Ω => F.ensemble.basis b ω * E.ensemble.basis a ω

/-- Parseval for coefficients in a complete one-coordinate finite basis. -/
theorem coeff_energy_eq_secondMoment
    (E : CompleteFiniteOrthonormalEnsemble P m) (f : Ω → ℝ) :
    finiteVectorEnergy (E.coeff f) = P.secondMoment f := by
  calc
    finiteVectorEnergy (E.coeff f)
        =
      P.secondMoment (E.ensemble.linearEval (E.coeff f)) := by
        unfold finiteVectorEnergy
        exact (E.ensemble.secondMoment_linearEval (E.coeff f)).symm
    _ =
      P.secondMoment f := by
        rw [show E.ensemble.linearEval (E.coeff f) = f from E.reconstruct_eq f]

/--
Target coefficients are obtained from reference coefficients by applying the
cross coefficient matrix.
-/
theorem coeff_eq_finiteMatrixApply_crossCoeffMatrix
    (E : CompleteFiniteOrthonormalEnsemble P m)
    (F : CompleteFiniteOrthonormalEnsemble Q m) (f : Ω → ℝ) :
    E.coeff f = finiteMatrixApply (crossCoeffMatrix E F) (F.coeff f) := by
  classical
  funext a
  calc
    E.coeff f a
        =
      P.avg fun ω : Ω =>
        F.ensemble.linearEval (F.coeff f) ω * E.ensemble.basis a ω := by
        rw [show F.ensemble.linearEval (F.coeff f) = f from F.reconstruct_eq f]
        rfl
    _ =
      P.avg fun ω : Ω =>
        ∑ b : Fin (m + 1),
          F.coeff f b * (F.ensemble.basis b ω * E.ensemble.basis a ω) := by
        refine congrArg (FiniteProbabilityMass.avg P) ?_
        funext ω
        unfold FiniteOrthonormalEnsemble.linearEval
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring
    _ =
      ∑ b : Fin (m + 1),
        P.avg fun ω : Ω =>
          F.coeff f b * (F.ensemble.basis b ω * E.ensemble.basis a ω) := by
        exact FiniteProbabilityMass.avg_finset_sum_indexed P Finset.univ
          (fun b : Fin (m + 1) =>
            fun ω : Ω =>
              F.coeff f b * (F.ensemble.basis b ω * E.ensemble.basis a ω))
    _ =
      ∑ b : Fin (m + 1),
        crossCoeffMatrix E F a b * F.coeff f b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left]
        unfold crossCoeffMatrix
        ring
    _ =
      finiteMatrixApply (crossCoeffMatrix E F) (F.coeff f) a := by
        rfl

/--
The energy of the `E`-coefficients of `f` is at most the squared Frobenius norm of the cross
matrix times the reference second moment `E_Q[f²]`.
-/
theorem coeff_energy_le_crossMatrixEnergy_mul_secondMoment
    (E : CompleteFiniteOrthonormalEnsemble P m)
    (F : CompleteFiniteOrthonormalEnsemble Q m) (f : Ω → ℝ) :
    finiteVectorEnergy (E.coeff f)
      ≤ finiteMatrixEnergy (crossCoeffMatrix E F) * Q.secondMoment f := by
  rw [coeff_eq_finiteMatrixApply_crossCoeffMatrix E F f]
  rw [← coeff_energy_eq_secondMoment F f]
  exact finiteMatrixApply_energy_le_matrixEnergy_mul
    (crossCoeffMatrix E F) (F.coeff f)

/--
If the reference coefficients of `f` vanish outside `s`, then the energy of the target
coefficients on `t` is at most the squared Frobenius norm of the cross matrix times the energy of
the reference coefficients on `s`.
-/
theorem coeff_energyOn_le_crossMatrixEnergy_mul_coeffEnergyOn
    (E : CompleteFiniteOrthonormalEnsemble P m)
    (F : CompleteFiniteOrthonormalEnsemble Q m) (f : Ω → ℝ)
    (t s : Finset (Fin (m + 1)))
    (hzero : ∀ b : Fin (m + 1), b ∉ s → F.coeff f b = 0) :
    finiteVectorEnergyOn t (E.coeff f)
      ≤ finiteMatrixEnergy (crossCoeffMatrix E F) *
        finiteVectorEnergyOn s (F.coeff f) := by
  rw [coeff_eq_finiteMatrixApply_crossCoeffMatrix E F f]
  exact finiteMatrixApply_energyOn_le_matrixEnergy_mul_energyOn
    (crossCoeffMatrix E F) (F.coeff f) t s hzero

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
