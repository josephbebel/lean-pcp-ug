import Invariance.Mossel.Ensemble.ChangeOfBasis
import ForMathlib.LinearAlgebra.FiniteMatrixEnergy

/-!
# Coefficient comparison between complete finite bases

For two complete orthonormal bases `E` and `F` of the same finite probability space, the
coefficients of a function in `F` are obtained from its coefficients in `E` by the transition
matrix `transitionCoeff E F`, an orthogonal matrix that fixes the constant basis vector. Hence the
energy (sum of squares) of the `F`-coefficients is at most the squared Frobenius norm of the
transition matrix times the energy of the `E`-coefficients. This is used to compare coefficient
mass of a block function computed in two different one-coordinate bases.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {Ω : Type*} [Fintype Ω] {P : FiniteProbabilityMass Ω} {m : ℕ}

/-- The transition matrix from the complete basis `E` to the complete basis `F`: its `(a, b)`
entry is `E[F_a · E_b]`, the `E_b`-coefficient of `F_a`. -/
def transitionCoeff
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a b : Fin (m + 1)) : ℝ :=
  P.avg fun ω : Ω => F.ensemble.basis a ω * E.ensemble.basis b ω

theorem transitionCoeff_eq_coeff
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a : Fin (m + 1)) :
    transitionCoeff E F a = E.coeff (F.ensemble.basis a) := by
  funext b
  unfold transitionCoeff coeff
  ring

theorem transitionCoeff_linearEval_eq_basis
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a : Fin (m + 1)) :
    E.ensemble.linearEval (transitionCoeff E F a) = F.ensemble.basis a := by
  rw [transitionCoeff_eq_coeff E F a]
  exact E.reconstruct_eq (F.ensemble.basis a)

theorem transitionCoeff_zero_row
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (b : Fin (m + 1)) :
    transitionCoeff E F 0 b = if b = 0 then 1 else 0 := by
  unfold transitionCoeff
  have hF0 := congrFun F.ensemble.basis_zero
  calc
    P.avg (fun ω : Ω => F.ensemble.basis 0 ω * E.ensemble.basis b ω)
        = P.avg (E.ensemble.basis b) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext ω
          rw [hF0 ω]
          ring
    _ = if b = 0 then 1 else 0 := E.ensemble.avg_basis b

theorem transitionCoeff_zero_column
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a : Fin (m + 1)) :
    transitionCoeff E F a 0 = if a = 0 then 1 else 0 := by
  unfold transitionCoeff
  have hE0 := congrFun E.ensemble.basis_zero
  calc
    P.avg (fun ω : Ω => F.ensemble.basis a ω * E.ensemble.basis 0 ω)
        = P.avg (F.ensemble.basis a) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext ω
          rw [hE0 ω]
          ring
    _ = if a = 0 then 1 else 0 := F.ensemble.avg_basis a

theorem transitionCoeff_row_orthonormal
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a b : Fin (m + 1)) :
    (∑ r : Fin (m + 1), transitionCoeff E F a r * transitionCoeff E F b r)
      =
    if a = b then 1 else 0 := by
  classical
  calc
    (∑ r : Fin (m + 1), transitionCoeff E F a r * transitionCoeff E F b r)
        =
      P.avg (fun ω : Ω =>
        E.ensemble.linearEval (transitionCoeff E F a) ω *
          E.ensemble.linearEval (transitionCoeff E F b) ω) := by
        exact (E.ensemble.avg_linearEval_mul_linearEval
          (transitionCoeff E F a) (transitionCoeff E F b)).symm
    _ =
      P.avg (fun ω : Ω => F.ensemble.basis a ω * F.ensemble.basis b ω) := by
        rw [transitionCoeff_linearEval_eq_basis E F a,
          transitionCoeff_linearEval_eq_basis E F b]
    _ = if a = b then 1 else 0 := F.ensemble.orthonormal a b

theorem transitionCoeff_column_orthonormal
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a b : Fin (m + 1)) :
    (∑ r : Fin (m + 1), transitionCoeff E F r a * transitionCoeff E F r b)
      =
    if a = b then 1 else 0 := by
  classical
  calc
    (∑ r : Fin (m + 1), transitionCoeff E F r a * transitionCoeff E F r b)
        =
      ∑ r : Fin (m + 1), transitionCoeff F E a r * transitionCoeff F E b r := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        have ha :
            P.avg (fun ω : Ω => F.ensemble.basis r ω * E.ensemble.basis a ω)
              =
            P.avg (fun ω : Ω => E.ensemble.basis a ω * F.ensemble.basis r ω) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext ω
          ring
        have hb :
            P.avg (fun ω : Ω => F.ensemble.basis r ω * E.ensemble.basis b ω)
              =
            P.avg (fun ω : Ω => E.ensemble.basis b ω * F.ensemble.basis r ω) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext ω
          ring
        unfold transitionCoeff
        rw [ha, hb]
    _ = if a = b then 1 else 0 :=
        transitionCoeff_row_orthonormal F E a b

/--
The transition matrix between two complete finite bases is an orthogonal
change of basis preserving the constant basis vector.
-/
def transitionOrthogonalMatrix
    (E F : CompleteFiniteOrthonormalEnsemble P m) :
    ConstantPreservingOrthogonalMatrix m where
  coeff := transitionCoeff E F
  zero_row := transitionCoeff_zero_row E F
  row_orthonormal := transitionCoeff_row_orthonormal E F
  column_orthonormal := transitionCoeff_column_orthonormal E F

theorem changeBasis_transitionOrthogonalMatrix_basis
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (a : Fin (m + 1)) :
    (E.ensemble.changeBasis (transitionOrthogonalMatrix E F)).basis a =
      F.ensemble.basis a := by
  exact transitionCoeff_linearEval_eq_basis E F a

/--
One-coordinate coefficient transport between two complete finite bases.

The coefficient vector of `f` in the target basis `F` is the transition matrix
from `E` to `F` applied to the coefficient vector of `f` in the source basis
`E`.
-/
theorem coeff_eq_sum_transitionCoeff_mul
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (f : Ω → ℝ) (a : Fin (m + 1)) :
    F.coeff f a =
      ∑ b : Fin (m + 1), transitionCoeff E F a b * E.coeff f b := by
  classical
  calc
    F.coeff f a
        =
      P.avg fun ω : Ω =>
        E.ensemble.linearEval (E.coeff f) ω * F.ensemble.basis a ω := by
        unfold coeff
        change
          P.avg (fun ω : Ω => f ω * F.ensemble.basis a ω) =
            P.avg (fun ω : Ω =>
              E.ensemble.linearEval (E.coeff f) ω *
                F.ensemble.basis a ω)
        refine congrArg (FiniteProbabilityMass.avg P) ?_
        funext ω
        have hfω : E.ensemble.linearEval (E.coeff f) ω = f ω := by
          simpa [reconstruct] using E.reconstruct_apply f ω
        rw [← hfω]
    _ =
      P.avg fun ω : Ω =>
        E.ensemble.linearEval (E.coeff f) ω *
          E.ensemble.linearEval (E.coeff (F.ensemble.basis a)) ω := by
        refine congrArg (FiniteProbabilityMass.avg P) ?_
        funext ω
        have haω :
            E.ensemble.linearEval (E.coeff (F.ensemble.basis a)) ω =
              F.ensemble.basis a ω := by
          simpa [reconstruct] using
            E.reconstruct_apply (F.ensemble.basis a) ω
        rw [← haω]
    _ =
      ∑ b : Fin (m + 1),
        E.coeff f b * E.coeff (F.ensemble.basis a) b :=
        E.ensemble.avg_linearEval_mul_linearEval
          (E.coeff f) (E.coeff (F.ensemble.basis a))
    _ =
      ∑ b : Fin (m + 1), transitionCoeff E F a b * E.coeff f b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        unfold transitionCoeff coeff
        ring

theorem coeff_eq_finiteMatrixApply_transitionCoeff
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (f : Ω → ℝ) :
    F.coeff f = finiteMatrixApply (transitionCoeff E F) (E.coeff f) := by
  funext a
  exact coeff_eq_sum_transitionCoeff_mul E F f a

/--
Energy comparison for one-coordinate coefficients under an arbitrary complete
finite basis change.  The constant is explicit: the squared Frobenius energy
of the transition matrix.
-/
theorem coeff_energy_le_transitionEnergy_mul
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (f : Ω → ℝ) :
    finiteVectorEnergy (F.coeff f)
      ≤ finiteMatrixEnergy (transitionCoeff E F) *
        finiteVectorEnergy (E.coeff f) := by
  rw [coeff_eq_finiteMatrixApply_transitionCoeff E F f]
  exact finiteMatrixApply_energy_le_matrixEnergy_mul
    (transitionCoeff E F) (E.coeff f)

/--
The bound of `coeff_energy_le_transitionEnergy_mul` when the `E`-coefficients of `f` vanish
outside `s`: the right side uses only the energy of the `E`-coefficients on `s`.
-/
theorem coeff_energy_le_transitionEnergy_mul_energyOn
    (E F : CompleteFiniteOrthonormalEnsemble P m)
    (f : Ω → ℝ) (s : Finset (Fin (m + 1)))
    (hzero : ∀ b : Fin (m + 1), b ∉ s → E.coeff f b = 0) :
    finiteVectorEnergy (F.coeff f)
      ≤ finiteMatrixEnergy (transitionCoeff E F) *
        finiteVectorEnergyOn s (E.coeff f) := by
  rw [coeff_eq_finiteMatrixApply_transitionCoeff E F f]
  exact finiteMatrixApply_energy_le_matrixEnergy_mul_energyOn
    (transitionCoeff E F) (E.coeff f) s hzero

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
