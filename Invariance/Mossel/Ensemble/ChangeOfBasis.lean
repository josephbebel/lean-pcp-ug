import Invariance.Mossel.Ensemble.Complete

/-!
# Orthogonal coefficient changes of finite orthonormal ensembles

The singular-value-decomposition (SVD) step in the proof of Theorem 6.3 of Mossel, "Gaussian
bounds for noise correlation of functions", replaces a one-coordinate orthonormal basis by an
orthogonal linear combination of that basis. This file proves the coefficient algebra: an
orthogonal matrix whose first row is the constant coefficient vector turns a finite orthonormal
ensemble into another one with the same constant element.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/--
An orthogonal matrix on `Fin (m+1)` whose row `0` is the constant coefficient vector `e₀`.

Row orthonormality is the hypothesis that preserves one-coordinate orthonormality; column
orthonormality gives the inverse change of basis. In the SVD step of Mossel's Theorem 6.3 the
matrix comes from the singular vectors (`Invariance.Mossel.MIST.Pair.FiniteSVD`).
-/
structure ConstantPreservingOrthogonalMatrix (m : ℕ) where
  coeff : Fin (m + 1) → Fin (m + 1) → ℝ
  zero_row : ∀ b : Fin (m + 1), coeff 0 b = if b = 0 then 1 else 0
  row_orthonormal :
    ∀ a b : Fin (m + 1),
      (∑ r : Fin (m + 1), coeff a r * coeff b r) =
        if a = b then 1 else 0
  column_orthonormal :
    ∀ a b : Fin (m + 1),
      (∑ r : Fin (m + 1), coeff r a * coeff r b) =
        if a = b then 1 else 0

namespace ConstantPreservingOrthogonalMatrix

variable {m : ℕ} (U : ConstantPreservingOrthogonalMatrix m)

@[simp]
theorem coeff_zero_zero : U.coeff 0 0 = 1 := by
  simpa using U.zero_row 0

theorem coeff_zero_ne {a : Fin (m + 1)} (ha : a ≠ 0) :
    U.coeff 0 a = 0 := by
  simpa [ha] using U.zero_row a

theorem coeff_ne_zero_zero {a : Fin (m + 1)} (ha : a ≠ 0) :
    U.coeff a 0 = 0 := by
  have hrow := U.row_orthonormal a 0
  have hsum :
      (∑ r : Fin (m + 1), U.coeff a r * U.coeff 0 r) =
        U.coeff a 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [U.coeff_zero_zero]
      ring
    · intro r _hr hr
      rw [U.coeff_zero_ne hr]
      ring
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ 0))
  rw [hsum] at hrow
  simpa [ha] using hrow

end ConstantPreservingOrthogonalMatrix

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω}

/-- The coefficient vector selecting the constant basis element evaluates to `1`. -/
theorem linearEval_single_zero
    (E : FiniteOrthonormalEnsemble P m) :
    E.linearEval (fun a : Fin (m + 1) => if a = 0 then 1 else 0) =
      fun _ω : Ω => 1 := by
  funext ω
  unfold linearEval
  rw [Finset.sum_eq_single 0]
  · simp [E.basis_zero]
  · intro a _ha ha
    by_cases h : a = 0
    · exact False.elim (ha h)
    · simp [h]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ 0))

/--
Apply a constant-preserving orthogonal coefficient matrix to an orthonormal
ensemble.
-/
def changeBasis
    (E : FiniteOrthonormalEnsemble P m)
    (U : ConstantPreservingOrthogonalMatrix m) :
    FiniteOrthonormalEnsemble P m where
  basis a := E.linearEval (U.coeff a)
  basis_zero := by
    calc
      E.linearEval (U.coeff 0)
          =
        E.linearEval (fun a : Fin (m + 1) => if a = 0 then 1 else 0) := by
          refine congrArg E.linearEval ?_
          funext a
          exact U.zero_row a
      _ = fun _ω : Ω => 1 := E.linearEval_single_zero
  orthonormal := by
    intro a b
    calc
      P.avg (fun ω : Ω =>
          E.linearEval (U.coeff a) ω * E.linearEval (U.coeff b) ω)
          =
        ∑ r : Fin (m + 1), U.coeff a r * U.coeff b r :=
          E.avg_linearEval_mul_linearEval (U.coeff a) (U.coeff b)
      _ = if a = b then 1 else 0 := U.row_orthonormal a b

/-- Changing basis preserves the constant basis vector pointwise. -/
@[simp]
theorem changeBasis_basis_zero
    (E : FiniteOrthonormalEnsemble P m)
    (U : ConstantPreservingOrthogonalMatrix m) :
    (E.changeBasis U).basis 0 = fun _ω : Ω => 1 :=
  (E.changeBasis U).basis_zero

/--
Evaluating in the changed basis with coefficient vector `c'` is the same as
evaluating in the old basis with coefficients obtained by multiplying by the
change-of-basis matrix.
-/
theorem changeBasis_linearEval
    (E : FiniteOrthonormalEnsemble P m)
    (U : ConstantPreservingOrthogonalMatrix m)
    (c' : Fin (m + 1) → ℝ) :
    (E.changeBasis U).linearEval c' =
      E.linearEval (fun s : Fin (m + 1) =>
        ∑ a : Fin (m + 1), c' a * U.coeff a s) := by
  funext ω
  unfold linearEval changeBasis
  calc
    (∑ a : Fin (m + 1),
        c' a * (∑ s : Fin (m + 1), U.coeff a s * E.basis s ω))
        =
      ∑ a : Fin (m + 1), ∑ s : Fin (m + 1),
        c' a * (U.coeff a s * E.basis s ω) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
    _ =
      ∑ s : Fin (m + 1), ∑ a : Fin (m + 1),
        c' a * (U.coeff a s * E.basis s ω) := by
        rw [Finset.sum_comm]
    _ =
      ∑ s : Fin (m + 1),
        (∑ a : Fin (m + 1), c' a * U.coeff a s) * E.basis s ω := by
        refine Finset.sum_congr rfl ?_
        intro s _hs
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring

/--
The transpose coefficients invert the changed basis, using the column
orthonormality of the coefficient matrix.
-/
theorem changeBasis_linearEval_inverseCoeff
    (E : FiniteOrthonormalEnsemble P m)
    (U : ConstantPreservingOrthogonalMatrix m)
    (c : Fin (m + 1) → ℝ) :
    (E.changeBasis U).linearEval
        (fun a : Fin (m + 1) =>
          ∑ r : Fin (m + 1), c r * U.coeff a r)
      =
    E.linearEval c := by
  rw [E.changeBasis_linearEval U]
  refine congrArg E.linearEval ?_
  funext s
  calc
    (∑ a : Fin (m + 1),
        (∑ r : Fin (m + 1), c r * U.coeff a r) * U.coeff a s)
        =
      ∑ a : Fin (m + 1), ∑ r : Fin (m + 1),
        (c r * U.coeff a r) * U.coeff a s := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]
    _ =
      ∑ r : Fin (m + 1), ∑ a : Fin (m + 1),
        (c r * U.coeff a r) * U.coeff a s := by
        rw [Finset.sum_comm]
    _ =
      ∑ r : Fin (m + 1),
        c r * (∑ a : Fin (m + 1), U.coeff a r * U.coeff a s) := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring
    _ =
      ∑ r : Fin (m + 1), c r * (if r = s then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        rw [U.column_orthonormal r s]
    _ = c s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _hr hrs
          simp [hrs]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ s))

end FiniteOrthonormalEnsemble

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω}

/-- Apply a constant-preserving orthogonal coefficient matrix to a complete ensemble. -/
def changeBasis
    (E : CompleteFiniteOrthonormalEnsemble P m)
    (U : ConstantPreservingOrthogonalMatrix m) :
    CompleteFiniteOrthonormalEnsemble P m where
  ensemble := E.ensemble.changeBasis U
  complete := by
    intro f
    let oldCoeff : Fin (m + 1) → ℝ := E.coeff f
    have hnewCoeff :
        ∀ a : Fin (m + 1),
          P.avg (fun ω : Ω =>
              f ω * (E.ensemble.changeBasis U).basis a ω)
            =
          ∑ r : Fin (m + 1), oldCoeff r * U.coeff a r := by
      intro a
      have hf : E.ensemble.linearEval oldCoeff = f := by
        change E.ensemble.linearEval (E.coeff f) = f
        exact E.complete f
      calc
        P.avg (fun ω : Ω =>
            f ω * (E.ensemble.changeBasis U).basis a ω)
            =
          P.avg (fun ω : Ω =>
            E.ensemble.linearEval oldCoeff ω *
              E.ensemble.linearEval (U.coeff a) ω) := by
            refine congrArg (FiniteProbabilityMass.avg P) ?_
            funext ω
            rw [← congrFun hf ω]
            rfl
        _ = ∑ r : Fin (m + 1), oldCoeff r * U.coeff a r :=
            E.ensemble.avg_linearEval_mul_linearEval oldCoeff (U.coeff a)
    calc
      (E.ensemble.changeBasis U).linearEval
          (fun a : Fin (m + 1) =>
            P.avg (fun ω : Ω =>
              f ω * (E.ensemble.changeBasis U).basis a ω))
          =
        (E.ensemble.changeBasis U).linearEval
          (fun a : Fin (m + 1) =>
            ∑ r : Fin (m + 1), oldCoeff r * U.coeff a r) := by
          refine congrArg (E.ensemble.changeBasis U).linearEval ?_
          funext a
          exact hnewCoeff a
      _ = E.ensemble.linearEval oldCoeff :=
          E.ensemble.changeBasis_linearEval_inverseCoeff U oldCoeff
      _ = f := by
          change E.ensemble.linearEval (E.coeff f) = f
          exact E.complete f

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
