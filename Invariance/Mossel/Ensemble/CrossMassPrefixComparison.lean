import Invariance.Mossel.Ensemble.CrossMassComparison

/-!
# Coefficients in tensor-prefix bases for two different product masses

This file extends `Invariance.Mossel.Ensemble.CrossMassComparison` to finite tensor products.
Given complete coordinatewise bases `Eseq` for the masses `Pseq` and `Fseq` for the masses
`Qseq` on the same finite alphabet, the tensor-prefix coefficients of a function with respect to
`Pseq` are the matrix `tensorPrefixCrossCoeffMatrix` applied to its coefficients with respect to
`Qseq`. Consequently the energy of the `Pseq`-coefficients on a set `t` is at most the squared
Frobenius norm of that matrix times the energy of the `Qseq`-coefficients on any set `s`
containing their support. Each statement is given for the tensor-indexed coefficients and for
the `MultiIndex`-indexed coefficient model used by low-degree influences.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}
variable {Pseq Qseq : ℕ → FiniteProbabilityMass Ω}

/--
The cross coefficient matrix between two complete tensor-prefix bases of the same length: entry
`(a, b)` is `E_P[F_b · E_a]`, with `P` the tensor-prefix product of the masses `Pseq`.
-/
def tensorPrefixCrossCoeffMatrix
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) :
    NonemptyTensorPowerType (Fin (m + 1)) n →
      NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
  fun a b =>
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
      fun x : NonemptyTensorPowerType Ω n =>
        FiniteOrthonormalEnsemble.tensorPrefixBasis Qseq
            (sequenceEnsemble Fseq) n b x *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
            (sequenceEnsemble Eseq) n a x

/--
The matrix `tensorPrefixCrossCoeffMatrix`, with rows and columns indexed by `MultiIndex (n + 1) m`
(the index type of the coefficient model used by low-degree influences).
-/
def prefixCrossCoeffMatrix
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) :
    MultiIndex (n + 1) m → MultiIndex (n + 1) m → ℝ :=
  fun σ τ =>
    let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
    tensorPrefixCrossCoeffMatrix Eseq Fseq n (e.symm σ) (e.symm τ)

/-- Parseval for tensor-prefix coefficients in a complete prefix basis. -/
theorem tensorPrefixCoeff_energy_eq_secondMoment
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    finiteVectorEnergy (tensorPrefixCoeff Eseq n f)
      =
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment f := by
  calc
    finiteVectorEnergy (tensorPrefixCoeff Eseq n f)
        =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment
        (tensorPrefixReconstruct Eseq n f) := by
        unfold finiteVectorEnergy tensorPrefixReconstruct
        exact
          (FiniteOrthonormalEnsemble.secondMoment_tensorPrefixLinearEval
            Pseq (sequenceEnsemble Eseq) n
            (tensorPrefixCoeff Eseq n f)).symm
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment f := by
        rw [tensorPrefixReconstruct_eq Eseq n f]

/--
Parseval for the `MultiIndex` coefficient model of a complete tensor-prefix
source expansion.
-/
theorem prefixCoefficientModel_coeff_energy_eq_secondMoment
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    finiteVectorEnergy (prefixCoefficientModel Eseq n f).coeff
      =
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment f := by
  let Q := prefixCoefficientModel Eseq n f
  calc
    finiteVectorEnergy Q.coeff
        =
      Q.secondMomentCoeff := by
        unfold finiteVectorEnergy MultilinearCoefficientModel.secondMomentCoeff
          MultilinearCoefficientModel.coeffSq
        rfl
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment
          (Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq)) := by
        exact
          (MultilinearCoefficientModel.secondMoment_tensorPrefixEval_eq_secondMomentCoeff
            Q Pseq (sequenceEnsemble Eseq)).symm
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment f := by
        rw [tensorPrefixEval_prefixCoefficientModel Eseq n f]

/--
Target tensor-prefix coefficients are obtained from reference tensor-prefix
coefficients by applying the finite tensor-prefix cross matrix.
-/
theorem tensorPrefixCoeff_eq_finiteMatrixApply_crossCoeffMatrix
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    tensorPrefixCoeff Eseq n f =
      finiteMatrixApply (tensorPrefixCrossCoeffMatrix Eseq Fseq n)
        (tensorPrefixCoeff Fseq n f) := by
  classical
  funext a
  let Pmass := FiniteProbabilityMass.tensorPrefixMass Pseq n
  let Ebasis :=
    fun a x =>
      FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
        (sequenceEnsemble Eseq) n a x
  let Fbasis :=
    fun b x =>
      FiniteOrthonormalEnsemble.tensorPrefixBasis Qseq
        (sequenceEnsemble Fseq) n b x
  calc
    tensorPrefixCoeff Eseq n f a
        =
      Pmass.avg fun x : NonemptyTensorPowerType Ω n =>
        tensorPrefixReconstruct Fseq n f x * Ebasis a x := by
        rw [show tensorPrefixReconstruct Fseq n f = f
          from tensorPrefixReconstruct_eq Fseq n f]
        rfl
    _ =
      Pmass.avg fun x : NonemptyTensorPowerType Ω n =>
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          tensorPrefixCoeff Fseq n f b * (Fbasis b x * Ebasis a x) := by
        refine congrArg (FiniteProbabilityMass.avg Pmass) ?_
        funext x
        unfold tensorPrefixReconstruct FiniteOrthonormalEnsemble.tensorPrefixLinearEval
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [Fbasis]
        ring
    _ =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        Pmass.avg fun x : NonemptyTensorPowerType Ω n =>
          tensorPrefixCoeff Fseq n f b * (Fbasis b x * Ebasis a x) := by
        exact FiniteProbabilityMass.avg_finset_sum_indexed Pmass Finset.univ
          (fun b : NonemptyTensorPowerType (Fin (m + 1)) n =>
            fun x : NonemptyTensorPowerType Ω n =>
              tensorPrefixCoeff Fseq n f b * (Fbasis b x * Ebasis a x))
    _ =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        tensorPrefixCrossCoeffMatrix Eseq Fseq n a b *
          tensorPrefixCoeff Fseq n f b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left]
        unfold tensorPrefixCrossCoeffMatrix Ebasis Fbasis Pmass
        ring
    _ =
      finiteMatrixApply (tensorPrefixCrossCoeffMatrix Eseq Fseq n)
        (tensorPrefixCoeff Fseq n f) a := by
        rfl

/--
`MultiIndex` coefficient-model version of
`tensorPrefixCoeff_eq_finiteMatrixApply_crossCoeffMatrix`.
-/
theorem prefixCoefficientModel_coeff_eq_finiteMatrixApply_crossCoeffMatrix
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    (prefixCoefficientModel Eseq n f).coeff =
      finiteMatrixApply (prefixCrossCoeffMatrix Eseq Fseq n)
        (prefixCoefficientModel Fseq n f).coeff := by
  classical
  funext σ
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  have htensor :=
    congrFun
      (tensorPrefixCoeff_eq_finiteMatrixApply_crossCoeffMatrix
        Eseq Fseq n f) (e.symm σ)
  calc
    (prefixCoefficientModel Eseq n f).coeff σ
        =
      tensorPrefixCoeff Eseq n f (e.symm σ) := by
        simp [prefixCoefficientModel, e]
    _ =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        tensorPrefixCrossCoeffMatrix Eseq Fseq n (e.symm σ) b *
          tensorPrefixCoeff Fseq n f b := by
        exact htensor
    _ =
      ∑ τ : MultiIndex (n + 1) m,
        prefixCrossCoeffMatrix Eseq Fseq n σ τ *
          (prefixCoefficientModel Fseq n f).coeff τ := by
        have hsum :=
          e.sum_comp fun τ : MultiIndex (n + 1) m =>
            prefixCrossCoeffMatrix Eseq Fseq n σ τ *
              (prefixCoefficientModel Fseq n f).coeff τ
        simpa [prefixCrossCoeffMatrix, prefixCoefficientModel, e] using hsum
    _ =
      finiteMatrixApply (prefixCrossCoeffMatrix Eseq Fseq n)
        (prefixCoefficientModel Fseq n f).coeff σ := by
        rfl

/--
The energy of the target tensor-prefix coefficients of `f` is at most the squared Frobenius norm of
the cross matrix times the reference second moment of `f`.
-/
theorem tensorPrefixCoeff_energy_le_crossMatrixEnergy_mul_secondMoment
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    finiteVectorEnergy (tensorPrefixCoeff Eseq n f)
      ≤
    finiteMatrixEnergy (tensorPrefixCrossCoeffMatrix Eseq Fseq n) *
      (FiniteProbabilityMass.tensorPrefixMass Qseq n).secondMoment f := by
  rw [tensorPrefixCoeff_eq_finiteMatrixApply_crossCoeffMatrix Eseq Fseq n f]
  rw [← tensorPrefixCoeff_energy_eq_secondMoment Fseq n f]
  exact finiteMatrixApply_energy_le_matrixEnergy_mul
    (tensorPrefixCrossCoeffMatrix Eseq Fseq n)
    (tensorPrefixCoeff Fseq n f)

/--
The bound of `tensorPrefixCoeff_energy_le_crossMatrixEnergy_mul_secondMoment` for the
`MultiIndex` prefix coefficient models.
-/
theorem prefixCoefficientModel_coeff_energy_le_crossMatrixEnergy_mul_secondMoment
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    finiteVectorEnergy (prefixCoefficientModel Eseq n f).coeff
      ≤
    finiteMatrixEnergy (prefixCrossCoeffMatrix Eseq Fseq n) *
      (FiniteProbabilityMass.tensorPrefixMass Qseq n).secondMoment f := by
  rw [prefixCoefficientModel_coeff_eq_finiteMatrixApply_crossCoeffMatrix
    Eseq Fseq n f]
  rw [← prefixCoefficientModel_coeff_energy_eq_secondMoment Fseq n f]
  exact finiteMatrixApply_energy_le_matrixEnergy_mul
    (prefixCrossCoeffMatrix Eseq Fseq n)
    (prefixCoefficientModel Fseq n f).coeff

/--
If the reference tensor-prefix coefficients of `f` vanish outside `s`, then the energy of the target
coefficients on `t` is at most the squared Frobenius norm of the cross matrix times the energy of
the reference coefficients on `s`.
-/
theorem tensorPrefixCoeff_energyOn_le_crossMatrixEnergy_mul_coeffEnergyOn
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (t s : Finset (NonemptyTensorPowerType (Fin (m + 1)) n))
    (hzero :
      ∀ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        b ∉ s → tensorPrefixCoeff Fseq n f b = 0) :
    finiteVectorEnergyOn t (tensorPrefixCoeff Eseq n f)
      ≤
    finiteMatrixEnergy (tensorPrefixCrossCoeffMatrix Eseq Fseq n) *
      finiteVectorEnergyOn s (tensorPrefixCoeff Fseq n f) := by
  rw [tensorPrefixCoeff_eq_finiteMatrixApply_crossCoeffMatrix Eseq Fseq n f]
  exact finiteMatrixApply_energyOn_le_matrixEnergy_mul_energyOn
    (tensorPrefixCrossCoeffMatrix Eseq Fseq n)
    (tensorPrefixCoeff Fseq n f) t s hzero

/--
The bound of `tensorPrefixCoeff_energyOn_le_crossMatrixEnergy_mul_coeffEnergyOn` for the
`MultiIndex` prefix coefficient models: if the reference coefficients vanish outside `s`, the
target coefficient energy on `t` is at most the squared Frobenius norm of
`prefixCrossCoeffMatrix` times the reference coefficient energy on `s`.
-/
theorem prefixCoefficientModel_coeff_energyOn_le_crossMatrixEnergy_mul_coeffEnergyOn
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (t s : Finset (MultiIndex (n + 1) m))
    (hzero :
      ∀ τ : MultiIndex (n + 1) m,
        τ ∉ s → (prefixCoefficientModel Fseq n f).coeff τ = 0) :
    finiteVectorEnergyOn t (prefixCoefficientModel Eseq n f).coeff
      ≤
    finiteMatrixEnergy (prefixCrossCoeffMatrix Eseq Fseq n) *
      finiteVectorEnergyOn s (prefixCoefficientModel Fseq n f).coeff := by
  rw [prefixCoefficientModel_coeff_eq_finiteMatrixApply_crossCoeffMatrix
    Eseq Fseq n f]
  exact finiteMatrixApply_energyOn_le_matrixEnergy_mul_energyOn
    (prefixCrossCoeffMatrix Eseq Fseq n)
    (prefixCoefficientModel Fseq n f).coeff t s hzero

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
