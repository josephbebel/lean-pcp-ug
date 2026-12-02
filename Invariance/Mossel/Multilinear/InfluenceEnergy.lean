import Invariance.Mossel.Ensemble.CrossMassPrefixComparison

/-!
# Low-degree influence as a restricted coefficient energy

This file writes the degree-`≤ d` influence of coordinate `i` as the squared norm of the
coefficient vector restricted to `lowDegreeActiveCoeffSet`, the monomials of degree at most `d`
that are nonconstant in coordinate `i`. Combined with the change-of-basis estimate of
`Invariance.Mossel.Ensemble.CrossMassPrefixComparison`, this bounds the low-degree influence of
a function computed in the orthonormal ensembles of one sequence of masses `Pseq` by the squared
Frobenius norm of the change-of-basis matrix times the coefficient energy (or the second moment)
of the function in the ensembles of a second sequence `Qseq`.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace MultilinearCoefficientModel
open ForMathlib

variable {n m : ℕ}

/-- The multi-indices counted by the degree-`≤ d` influence of coordinate `i`: those of degree at
most `d` that are nonconstant in coordinate `i`. -/
def lowDegreeActiveCoeffSet
    (Q : MultilinearCoefficientModel n m) (d : ℕ) (i : Fin n) :
    Finset (MultiIndex n m) :=
  Finset.univ.filter fun σ : MultiIndex n m => Q.degree σ ≤ d ∧ σ i ≠ 0

/-- The degree-`≤ d` influence of coordinate `i` is the sum of the squared coefficients over
`lowDegreeActiveCoeffSet d i`. -/
theorem lowDegreeInfluence_eq_finiteVectorEnergyOn_activeCoeffSet
    (Q : MultilinearCoefficientModel n m) (d : ℕ) (i : Fin n) :
    Q.lowDegreeInfluence d i =
      finiteVectorEnergyOn (Q.lowDegreeActiveCoeffSet d i) Q.coeff := by
  classical
  unfold lowDegreeInfluence lowDegreeActiveCoeffSet finiteVectorEnergyOn coeffSq
  exact (Finset.sum_filter
    (s := (Finset.univ : Finset (MultiIndex n m)))
    (p := fun σ : MultiIndex n m => Q.degree σ ≤ d ∧ σ i ≠ 0)
    (f := fun σ : MultiIndex n m => Q.coeff σ ^ (2 : ℕ))).symm

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}
variable {Pseq Qseq : ℕ → FiniteProbabilityMass Ω}

/--
Let `f` have coefficients in the ensembles `Eseq` (for the masses `Pseq`) and in the ensembles
`Fseq` (for the masses `Qseq`). If the `Fseq` coefficients of `f` vanish outside a set `s`, then
the degree-`≤ d` influence of coordinate `i` in the `Eseq` coefficients is at most the squared
Frobenius norm of the change-of-basis matrix `prefixCrossCoeffMatrix Eseq Fseq n` times the
energy of the `Fseq` coefficients on `s`.
-/
theorem prefixCoefficientModel_lowDegreeInfluence_le_crossMatrixEnergy_mul_coeffEnergyOn
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (d : ℕ) (i : Fin (n + 1)) (s : Finset (MultiIndex (n + 1) m))
    (hzero :
      ∀ τ : MultiIndex (n + 1) m,
        τ ∉ s → (prefixCoefficientModel Fseq n f).coeff τ = 0) :
    (prefixCoefficientModel Eseq n f).lowDegreeInfluence d i
      ≤
    finiteMatrixEnergy (prefixCrossCoeffMatrix Eseq Fseq n) *
      finiteVectorEnergyOn s (prefixCoefficientModel Fseq n f).coeff := by
  rw [MultilinearCoefficientModel.lowDegreeInfluence_eq_finiteVectorEnergyOn_activeCoeffSet]
  exact prefixCoefficientModel_coeff_energyOn_le_crossMatrixEnergy_mul_coeffEnergyOn
    Eseq Fseq n f
    ((prefixCoefficientModel Eseq n f).lowDegreeActiveCoeffSet d i)
    s hzero

/--
The degree-`≤ d` influence of coordinate `i` in the `Eseq` coefficients of `f` is at most the
squared Frobenius norm of `prefixCrossCoeffMatrix Eseq Fseq n` times the second moment of `f`
under the product of the masses `Qseq`.
-/
theorem prefixCoefficientModel_lowDegreeInfluence_le_crossMatrixEnergy_mul_secondMoment
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Qseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (d : ℕ) (i : Fin (n + 1)) :
    (prefixCoefficientModel Eseq n f).lowDegreeInfluence d i
      ≤
    finiteMatrixEnergy (prefixCrossCoeffMatrix Eseq Fseq n) *
      (FiniteProbabilityMass.tensorPrefixMass Qseq n).secondMoment f := by
  rw [MultilinearCoefficientModel.lowDegreeInfluence_eq_finiteVectorEnergyOn_activeCoeffSet]
  exact
    (finiteVectorEnergyOn_le_finiteVectorEnergy
      ((prefixCoefficientModel Eseq n f).lowDegreeActiveCoeffSet d i)
      (prefixCoefficientModel Eseq n f).coeff).trans
      (prefixCoefficientModel_coeff_energy_le_crossMatrixEnergy_mul_secondMoment
        Eseq Fseq n f)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
