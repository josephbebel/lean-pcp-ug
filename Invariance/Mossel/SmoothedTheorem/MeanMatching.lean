import Invariance.Mossel.Ensemble.Complete
import Invariance.Mossel.CJ.CoordinateMoments

/-!
# Mean matching for complete-source coefficient expansions

In the proof of Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*, the
finite source function is expanded in a complete orthonormal tensor-prefix basis and the same
coefficients are then evaluated in a replacement basis. The constant coefficient is unchanged,
so every coordinate mean is preserved exactly. This file proves that identity and its
absolute-value form `|E_source F_j - E_target G_j| ≤ η` for every `η ≥ 0`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Scalar mean matching for a complete-source tensor-prefix expansion.

The source law/basis `Pseq,Eseq` determines the coefficients.  Any target
orthonormal basis `Fseq` for a target law `Rseq` evaluates the same coefficient
model with the same constant coefficient, hence the same mean.
-/
theorem avg_tensorPrefixEval_prefixCoefficientModel_eq_source_avg
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
        ((prefixCoefficientModel Eseq n f).tensorPrefixEval Rseq Fseq)
      =
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg f := by
  let Q := prefixCoefficientModel Eseq n f
  let Esource := sequenceEnsemble Eseq
  have htarget :
      (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
          (Q.tensorPrefixEval Rseq Fseq)
        =
      Q.meanCoeff :=
    MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff Q Rseq Fseq
  have hsourceCoeff :
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
          (Q.tensorPrefixEval Pseq Esource)
        =
      Q.meanCoeff :=
    MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff Q Pseq Esource
  have hsourceEval :
      Q.tensorPrefixEval Pseq Esource = f := by
    simpa [Q, Esource] using tensorPrefixEval_prefixCoefficientModel Eseq n f
  calc
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
        ((prefixCoefficientModel Eseq n f).tensorPrefixEval Rseq Fseq)
        =
      Q.meanCoeff := by
        simpa [Q] using htarget
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
          (Q.tensorPrefixEval Pseq Esource) := hsourceCoeff.symm
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg f := by
        rw [hsourceEval]

/--
Coordinatewise vector mean matching for a complete-source tensor-prefix
expansion.
-/
theorem avg_vectorPrefixEval_coord_eq_source_avg
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          ((vectorPrefixCoefficientModel Eseq n F).coord j).tensorPrefixEval
            Rseq Fseq x)
      =
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) := by
  exact avg_tensorPrefixEval_prefixCoefficientModel_eq_source_avg
    Eseq Fseq n (fun x : NonemptyTensorPowerType Ω n => F x j)

/--
The target-side vector function obtained by expanding `F` in the complete
source basis and evaluating the same coefficients in a target orthonormal
basis.
-/
def targetVectorPrefixEval
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) {k : ℕ} (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    NonemptyTensorPowerType Ω n → Fin k → ℝ :=
  fun x j =>
    ((vectorPrefixCoefficientModel Eseq n F).coord j).tensorPrefixEval Rseq Fseq x

/--
Coordinatewise mean matching stated for `targetVectorPrefixEval`.
-/
theorem avg_targetVectorPrefixEval_coord_eq_source_avg
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          targetVectorPrefixEval Eseq Fseq n F x j)
      =
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) := by
  exact avg_vectorPrefixEval_coord_eq_source_avg Eseq Fseq n F j

/--
Absolute-value form of exact vector mean matching: the source mean of `F_j` and the target mean
of the `j`-th coordinate of the replacement evaluation differ by at most any `η ≥ 0`. This is
the form of the mean hypothesis used in the proof of Theorem 6.3 (modules `MIST`).
-/
theorem abs_source_avg_sub_vectorPrefixEval_coord_le
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k)
    {η : ℝ} (hη : 0 ≤ η) :
    |(FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) -
      (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          ((vectorPrefixCoefficientModel Eseq n F).coord j).tensorPrefixEval
            Rseq Fseq x)|
      ≤ η := by
  have hmean :=
    avg_vectorPrefixEval_coord_eq_source_avg Eseq Fseq n F j
  rw [hmean]
  simp [hη]

/--
`abs_source_avg_sub_vectorPrefixEval_coord_le` stated for `targetVectorPrefixEval`.
-/
theorem abs_source_avg_sub_targetVectorPrefixEval_coord_le
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k)
    {η : ℝ} (hη : 0 ≤ η) :
    |(FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) -
      (FiniteProbabilityMass.tensorPrefixMass Rseq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          targetVectorPrefixEval Eseq Fseq n F x j)|
      ≤ η := by
  have hmean :=
    avg_targetVectorPrefixEval_coord_eq_source_avg Eseq Fseq n F j
  rw [hmean]
  simp [hη]

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
