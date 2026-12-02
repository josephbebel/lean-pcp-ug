import Invariance.Mossel.SmoothedTheorem.MeanMatching
import Invariance.Mossel.SmoothedTruncation.Endpoint

/-!
# Low-degree second-moment bounds for complete-source expansions

To apply Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of functions*, in the proof
of Theorem 6.3, the source functions are expanded in a complete orthonormal tensor-prefix basis
and the same low-degree coefficients are then evaluated in a replacement ensemble. Theorem 4.2
needs coordinatewise `L^2` bounds on these low-degree parts.

This file proves those bounds from Parseval: a low-degree projection has no larger coefficient
square mass than the full complete-source expansion, and a `[0,1]`-valued source function has
second moment at most one.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- A `[0,1]`-valued function has weighted second moment at most one. -/
theorem secondMoment_le_one_of_mem_Icc
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ)
    (hf : ∀ x : Ω, 0 ≤ f x ∧ f x ≤ 1) :
    P.secondMoment f ≤ 1 := by
  calc
    P.secondMoment f
        ≤ P.avg (fun _x : Ω => 1) := by
          unfold Probability.FiniteProbabilityMass.secondMoment
          exact P.avg_le_of_pointwise fun x => by
            have hx0 := (hf x).1
            have hx1 := (hf x).2
            nlinarith
    _ = 1 := P.avg_const 1

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/--
The degree-at-most truncation has no larger coefficient-square mass than the
original polynomial.
-/
theorem secondMomentCoeff_lowDegreePart_le (d : ℕ) :
    (Q.lowDegreePart d).secondMomentCoeff ≤ Q.secondMomentCoeff := by
  unfold secondMomentCoeff coeffSq
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hdeg : Q.degree σ ≤ d
    · simp [MultilinearCoefficientModel.lowDegreePart, hdeg]
    · simp [MultilinearCoefficientModel.lowDegreePart, hdeg, sq_nonneg]

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Scalar low-degree Parseval domination for complete-source coefficient
expansions.  The source law/basis `Pseq,Eseq` determines the coefficients; any
target orthonormal prefix ensemble has low-degree second moment bounded by the
source second moment of the original function.
-/
theorem secondMoment_lowDegreePrefixEval_le_source_secondMoment
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) (d : ℕ) :
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).secondMoment
        (((prefixCoefficientModel Eseq n f).lowDegreePart d).tensorPrefixEval
          Rseq Fseq)
      ≤
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment f := by
  let Q := prefixCoefficientModel Eseq n f
  let Esource := sequenceEnsemble Eseq
  have htarget :
      (FiniteProbabilityMass.tensorPrefixMass Rseq n).secondMoment
          ((Q.lowDegreePart d).tensorPrefixEval Rseq Fseq)
        =
      (Q.lowDegreePart d).secondMomentCoeff :=
    MultilinearCoefficientModel.secondMoment_tensorPrefixEval_eq_secondMomentCoeff
      (Q.lowDegreePart d) Rseq Fseq
  have hlow : (Q.lowDegreePart d).secondMomentCoeff ≤ Q.secondMomentCoeff :=
    Q.secondMomentCoeff_lowDegreePart_le d
  have hsource :
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment
          (Q.tensorPrefixEval Pseq Esource)
        =
      Q.secondMomentCoeff :=
    MultilinearCoefficientModel.secondMoment_tensorPrefixEval_eq_secondMomentCoeff
      Q Pseq Esource
  have hsourceEval : Q.tensorPrefixEval Pseq Esource = f := by
    simpa [Q, Esource] using tensorPrefixEval_prefixCoefficientModel Eseq n f
  calc
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).secondMoment
        (((prefixCoefficientModel Eseq n f).lowDegreePart d).tensorPrefixEval
          Rseq Fseq)
        =
      (Q.lowDegreePart d).secondMomentCoeff := by
        simpa [Q] using htarget
    _ ≤ Q.secondMomentCoeff := hlow
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment
          (Q.tensorPrefixEval Pseq Esource) := hsource.symm
    _ =
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment f := by
        rw [hsourceEval]

/--
Coordinate form of low-degree Parseval domination for vector complete-source
expansions.
-/
theorem secondMoment_lowDegreeVectorPrefixEval_coord_le_source_secondMoment
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    (d : ℕ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).secondMoment
        (fun x : NonemptyTensorPowerType Ω n =>
          (vectorPrefixCoefficientModel Eseq n F).lowDegreeTensorPrefixEval
            Rseq Fseq d x j)
      ≤
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment
        (fun x : NonemptyTensorPowerType Ω n => F x j) := by
  change
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).secondMoment
        (((prefixCoefficientModel Eseq n
          (fun x : NonemptyTensorPowerType Ω n => F x j)).lowDegreePart d).tensorPrefixEval
            Rseq Fseq)
      ≤
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).secondMoment
        (fun x : NonemptyTensorPowerType Ω n => F x j)
  exact secondMoment_lowDegreePrefixEval_le_source_secondMoment
    Eseq Fseq n (fun x : NonemptyTensorPowerType Ω n => F x j) d

/--
If the source vector function is `[0,1]`-valued coordinatewise, every
low-degree target replacement coordinate has second moment at most one.
-/
theorem secondMoment_lowDegreeVectorPrefixEval_coord_le_one_of_source_mem_Icc
    {Pseq Rseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (Fseq : ∀ i : ℕ, FiniteOrthonormalEnsemble (Rseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    (hF : ∀ x : NonemptyTensorPowerType Ω n, ∀ j : Fin k,
      0 ≤ F x j ∧ F x j ≤ 1)
    (d : ℕ) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass Rseq n).secondMoment
        (fun x : NonemptyTensorPowerType Ω n =>
          (vectorPrefixCoefficientModel Eseq n F).lowDegreeTensorPrefixEval
            Rseq Fseq d x j)
      ≤ 1 := by
  exact
    (secondMoment_lowDegreeVectorPrefixEval_coord_le_source_secondMoment
      Eseq Fseq n F d j).trans
      (FiniteProbabilityMass.secondMoment_le_one_of_mem_Icc
        (FiniteProbabilityMass.tensorPrefixMass Pseq n)
        (fun x : NonemptyTensorPowerType Ω n => F x j)
        (fun x => hF x j))

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
