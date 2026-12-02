import Invariance.Mossel.SmoothedTruncation.LowHighSplit

/-!
# From low-degree estimates to the full polynomial

This file is the coefficient-model core of Theorem 4.2 of Mossel, *Gaussian bounds for noise
correlation of functions*. It splits a vector multilinear polynomial into its degree-`≤ d` and
degree-`> d` parts, and bounds the effect of the high-degree part on the averages of
`ζ = trunc` and `χ = truncProd` by Parseval. Given an invariance estimate `η` for the low-degree
part, the averages of `ζ(Q)` under the two laws differ by at most
`η + 2k (√V + V)`, and those of `χ(Q)` by at most `η + 2k √V`, where `V` is the high-degree
variance.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/-- Evaluated degree-at-most-`d` part of a vector coefficient model. -/
def lowDegreeTensorPrefixEval
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
  (Q.lowDegreePart d).tensorPrefixEval P E

/-- Evaluated degree-`> d` part of a vector coefficient model. -/
def highDegreeTensorPrefixEval
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
  (Q.highDegreePart d).tensorPrefixEval P E

theorem tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) (x : NonemptyTensorPowerType Ω n) (j : Fin k) :
    Q.tensorPrefixEval P E x j =
      Q.lowDegreeTensorPrefixEval P E d x j +
        Q.highDegreeTensorPrefixEval P E d x j := by
  exact Q.tensorPrefixEval_eq_lowDegreePart_add_highDegreePart P E d x j

theorem truncSecondMomentTailBudget_highDegreeTensorPrefixEval_le
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ)
    (hlow : ∀ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
          (fun x : NonemptyTensorPowerType Ω n =>
            Q.lowDegreeTensorPrefixEval P E d x j)
        ≤ 1) :
    FiniteProbabilityMass.truncSecondMomentTailBudget
        (FiniteProbabilityMass.tensorPrefixMass P n)
        (Q.lowDegreeTensorPrefixEval P E d)
        (Q.highDegreeTensorPrefixEval P E d)
      ≤
    (k : ℝ) *
      (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
  simpa [lowDegreeTensorPrefixEval, highDegreeTensorPrefixEval] using
    Q.truncSecondMomentTailBudget_tensorPrefixEval_low_high_le_of_lowSecondMoment
      P E d hlow

theorem truncProdSecondMomentTailBudget_highDegreeTensorPrefixEval_le
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (d : ℕ) :
    FiniteProbabilityMass.truncProdSecondMomentTailBudget
        (FiniteProbabilityMass.tensorPrefixMass P n)
        (Q.highDegreeTensorPrefixEval P E d)
      ≤
    (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := by
  simpa [highDegreeTensorPrefixEval] using
    Q.truncProdTailBudget_tensorPrefixEval_highDegreePart_le P E d

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

/--
The `ζ = trunc` estimate of Mossel's Theorem 4.2 before the power-law parameter choice. If both
evaluations of `Q` take values in `[0,1]^k`, the low-degree parts have componentwise second
moment at most `1` under both laws, and the averages of `ζ` of the degree-`≤ d` parts differ by
at most `η`, then the averages of `ζ(Q)` differ by at most `η + 2k (√V + V)`, where
`V = Q.highDegreeVariance d`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_low_error_add_highDegreeVariance
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) {η : ℝ}
    (hRmem : ∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
      0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1)
    (hSmem : ∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
      0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1)
    (hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            trunc (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            trunc (Q.lowDegreeTensorPrefixEval PS ES d x))| ≤ η)
    (hlowR : ∀ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass PR n).secondMoment
          (fun x : NonemptyTensorPowerType ΩR n =>
            Q.lowDegreeTensorPrefixEval PR ER d x j)
        ≤ 1)
    (hlowS : ∀ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass PS n).secondMoment
          (fun x : NonemptyTensorPowerType ΩS n =>
            Q.lowDegreeTensorPrefixEval PS ES d x j)
        ≤ 1) :
    |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType ΩR n =>
          trunc (Q.tensorPrefixEval PR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass PS n).avg
        (fun x : NonemptyTensorPowerType ΩS n =>
          trunc (Q.tensorPrefixEval PS ES x))|
      ≤
    η +
      (k : ℝ) * (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) +
      (k : ℝ) * (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
  let MR := FiniteProbabilityMass.tensorPrefixMass PR n
  let MS := FiniteProbabilityMass.tensorPrefixMass PS n
  let lowR := Q.lowDegreeTensorPrefixEval PR ER d
  let highR := Q.highDegreeTensorPrefixEval PR ER d
  let lowS := Q.lowDegreeTensorPrefixEval PS ES d
  let highS := Q.highDegreeTensorPrefixEval PS ES d
  have hRavg :
      MR.avg (fun x : NonemptyTensorPowerType ΩR n =>
          trunc (Q.tensorPrefixEval PR ER x))
        =
      MR.avg (fun x : NonemptyTensorPowerType ΩR n =>
          trunc (fun j : Fin k => lowR x j + highR x j)) := by
    congr 1
    funext x
    congr 1
    funext j
    exact Q.tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
      PR ER d x j
  have hSavg :
      MS.avg (fun x : NonemptyTensorPowerType ΩS n =>
          trunc (Q.tensorPrefixEval PS ES x))
        =
      MS.avg (fun x : NonemptyTensorPowerType ΩS n =>
          trunc (fun j : Fin k => lowS x j + highS x j)) := by
    congr 1
    funext x
    congr 1
    funext j
    exact Q.tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
      PS ES d x j
  have hRmem' : ∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
      0 ≤ lowR x j + highR x j ∧ lowR x j + highR x j ≤ 1 := by
    intro x j
    have h := hRmem x j
    rw [Q.tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
      PR ER d x j] at h
    simpa [lowR, highR] using h
  have hSmem' : ∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
      0 ≤ lowS x j + highS x j ∧ lowS x j + highS x j ≤ 1 := by
    intro x j
    have h := hSmem x j
    rw [Q.tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
      PS ES d x j] at h
    simpa [lowS, highS] using h
  have htailR :
      FiniteProbabilityMass.truncSecondMomentTailBudget MR lowR highR
        ≤ (k : ℝ) *
          (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
    simpa [MR, lowR, highR] using
      Q.truncSecondMomentTailBudget_highDegreeTensorPrefixEval_le PR ER d hlowR
  have htailS :
      FiniteProbabilityMass.truncSecondMomentTailBudget MS lowS highS
        ≤ (k : ℝ) *
          (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := by
    simpa [MS, lowS, highS] using
      Q.truncSecondMomentTailBudget_highDegreeTensorPrefixEval_le PS ES d hlowS
  have hmain :
      |MR.avg (fun x : NonemptyTensorPowerType ΩR n =>
          trunc (fun j : Fin k => lowR x j + highR x j)) -
        MS.avg (fun x : NonemptyTensorPowerType ΩS n =>
          trunc (fun j : Fin k => lowS x j + highS x j))|
        ≤
      η +
        FiniteProbabilityMass.truncSecondMomentTailBudget MR lowR highR +
        FiniteProbabilityMass.truncSecondMomentTailBudget MS lowS highS := by
    exact FiniteProbabilityMass.abs_avg_trunc_twoMass_full_sub_full_le_low_error_add_tailBudgets
        MR MS lowR highR lowS highS hRmem' hSmem'
        (by simpa [MR, MS, lowR, lowS] using hlow)
  rw [hRavg, hSavg]
  nlinarith

/--
The `χ = truncProd` estimate of Mossel's Theorem 4.2 before the power-law parameter choice. If
the averages of `χ` of the degree-`≤ d` parts under the two laws differ by at most `η`, then the
averages of `χ(Q)` differ by at most `η + 2k √V`, where `V = Q.highDegreeVariance d`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_highDegreeVariance
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) {η : ℝ}
    (hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))| ≤ η) :
    |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType ΩR n =>
          truncProd (Q.tensorPrefixEval PR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass PS n).avg
        (fun x : NonemptyTensorPowerType ΩS n =>
          truncProd (Q.tensorPrefixEval PS ES x))|
      ≤
    η + (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) +
      (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := by
  let MR := FiniteProbabilityMass.tensorPrefixMass PR n
  let MS := FiniteProbabilityMass.tensorPrefixMass PS n
  let lowR := Q.lowDegreeTensorPrefixEval PR ER d
  let highR := Q.highDegreeTensorPrefixEval PR ER d
  let lowS := Q.lowDegreeTensorPrefixEval PS ES d
  let highS := Q.highDegreeTensorPrefixEval PS ES d
  have hRavg :
      MR.avg (fun x : NonemptyTensorPowerType ΩR n =>
          truncProd (Q.tensorPrefixEval PR ER x))
        =
      MR.avg (fun x : NonemptyTensorPowerType ΩR n =>
          truncProd (fun j : Fin k => lowR x j + highR x j)) := by
    congr 1
    funext x
    congr 1
    funext j
    exact Q.tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
      PR ER d x j
  have hSavg :
      MS.avg (fun x : NonemptyTensorPowerType ΩS n =>
          truncProd (Q.tensorPrefixEval PS ES x))
        =
      MS.avg (fun x : NonemptyTensorPowerType ΩS n =>
          truncProd (fun j : Fin k => lowS x j + highS x j)) := by
    congr 1
    funext x
    congr 1
    funext j
    exact Q.tensorPrefixEval_eq_lowDegreeTensorPrefixEval_add_highDegreeTensorPrefixEval
      PS ES d x j
  have htailR :
      FiniteProbabilityMass.truncProdSecondMomentTailBudget MR highR
        ≤ (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := by
    simpa [MR, highR] using
      Q.truncProdSecondMomentTailBudget_highDegreeTensorPrefixEval_le PR ER d
  have htailS :
      FiniteProbabilityMass.truncProdSecondMomentTailBudget MS highS
        ≤ (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := by
    simpa [MS, highS] using
      Q.truncProdSecondMomentTailBudget_highDegreeTensorPrefixEval_le PS ES d
  have hmain :
      |MR.avg (fun x : NonemptyTensorPowerType ΩR n =>
          truncProd (fun j : Fin k => lowR x j + highR x j)) -
        MS.avg (fun x : NonemptyTensorPowerType ΩS n =>
          truncProd (fun j : Fin k => lowS x j + highS x j))|
        ≤
      η +
        FiniteProbabilityMass.truncProdSecondMomentTailBudget MR highR +
        FiniteProbabilityMass.truncProdSecondMomentTailBudget MS highS := by
    exact FiniteProbabilityMass.abs_avg_truncProd_twoMass_full_sub_full_le_low_error_add_tailBudgets
        MR MS lowR highR lowS highS
        (by simpa [MR, MS, lowR, lowS] using hlow)
  rw [hRavg, hSavg]
  nlinarith

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
