import Invariance.Mossel.MIST.Replacement.Head
import Invariance.Mossel.Hypercontractivity.Vector

/-!
# Influence bound for the head finite-to-Gaussian `ζ` replacement

`Invariance.Mossel.MIST.Replacement.Head` bounds the error of replacing the head coordinate's
finite inputs by Gaussian ones in the smoothed truncation `ζ_λ` by a cubic Taylor remainder: the
sum of third moments of the active parts on the finite side and on the Gaussian side. This file
bounds that remainder by the low-degree influence of the head coordinate, as in the proof of
Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*. The Gaussian third
moment is at most twice the finite one: a Gaussian linear form has `L³` norm controlled by its
`L²` norm, Parseval identifies that `L²` norm with the finite second moment, and `L² ≤ L³` on a
finite probability space. The finite third moment is then bounded by hypercontractivity with
noise `propBddEta3 α`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
On a finite probability space, `(E f²)^(3/2) ≤ E|f|³` (the inequality `‖f‖₂ ≤ ‖f‖₃` in moment
form).
-/
theorem secondMoment_rpow_three_halves_le_thirdAbsMoment
    (prob : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    (prob.secondMoment f) ^ (3 / 2 : ℝ) ≤ prob.thirdAbsMoment f := by
  let S : ℝ := prob.secondMoment f
  let T : ℝ := prob.thirdAbsMoment f
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact prob.secondMoment_nonneg f
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact thirdAbsMoment_nonneg prob f
  have hholder :=
    avg_abs_triple_mul_le_thirdAbsMoment_rpow prob f f
      (fun _ω : Ω => (1 : ℝ))
  have hleft :
      prob.avg (fun ω : Ω => |f ω * f ω * (1 : ℝ)|) = S := by
    dsimp [S]
    unfold Probability.FiniteProbabilityMass.secondMoment
    refine congrArg (FiniteProbabilityMass.avg prob) ?_
    funext ω
    rw [mul_one]
    simp [pow_two]
  have hone :
      prob.thirdAbsMoment (fun _ω : Ω => (1 : ℝ)) = 1 := by
    unfold Probability.FiniteProbabilityMass.thirdAbsMoment
    rw [prob.avg_const]
    norm_num
  have hpow_add :
      T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) = T ^ (2 / 3 : ℝ) := by
    by_cases hTz : T = 0
    · simp [hTz]
    · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hTz)
      rw [← Real.rpow_add hTpos]
      congr 1
      norm_num
  have hS_le : S ≤ T ^ (2 / 3 : ℝ) := by
    calc
      S =
          prob.avg (fun ω : Ω => |f ω * f ω * (1 : ℝ)|) := hleft.symm
      _ ≤
          T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) *
            (prob.thirdAbsMoment (fun _ω : Ω => (1 : ℝ))) ^ (1 / 3 : ℝ) := by
            simpa [T] using hholder
      _ = T ^ (2 / 3 : ℝ) := by
            rw [hone]
            simp
            simpa [one_div] using hpow_add
  have hpow_le :
      S ^ (3 / 2 : ℝ) ≤ (T ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hS0 hS_le (by positivity)
  calc
    S ^ (3 / 2 : ℝ)
        ≤ (T ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := hpow_le
    _ = T := by
        by_cases hTz : T = 0
        · simp [hTz]
        · rw [← Real.rpow_mul hT0]
          norm_num

end FiniteProbabilityMass

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The sum over output coordinates `j` of the third moments of the Gaussian linear forms in the head
block (averaged over the finite tail inputs) is at most twice the corresponding sum of third
moments of the head-active increments of the degree-`≤ d` part of `Q` on the finite side.

For each fixed tail, the Gaussian `L³` norm of the linear form is controlled by its `L²` norm;
Parseval identifies that `L²` norm with the finite second moment, and `L² ≤ L³` on the finite
head space.
-/
theorem sum_gaussianHeadLowDegreeActiveCoeff_cubic_le_two_sum_source_cubic
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (d : ℕ) :
    let prob := headConsProb P0 Ptail
    let E := headConsEnsemble E0 Etail
    let PB := FiniteProbabilityMass.tensorPrefixMass Ptail n
    (∑ j : Fin k,
      PB.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x
                  (0 : Fin ((n + 1) + 1)) a)
                (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                  (3 : ℕ))))
      ≤
    2 *
      (∑ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
              prob E 0 j x| ^ (3 : ℕ))) := by
  intro prob E PB
  have hterm :
      ∀ j : Fin k,
        PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a)
                  (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                    (3 : ℕ)))
          ≤
        2 *
          (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                prob E 0 j x| ^ (3 : ℕ)) := by
    intro j
    have hpoint :
        ∀ xtail : NonemptyTensorPowerType Ω n,
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a)
                  (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                    (3 : ℕ))
            ≤
          2 *
            P0.avg
              (fun x0 : Ω =>
                |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                  prob E 0 j (x0, xtail)| ^ (3 : ℕ)) := by
      intro xtail
      let c : Fin (m + 1) → ℝ :=
        Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail
      let A : Ω → ℝ := fun x0 : Ω =>
        (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
          prob E 0 j (x0, xtail)
      have hc0 : c 0 = 0 := by
        dsimp [c]
        exact Q.tensorPrefixHeadLowDegreeActiveCoeff_zero d prob E j xtail
      have hgauss :=
        GaussianCoordinateReplacement.gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_secondMoment_rpow
          (0 : Fin ((n + 1) + 1)) c hc0
      have hsecond :
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                (basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a) c x) ^ (2 : ℕ))
            =
          P0.secondMoment A := by
        have hgauss_sq :=
          GaussianCoordinateReplacement.gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq
            (0 : Fin ((n + 1) + 1)) c
        have hfinite_sq : P0.secondMoment A = ∑ a : Fin (m + 1), c a ^ (2 : ℕ) := by
          have hA :
              A = E0.linearEval c := by
            funext x0
            dsimp [A, c]
            rw [Q.tensorPrefixCoordinateActiveIncrement_lowDegree_head_eq_basisLinearEval
              prob E d j x0 xtail]
            rfl
          rw [hA]
          exact E0.secondMoment_linearEval c
        exact hgauss_sq.trans hfinite_sq.symm
      have hfinite_l2_l3 :
          (P0.secondMoment A) ^ (3 / 2 : ℝ) ≤ P0.thirdAbsMoment A :=
        Invariance.Mossel.FiniteProbabilityMass.secondMoment_rpow_three_halves_le_thirdAbsMoment
          P0 A
      calc
        gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x
                  (0 : Fin ((n + 1) + 1)) a) c x| ^ (3 : ℕ))
            ≤
          2 *
            (gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                (basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a) c x) ^ (2 : ℕ))) ^
              (3 / 2 : ℝ) := hgauss
        _ =
          2 * (P0.secondMoment A) ^ (3 / 2 : ℝ) := by
            rw [hsecond]
        _ ≤ 2 * P0.thirdAbsMoment A := by
            exact mul_le_mul_of_nonneg_left hfinite_l2_l3 (by norm_num)
        _ =
          2 *
            P0.avg
              (fun x0 : Ω =>
                |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                  prob E 0 j (x0, xtail)| ^ (3 : ℕ)) := by
            rfl
    have havg :
        PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a)
                  (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                    (3 : ℕ)))
          ≤
        PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            2 *
              P0.avg
                (fun x0 : Ω =>
                  |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                    prob E 0 j (x0, xtail)| ^ (3 : ℕ))) :=
      PB.avg_le_of_pointwise hpoint
    have hprod :
        PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            P0.avg
              (fun x0 : Ω =>
                |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                  prob E 0 j (x0, xtail)| ^ (3 : ℕ)))
          =
        (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
              prob E 0 j x| ^ (3 : ℕ)) := by
      unfold PB
      change
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
            (fun xtail : NonemptyTensorPowerType Ω n =>
              P0.avg
                (fun x0 : Ω =>
                  |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                    prob E 0 j (x0, xtail)| ^ (3 : ℕ)))
          =
        (P0.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
              prob E 0 j x| ^ (3 : ℕ))
      exact (FiniteProbabilityMass.prod_avg_swap P0
        (FiniteProbabilityMass.tensorPrefixMass Ptail n)
        (fun x0 xtail =>
          |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
            prob E 0 j (x0, xtail)| ^ (3 : ℕ))).symm
    calc
      PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x
                    (0 : Fin ((n + 1) + 1)) a)
                  (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                    (3 : ℕ)))
          ≤
        PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            2 *
              P0.avg
                (fun x0 : Ω =>
                  |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                    prob E 0 j (x0, xtail)| ^ (3 : ℕ))) := havg
      _ =
        2 *
          (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                prob E 0 j x| ^ (3 : ℕ)) := by
          rw [← hprod]
          unfold Probability.FiniteProbabilityMass.avg
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro xtail _hxtail
          ring
  calc
    (∑ j : Fin k,
      PB.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x
                  (0 : Fin ((n + 1) + 1)) a)
                (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                  (3 : ℕ))))
        ≤
      ∑ j : Fin k,
        2 *
          (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                prob E 0 j x| ^ (3 : ℕ)) := by
        exact Finset.sum_le_sum fun j _hj => hterm j
    _ =
      2 *
        (∑ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                prob E 0 j x| ^ (3 : ℕ))) := by
        rw [Finset.mul_sum]

/--
If all coordinate spaces have nonzero atom masses at least `α > 0`, the sum over output
coordinates of the third moments of the head-active increments of the degree-`≤ d` part of `Q`
is at most `k · (propBddEta3 α)^(-3d) · I √I`, where `I` is the degree-`d` influence of the head
coordinate.
-/
theorem sum_source_headLowDegreeActive_cubic_le_lowDegreeInfluence
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (headConsProb P0 Ptail t) α)
    (d : ℕ) :
    let prob := headConsProb P0 Ptail
    let E := headConsEnsemble E0 Etail
    (∑ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
            prob E 0 j x| ^ (3 : ℕ)))
      ≤
    (k : ℝ) *
      ((1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
        (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0))) := by
  intro prob E
  have hterm :
      ∀ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
              prob E 0 j x| ^ (3 : ℕ))
          ≤
        (1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
          (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0)) := by
    intro j
    exact
      Q.thirdAbsMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_le_lowDegreeInfluence
        prob E hα0 hatom d 0 j
  calc
    (∑ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
            prob E 0 j x| ^ (3 : ℕ)))
        ≤
      ∑ _j : Fin k,
        (1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
          (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0)) := by
        exact Finset.sum_le_sum fun j _hj => hterm j
    _ =
      (k : ℝ) *
        ((1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
          (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0))) := by
        simp

/--
Head finite-to-Gaussian replacement for `ζ_λ` with an influence bound: for `λ > 0` and atom masses
at least `α > 0`, replacing the finite head inputs of the degree-`≤ d` part of `Q` by Gaussian
ones changes `E[ζ_λ]` by at most
`(40 / λ) / 6 · 3 k (propBddEta3 α)^(-3d) · I √I`, where `I` is the degree-`d` influence of the
head coordinate.
-/
theorem abs_avg_truncSmoothApprox_tensorPrefixLowDegree_head_finite_gaussian_le_lowDegreeInfluence
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    {α lam : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (headConsProb P0 Ptail t) α)
    (hlam : 0 < lam)
    (d : ℕ) :
    let prob := headConsProb P0 Ptail
    let E := headConsEnsemble E0 Etail
    let PB := FiniteProbabilityMass.tensorPrefixMass Ptail n
    |(FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x)) -
      PB.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x
                        (0 : Fin ((n + 1) + 1)) a)
                      (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x)))|
      ≤
    (40 / lam) / 6 *
      (3 *
        ((k : ℝ) *
          ((1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
            (Q.lowDegreeInfluence d 0 *
              Real.sqrt (Q.lowDegreeInfluence d 0))))) := by
  intro prob E PB
  let S : ℝ :=
    ∑ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
            prob E 0 j x| ^ (3 : ℕ))
  let T : ℝ :=
    ∑ j : Fin k,
      PB.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x
                  (0 : Fin ((n + 1) + 1)) a)
                (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                  (3 : ℕ)))
  let B : ℝ :=
    (k : ℝ) *
      ((1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
        (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0)))
  have hbase :
      |(FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x)) -
        PB.avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
              (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                truncSmoothApprox lam
                  (fun j : Fin k =>
                    Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail +
                      basisLinearEval
                        (fun a x => gaussianCoordBasisValue x
                          (0 : Fin ((n + 1) + 1)) a)
                        (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x)))|
        ≤
      (40 / lam) / 6 * (S + T) := by
    simpa [S, T, prob, E, PB] using
      Q.abs_avg_truncSmoothApprox_tensorPrefixLowDegree_head_finite_gaussian_le_diagonal
        P0 Ptail E0 Etail hlam d
  have htarget : T ≤ 2 * S := by
    simpa [T, S, prob, E, PB] using
      Q.sum_gaussianHeadLowDegreeActiveCoeff_cubic_le_two_sum_source_cubic
        P0 Ptail E0 Etail d
  have hsource : S ≤ B := by
    simpa [S, B, prob, E] using
      Q.sum_source_headLowDegreeActive_cubic_le_lowDegreeInfluence
        P0 Ptail E0 Etail hα0 hatom d
  have htotal : S + T ≤ 3 * B := by
    nlinarith
  have hfactor_nonneg : 0 ≤ (40 / lam) / 6 := by
    positivity
  calc
    |(FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x)) -
      PB.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x
                        (0 : Fin ((n + 1) + 1)) a)
                      (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x)))|
        ≤ (40 / lam) / 6 * (S + T) := hbase
    _ ≤ (40 / lam) / 6 * (3 * B) :=
        mul_le_mul_of_nonneg_left htotal hfactor_nonneg
    _ =
      (40 / lam) / 6 *
        (3 *
          ((k : ℝ) *
            ((1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
              (Q.lowDegreeInfluence d 0 *
                Real.sqrt (Q.lowDegreeInfluence d 0))))) := by
        rfl

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
