import Invariance.Mossel.CJ.CoordinateData
import Invariance.Mossel.CJ.ZetaOneCoordinate

/-!
# Head-coordinate replacement step for the smoothed truncation `ζ`

This file proves the one-coordinate replacement step of the proof of Theorem 4.1 of Mossel,
*Gaussian bounds for noise correlation of functions* (the invariance principle, called CJ in
Lean names), for the explicit smooth approximation `truncSmoothApprox` of the truncation
functional `ζ = trunc`, when the replaced coordinate is the head of a tensor prefix. The source
and target one-coordinate laws may differ at the head coordinate, while the tail product is
common. The proof combines:

* the tensor-prefix split into an inactive base plus an active increment;
* the head-fiber linear representation of the active increment;
* degree-two moment matching for the one-coordinate bases;
* the low-degree moment and hypercontractive bounds from
  `Invariance.Mossel.CJ.CoordinateData`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/-- Cons a head probability mass onto a tensor-prefix tail. -/
def headConsProb (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω) : ℕ → FiniteProbabilityMass Ω
  | 0 => P0
  | t + 1 => Ptail t

/-- Cons a head orthonormal ensemble onto a tensor-prefix tail. -/
def headConsEnsemble
    {P0 : FiniteProbabilityMass Ω}
    {Ptail : ℕ → FiniteProbabilityMass Ω}
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m) :
    ∀ t : ℕ, FiniteOrthonormalEnsemble (headConsProb P0 Ptail t) m
  | 0 => E0
  | t + 1 => Etail t

/--
Tail-dependent inactive value for the head coordinate.  Since the head
inactive part has head basis index `0`, the head basis contributes the
constant `1`; the remaining value is a function of the tail only.
-/
def tensorPrefixHeadInactiveValue
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (xtail : NonemptyTensorPowerType Ω n) : ℝ :=
  FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff prob E n
    (((Q.coord j).coordinateInactivePart 0).tensorCoeff) xtail 0

/--
The coordinate-inactive tensor-prefix value at the head is independent of the
head sample and equals `tensorPrefixHeadInactiveValue`.
-/
theorem tensorPrefixCoordinateInactiveValue_head_eq_headInactiveValue
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (x0 : Ω) (xtail : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixCoordinateInactiveValue prob E 0 j (x0, xtail) =
      Q.tensorPrefixHeadInactiveValue prob E j xtail := by
  unfold tensorPrefixCoordinateInactiveValue tensorPrefixHeadInactiveValue
  unfold MultilinearCoefficientModel.tensorPrefixEval
  rw [FiniteOrthonormalEnsemble.tensorPrefixLinearEval_succ_eq_basisLinearEval_head]
  unfold basisLinearEval
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [show
      (FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff prob E n
            (((Q.coord j).coordinateInactivePart 0).tensorCoeff) xtail 0) *
          (E 0).basis 0 x0
        =
      FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff prob E n
        (((Q.coord j).coordinateInactivePart 0).tensorCoeff) xtail 0 by
      rw [show (E 0).basis 0 x0 = 1 by
        exact congrFun (E 0).basis_zero x0]
      ring]
  · intro a _ha ha
    have hcoeff_zero :
        FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff prob E n
            (((Q.coord j).coordinateInactivePart 0).tensorCoeff) xtail a = 0 := by
      unfold FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff
      rw [Finset.sum_eq_zero]
      intro atail _hatail
      unfold MultilinearCoefficientModel.tensorCoeff
      have hhead :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) (n + 1) (a, atail)) 0 = a := by
        rfl
      have hnot :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) (n + 1) (a, atail)) 0 ≠ 0 := by
        rw [hhead]
        exact ha
      simp [MultilinearCoefficientModel.coordinateInactivePart, hnot]
    rw [hcoeff_zero]
    ring
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ 0))

/--
The head inactive value `tensorPrefixHeadInactiveValue` of the degree-`≤ d` part of `Q`, as a
function of the tail sample.
-/
def tensorPrefixHeadLowDegreeInactiveValue
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (d : ℕ)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (xtail : NonemptyTensorPowerType Ω n) : ℝ :=
  (Q.lowDegreePart d).tensorPrefixHeadInactiveValue prob E j xtail

/--
At the head coordinate, the low-degree inactive value is a tail function.
-/
theorem tensorPrefixCoordinateInactiveValue_lowDegree_head_eq_headInactiveValue
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (d : ℕ) (j : Fin k) (x0 : Ω) (xtail : NonemptyTensorPowerType Ω n) :
    (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue prob E 0 j (x0, xtail) =
      Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail := by
  exact (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue_head_eq_headInactiveValue
    prob E j x0 xtail

/--
Head-coordinate replacement step for `truncSmoothApprox lam` applied to the degree-`≤ d` part
of `Q`: replacing the head law `PR` by a moment-matched `PS` (common tail) changes the average
by at most `2 (40 / lam) / 6 · k³ η^{-3d} Inf_0^{≤ d}(Q)^{3/2}`.

This is the paper's fixed-coordinate argument in the case where the replaced coordinate is the
head of a common tail product.
-/
theorem abs_avg_truncSmoothApprox_tensorPrefixLowDegree_head_twoMass_le_propBddEta3_of_momentMatch
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (ER0 : FiniteOrthonormalEnsemble PR m)
    (ES0 : FiniteOrthonormalEnsemble PS m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (Hmatch : DegreeTwoMomentMatch PR PS ER0.basis ES0.basis)
    {α lam : ℝ} (hα0 : 0 < α) (hlam : 0 < lam)
    (hatomR0 : Invariance.MOO.nonzeroAtomMassAtLeast PR α)
    (hatomS0 : Invariance.MOO.nonzeroAtomMassAtLeast PS α)
    (hatomTail : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (Ptail t) α)
    (d : ℕ) :
    let probR := headConsProb PR Ptail
    let probS := headConsProb PS Ptail
    let ER := headConsEnsemble ER0 Etail
    let ES := headConsEnsemble ES0 Etail
    |(FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval probR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval probS ES x))|
      ≤
    2 * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) *
      (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0)) := by
  intro probR probS ER ES
  let PB := FiniteProbabilityMass.tensorPrefixMass Ptail n
  let ψ := UniqueGames.mooExplicitZeta lam
  let base : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
    fun xtail j => Q.tensorPrefixHeadLowDegreeInactiveValue d probR ER j xtail
  let coeff : Fin k → NonemptyTensorPowerType Ω n → Fin (m + 1) → ℝ :=
    fun j xtail => Q.tensorPrefixHeadLowDegreeActiveCoeff d probR ER j xtail
  let lowR : Unit → ℝ := fun _ =>
    (FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        scalarTaylor2Sum ψ
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probR ER 0 j x)
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 j x))
  let lowS : Unit → ℝ := fun _ =>
    (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        scalarTaylor2Sum ψ
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probS ES 0 j x)
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 j x))
  have hR_low :
      lowR () =
        (PB.prod PR).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            scalarTaylor2Sum ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j z)) := by
    unfold lowR PB
    change
      (PR.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            scalarTaylor2Sum ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probR ER 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 j x))
        =
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod PR).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            scalarTaylor2Sum ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j z))
    calc
      (PR.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            scalarTaylor2Sum ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probR ER 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 j x))
          =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            PR.avg
              (fun x0 : Ω =>
                scalarTaylor2Sum ψ
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue
                      probR ER 0 j (x0, xtail))
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                      probR ER 0 j (x0, xtail)))) := by
          exact FiniteProbabilityMass.prod_avg_swap PR
            (FiniteProbabilityMass.tensorPrefixMass Ptail n)
            (fun x0 xtail =>
              scalarTaylor2Sum ψ
                (fun j : Fin k =>
                  (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue
                    probR ER 0 j (x0, xtail))
                (fun j : Fin k =>
                  (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                    probR ER 0 j (x0, xtail)))
      _ =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            PR.avg
              (fun x0 : Ω =>
                scalarTaylor2Sum ψ (base xtail)
                  (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j (xtail, x0)))) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext xtail
          refine congrArg (FiniteProbabilityMass.avg PR) ?_
          funext x0
          unfold scalarTaylor2Sum
          refine Finset.sum_congr rfl ?_
          intro j _hj
          congr 1
          · funext r
            exact Q.tensorPrefixCoordinateInactiveValue_lowDegree_head_eq_headInactiveValue
              probR ER d r x0 xtail
          · funext r
            unfold fiberLinearIncrement coeff
            exact Q.tensorPrefixCoordinateActiveIncrement_lowDegree_head_eq_basisLinearEval
              probR ER d r x0 xtail
      _ =
        ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod PR).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            scalarTaylor2Sum ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j z)) := by
          exact (FiniteProbabilityMass.prod_avg
            (FiniteProbabilityMass.tensorPrefixMass Ptail n) PR
            (fun xtail x0 =>
              scalarTaylor2Sum ψ (base xtail)
                (fun j : Fin k =>
                  fiberLinearIncrement ER0.basis coeff j (xtail, x0)))).symm
  have hS_low :
      lowS () =
        (PB.prod PS).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            scalarTaylor2Sum ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j z)) := by
    unfold lowS PB
    change
      (PS.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            scalarTaylor2Sum ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probS ES 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 j x))
        =
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod PS).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            scalarTaylor2Sum ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j z))
    calc
      (PS.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            scalarTaylor2Sum ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probS ES 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 j x))
          =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            PS.avg
              (fun x0 : Ω =>
                scalarTaylor2Sum ψ
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue
                      probS ES 0 j (x0, xtail))
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                      probS ES 0 j (x0, xtail)))) := by
          exact FiniteProbabilityMass.prod_avg_swap PS
            (FiniteProbabilityMass.tensorPrefixMass Ptail n)
            (fun x0 xtail =>
              scalarTaylor2Sum ψ
                (fun j : Fin k =>
                  (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue
                    probS ES 0 j (x0, xtail))
                (fun j : Fin k =>
                  (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                    probS ES 0 j (x0, xtail)))
      _ =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            PS.avg
              (fun x0 : Ω =>
                scalarTaylor2Sum ψ (base xtail)
                  (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j (xtail, x0)))) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext xtail
          refine congrArg (FiniteProbabilityMass.avg PS) ?_
          funext x0
          unfold scalarTaylor2Sum
          refine Finset.sum_congr rfl ?_
          intro j _hj
          congr 1
          · funext r
            rw [Q.tensorPrefixCoordinateInactiveValue_lowDegree_head_eq_headInactiveValue
              probS ES d r x0 xtail]
            simp [base, tensorPrefixHeadLowDegreeInactiveValue,
              tensorPrefixHeadInactiveValue, FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff,
              headConsProb, headConsEnsemble, probR, probS, ER, ES]
          · funext r
            unfold fiberLinearIncrement coeff
            rw [Q.tensorPrefixCoordinateActiveIncrement_lowDegree_head_eq_basisLinearEval
              probS ES d r x0 xtail]
            unfold tensorPrefixHeadLowDegreeActiveCoeff tensorPrefixHeadActiveCoeff
            unfold FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff
            simp [headConsProb, headConsEnsemble, probR, probS, ER, ES]
      _ =
        ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod PS).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            scalarTaylor2Sum ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j z)) := by
          exact (FiniteProbabilityMass.prod_avg
            (FiniteProbabilityMass.tensorPrefixMass Ptail n) PS
            (fun xtail x0 =>
              scalarTaylor2Sum ψ (base xtail)
                (fun j : Fin k =>
                  fiberLinearIncrement ES0.basis coeff j (xtail, x0)))).symm
  have hlow_total : lowR () = lowS () := by
    have hmatch :=
      avg_prod_scalarTaylor2Sum_linearBasis_eq_of_momentMatch
        (PB := PB) Hmatch ψ base coeff
    rw [hR_low, hS_low]
    exact hmatch
  have hlow : ∀ u : Unit, lowR u = lowS u := by
    intro u
    cases u
    exact hlow_total
  have hR_taylor :
      |(FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval probR ER x)) -
          ∑ u : Unit, lowR u|
        ≤
      (40 / lam) / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 a x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 b x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 c x|)) := by
    simpa [lowR, ψ] using
      (Q.lowDegreePart d).abs_avg_truncSmoothApprox_tensorPrefixEval_sub_avg_scalarTaylor_coordinateSplit_le
        probR ER (0 : Fin ((n + 1) + 1)) hlam
  have hS_taylor :
      |(FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval probS ES x)) -
          ∑ u : Unit, lowS u|
        ≤
      (40 / lam) / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 a x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 b x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 c x|)) := by
    simpa [lowS, ψ] using
      (Q.lowDegreePart d).abs_avg_truncSmoothApprox_tensorPrefixEval_sub_avg_scalarTaylor_coordinateSplit_le
        probS ES (0 : Fin ((n + 1) + 1)) hlam
  have hη : 0 < Invariance.MOO.propBddEta3 α :=
    Invariance.MOO.propBddEta3_pos hα0
  have hI : 0 ≤ Q.lowDegreeInfluence d (0 : Fin ((n + 1) + 1)) :=
    Q.lowDegreeInfluence_nonneg d 0
  have hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probR t) α := by
    intro t
    cases t with
    | zero => exact hatomR0
    | succ t => exact hatomTail t
  have hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probS t) α := by
    intro t
    cases t with
    | zero => exact hatomS0
    | succ t => exact hatomTail t
  let data :=
    Q.cjTwoMassTaylorData_tensorPrefixLowDegreeCoordinateActive_propBddEta3
      probR probS ER ES hα0 hatomR hatomS d (0 : Fin ((n + 1) + 1))
      lowR lowS hlow hR_taylor hS_taylor
  have hstep :=
    FiniteProbabilityMass.cjOneCoordinateExpectationDifference_le_eta_of_taylor_twoMass
      (FiniteProbabilityMass.tensorPrefixMass probR (n + 1))
      (FiniteProbabilityMass.tensorPrefixMass probS (n + 1))
      data.R data.S
      ((FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval probR ER x)))
      ((FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval probS ES x)))
      lowR lowS
      (by positivity : 0 ≤ (40 / lam) / 6)
      hη hI hlow hR_taylor hS_taylor
      data.R_l3_l2 data.S_l3_l2 data.R_second data.S_second
  simpa [data, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hstep

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
