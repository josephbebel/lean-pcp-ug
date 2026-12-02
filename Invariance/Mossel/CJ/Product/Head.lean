import Invariance.Mossel.CJ.HeadZeta
import Invariance.Mossel.CJ.TensorPrefix.ProductTaylor

/-!
# Head-coordinate replacement step for a product smoother

This file is the product-smoother analogue of `Invariance.Mossel.CJ.HeadZeta`. It proves the
head-coordinate replacement step of the invariance principle (Theorem 4.1 of Mossel, *Gaussian
bounds for noise correlation of functions*, called CJ in Lean names) for `productSmooth ψ`,
which is needed for the `truncProd` case of Theorem 4.2.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Head-coordinate replacement step for a coordinatewise product smoother `productSmooth ψ`
applied to the degree-`≤ d` part of `Q`: replacing the head law `PR` by a moment-matched `PS`
(common tail) changes the average by at most
`2 (productLineThirdConstant D₁ D₂ D₃ / 6) k³ η^{-3d} Inf_0^{≤ d}(Q)^{3/2}`.

The scalar smoother enters only through the `ScalarProductC3Bounds` derivative bounds.
-/
theorem abs_avg_productSmooth_tensorPrefixLowDegree_head_twoMass_le_propBddEta3_of_momentMatch
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (ER0 : FiniteOrthonormalEnsemble PR m)
    (ES0 : FiniteOrthonormalEnsemble PS m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (Hmatch : DegreeTwoMomentMatch PR PS ER0.basis ES0.basis)
    {ψ : ℝ → ℝ} {D₁ D₂ D₃ α : ℝ}
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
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
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval probR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval probS ES x))|
      ≤
    2 * (productLineThirdConstant D₁ D₂ D₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) *
      (Q.lowDegreeInfluence d 0 * Real.sqrt (Q.lowDegreeInfluence d 0)) := by
  intro probR probS ER ES
  let PB := FiniteProbabilityMass.tensorPrefixMass Ptail n
  let base : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
    fun xtail j => Q.tensorPrefixHeadLowDegreeInactiveValue d probR ER j xtail
  let coeff : Fin k → NonemptyTensorPowerType Ω n → Fin (m + 1) → ℝ :=
    fun j xtail => Q.tensorPrefixHeadLowDegreeActiveCoeff d probR ER j xtail
  let lowR : Unit → ℝ := fun _ =>
    (FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        productTaylorLowAlong ψ
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probR ER 0 j x)
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 j x))
  let lowS : Unit → ℝ := fun _ =>
    (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
      (fun x : NonemptyTensorPowerType Ω (n + 1) =>
        productTaylorLowAlong ψ
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probS ES 0 j x)
          (fun j : Fin k =>
            (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 j x))
  have hR_low :
      lowR () =
        (PB.prod PR).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            productTaylorLowAlong ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j z)) := by
    unfold lowR PB
    change
      (PR.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            productTaylorLowAlong ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probR ER 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 j x))
        =
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod PR).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            productTaylorLowAlong ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j z))
    calc
      (PR.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            productTaylorLowAlong ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probR ER 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 j x))
          =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            PR.avg
              (fun x0 : Ω =>
                productTaylorLowAlong ψ
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue
                      probR ER 0 j (x0, xtail))
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                      probR ER 0 j (x0, xtail)))) := by
          exact FiniteProbabilityMass.prod_avg_swap PR
            (FiniteProbabilityMass.tensorPrefixMass Ptail n)
            (fun x0 xtail =>
              productTaylorLowAlong ψ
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
                productTaylorLowAlong ψ (base xtail)
                  (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j (xtail, x0)))) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext xtail
          refine congrArg (FiniteProbabilityMass.avg PR) ?_
          funext x0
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
            productTaylorLowAlong ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ER0.basis coeff j z)) := by
          exact (FiniteProbabilityMass.prod_avg
            (FiniteProbabilityMass.tensorPrefixMass Ptail n) PR
            (fun xtail x0 =>
              productTaylorLowAlong ψ (base xtail)
                (fun j : Fin k =>
                  fiberLinearIncrement ER0.basis coeff j (xtail, x0)))).symm
  have hS_low :
      lowS () =
        (PB.prod PS).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            productTaylorLowAlong ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j z)) := by
    unfold lowS PB
    change
      (PS.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            productTaylorLowAlong ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probS ES 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 j x))
        =
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod PS).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            productTaylorLowAlong ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j z))
    calc
      (PS.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            productTaylorLowAlong ψ
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue probS ES 0 j x)
              (fun j : Fin k =>
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 j x))
          =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            PS.avg
              (fun x0 : Ω =>
                productTaylorLowAlong ψ
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateInactiveValue
                      probS ES 0 j (x0, xtail))
                  (fun j : Fin k =>
                    (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                      probS ES 0 j (x0, xtail)))) := by
          exact FiniteProbabilityMass.prod_avg_swap PS
            (FiniteProbabilityMass.tensorPrefixMass Ptail n)
            (fun x0 xtail =>
              productTaylorLowAlong ψ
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
                productTaylorLowAlong ψ (base xtail)
                  (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j (xtail, x0)))) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext xtail
          refine congrArg (FiniteProbabilityMass.avg PS) ?_
          funext x0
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
            productTaylorLowAlong ψ (base z.1)
              (fun j : Fin k => fiberLinearIncrement ES0.basis coeff j z)) := by
          exact (FiniteProbabilityMass.prod_avg
            (FiniteProbabilityMass.tensorPrefixMass Ptail n) PS
            (fun xtail x0 =>
              productTaylorLowAlong ψ (base xtail)
                (fun j : Fin k =>
                  fiberLinearIncrement ES0.basis coeff j (xtail, x0)))).symm
  have hlow_total : lowR () = lowS () := by
    have hmatch :=
      avg_prod_productTaylorLowAlong_linearBasis_eq_of_momentMatch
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
            productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval probR ER x)) -
          ∑ u : Unit, lowR u|
        ≤
      productLineThirdConstant D₁ D₂ D₃ / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 a x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 b x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER 0 c x|)) := by
    simpa [lowR] using
      (Q.lowDegreePart d).abs_avg_productSmooth_tensorPrefixEval_sub_avg_productTaylorLowAlong_coordinateSplit_le
        probR ER (0 : Fin ((n + 1) + 1)) Hψ
  have hS_taylor :
      |(FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval probS ES x)) -
          ∑ u : Unit, lowS u|
        ≤
      productLineThirdConstant D₁ D₂ D₃ / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 a x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 b x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES 0 c x|)) := by
    simpa [lowS] using
      (Q.lowDegreePart d).abs_avg_productSmooth_tensorPrefixEval_sub_avg_productTaylorLowAlong_coordinateSplit_le
        probS ES (0 : Fin ((n + 1) + 1)) Hψ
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
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval probR ER x)))
      ((FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval probS ES x)))
      lowR lowS
      (by
        exact div_nonneg
          (productLineThirdConstant_nonneg
            Hψ.deriv_nonneg Hψ.deriv2_nonneg Hψ.deriv3_nonneg)
          (by norm_num))
      hη hI hlow hR_taylor hS_taylor
      data.R_l3_l2 data.S_l3_l2 data.R_second data.S_second
  simpa [data, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hstep

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
