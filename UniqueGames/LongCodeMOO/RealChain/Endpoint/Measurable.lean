import UniqueGames.LongCodeMOO.RealChain.Endpoint.Basic
import UniqueGames.LongCodeMOO.RealChain.FactorForms

/-!
# Measurability of the chain endpoint

The real-basis Gaussian factors `longCodePaperRealGaussianFactor` and the chain endpoint
polynomial `longCodePaperRealChainEndpointPoly` (and its complex form) are measurable functions
of the Gaussian vector.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

lemma measurable_longCodePaperRealGaussianFactor
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R) :
    Measurable (longCodePaperRealGaussianFactor (q := q) (R := R) β j) := by
  classical
  by_cases hβ : β j = 0
  · have hfun :
        longCodePaperRealGaussianFactor (q := q) (R := R) β j =
          fun _ : Fin (longCodePaperRealGaussianDim q R) → ℝ => (1 : ℂ) := by
      funext y
      rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ y]
    rw [hfun]
    exact measurable_const
  · by_cases hself : (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1
    · have hfun :
          longCodePaperRealGaussianFactor (q := q) (R := R) β j =
            fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              (y ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) := by
        funext y
        rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself y]
      rw [hfun]
      exact Complex.measurable_ofReal.comp
        (measurable_pi_apply
          ((longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))))
    · by_cases hrep : β j = (longCodePaperRealRep (q := q) hβ).1
      · let reIdx :=
          (longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))
        let imIdx :=
          (longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep (q := q) hβ, hself⟩)
        have hre : Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ((y reIdx : ℝ) : ℂ)) := by
          exact Complex.measurable_ofReal.comp (measurable_pi_apply reIdx)
        have him : Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ((y imIdx : ℝ) : ℂ)) := by
          exact Complex.measurable_ofReal.comp (measurable_pi_apply imIdx)
        have hsum :
            Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              ((y reIdx : ℝ) : ℂ) + Complex.I * ((y imIdx : ℝ) : ℂ)) := by
          exact hre.add (measurable_const.mul him)
        have hmul :
            Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (((y reIdx : ℝ) : ℂ) + Complex.I * ((y imIdx : ℝ) : ℂ)))) := by
          exact measurable_const.mul hsum
        have hfun :
            longCodePaperRealGaussianFactor (q := q) (R := R) β j =
              fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  (((y reIdx : ℝ) : ℂ) + Complex.I * ((y imIdx : ℝ) : ℂ))) := by
          funext y
          rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep (q := q) (R := R) hβ hself hrep y]
        rw [hfun]
        simpa [reIdx, imIdx] using hmul
      · let reIdx :=
          (longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))
        let imIdx :=
          (longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep (q := q) hβ, hself⟩)
        have hre : Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ((y reIdx : ℝ) : ℂ)) := by
          exact Complex.measurable_ofReal.comp (measurable_pi_apply reIdx)
        have him : Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            ((y imIdx : ℝ) : ℂ)) := by
          exact Complex.measurable_ofReal.comp (measurable_pi_apply imIdx)
        have hsum :
            Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              ((y reIdx : ℝ) : ℂ) - Complex.I * ((y imIdx : ℝ) : ℂ)) := by
          exact hre.sub (measurable_const.mul him)
        have hmul :
            Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (((y reIdx : ℝ) : ℂ) - Complex.I * ((y imIdx : ℝ) : ℂ)))) := by
          exact measurable_const.mul hsum
        have hfun :
            longCodePaperRealGaussianFactor (q := q) (R := R) β j =
              fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  (((y reIdx : ℝ) : ℂ) - Complex.I * ((y imIdx : ℝ) : ℂ))) := by
          funext y
          rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep (q := q) (R := R) hβ hself hrep y]
        rw [hfun]
        simpa [reIdx, imIdx] using hmul

lemma measurable_longCodePaperRealChainEndpointPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Measurable (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h) := by
  classical
  unfold longCodePaperRealChainEndpointPolyC
  refine Finset.measurable_sum _ ?_
  intro β hβ
  exact (measurable_const.mul <|
    Finset.measurable_prod _ fun j hj =>
      measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β j)

lemma measurable_longCodePaperRealChainEndpointPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Measurable (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h) := by
  unfold longCodePaperRealChainEndpointPoly
  exact Complex.continuous_re.measurable.comp
    (measurable_longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h)

end

end
end UniqueGames
