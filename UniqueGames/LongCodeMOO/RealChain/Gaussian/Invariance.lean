import UniqueGames.LongCodeMOO.RealChain.Increment
import UniqueGames.LongCodeMOO.RealChain.FactorForms

/-!
# Independence from the active Gaussians

This file proves that changing one active Gaussian `y_{(k, u)}` leaves unchanged the Gaussian
factors of the other coordinates `j ≠ k`, the base of the chain at step `k`
(`longCodePaperRealChainBase`), the rest coefficients `longCodePaperRealChainRestCoeffC`, the
coordinate coefficients `longCodePaperRealChainCoordCoeff`, and the Gaussian-averaged evaluation
`longCodePaperRealChainGaussianEval`. These identities are used to resample the active
Gaussians when comparing consecutive steps of the real-basis chain.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

theorem longCodePaperRealGaussianFactor_update_of_ne
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j k : Fin R}
    (hjk : j ≠ k)
    (u : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β j
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
      =
    longCodePaperRealGaussianFactor (q := q) (R := R) β j y := by
  by_cases hβ : β j = 0
  · rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ,
      longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ]
  ·
    let r := longCodePaperRealRep (q := q) hβ
    have hre :
        (longCodePaperRealGaussianEquiv q R) (j, .re r)
          ≠
        (longCodePaperRealGaussianEquiv q R) (k, u) := by
      intro hEq
      exact hjk (by
        simpa using congrArg Prod.fst ((longCodePaperRealGaussianEquiv q R).injective hEq))
    by_cases hself : r.1 = -r.1
    · rw [show longCodePaperRealGaussianFactor (q := q) (R := R) β j
          (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) =
            ((Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
              ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) by
            simpa [r] using
              longCodePaperRealGaussianFactor_eq_re_of_self
                (q := q) (R := R) hβ hself
                (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)]
      rw [show longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
            (y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) by
            simpa [r] using
              longCodePaperRealGaussianFactor_eq_re_of_self
                (q := q) (R := R) hβ hself y]
      simp [Function.update, hre]
    · by_cases hrep : β j = r.1
      · have him :
            (longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)
              ≠
            (longCodePaperRealGaussianEquiv q R) (k, u) := by
          intro hEq
          exact hjk (by
            simpa using congrArg Prod.fst ((longCodePaperRealGaussianEquiv q R).injective hEq))
        rw [show longCodePaperRealGaussianFactor (q := q) (R := R) β j
            (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (((Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
                    ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) +
                  Complex.I *
                    ((Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
                      ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) : ℂ)) by
              simpa [r] using
                longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                  (q := q) (R := R) hβ hself hrep
                  (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)]
        rw [show longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) +
                  Complex.I * (y ((longCodePaperRealGaussianEquiv q R)
                    (j, .im ⟨r, hself⟩)) : ℂ)) by
              simpa [r] using
                longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                  (q := q) (R := R) hβ hself hrep y]
        simp [Function.update, hre, him]
      · have him :
            (longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)
              ≠
            (longCodePaperRealGaussianEquiv q R) (k, u) := by
          intro hEq
          exact hjk (by
            simpa using congrArg Prod.fst ((longCodePaperRealGaussianEquiv q R).injective hEq))
        rw [show longCodePaperRealGaussianFactor (q := q) (R := R) β j
            (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (((Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
                    ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) -
                  Complex.I *
                    ((Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
                      ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) : ℂ)) by
              simpa [r] using
                longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                  (q := q) (R := R) hβ hself hrep
                  (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)]
        rw [show longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) -
                  Complex.I * (y ((longCodePaperRealGaussianEquiv q R)
                    (j, .im ⟨r, hself⟩)) : ℂ)) by
              simpa [r] using
                longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                  (q := q) (R := R) hβ hself hrep y]
        simp [Function.update, hre, him]

theorem longCodePaperRealChainBase_update_gaussian_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (u : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperRealChainBase (q := q) (R := R) γ d k h x
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
      =
    longCodePaperRealChainBase (q := q) (R := R) γ d k h x y := by
  unfold longCodePaperRealChainBase longCodePaperRealChainBaseC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hprod :
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j
              (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)))
        =
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjne : j ≠ k := by
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      intro hEq
      subst hEq
      exact (lt_irrefl j.1) hjlt
    exact longCodePaperRealGaussianFactor_update_of_ne
      (q := q) (R := R) hjne u y t
  rw [hprod]

theorem longCodePaperRealChainRestCoeffC_update_gaussian_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (u : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
      =
    longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y := by
  unfold longCodePaperRealChainRestCoeffC
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    intro hEq
    subst hEq
    exact (lt_irrefl j.1) hjlt
  exact longCodePaperRealGaussianFactor_update_of_ne
    (q := q) (R := R) hjne u y t

theorem longCodePaperRealChainCoordCoeff_update_gaussian_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (u v : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) v
      =
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y v := by
  unfold longCodePaperRealChainCoordCoeff
  refine Finset.sum_congr rfl ?_
  intro β hβ
  simp [longCodePaperRealChainRestCoeffC_update_gaussian_active
    (q := q) (R := R) γ k h β x u y t]

theorem longCodePaperRealChainGaussianEval_update_gaussian_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (u : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
      =
    longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y := by
  unfold longCodePaperRealChainGaussianEval
  refine congrArg (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)) ?_
  funext yk
  rw [longCodePaperRealChainBase_update_gaussian_active
    (q := q) (R := R) γ d k h x u y t]
  refine congrArg Ψ ?_
  have hcoeff :
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
        (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
        =
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y := by
    funext v
    exact longCodePaperRealChainCoordCoeff_update_gaussian_active
      (q := q) (R := R) γ d k h x u v y t
  rw [hcoeff]

end

end
end UniqueGames
