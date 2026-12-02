import UniqueGames.LongCodeMOO.RealChain.Model
import UniqueGames.LongCodeMOO.RealChain.FactorForms
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# Conjugation of the discrete and Gaussian factors

This file proves that the discrete character factor `longCodePaperDiscreteFactor` and the
real-basis Gaussian factor `longCodePaperRealGaussianFactor` of the replacement chain both
satisfy `factor (-β) = conj (factor β)`. These identities depend only on the definitions in
`UniqueGames.LongCodeMOO.RealChain.Model`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

theorem longCodePaperDiscreteFactor_neg_eq_conj_core
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R) (x : LongCodePoint q R) :
    longCodePaperDiscreteFactor (q := q) (R := R) (-β) j x =
      conj (longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
  unfold longCodePaperDiscreteFactor
  simpa [sub_eq_add_neg] using
    (AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := q)) (β j * x j))

theorem longCodePaperRealGaussianFactor_neg_eq_conj_core
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) (-β) j y =
      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y) := by
  classical
  by_cases hβ : β j = 0
  · have hβneg : (-β) j = 0 := by simp [hβ]
    rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβneg]
    rw [longCodePaperRealGaussianFactor_eq_one_of_zero (q := q) (R := R) hβ]
    simp
  · have hβneg : (-β) j ≠ 0 := by
      simpa using neg_ne_zero.mpr hβ
    let r := longCodePaperRealRep (q := q) hβ
    have hrepNeg :
        longCodePaperRealRep (q := q) hβneg = r := by
      exact longCodePaperRealRep_neg_eq (q := q) hβ
    subst r
    by_cases hself :
        (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1
    · have hselfNeg :
          (longCodePaperRealRep (q := q) hβneg).1 =
            -(longCodePaperRealRep (q := q) hβneg).1 := by
        simpa [hrepNeg] using hself
      rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβneg hselfNeg]
      rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself]
      simp [hrepNeg]
    · by_cases hrep : β j = (longCodePaperRealRep (q := q) hβ).1
      · have hselfNeg :
            ¬ (longCodePaperRealRep (q := q) hβneg).1 =
                -(longCodePaperRealRep (q := q) hβneg).1 := by
          simpa [hrepNeg] using hself
        have hnegrep : (-β) j ≠ (longCodePaperRealRep (q := q) hβ).1 := by
          intro h
          have : (longCodePaperRealRep (q := q) hβ).1 =
              -(longCodePaperRealRep (q := q) hβ).1 := by
            calc
              (longCodePaperRealRep (q := q) hβ).1 = β j := hrep.symm
              _ = -((-β) j) := by simp
              _ = -(longCodePaperRealRep (q := q) hβ).1 := by rw [h]
          exact hself this
        rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep (q := q) (R := R) hβneg hselfNeg]
        rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep (q := q) (R := R) hβ hself hrep]
        · simp [sub_eq_add_neg, hrepNeg]
        · simpa [hrepNeg] using hnegrep
      · have hselfNeg :
            ¬ (longCodePaperRealRep (q := q) hβneg).1 =
                -(longCodePaperRealRep (q := q) hβneg).1 := by
          simpa [hrepNeg] using hself
        have hnegrep : (-β) j = (longCodePaperRealRep (q := q) hβ).1 := by
          rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with h | h
          · exact (hrep h).elim
          · have hneg := congrArg Neg.neg h
            simpa using hneg
        rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep (q := q) (R := R) hβneg hselfNeg]
        rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep (q := q) (R := R) hβ hself hrep]
        · simp [sub_eq_add_neg, hrepNeg]
        · simpa [hrepNeg] using hnegrep

end

end
end UniqueGames
