import UniqueGames.LongCodeMOO.RealChain.Model
import UniqueGames.LongCodeMOO.RealChain.MixedBasis
import UniqueGames.LongCodeMOO.RealChain.FactorConjugation
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# Conjugation symmetry of the replacement-chain factors

The identities `β ↦ -β` ↔ complex conjugation for the real-basis replacement chain, used in the
Parseval computation of the square mass of the chain coefficients:

* the discrete factor at `-β` is the conjugate of the discrete factor at `β`;
* the real-basis Gaussian factor at `-β` is the conjugate of the one at `β`;
* hence the rest coefficient and the rest/chain basis products satisfy the same law (for the
  rest coefficient this also uses `ĥ(-β) = conj ĥ(β)` for real `h`).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

theorem longCodePaperDiscreteFactor_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R) (x : LongCodePoint q R) :
    longCodePaperDiscreteFactor (q := q) (R := R) (-β) j x =
      conj (longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
  simpa using longCodePaperDiscreteFactor_neg_eq_conj_core (q := q) (R := R) β j x

theorem longCodePaperRealGaussianFactor_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) (-β) j y =
      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y) := by
  simpa using longCodePaperRealGaussianFactor_neg_eq_conj_core (q := q) (R := R) β j y

theorem longCodePaperRealChainRestCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h (-β) x y =
      conj (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) := by
  unfold longCodePaperRealChainRestCoeffC
  simp_rw [longCodePaperRealGaussianFactor_neg_eq_conj, longCodePaperDiscreteFactor_neg_eq_conj]
  rw [longCodeDegree_neg]
  simp [longCodeFourierCoeffReal_neg_eq_conj, map_mul, map_prod]

theorem longCodePaperRealChainRestBasisC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainRestBasisC (q := q) (R := R) k (-β) x y =
      conj (longCodePaperRealChainRestBasisC (q := q) (R := R) k β x y) := by
  unfold longCodePaperRealChainRestBasisC
  simp_rw [longCodePaperRealGaussianFactor_neg_eq_conj, longCodePaperDiscreteFactor_neg_eq_conj]
  simp [map_mul, map_prod]

theorem longCodePaperRealChainBasisC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBasisC (q := q) (R := R) k (-β) x y =
      conj (longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
  unfold longCodePaperRealChainBasisC
  simp_rw [longCodePaperRealGaussianFactor_neg_eq_conj, longCodePaperDiscreteFactor_neg_eq_conj]
  simp [map_mul, map_prod]

end

end
end UniqueGames
