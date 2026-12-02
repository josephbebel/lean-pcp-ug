import UniqueGames.LongCodeMOO.Coordinates.Concrete.Gaussian
import UniqueGames.LongCodeMOO.Coordinates.Active.RestCoeff
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# Conjugation symmetry of the active coefficients

Since `h` is real-valued, `ĥ(-β) = conj ĥ(β)`. If moreover the Gaussian vector `z` satisfies
`z_{(j, -a)} = z_{(j, a)}` (`LongCodePaperGaussianNegInvariant`), every factor of the hybrid
polynomial transforms the same way under `β ↦ -β`. This file proves the resulting identities for
the Gaussian and discrete factors, the rest coefficients and the coefficients of the active
Gaussian variables: the coefficient of `z_{(k, -a)}` is the conjugate of that of `z_{(k, a)}`, so
their real parts agree.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The Gaussian vector `z` is invariant under negating labels: `z_{(j, -a)} = z_{(j, a)}` for
every coordinate `j` and nonzero label `a`. -/
def LongCodePaperGaussianNegInvariant
    {q R : ℕ} [NeZero q]
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : Prop :=
  ∀ (j : Fin R) (a : LongCodePaperGaussianLabel q),
    z ((longCodePaperGaussianEquiv q R) (j, ⟨-a.1, by
      simpa using neg_ne_zero.mpr a.2⟩))
      =
    z ((longCodePaperGaussianEquiv q R) (j, a))

theorem longCodePaperGaussianFactor_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    longCodePaperGaussianFactor (q := q) (R := R) (-β) j z =
      conj (longCodePaperGaussianFactor (q := q) (R := R) β j z) := by
  unfold longCodePaperGaussianFactor
  by_cases hβ : β j = 0
  · have hβneg : (-β) j = 0 := by simp [hβ]
    simp [hβ, hβneg]
  · have hβneg : (-β) j ≠ 0 := by
      simpa using neg_ne_zero.mpr hβ
    let a : LongCodePaperGaussianLabel q := ⟨β j, hβ⟩
    have hz' :
        z ((longCodePaperGaussianEquiv q R) (j, ⟨-β j, hβneg⟩))
          =
        z ((longCodePaperGaussianEquiv q R) (j, a)) := by
      simpa [a] using hz j a
    simp [hβ, hz', a]

theorem longCodePaperCoordinateDiscreteFactor_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R) (x : LongCodePoint q R) :
    longCodePaperDiscreteFactor (q := q) (R := R) (-β) j x =
      conj (longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
  unfold longCodePaperDiscreteFactor
  simpa [sub_eq_add_neg] using
    (AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := q)) (β j * x j))

theorem longCodePaperCoordinateRestCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h (-β) x z =
      conj (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) := by
  unfold longCodePaperCoordinateRestCoeffC
  simp_rw [longCodePaperGaussianFactor_neg_eq_conj (z := z) (hz := hz),
    longCodePaperCoordinateDiscreteFactor_neg_eq_conj]
  rw [longCodeDegree_neg]
  simp [map_mul, map_prod, longCodeFourierCoeffReal_neg_eq_conj]

/-- Under `LongCodePaperGaussianNegInvariant z`, the complex coefficient of `z_{(k, -a)}` is the
conjugate of that of `z_{(k, a)}`. -/
theorem longCodePaperCoordinateGaussianLabelCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h
      ⟨-a.1, by simpa using neg_ne_zero.mpr a.2⟩ x z =
      conj
        (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z) := by
  classical
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [map_sum]
  rw [show
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R =>
            β k = a.1 ∧
              longCodeDegree (q := q) β ≤ d))
        (fun β =>
          conj (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z))
        =
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R =>
            β k = a.1 ∧
              longCodeDegree (q := q) β ≤ d))
        (fun β =>
          longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h (-β) x z) by
      refine Finset.sum_congr rfl ?_
      intro β hβ
      symm
      exact longCodePaperCoordinateRestCoeffC_neg_eq_conj
        (q := q) (R := R) γ k h β x z hz]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    have hk : β k = -a.1 := (Finset.mem_filter.mp hβ).2.1
    have hd : longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2.2
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    exact ⟨by simpa using congrArg Neg.neg hk, by simpa [longCodeDegree_neg] using hd⟩
  · intro β₁ hβ₁ β₂ hβ₂ hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    have hk : β k = a.1 := (Finset.mem_filter.mp hβ).2.1
    have hd : longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2.2
    refine ⟨-β, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    exact ⟨by simpa using congrArg Neg.neg hk, by simpa [longCodeDegree_neg] using hd⟩
  · intro β hβ
    simp

/-- Under `LongCodePaperGaussianNegInvariant z`, the real coefficients of `z_{(k, -a)}` and
`z_{(k, a)}` in the Gaussian active block agree. -/
theorem longCodePaperCoordinateGaussianLabelCoeff_neg_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h
      ⟨-a.1, by simpa using neg_ne_zero.mpr a.2⟩ x z =
      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z := by
  unfold longCodePaperCoordinateGaussianLabelCoeff
  rw [longCodePaperCoordinateGaussianLabelCoeffC_neg_eq_conj
    (q := q) (R := R) γ d k h a x z hz]
  simp

end

end
end UniqueGames
