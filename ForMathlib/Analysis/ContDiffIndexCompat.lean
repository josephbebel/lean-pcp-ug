import Mathlib.Data.ENat.Basic

namespace ForMathlib.Compat

/-!
# Order lemmas for `WithTop ℕ∞` smoothness indices

The smoothness index of `ContDiff` has type `WithTop ℕ∞`, where `le_top` and the order on
natural-number casts do not always elaborate directly. This file provides the inequalities
`m ≤ ⊤` and `(a : WithTop ℕ∞) ≤ b` for `a ≤ b`, for use with `ContDiff.of_le` and similar.
-/

lemma withTopNatInf_le_top (m : WithTop ℕ∞) : m ≤ (⊤ : WithTop ℕ∞) := by
  change @LE.le (WithTop ℕ∞) WithTop.instLE m ⊤
  rw [WithTop.le_def]
  exact Or.inl rfl

lemma withTop_enat_nat_le_top (k : ℕ) : (k : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞) :=
  withTopNatInf_le_top (m := (k : WithTop ℕ∞))

lemma withTopNatInf_le_of_nat_le {a b : ℕ} (hab : a ≤ b) :
    (a : WithTop ℕ∞) ≤ (b : WithTop ℕ∞) := by
  -- `WithTop ℕ∞ = WithTop (WithTop ℕ)`, so peel off `WithTop` twice.
  refine (WithTop.coe_le_coe (a := (b : ℕ∞)) (b := (a : ℕ∞))).2 ?_
  exact (WithTop.coe_le_coe (a := b) (b := a)).2 hab

end ForMathlib.Compat
