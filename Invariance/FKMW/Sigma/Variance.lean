import Mathlib.Basic.Real.Basic

/-!
# The p-like variance factor

Named definitions for the bracket `plikeVarianceBracket n p d = 1 + 4d²/(p(1-p)n)` and the factor
`plikeVarianceFactor n p d = 2 · plikeVarianceBracket n p d` that appear in the `L²` comparison
bounds between `p`-like slices (levels `ℓ` with `|ℓ/n - p| ≤ √(p(1-p)/n)`, `isPLikeSlice`).
-/

namespace Invariance.FKMW

noncomputable section

section

section

/-- The bracket `1 + 4d² / (p(1-p)n)` in the p-like `L²` comparison bounds. -/
noncomputable def plikeVarianceBracket (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)

/-- The factor `2 · (1 + 4d² / (p(1-p)n))`, twice `plikeVarianceBracket`. -/
noncomputable def plikeVarianceFactor (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  plikeVarianceBracket n p d * 2

@[simp] lemma plikeVarianceBracket_def (n : ℕ) (p : ℝ) (d : ℕ) :
    plikeVarianceBracket n p d = 1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) := rfl

@[simp] lemma plikeVarianceFactor_def (n : ℕ) (p : ℝ) (d : ℕ) :
    plikeVarianceFactor n p d = plikeVarianceBracket n p d * 2 := rfl

end

end

end

end Invariance.FKMW
