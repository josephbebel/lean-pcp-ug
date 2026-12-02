import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Truncation of Lipschitz test functions

`LipschitzTruncation.truncate M ψ` clamps `ψ` to `[-M, M]`; it is bounded by `M` and keeps the
Lipschitz constant of `ψ`. It is used to remove `|ψ| ≤ 1` hypotheses: the invariance theorem for
bounded tests is applied to the truncation, and the truncation error is controlled by a
second-moment bound.
-/

namespace Invariance.FKMW

open Real

namespace LipschitzTruncation

noncomputable section

/-- Clamp a real-valued function to the interval `[-M, M]`. -/
def truncate (M : ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  fun t => max (-M) (min (ψ t) M)

lemma truncate_apply (M : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    truncate M ψ t = max (-M) (min (ψ t) M) := rfl

/-- The unapplied (η-expanded) form of `truncate`.  `simp [truncate]` only rewrites the
*applied* occurrences via the equation lemma `truncate.eq_1`, so proofs that need to see
`truncate M ψ` itself as a `max`/`min` combination should use this. -/
lemma truncate_eq (M : ℝ) (ψ : ℝ → ℝ) :
    truncate M ψ = fun t => max (-M) (min (ψ t) M) := rfl

lemma abs_truncate_le (M : ℝ) (hM : 0 ≤ M) (ψ : ℝ → ℝ) (t : ℝ) :
    |truncate M ψ t| ≤ M := by
  unfold truncate
  have hmax_lower : -M ≤ max (-M) (min (ψ t) M) := le_max_left _ _
  have hmax_upper : max (-M) (min (ψ t) M) ≤ M := by
    refine max_le ?_ (min_le_right _ _)
    linarith [hM]
  exact abs_le.2 ⟨hmax_lower, hmax_upper⟩

lemma LipschitzWith.truncate {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ) (M : ℝ) :
    LipschitzWith C (truncate M ψ) := by
  -- `t ↦ min (ψ t) M` and `t ↦ max (...) (-M)` preserve the Lipschitz constant.
  simpa [truncate_eq] using (hψ.min_const M).const_max (-M)

end

end LipschitzTruncation

end Invariance.FKMW
