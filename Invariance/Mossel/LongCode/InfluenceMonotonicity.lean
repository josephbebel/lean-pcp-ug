import UniqueGames.LongCode.Influence

/-!
# Monotonicity of long-code low-degree influence

The low-degree influence of coordinate `i` on a `q`-ary long-code function, the Fourier mass on
characters of degree at most `d` that involve `i`, is monotone in the cutoff `d`.
-/

namespace Invariance.Mossel
open UniqueGames

open scoped BigOperators

noncomputable section

/--
For `d ≤ e`, the degree-`≤ d` influence of coordinate `i` on a `q`-ary long-code function is at
most its degree-`≤ e` influence.
-/
theorem longCodeLowDegreeInfluence_mono
    {q R : ℕ} [NeZero q] {d e : ℕ} (hde : d ≤ e)
    (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) d h i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) e h i := by
  classical
  unfold longCodeLowDegreeInfluence
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro α hα
      simp at hα ⊢
      exact ⟨hα.1, hα.2.trans hde⟩)
    (by
      intro α _hα _hnot
      exact Complex.normSq_nonneg _)

end

end Invariance.Mossel
