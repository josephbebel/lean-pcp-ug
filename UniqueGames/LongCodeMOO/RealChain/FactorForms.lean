import UniqueGames.LongCodeMOO.RealChain.Model

/-!
# Case-by-case forms of the real-basis Gaussian factor

`longCodePaperRealGaussianFactor β j y` is defined by nested dependent `if`s. This file states
its value in each case: `1` when `β j = 0`; the single real Gaussian `y_{(j, re r)}` when the
representative `r` of `β j` is self-inverse; and `(y_{(j, re r)} ± i · y_{(j, im r)}) / √2`
when `β j = r` or `β j = -r` with `r ≠ -r`.
-/

namespace UniqueGames
section

noncomputable section

theorem longCodePaperRealGaussianFactor_eq_one_of_zero
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j = 0)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β j y = 1 := by
  simp [longCodePaperRealGaussianFactor, hβ]

theorem longCodePaperRealGaussianFactor_eq_re_of_self
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0)
    (hself : (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
      (y ((longCodePaperRealGaussianEquiv q R)
        (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) := by
  unfold longCodePaperRealGaussianFactor
  split_ifs with h0
  · contradiction
  · have hh : h0 = hβ := Subsingleton.elim _ _
    subst hh
    dsimp
    split_ifs with hs
    · rfl
    · contradiction

theorem longCodePaperRealGaussianFactor_eq_add_of_eq_rep
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0)
    (hself : ¬ (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1)
    (hrep : β j = (longCodePaperRealRep (q := q) hβ).1)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((y ((longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) +
          Complex.I * (y ((longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep (q := q) hβ, hself⟩)) : ℂ)) := by
  unfold longCodePaperRealGaussianFactor
  split_ifs with h0
  · contradiction
  · have hh : h0 = hβ := Subsingleton.elim _ _
    subst hh
    dsimp
    split_ifs with hs
    · contradiction
    · rfl

theorem longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0)
    (hself : ¬ (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1)
    (hrep : β j ≠ (longCodePaperRealRep (q := q) hβ).1)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((y ((longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) -
          Complex.I * (y ((longCodePaperRealGaussianEquiv q R)
            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep (q := q) hβ, hself⟩)) : ℂ)) := by
  unfold longCodePaperRealGaussianFactor
  split_ifs with h0
  · contradiction
  · have hh : h0 = hβ := Subsingleton.elim _ _
    subst hh
    dsimp
    split_ifs with hs
    · contradiction
    · have hhs : hs = hself := Subsingleton.elim _ _
      subst hhs
      rfl

end

end
end UniqueGames
