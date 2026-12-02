import UniqueGames.LongCodeMOO.Analytic.ThirdDerivBound
import Mathlib.Analysis.Calculus.Taylor

/-!
# Second-order Taylor remainder for a forward increment

The scalar Taylor estimate used in the one-coordinate replacement step of the invariance proof:
if `Ψ` is `C^3` with `|Ψ'''| ≤ M`, then for `δ ≥ 0` the second-order Taylor remainder of `Ψ` at
`x` evaluated at `x + δ` is at most `M δ³ / 2` in absolute value. Signed increments are handled in
`UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned`.
-/

namespace UniqueGames
section

noncomputable section

/-- The bound `M` in `MooUniformThirdDerivBound Ψ M` is nonnegative. -/
theorem mooUniformThirdDerivBound_nonneg
    {Ψ : ℝ → ℝ} {M : ℝ} (hΨ : MooUniformThirdDerivBound Ψ M) :
    0 ≤ M := by
  have h0 := hΨ.2 0
  linarith [abs_nonneg (iteratedDeriv 3 Ψ 0)]

/-- For `δ ≥ 0` and `Ψ` that is `C^3` with `|Ψ'''| ≤ M`,
`|Ψ(x + δ) - P₂(x + δ)| ≤ M δ³ / 2`, where `P₂` is the degree-2 Taylor polynomial of `Ψ` at `x`
within `[x, x + δ]`. -/
theorem abs_sub_taylorWithinEval_two_le_of_nonneg
    {Ψ : ℝ → ℝ} {M x δ : ℝ}
    (hδ : 0 ≤ δ) (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Ψ (x + δ) - taylorWithinEval Ψ 2 (Set.Icc x (x + δ)) x (x + δ)|
      ≤ M * δ ^ 3 / 2 := by
  by_cases hzero : δ = 0
  · subst hzero
    simp
  have hδne : 0 ≠ δ := by
    simpa [eq_comm] using hzero
  have hδpos : 0 < δ := lt_of_le_of_ne hδ hδne
  have hcont : ContDiffOn ℝ 3 Ψ (Set.Icc x (x + δ)) :=
    hΨ.1.contDiffOn
  have hbound :
      ∀ y ∈ Set.Icc x (x + δ),
        ‖iteratedDerivWithin 3 Ψ (Set.Icc x (x + δ)) y‖ ≤ M := by
    intro y hy
    have hycont : ContDiffAt ℝ 3 Ψ y := hΨ.1.contDiffAt
    have hxlt : x < x + δ := by linarith
    have hEq := iteratedDerivWithin_eq_iteratedDeriv
      (𝕜 := ℝ) (s := Set.Icc x (x + δ))
      (uniqueDiffOn_Icc hxlt) hycont hy
    rw [hEq]
    simpa [Real.norm_eq_abs] using hΨ.2 y
  have hTaylor :=
    taylor_mean_remainder_bound (f := Ψ)
      (a := x) (b := x + δ) (C := M) (x := x + δ)
      hcont (by constructor <;> linarith) hbound
  have hM : 0 ≤ M := mooUniformThirdDerivBound_nonneg hΨ
  have hδpow : 0 ≤ δ ^ 3 := by positivity
  calc
    |Ψ (x + δ) - taylorWithinEval Ψ 2 (Set.Icc x (x + δ)) x (x + δ)|
      = ‖Ψ (x + δ) - taylorWithinEval Ψ 2 (Set.Icc x (x + δ)) x (x + δ)‖ := by
          simp [Real.norm_eq_abs]
    _ ≤ M * ((x + δ) - x) ^ (2 + 1) / Nat.factorial 2 := hTaylor
    _ = M * δ ^ 3 / 2 := by
          norm_num [Nat.factorial]

end

end
end UniqueGames
