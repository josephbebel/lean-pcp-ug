import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# Lipschitz bounds from a uniform first-derivative bound

This file defines `MooUniformFirstDerivBound φ M` (`φ` is `C¹` with `|φ'| ≤ M` everywhere) and
proves the mean-value consequence `|φ y - φ x| ≤ M |y - x|`. It is used to turn bounds on mixed
third partials into Lipschitz estimates in the proof of the mixed second-difference bound.
-/

namespace UniqueGames
section

noncomputable section

/-- A one-variable `C¹` function with uniformly bounded first derivative. -/
structure MooUniformFirstDerivBound (φ : ℝ → ℝ) (M : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  bound : ∀ x : ℝ, |deriv φ x| ≤ M

theorem mooUniformFirstDerivBound_nonneg
    {φ : ℝ → ℝ} {M : ℝ} (hφ : MooUniformFirstDerivBound φ M) :
    0 ≤ M := by
  have h0 := hφ.bound 0
  linarith [abs_nonneg (deriv φ 0)]

theorem abs_sub_le_of_firstDerivBound_of_nonneg
    {φ : ℝ → ℝ} {x δ M : ℝ}
    (hδ : 0 ≤ δ) (hφ : MooUniformFirstDerivBound φ M) :
    |φ (x + δ) - φ x| ≤ M * δ := by
  by_cases hzero : δ = 0
  · subst hzero
    simp
  have hδne : 0 ≠ δ := by
    simpa [eq_comm] using hzero
  have hδpos : 0 < δ := lt_of_le_of_ne hδ hδne
  have hcont : ContDiffOn ℝ 1 φ (Set.Icc x (x + δ)) :=
    hφ.contDiff.contDiffOn
  have hbound :
      ∀ y ∈ Set.Icc x (x + δ),
        ‖iteratedDerivWithin 1 φ (Set.Icc x (x + δ)) y‖ ≤ M := by
    intro y hy
    have hycont : ContDiffAt ℝ 1 φ y := hφ.contDiff.contDiffAt
    have hxlt : x < x + δ := by linarith
    have hEq :=
      iteratedDerivWithin_eq_iteratedDeriv
        (𝕜 := ℝ) (n := 1) (f := φ) (s := Set.Icc x (x + δ))
        (uniqueDiffOn_Icc hxlt) hycont hy
    rw [hEq]
    simpa [Real.norm_eq_abs, iteratedDeriv_one] using hφ.bound y
  have hTaylor :=
    taylor_mean_remainder_bound (f := φ) (n := 0)
      (a := x) (b := x + δ) (C := M) (x := x + δ)
      hcont (by constructor <;> linarith) hbound
  calc
    |φ (x + δ) - φ x|
        = ‖φ (x + δ) - taylorWithinEval φ 0 (Set.Icc x (x + δ)) x (x + δ)‖ := by
          rw [taylor_within_zero_eval]
          simp [Real.norm_eq_abs]
    _ ≤ M * ((x + δ) - x) ^ (0 + 1) / Nat.factorial 0 := hTaylor
    _ = M * δ := by
          norm_num [Nat.factorial]

/--
A uniform first-derivative bound `|φ'| ≤ M` gives `|φ (x + δ) - φ x| ≤ M |δ|` for every real `δ`.
-/
theorem abs_sub_le_of_firstDerivBound
    {φ : ℝ → ℝ} {x δ M : ℝ}
    (hφ : MooUniformFirstDerivBound φ M) :
    |φ (x + δ) - φ x| ≤ M * |δ| := by
  by_cases hδ : 0 ≤ δ
  · rw [abs_of_nonneg hδ]
    exact abs_sub_le_of_firstDerivBound_of_nonneg hδ hφ
  · have hδneg : δ < 0 := lt_of_not_ge hδ
    let ψ : ℝ → ℝ := fun t : ℝ => φ (x - t)
    have hψ : MooUniformFirstDerivBound ψ M := by
      constructor
      · change ContDiff ℝ 1 (φ ∘ fun t : ℝ => x + -t)
        exact hφ.contDiff.comp (contDiff_const.sub contDiff_id)
      · intro t
        have hderiv :
            deriv ψ t = -deriv φ (x - t) := by
          simpa [ψ, sub_eq_add_neg] using
            (deriv_comp_const_sub (f := φ) (a := x) (x := t))
        rw [hderiv, abs_neg]
        exact hφ.bound (x - t)
    have hpos :=
      abs_sub_le_of_firstDerivBound_of_nonneg
        (φ := ψ) (x := 0) (δ := -δ) (M := M) (by linarith) hψ
    have habs : -δ = |δ| := by
      rw [abs_of_neg hδneg]
    have hpos' : |φ (x + δ) - φ x| ≤ M * (-δ) := by
      simpa [ψ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hpos
    calc
      |φ (x + δ) - φ x| ≤ M * (-δ) := hpos'
      _ = M * |δ| := by rw [habs]

theorem abs_sub_le_of_firstDerivBound'
    {φ : ℝ → ℝ} {x y M : ℝ}
    (hφ : MooUniformFirstDerivBound φ M) :
    |φ y - φ x| ≤ M * |y - x| := by
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    (abs_sub_le_of_firstDerivBound
      (φ := φ) (x := x) (δ := y - x) (M := M) hφ)

end

end
end UniqueGames
