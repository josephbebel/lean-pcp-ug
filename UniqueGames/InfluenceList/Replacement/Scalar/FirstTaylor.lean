import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# First-order scalar Taylor remainder

This file defines `MooUniformSecondDerivBound φ M` (`φ` is `C²` with `|φ''| ≤ M` everywhere) and
proves the first-order Taylor bound `|φ (x + δ) - φ x - φ' x δ| ≤ M |δ|²`. The mixed part of
one-coordinate replacement applies it to a one-variable section whose second derivative is
proportional to the displacement in the other coordinate.
-/

namespace UniqueGames
section

noncomputable section

/-- A one-variable `C²` function with uniformly bounded second derivative. -/
structure MooUniformSecondDerivBound (φ : ℝ → ℝ) (M : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 φ
  bound : ∀ x : ℝ, |iteratedDeriv 2 φ x| ≤ M

theorem mooUniformSecondDerivBound_nonneg
    {φ : ℝ → ℝ} {M : ℝ} (hφ : MooUniformSecondDerivBound φ M) :
    0 ≤ M := by
  have h0 := hφ.bound 0
  linarith [abs_nonneg (iteratedDeriv 2 φ 0)]

theorem abs_sub_explicit_taylor_one_le_of_nonneg
    {φ : ℝ → ℝ} {x δ M : ℝ}
    (hδ : 0 ≤ δ) (hφ : MooUniformSecondDerivBound φ M) :
    |φ (x + δ) - (φ x + deriv φ x * δ)| ≤ M * δ ^ (2 : ℕ) := by
  by_cases hzero : δ = 0
  · subst hzero
    simp
  have hδne : 0 ≠ δ := by
    simpa [eq_comm] using hzero
  have hδpos : 0 < δ := lt_of_le_of_ne hδ hδne
  have hcont : ContDiffOn ℝ 2 φ (Set.Icc x (x + δ)) :=
    hφ.contDiff.contDiffOn
  have hbound :
      ∀ y ∈ Set.Icc x (x + δ),
        ‖iteratedDerivWithin 2 φ (Set.Icc x (x + δ)) y‖ ≤ M := by
    intro y hy
    have hycont : ContDiffAt ℝ 2 φ y := hφ.contDiff.contDiffAt
    have hxlt : x < x + δ := by linarith
    have hEq :=
      iteratedDerivWithin_eq_iteratedDeriv
        (𝕜 := ℝ) (n := 2) (f := φ) (s := Set.Icc x (x + δ))
        (uniqueDiffOn_Icc hxlt) hycont hy
    rw [hEq]
    simpa [Real.norm_eq_abs] using hφ.bound y
  have hTaylor :=
    taylor_mean_remainder_bound (f := φ) (n := 1)
      (a := x) (b := x + δ) (C := M) (x := x + δ)
      hcont (by constructor <;> linarith) hbound
  have hUnique : UniqueDiffOn ℝ (Set.Icc x (x + δ)) :=
    uniqueDiffOn_Icc (by linarith)
  have hxmem : x ∈ Set.Icc x (x + δ) := by
    constructor <;> linarith
  have h1within :
      iteratedDerivWithin 1 φ (Set.Icc x (x + δ)) x =
        iteratedDeriv 1 φ x := by
    simpa using
      iteratedDerivWithin_eq_iteratedDeriv
        (𝕜 := ℝ) (n := 1) (f := φ) (s := Set.Icc x (x + δ))
        hUnique (hφ.contDiff.contDiffAt.of_le (by norm_num)) hxmem
  have htaylorEval :
      taylorWithinEval φ 1 (Set.Icc x (x + δ)) x (x + δ) =
        φ x + deriv φ x * δ := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp [h1within, iteratedDeriv_one]
    ring
  calc
    |φ (x + δ) - (φ x + deriv φ x * δ)|
        = ‖φ (x + δ) - taylorWithinEval φ 1 (Set.Icc x (x + δ)) x (x + δ)‖ := by
          rw [htaylorEval]
          simp [Real.norm_eq_abs]
    _ ≤ M * ((x + δ) - x) ^ (1 + 1) / Nat.factorial 1 := hTaylor
    _ = M * δ ^ (2 : ℕ) := by
          norm_num [Nat.factorial]

/-- First-order Taylor bound: if `|φ''| ≤ M`, then `|φ (x + δ) - (φ x + φ' x δ)| ≤ M |δ|²`. -/
theorem abs_sub_explicit_taylor_one_le
    {φ : ℝ → ℝ} {x δ M : ℝ}
    (hφ : MooUniformSecondDerivBound φ M) :
    |φ (x + δ) - (φ x + deriv φ x * δ)| ≤ M * |δ| ^ (2 : ℕ) := by
  by_cases hδ : 0 ≤ δ
  · rw [abs_of_nonneg hδ]
    exact abs_sub_explicit_taylor_one_le_of_nonneg hδ hφ
  · have hδneg : δ < 0 := lt_of_not_ge hδ
    let ψ : ℝ → ℝ := fun t : ℝ => φ (x - t)
    have hψ : MooUniformSecondDerivBound ψ M := by
      constructor
      · change ContDiff ℝ 2 (φ ∘ fun t : ℝ => x + -t)
        exact hφ.contDiff.comp (contDiff_const.sub contDiff_id)
      · intro t
        have hiter2 :
            iteratedDeriv 2 ψ t = iteratedDeriv 2 φ (x - t) := by
          have htmp :=
            congrFun
              (iteratedDeriv_comp_const_sub (𝕜 := ℝ) (n := 2) (f := φ) x) t
          rw [show ((-1 : ℝ) ^ 2) = (1 : ℝ) by norm_num, one_smul] at htmp
          simpa [ψ, sub_eq_add_neg] using htmp
        rw [hiter2]
        exact hφ.bound (x - t)
    have hpos :=
      abs_sub_explicit_taylor_one_le_of_nonneg
        (φ := ψ) (x := 0) (δ := -δ) (M := M) (by linarith) hψ
    have hderiv :
        deriv ψ 0 = -deriv φ x := by
      simpa [ψ, sub_eq_add_neg] using
        (deriv_comp_const_sub (f := φ) (a := x) (x := 0))
    have hsquare : (-δ) ^ (2 : ℕ) = |δ| ^ (2 : ℕ) := by
      rw [abs_of_neg hδneg]
    rw [hderiv, hsquare] at hpos
    simpa [ψ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm,
      mul_left_comm, mul_assoc] using hpos

/-- One-sided form of `abs_sub_explicit_taylor_one_le`:
`φ (x + a) - φ x ≤ φ' x a + M |a|²`. -/
theorem firstOrderTaylorPointwise_le_of_secondDerivBound
    {φ : ℝ → ℝ} {x a M : ℝ}
    (hφ : MooUniformSecondDerivBound φ M) :
    φ (x + a) - φ x ≤ deriv φ x * a + M * |a| ^ (2 : ℕ) := by
  have hAbs :=
    abs_sub_explicit_taylor_one_le (φ := φ) (x := x) (δ := a) (M := M) hφ
  have hupper :
      φ (x + a) - (φ x + deriv φ x * a) ≤ M * |a| ^ (2 : ℕ) :=
    (le_abs_self _).trans hAbs
  linarith

/--
A centered first-order Taylor estimate: if `φ 0 = 0` and `φ' 0 = slope`,
then `φ t` is within `M |t|²` of `slope * t`.
-/
theorem abs_sub_linear_at_zero_le_of_secondDerivBound
    {φ : ℝ → ℝ} {slope t M : ℝ}
    (hφ : MooUniformSecondDerivBound φ M)
    (hzero : φ 0 = 0)
    (hderiv : deriv φ 0 = slope) :
    |φ t - slope * t| ≤ M * |t| ^ (2 : ℕ) := by
  have h :=
    abs_sub_explicit_taylor_one_le
      (φ := φ) (x := 0) (δ := t) (M := M) hφ
  simpa [hzero, hderiv] using h

end

end
end UniqueGames
