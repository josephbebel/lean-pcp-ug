import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finite derivative bounds for `Real.smoothTransition`

The transition profile `Real.smoothTransition` is smooth and constant off `[0,1]`, so its value
and its first three derivatives are bounded on `ℝ` (compactness of `[0,1]`).
`exists_smoothTransitionC3DerivativeBounds` produces the four constants, packaged in the
structure `SmoothTransitionC3DerivativeBounds`; they enter the derivative growth estimates for the
smooth clamp used in the invariance principle of Mossel, *Gaussian bounds for noise correlation of
functions* (GAFA 2010), formalized in `Invariance.Mossel`.
-/

namespace ForMathlib

open scoped BigOperators

noncomputable section

/-- `Real.smoothTransition` is identically zero on `(-∞,0)`. -/
theorem smoothTransition_eq_zero_on_Iio :
    Set.EqOn Real.smoothTransition (fun _ : ℝ => 0) (Set.Iio 0) := by
  intro x hx
  exact Real.smoothTransition.zero_of_nonpos hx.le

/-- `Real.smoothTransition` is identically one on `(1,∞)`. -/
theorem smoothTransition_eq_one_on_Ioi :
    Set.EqOn Real.smoothTransition (fun _ : ℝ => 1) (Set.Ioi 1) := by
  intro x hx
  exact Real.smoothTransition.one_of_one_le hx.le

/-- Every derivative of `Real.smoothTransition` vanishes on `(-∞, 0)`. -/
theorem iteratedDeriv_smoothTransition_of_lt_zero
    (r : ℕ) {x : ℝ} (hx : x < 0) :
    iteratedDeriv r Real.smoothTransition x = 0 := by
  have h :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := Real.smoothTransition) (g := fun _ : ℝ => 0)
      smoothTransition_eq_zero_on_Iio isOpen_Iio r hx
  rw [h]
  simp

/-- Every derivative of order at least one of `Real.smoothTransition` vanishes on `(1, ∞)`. -/
theorem iteratedDeriv_smoothTransition_of_one_lt
    (r : ℕ) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv (r + 1) Real.smoothTransition x = 0 := by
  have h :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := Real.smoothTransition) (g := fun _ : ℝ => 1)
      smoothTransition_eq_one_on_Ioi isOpen_Ioi (r + 1) hx
  rw [h]
  rw [iteratedDeriv_const]
  simp

/--
For each derivative order `r` with `1 ≤ r ≤ 3` there is `M ≥ 0` with
`|iteratedDeriv r Real.smoothTransition x| ≤ M` for all real `x`.
-/
theorem exists_abs_iteratedDeriv_smoothTransition_le
    (r : ℕ) (hr : 1 ≤ r) (hr3 : r ≤ 3) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ M := by
  have hsmooth : ContDiff ℝ 3 Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hcont : Continuous (iteratedDeriv r Real.smoothTransition) :=
    hsmooth.continuous_iteratedDeriv r (by exact_mod_cast hr3)
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn with
    ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro x
  by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
  · have hCx : |iteratedDeriv r Real.smoothTransition x| ≤ C := by
      simpa [Real.norm_eq_abs] using hC x hxI
    exact hCx.trans (le_max_left C 0)
  · have hxlt_or : x < 0 ∨ 1 < x := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxI
      exact hxI
    rcases hxlt_or with hxlt | hxgt
    · rw [iteratedDeriv_smoothTransition_of_lt_zero r hxlt]
      simp [le_max_right C 0]
    · rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hr) with ⟨s, rfl⟩
      rw [iteratedDeriv_smoothTransition_of_one_lt s hxgt]
      simp [le_max_right C 0]

/--
The assertion that `M₀, M₁, M₂, M₃` are nonnegative global bounds on the absolute value of
`Real.smoothTransition` and of its first, second and third derivatives.
-/
structure SmoothTransitionC3DerivativeBounds
    (M₀ M₁ M₂ M₃ : ℝ) : Prop where
  value_nonneg : 0 ≤ M₀
  deriv1_nonneg : 0 ≤ M₁
  deriv2_nonneg : 0 ≤ M₂
  deriv3_nonneg : 0 ≤ M₃
  value_le : ∀ x : ℝ, |Real.smoothTransition x| ≤ M₀
  deriv1_le : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M₁
  deriv2_le : ∀ x : ℝ, |iteratedDeriv 2 Real.smoothTransition x| ≤ M₂
  deriv3_le : ∀ x : ℝ, |iteratedDeriv 3 Real.smoothTransition x| ≤ M₃

/-- There are constants `M₀, M₁, M₂, M₃` satisfying `SmoothTransitionC3DerivativeBounds`. -/
theorem exists_smoothTransitionC3DerivativeBounds :
    ∃ M₀ M₁ M₂ M₃ : ℝ,
      SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃ := by
  rcases exists_abs_iteratedDeriv_smoothTransition_le
      1 (by norm_num) (by norm_num) with
    ⟨M₁, hM₁0, hM₁⟩
  rcases exists_abs_iteratedDeriv_smoothTransition_le
      2 (by norm_num) (by norm_num) with
    ⟨M₂, hM₂0, hM₂⟩
  rcases exists_abs_iteratedDeriv_smoothTransition_le
      3 (by norm_num) (by norm_num) with
    ⟨M₃, hM₃0, hM₃⟩
  refine ⟨1, M₁, M₂, M₃, ?_⟩
  refine
    { value_nonneg := by norm_num
      deriv1_nonneg := hM₁0
      deriv2_nonneg := hM₂0
      deriv3_nonneg := hM₃0
      value_le := ?_
      deriv1_le := ?_
      deriv2_le := hM₂
      deriv3_le := hM₃ }
  · intro x
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  · intro x
    simpa [iteratedDeriv_one] using hM₁ x

end

end ForMathlib
