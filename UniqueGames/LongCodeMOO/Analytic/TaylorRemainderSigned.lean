import UniqueGames.LongCodeMOO.Analytic.TaylorRemainder
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Second-order Taylor remainder for a signed increment

Symmetric versions of the estimate in `UniqueGames.LongCodeMOO.Analytic.TaylorRemainder`. In the
replacement (hybrid) argument of the invariance proof the increment of a coordinate block can
have either sign, so the bounds here are stated with `|δ|³`: for `Ψ` that is `C^3` with
`|Ψ'''| ≤ M`,

* `abs_sub_explicit_taylor_two_le_sixth`:
  `|Ψ(x + δ) - (Ψ x + Ψ'(x) δ + Ψ''(x) δ² / 2)| ≤ M |δ|³ / 6`;
* `abs_sub_taylorWithinEval_two_le_abs_cube`: the same remainder, written with
  `taylorWithinEval`, is at most `M |y - x|³ / 2`.
-/

namespace UniqueGames
section

noncomputable section

/-- For `C^3` `Ψ`, the degree-2 Taylor polynomial of `Ψ` at `x` within the interval between `x`
and `x + δ`, evaluated at `x + δ`, is `Ψ x + Ψ'(x) δ + Ψ''(x) δ² / 2`. -/
lemma taylorWithinEval_two_eq_explicit_signed
    {Ψ : ℝ → ℝ} {x δ : ℝ}
    (hΨ : ContDiff ℝ 3 Ψ) :
    taylorWithinEval Ψ 2 (Set.Icc (min x (x + δ)) (max x (x + δ))) x (x + δ) =
      Ψ x + deriv Ψ x * δ + (iteratedDeriv 2 Ψ x / 2) * δ ^ 2 := by
  by_cases hzero : δ = 0
  · subst hzero
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp
  by_cases hδ : 0 ≤ δ
  · have hxxδ : x < x + δ := by
      have hδne : 0 ≠ δ := by simpa [eq_comm] using hzero
      have hδpos : 0 < δ := lt_of_le_of_ne hδ hδne
      linarith
    have h1cont : ContDiffAt ℝ 1 Ψ x := hΨ.contDiffAt.of_le (by norm_num)
    have h2cont : ContDiffAt ℝ 2 Ψ x := hΨ.contDiffAt.of_le (by norm_num)
    have h1 :
        iteratedDerivWithin 1 Ψ (Set.Icc x (x + δ)) x = iteratedDeriv 1 Ψ x := by
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv
          (𝕜 := ℝ) (s := Set.Icc x (x + δ)) (uniqueDiffOn_Icc hxxδ) h1cont
          (by constructor <;> linarith : x ∈ Set.Icc x (x + δ))
    have h2 :
        iteratedDerivWithin 2 Ψ (Set.Icc x (x + δ)) x = iteratedDeriv 2 Ψ x := by
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv
          (𝕜 := ℝ) (s := Set.Icc x (x + δ)) (uniqueDiffOn_Icc hxxδ) h2cont
          (by constructor <;> linarith : x ∈ Set.Icc x (x + δ))
    have hmin : min x (x + δ) = x := by simp [hδ]
    have hmax : max x (x + δ) = x + δ := by simp [hδ]
    rw [hmin, hmax, taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [h1, h2]
    ring
  · have hδneg : δ < 0 := lt_of_not_ge hδ
    have hδle : δ ≤ 0 := le_of_lt hδneg
    have h1cont : ContDiffAt ℝ 1 Ψ x := hΨ.contDiffAt.of_le (by norm_num)
    have h2cont : ContDiffAt ℝ 2 Ψ x := hΨ.contDiffAt.of_le (by norm_num)
    have h1 :
        iteratedDerivWithin 1 Ψ (Set.Icc (x + δ) x) x = iteratedDeriv 1 Ψ x := by
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv
          (𝕜 := ℝ) (s := Set.Icc (x + δ) x) (uniqueDiffOn_Icc (by linarith)) h1cont
          (by constructor <;> linarith : x ∈ Set.Icc (x + δ) x)
    have h2 :
        iteratedDerivWithin 2 Ψ (Set.Icc (x + δ) x) x = iteratedDeriv 2 Ψ x := by
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv
          (𝕜 := ℝ) (s := Set.Icc (x + δ) x) (uniqueDiffOn_Icc (by linarith)) h2cont
          (by constructor <;> linarith : x ∈ Set.Icc (x + δ) x)
    have hmin : min x (x + δ) = x + δ := by simp [hδle]
    have hmax : max x (x + δ) = x := by simp [hδle]
    rw [hmin, hmax, taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [h1, h2]
    ring

/-- Lagrange form of the remainder for `δ ≥ 0`:
`|Ψ(x + δ) - (Ψ x + Ψ'(x) δ + Ψ''(x) δ² / 2)| ≤ M δ³ / 6` when `|Ψ'''| ≤ M`. -/
theorem abs_sub_explicit_taylor_two_le_sixth_of_nonneg
    {Ψ : ℝ → ℝ} {x δ M : ℝ}
    (hδ : 0 ≤ δ) (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Ψ (x + δ) - (Ψ x + deriv Ψ x * δ + (iteratedDeriv 2 Ψ x / 2) * δ ^ 2)|
      ≤ M * ((1 : ℝ) / 6) * δ ^ 3 := by
  by_cases hzero : δ = 0
  · subst hzero
    simp
  have hδne : 0 ≠ δ := by
    simpa [eq_comm] using hzero
  have hδpos : 0 < δ := lt_of_le_of_ne hδ hδne
  have hlag :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := Ψ) (x₀ := x) (x := x + δ) (n := 2) (by linarith) hΨ.1.contDiffOn
  rcases hlag with ⟨ξ, hξ, hξeq⟩
  have hexp :
      taylorWithinEval Ψ 2 (Set.uIcc x (x + δ)) x (x + δ) =
        Ψ x + deriv Ψ x * δ + (iteratedDeriv 2 Ψ x / 2) * δ ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hxxδ : x < x + δ := by linarith
    have huIcc : Set.uIcc x (x + δ) = Set.Icc x (x + δ) := Set.uIcc_of_le (by linarith)
    rw [huIcc]
    have hu : UniqueDiffOn ℝ (Set.Icc x (x + δ)) := uniqueDiffOn_Icc hxxδ
    have hxmem : x ∈ Set.Icc x (x + δ) := by
      constructor <;> linarith
    have h1cont : ContDiffAt ℝ 1 Ψ x := hΨ.1.contDiffAt.of_le (by norm_num)
    have h2cont : ContDiffAt ℝ 2 Ψ x := hΨ.1.contDiffAt.of_le (by norm_num)
    have h1 :
        iteratedDerivWithin 1 Ψ (Set.Icc x (x + δ)) x = iteratedDeriv 1 Ψ x := by
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv
          (𝕜 := ℝ) (s := Set.Icc x (x + δ)) hu h1cont hxmem
    have h2 :
        iteratedDerivWithin 2 Ψ (Set.Icc x (x + δ)) x = iteratedDeriv 2 Ψ x := by
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv
          (𝕜 := ℝ) (s := Set.Icc x (x + δ)) hu h2cont hxmem
    simp [h1, h2]
    ring
  rw [← hexp, hξeq]
  have hMnonneg : 0 ≤ M := mooUniformThirdDerivBound_nonneg hΨ
  have hδpow : 0 ≤ δ ^ 3 := by positivity
  have habsξ : |iteratedDeriv 3 Ψ ξ| ≤ M := hΨ.2 ξ
  rw [show ((x + δ) - x) ^ (2 + 1) = δ ^ 3 by ring]
  norm_num [Nat.factorial]
  rw [abs_div, abs_mul, abs_of_nonneg hδpow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  nlinarith

/-- For any real `δ`, `|Ψ(x + δ) - (Ψ x + Ψ'(x) δ + Ψ''(x) δ² / 2)| ≤ M |δ|³ / 6` when `Ψ` is
`C^3` with `|Ψ'''| ≤ M`. -/
theorem abs_sub_explicit_taylor_two_le_sixth
    {Ψ : ℝ → ℝ} {x δ M : ℝ}
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Ψ (x + δ) - (Ψ x + deriv Ψ x * δ + (iteratedDeriv 2 Ψ x / 2) * δ ^ 2)|
      ≤ M * ((1 : ℝ) / 6) * |δ| ^ 3 := by
  by_cases hδ : 0 ≤ δ
  · rw [abs_of_nonneg hδ]
    exact abs_sub_explicit_taylor_two_le_sixth_of_nonneg hδ hΨ
  · have hδneg : δ < 0 := lt_of_not_ge hδ
    let Φ : ℝ → ℝ := fun t => Ψ (x - t)
    have hΦ : MooUniformThirdDerivBound Φ M := by
      constructor
      · exact hΨ.1.comp (contDiff_const.sub contDiff_id)
      · intro t
        have hiter3 :
            iteratedDeriv 3 Φ t = -iteratedDeriv 3 Ψ (x - t) := by
          have htmp :=
            congrFun (iteratedDeriv_comp_const_sub (𝕜 := ℝ) (n := 3) (f := Ψ) x) t
          rw [show ((-1 : ℝ) ^ 3) = (-1 : ℝ) by norm_num, smul_eq_mul] at htmp
          simpa [Φ, sub_eq_add_neg] using htmp
        rw [hiter3, abs_neg]
        exact hΨ.2 (x - t)
    have hpos := abs_sub_explicit_taylor_two_le_sixth_of_nonneg
      (x := 0) (δ := -δ) (M := M) (by linarith) hΦ
    have hderiv :
        deriv Φ 0 = - deriv Ψ x := by
      simpa [Φ, sub_eq_add_neg] using
        (deriv_comp_const_sub (f := Ψ) (a := x) (x := 0))
    have hiter2 :
        iteratedDeriv 2 Φ 0 = iteratedDeriv 2 Ψ x := by
      simpa [Φ, smul_eq_mul, sub_eq_add_neg] using
        congrFun (iteratedDeriv_comp_const_sub (𝕜 := ℝ) (n := 2) (f := Ψ) x) 0
    have hneg3 :
        |(-δ)| ^ 3 = |δ| ^ 3 := by
      simp
    have hneg3' : (-δ) ^ 3 = |δ| ^ 3 := by
      rw [← abs_of_nonneg (show 0 ≤ -δ by linarith), hneg3]
    have hpos' := hpos
    rw [hderiv, hiter2, hneg3'] at hpos'
    simpa [Φ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using hpos'

/-- For any real `δ`, the second-order Taylor remainder of `Ψ` at `x`, evaluated at `x + δ`, is at
most `M |δ|³ / 2`. -/
theorem abs_sub_taylorWithinEval_two_le
    {Ψ : ℝ → ℝ} {x δ M : ℝ}
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Ψ (x + δ) - taylorWithinEval Ψ 2 (Set.Icc (min x (x + δ)) (max x (x + δ))) x (x + δ)|
      ≤ M * |δ| ^ 3 / 2 := by
  rw [taylorWithinEval_two_eq_explicit_signed (x := x) (δ := δ) hΨ.1]
  calc
    |Ψ (x + δ) - (Ψ x + deriv Ψ x * δ + (iteratedDeriv 2 Ψ x / 2) * δ ^ 2)|
      ≤ M * ((1 : ℝ) / 6) * |δ| ^ 3 := abs_sub_explicit_taylor_two_le_sixth hΨ
    _ ≤ M * |δ| ^ 3 / 2 := by
      have hM : 0 ≤ M := mooUniformThirdDerivBound_nonneg hΨ
      have hδ3 : 0 ≤ |δ| ^ 3 := by positivity
      nlinarith

/-- The second-order Taylor remainder of `Ψ` at `x`, evaluated at `y`, is at most
`M |y - x|³ / 2`. -/
theorem abs_sub_taylorWithinEval_two_le_abs_cube
    {Ψ : ℝ → ℝ} {x y M : ℝ}
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Ψ y - taylorWithinEval Ψ 2 (Set.Icc (min x y) (max x y)) x y|
      ≤ M * |y - x| ^ 3 / 2 := by
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    (abs_sub_taylorWithinEval_two_le (Ψ := Ψ) (x := x) (δ := y - x) (M := M) hΨ)

end

end
end UniqueGames
