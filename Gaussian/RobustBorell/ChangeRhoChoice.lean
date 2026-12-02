import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Choosing `k` so that `k * arccos ρ` is near `π/2`

The quantitative choice of `k` in the proof of the one-function robustness theorem of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*.

The paper chooses `k` so that `k * arccos(ρ) ∈ [π/2 - ε, π/2 - ε/2]`. This forces
`θ = cos(k * arccos ρ)` into `[sin(ε/2), sin ε]`, and `k ≤ (π/2) / √(2(1 - ρ)) + 1`.
-/

namespace Gaussian.RobustBorell

open Real

namespace Borell

open scoped BigOperators

/-- Lower bound `arccos ρ ≥ √(2(1-ρ))` for `ρ ∈ [-1,1]`. -/
lemma sqrt_two_mul_one_sub_le_arccos
    (ρ : ℝ) (hρ : -1 ≤ ρ ∧ ρ ≤ 1) :
    Real.sqrt (2 * (1 - ρ)) ≤ arccos ρ := by
  have hx0 : 0 ≤ arccos ρ := Real.arccos_nonneg ρ
  have hcos : 1 - (arccos ρ) ^ 2 / 2 ≤ ρ := by
    have := (one_sub_sq_div_two_le_cos (x := arccos ρ))
    simpa [Real.cos_arccos hρ.1 hρ.2] using this
  have hnonneg : 0 ≤ 2 * (1 - ρ) := by nlinarith [hρ.2]
  have hsq : 2 * (1 - ρ) ≤ (arccos ρ) ^ 2 := by
    nlinarith [hcos]
  have := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hx0, hnonneg] using this

/--
If `ρ < 1`, `ε ≤ π/2` and `arccos ρ ≤ ε/2`, some natural number `k` puts `k * arccos ρ` in the
window `[π/2 - ε, π/2 - ε/2]`; the proof takes `k = ⌈(π/2 - ε) / arccos ρ⌉`.
-/
lemma exists_nat_mul_arccos_mem_Icc_piDiv2_sub
    (ε ρ : ℝ)
    (hε_piDiv2 : ε ≤ π / 2)
    (hρ : ρ < 1)
    (h_arccos : arccos ρ ≤ ε / 2) :
    ∃ k : ℕ,
      (π / 2 - ε) ≤ (k : ℝ) * arccos ρ ∧ (k : ℝ) * arccos ρ ≤ (π / 2 - ε / 2) := by
  classical
  have harccos_pos : 0 < arccos ρ := (Real.arccos_pos).2 hρ
  let α : ℝ := arccos ρ
  have hαpos : 0 < α := by simpa [α] using harccos_pos

  -- Choose `k = ceil ((π/2 - ε)/α)`.
  let k : ℕ := Nat.ceil ((π / 2 - ε) / α)
  refine ⟨k, ?_, ?_⟩
  · -- Lower bound: `π/2 - ε ≤ k * α`.
    have hle : (π / 2 - ε) / α ≤ (k : ℝ) := Nat.le_ceil _
    have : π / 2 - ε ≤ (k : ℝ) * α := by
      have := (mul_le_mul_of_nonneg_right hle hαpos.le)
      simpa [div_mul_eq_mul_div, mul_assoc, α, hαpos.ne'] using this
    simpa [α] using this
  · -- Upper bound: `k * α ≤ π/2 - ε/2`.
    have hnum0 : 0 ≤ (π / 2 - ε) := by linarith
    have hlt : (k : ℝ) < (π / 2 - ε) / α + 1 := by
      have hrat0 : 0 ≤ (π / 2 - ε) / α := by
        exact div_nonneg hnum0 hαpos.le
      exact Nat.ceil_lt_add_one (a := (π / 2 - ε) / α) hrat0
    have hlt' : (k : ℝ) * α < (π / 2 - ε) + α := by
      have hlt'' : (k : ℝ) * α < (((π / 2 - ε) / α) + 1) * α := by
        nlinarith [hlt, hαpos]
      simpa [mul_add, add_mul, div_mul_eq_mul_div, mul_assoc, hαpos.ne', α] using hlt''
    have hα_le : α ≤ ε / 2 := h_arccos
    have : (k : ℝ) * α ≤ (π / 2 - ε / 2) := by
      have h1 : (π / 2 - ε) + α ≤ (π / 2 - ε / 2) := by
        linarith [hα_le]
      exact (lt_of_lt_of_le hlt' h1).le
    simpa [α] using this

/--
If `ε ∈ (0, π)` and `cos(ε/2) < ρ ≤ 1`, then `arccos ρ < ε/2`. This is the paper's choice of
the threshold `ρ₀(ε) = cos(ε/2)`.
-/
lemma arccos_lt_half_of_cos_half_lt
    (ε ρ : ℝ)
    (hε : 0 < ε)
    (hεpi : ε < π)
    (hρ : cos (ε / 2) < ρ) (hρ1 : ρ ≤ 1) :
    arccos ρ < ε / 2 := by
  -- `arccos` is strictly decreasing on `[-1,1]`.
  have hmono : StrictAntiOn arccos (Set.Icc (-1 : ℝ) 1) :=
    Real.strictAntiOn_arccos
  have hcosε : cos (ε / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hρI : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, hρ1⟩
    exact le_trans (Real.neg_one_le_cos (ε / 2)) (le_of_lt hρ)
  have : arccos ρ < arccos (cos (ε / 2)) := by
    exact hmono hcosε hρI hρ
  -- `arccos (cos x) = x` for `x ∈ [0,π]`.
  have harccos_cos : arccos (cos (ε / 2)) = ε / 2 := by
    refine Real.arccos_cos (x := ε / 2) ?_ ?_
    · linarith [hε.le]
    · linarith [hεpi.le]
  simpa [harccos_cos] using this

/--
Parameters for the change of correlation from `ρ` to `θ`: if `0 < ε ≤ π/2` and
`cos(ε/2) < ρ < 1`, there is `k : ℕ` such that `θ = cos(k * arccos ρ)` satisfies
`sin(ε/2) ≤ θ ≤ sin ε` and `k ≤ (π/2) / √(2(1 - ρ)) + 1`.
-/
lemma exists_change_rho_parameters_explicit
    (ε ρ : ℝ)
    (hε : 0 < ε)
    (hε_piDiv2 : ε ≤ π / 2)
    (hρ0 : cos (ε / 2) < ρ)
    (hρ : ρ < 1) :
    ∃ k : ℕ,
      let θ : ℝ := cos ((k : ℝ) * arccos ρ)
      (sin (ε / 2) ≤ θ ∧ θ ≤ sin ε) ∧
      (k : ℝ) ≤ (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
  have hε_pi : ε < π := by
    have : (π / 2 : ℝ) < π := by nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt hε_piDiv2 this
  have hρle1 : ρ ≤ 1 := le_of_lt hρ
  have hρge : -1 ≤ ρ := le_trans (Real.neg_one_le_cos (ε / 2)) (le_of_lt hρ0)
  have harccos_lt : arccos ρ < ε / 2 :=
    arccos_lt_half_of_cos_half_lt (ε := ε) (ρ := ρ) hε hε_pi hρ0 hρle1
  have harccos_le : arccos ρ ≤ ε / 2 := le_of_lt harccos_lt
  rcases exists_nat_mul_arccos_mem_Icc_piDiv2_sub (ε := ε) (ρ := ρ)
      (hε_piDiv2 := hε_piDiv2) (hρ := hρ) (h_arccos := harccos_le) with ⟨k, hk1, hk2⟩
  refine ⟨k, ?_⟩
  intro θ
  have h0 : 0 ≤ π / 2 - ε := by linarith [hε_piDiv2]
  have hk0 : 0 ≤ (k : ℝ) * arccos ρ := le_trans (by linarith) hk1
  have hkpi : (k : ℝ) * arccos ρ ≤ π := by
    have : (π / 2 - ε / 2 : ℝ) ≤ π := by nlinarith [Real.pi_pos]
    exact le_trans hk2 this
  have hθ_lower : cos (π / 2 - ε / 2) ≤ cos ((k : ℝ) * arccos ρ) := by
    have hle : (k : ℝ) * arccos ρ ≤ (π / 2 - ε / 2) := hk2
    have hy : (π / 2 - ε / 2) ≤ π := by nlinarith [Real.pi_pos]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := (k : ℝ) * arccos ρ) (y := (π / 2 - ε / 2))
      hk0 hy hle
    simpa using this
  have hθ_upper : cos ((k : ℝ) * arccos ρ) ≤ cos (π / 2 - ε) := by
    have hle : (π / 2 - ε) ≤ (k : ℝ) * arccos ρ := hk1
    have hx : 0 ≤ π / 2 - ε := by linarith [hε_piDiv2]
    have hy : (k : ℝ) * arccos ρ ≤ π := hkpi
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := (π / 2 - ε)) (y := (k : ℝ) * arccos ρ)
      hx hy hle
    simpa using this
  have hθ_sin : (sin (ε / 2) ≤ θ ∧ θ ≤ sin ε) := by
    have h1 : cos (π / 2 - ε / 2) = sin (ε / 2) := by
      simpa using (Real.cos_pi_div_two_sub (ε / 2))
    have h2 : cos (π / 2 - ε) = sin ε := by
      simpa using (Real.cos_pi_div_two_sub ε)
    constructor
    · simpa [θ, h1] using hθ_lower
    · simpa [θ, h2] using hθ_upper

  -- Bound `k` by `(π/2) / √(2(1 - ρ)) + 1`, using `√(2(1 - ρ)) ≤ arccos ρ`.
  have hαpos : 0 < arccos ρ := (Real.arccos_pos).2 hρ
  have hk_real : (k : ℝ) ≤ (π / 2) / arccos ρ + 1 := by
    -- From `hk2`: `k*α ≤ π/2` (since `ε/2 > 0`), hence `k ≤ (π/2)/α`.
    have hk2' : (k : ℝ) * arccos ρ ≤ π / 2 := by
      have : (π / 2 - ε / 2 : ℝ) ≤ π / 2 := by linarith [hε.le]
      exact le_trans hk2 this
    have hk_div : (k : ℝ) ≤ (π / 2) / arccos ρ := by
      exact (le_div_iff₀ hαpos).2 (by simpa [mul_comm, mul_assoc] using hk2')
    linarith
  have harccos_lb : Real.sqrt (2 * (1 - ρ)) ≤ arccos ρ :=
    sqrt_two_mul_one_sub_le_arccos (ρ := ρ) ⟨hρge, hρle1⟩
  have hpos_sqrt : 0 < Real.sqrt (2 * (1 - ρ)) := by
    have : 0 < 2 * (1 - ρ) := by nlinarith [hρ]
    exact Real.sqrt_pos.2 this
  have h_inv : (1 : ℝ) / arccos ρ ≤ 1 / Real.sqrt (2 * (1 - ρ)) := by
    exact one_div_le_one_div_of_le hpos_sqrt harccos_lb
  have hπ : 0 ≤ (π / 2 : ℝ) := by nlinarith [Real.pi_pos]
  have hmul : (π / 2) / arccos ρ ≤ (π / 2) / Real.sqrt (2 * (1 - ρ)) := by
    have := mul_le_mul_of_nonneg_left h_inv hπ
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hk_bound :
      (k : ℝ) ≤ (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
    linarith [hk_real, hmul]
  exact ⟨hθ_sin, hk_bound⟩

/--
Variant of `exists_change_rho_parameters_explicit` that returns the window bounds
`π/2 - ε ≤ k * arccos ρ ≤ π/2 - ε/2` together with `k ≤ (π/2) / √(2(1 - ρ)) + 1`.

The window gives the angular bound `k * arccos ρ ≤ π` that
`Gaussian.stability_subadditivity` requires.
-/
lemma exists_change_rho_window_explicit
    (ε ρ : ℝ)
    (hε : 0 < ε)
    (hε_piDiv2 : ε ≤ π / 2)
    (hρ0 : cos (ε / 2) < ρ)
    (hρ : ρ < 1) :
    ∃ k : ℕ,
      (π / 2 - ε) ≤ (k : ℝ) * arccos ρ ∧
      (k : ℝ) * arccos ρ ≤ (π / 2 - ε / 2) ∧
      (k : ℝ) ≤ (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
  have hε_pi : ε < π := by
    have : (π / 2 : ℝ) < π := by nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt hε_piDiv2 this
  have hρle1 : ρ ≤ 1 := le_of_lt hρ
  have harccos_lt : arccos ρ < ε / 2 :=
    arccos_lt_half_of_cos_half_lt (ε := ε) (ρ := ρ) hε hε_pi hρ0 hρle1
  have harccos_le : arccos ρ ≤ ε / 2 := le_of_lt harccos_lt
  rcases exists_nat_mul_arccos_mem_Icc_piDiv2_sub (ε := ε) (ρ := ρ)
      (hε_piDiv2 := hε_piDiv2) (hρ := hρ) (h_arccos := harccos_le) with ⟨k, hk1, hk2⟩
  have hαpos : 0 < arccos ρ := (Real.arccos_pos).2 hρ
  have hk_real : (k : ℝ) ≤ (π / 2) / arccos ρ + 1 := by
    have hk2' : (k : ℝ) * arccos ρ ≤ π / 2 := by
      have : (π / 2 - ε / 2 : ℝ) ≤ π / 2 := by linarith [hε.le]
      exact le_trans hk2 this
    have hk_div : (k : ℝ) ≤ (π / 2) / arccos ρ :=
      (le_div_iff₀ hαpos).2 (by simpa [mul_comm, mul_assoc] using hk2')
    linarith
  have hρge : -1 ≤ ρ := le_trans (Real.neg_one_le_cos (ε / 2)) (le_of_lt hρ0)
  have harccos_lb : Real.sqrt (2 * (1 - ρ)) ≤ arccos ρ :=
    sqrt_two_mul_one_sub_le_arccos (ρ := ρ) ⟨hρge, hρle1⟩
  have hpos_sqrt : 0 < Real.sqrt (2 * (1 - ρ)) := by
    have : 0 < 2 * (1 - ρ) := by nlinarith [hρ]
    exact Real.sqrt_pos.2 this
  have h_inv : (1 : ℝ) / arccos ρ ≤ 1 / Real.sqrt (2 * (1 - ρ)) :=
    one_div_le_one_div_of_le hpos_sqrt harccos_lb
  have hπ : 0 ≤ (π / 2 : ℝ) := by nlinarith [Real.pi_pos]
  have hmul : (π / 2) / arccos ρ ≤ (π / 2) / Real.sqrt (2 * (1 - ρ)) := by
    have := mul_le_mul_of_nonneg_left h_inv hπ
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hk_bound : (k : ℝ) ≤ (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
    linarith [hk_real, hmul]
  exact ⟨k, hk1, hk2, hk_bound⟩

end Borell

end Gaussian.RobustBorell
