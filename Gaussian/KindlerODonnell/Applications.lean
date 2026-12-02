import Gaussian.KindlerODonnell.Subadditivity
import Gaussian.KindlerODonnell.Sheppard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Kindler–O'Donnell §2.3: the Max-Cut soundness parameter

Theorem 2.7 of Kindler–O'Donnell (Max-Cut is Unique-Games-hard to
`(½ + ½ cos ε, 1 - s(ε) + η)`-approximate) is `MaxCut.theorem_2_7` in
`Gaussian.KindlerODonnell.MaxCut.Theorem`, proved through the Khot–Kindler–Mossel–O'Donnell
(KKMO) reduction using `maxCutS_le` from this file. This file formalises the paper's own
deductions about the soundness parameter `s(ε)`.

## Main definitions and results

* `maxCutS ε = s(ε) = inf {RS_A(ε) : A ⊆ ℝ^d measurable, vol(A) = ½}` (over all `d`).
* `maxCutS_ge` (Theorem 2.5 ⇒ `s(π/(2ℓ)) ≥ 1/(2ℓ) = ε/π`), `maxCutS_le` (halfspaces, Sheppard:
  `s(ε) ≤ ε/π` on `[0, π]`), hence `maxCutS_eq` (`s(π/(2ℓ)) = 1/(2ℓ)`).
* The `.8787` ratio at `ε = π/4`: `ratio_pi_div_four`
  (`(1 - s(π/4)) / (½ + ½ cos(π/4)) = 3/(2+√2)`) and `three_div_two_add_sqrt_two_mem`
  (`.8786 < 3/(2+√2) < .8787`).
* The `(1-δ, 1-(2/π + o(1))√δ)` asymptotics along `ε_ℓ = π/(2ℓ)`: `tendsto_soundness_ratio`.

The lower bound comes from `rotSensSet_ge_of_vol_half` (module
`Gaussian.KindlerODonnell.Subadditivity`), the upper bound from `rotSensSet_halfspace` (module
`Gaussian.KindlerODonnell.Sheppard`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace Gaussian.KindlerODonnell

open Gaussian.KindlerODonnell

/-- The Max-Cut soundness parameter
`s(ε) = inf {RS_A(ε) : d ∈ ℕ, A ⊆ ℝ^d measurable, vol(A) = ½}`: the least Gaussian rotation
sensitivity at angle `ε` of a volume-`½` set, over all dimensions. -/
def maxCutS (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (d : ℕ) (A : Set (Fin d → ℝ)), MeasurableSet A ∧ gaussVol d A = 1 / 2 ∧
    r = rotSensSet d A ε}

/-- The defining set of `s(ε)` is nonempty: it contains `RS_H(ε)` for the halfspace
`H = {x ∈ ℝ¹ | 0 ≤ x₀}`. -/
private lemma halfspace_mem_maxCutS_set (ε : ℝ) :
    rotSensSet 1 (halfspace (fun _ => (1 : ℝ))) ε ∈
      {r : ℝ | ∃ (d : ℕ) (A : Set (Fin d → ℝ)), MeasurableSet A ∧ gaussVol d A = 1 / 2 ∧
        r = rotSensSet d A ε} :=
  ⟨1, _, measurableSet_halfspace _,
    gaussVol_halfspace _ (fun h => by simpa using congr_fun h 0), rfl⟩

private lemma maxCutS_set_bddBelow (ε : ℝ) :
    BddBelow {r : ℝ | ∃ (d : ℕ) (A : Set (Fin d → ℝ)), MeasurableSet A ∧ gaussVol d A = 1 / 2 ∧
        r = rotSensSet d A ε} := by
  refine ⟨0, ?_⟩
  rintro r ⟨d, A, -, -, rfl⟩
  exact rotSens_nonneg _ _ _

/-- §2.3: by Theorem 2.5, `s(π/(2ℓ)) ≥ 1/(2ℓ)` (`= ε/π`). -/
theorem maxCutS_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Real.pi / (2 * ℓ)) / Real.pi ≤ maxCutS (Real.pi / (2 * ℓ)) := by
  refine le_csInf ⟨_, halfspace_mem_maxCutS_set _⟩ ?_
  rintro r ⟨d, A, hA, hvol, rfl⟩
  exact rotSensSet_ge_of_vol_half d A hA hvol ℓ hℓ

/-- Halfspaces through the origin give `s(ε) ≤ ε/π` for `ε ∈ [0, π]`. -/
theorem maxCutS_le (ε : ℝ) (hε0 : 0 ≤ ε) (hεπ : ε ≤ Real.pi) : maxCutS ε ≤ ε / Real.pi := by
  have h := csInf_le (maxCutS_set_bddBelow ε) (halfspace_mem_maxCutS_set ε)
  rwa [rotSensSet_halfspace _ (fun h => by simpa using congr_fun h 0) ε hε0 hεπ] at h

/-- `s(π/(2ℓ)) = 1/(2ℓ)` exactly. -/
theorem maxCutS_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    maxCutS (Real.pi / (2 * ℓ)) = 1 / (2 * ℓ) := by
  have hpi := Real.pi_pos
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have heq : Real.pi / (2 * ℓ) / Real.pi = 1 / (2 * ℓ) := by
    field_simp
  rw [← heq]
  refine le_antisymm (maxCutS_le _ (by positivity) ?_) (maxCutS_ge ℓ hℓ)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The approximation ratio obtained at `ε = π/4`: `(1 - s(π/4)) / (½ + ½ cos(π/4)) = 3/(2+√2)`. -/
theorem ratio_pi_div_four :
    (1 - maxCutS (Real.pi / 4)) / (1 / 2 + 1 / 2 * Real.cos (Real.pi / 4)) =
      3 / (2 + Real.sqrt 2) := by
  have h := maxCutS_eq 2 (by norm_num)
  rw [show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by norm_num] at h
  rw [h, Real.cos_pi_div_four]
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hpos : (0 : ℝ) < 2 + Real.sqrt 2 := by linarith
  field_simp
  norm_num

/-- `.8786 < 3/(2+√2) < .8787`. -/
theorem three_div_two_add_sqrt_two_mem :
    (0.8786 : ℝ) < 3 / (2 + Real.sqrt 2) ∧ 3 / (2 + Real.sqrt 2) < 0.8787 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  have hlo : (1.41421 : ℝ) < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < 1.41422 := by nlinarith
  have hpos : (0 : ℝ) < 2 + Real.sqrt 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- `(1 - δ, 1 - (2/π + o(1))√δ)`: along `ε_ℓ = π/(2ℓ)` with completeness `1 - δ_ℓ`,
`δ_ℓ = (1 - cos ε_ℓ)/2`, the soundness gap `ε_ℓ/π` satisfies `(ε_ℓ/π)/√δ_ℓ → 2/π`. -/
theorem tendsto_soundness_ratio :
    Tendsto (fun ℓ : ℕ => (Real.pi / (2 * ℓ)) / Real.pi /
        Real.sqrt ((1 - Real.cos (Real.pi / (2 * ℓ))) / 2)) atTop (𝓝 (2 / Real.pi)) := by
  have hpi := Real.pi_pos
  -- `y_ℓ = π/(4ℓ) → 0`, and `sinc` is continuous with `sinc 0 = 1`
  have hy : Tendsto (fun ℓ : ℕ => Real.pi / (4 * ℓ)) atTop (𝓝 (0 : ℝ)) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 4)).congr' ?_
    filter_upwards with ℓ
    rw [div_div]
  have hsinc : Tendsto (fun ℓ : ℕ => Real.sinc (Real.pi / (4 * ℓ))) atTop (𝓝 1) := by
    have h := (Real.continuous_sinc.tendsto 0).comp hy
    rw [Real.sinc_zero] at h
    exact h
  have hlim : Tendsto (fun ℓ : ℕ => (2 / Real.pi) / Real.sinc (Real.pi / (4 * ℓ))) atTop
      (𝓝 ((2 / Real.pi) / 1)) :=
    tendsto_const_nhds.div hsinc one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set y := Real.pi / (4 * ℓ) with hydef
  have hy0 : 0 < y := div_pos hpi (by positivity)
  have hyπ : y < Real.pi := by
    rw [hydef, div_lt_iff₀ (by positivity)]
    nlinarith
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hx : Real.pi / (2 * ℓ) = 2 * y := by
    rw [hydef]
    field_simp
    ring
  have hcos : (1 - Real.cos (2 * y)) / 2 = Real.sin y ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hx, hcos, Real.sqrt_sq hsin.le, Real.sinc_of_ne_zero hy0.ne']
  field_simp

end Gaussian.KindlerODonnell
