import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms

import Gaussian.Borell.RtPath.WindowControl

/-!
# Constants in the dominating bound for the Leibniz rule on the `R_t` path

Nonnegativity of the constants in the polynomial bound on `∂_s J(P_s f(x), P_s g(y))`, and their
uniform bounds for `s ≥ t/2` by a single constant `K` depending only on `t`, `n`, the growth
constants of `f, g` and the growth exponent. The resulting bound
`K (1 + ∑ᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)` dominates the derivative in `R_t_deriv_eq_integral_deriv`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The constant `K = 2 (CxConst_max (2 Cz_max + 1) + 1)` is nonnegative, where
`CxConst_max = 8 n max(Cf, Cg) (1 + 2·2^m) (e^{-t/2} + e^{-t}/√(1 - e^{-t}))` and `Cz_max` is the
standard Gaussian expectation of `1 + ‖z‖^(m+1)`. -/
lemma K_nonneg (Cf Cg m t : ℝ) (hCf_pos : 0 < Cf) (ht : 0 < t) :
    let C := max Cf Cg
    let ρ_max := Real.exp (-t/2)
    let σ_min := Real.sqrt (1 - Real.exp (-t))
    let kmax_max := Real.exp (-t) / σ_min
    let C0_max := 1 + 2 * (2 : ℝ)^m
    let γn_unif := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Cz_max := ∫ z, (1 + ‖z‖^(m + 1)) ∂γn_unif
    let CxConst_max := 8 * (n : ℝ) * C * C0_max * (ρ_max + kmax_max)
    let K := 2 * (CxConst_max * (2 * Cz_max + 1) + 1)
    0 ≤ K := by
  intro C ρ_max σ_min kmax_max C0_max γn_unif Cz_max CxConst_max K
  have hσ_min_pos : 0 < σ_min := by
    apply Real.sqrt_pos.mpr
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -t < 0)
    linarith
  have hCz_nn : 0 ≤ Cz_max := Cz_max_nonneg m
  have hC_nn : 0 ≤ C := le_max_of_le_left (le_of_lt hCf_pos)
  have hC0_nn : 0 ≤ C0_max := by
    have h2m : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by linarith) _
    linarith
  have hρ_nn : 0 ≤ ρ_max := le_of_lt (Real.exp_pos _)
  have hk_nn : 0 ≤ kmax_max := le_of_lt (div_pos (Real.exp_pos _) hσ_min_pos)
  have hCx_nn : 0 ≤ CxConst_max := by
    simp only [CxConst_max]
    apply mul_nonneg
    · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
      · linarith
      · exact Nat.cast_nonneg n
      · exact hC_nn
      · exact hC0_nn
    · linarith
  have h2Cz1 : 0 ≤ 2 * Cz_max + 1 := by linarith
  have hinner : 0 ≤ CxConst_max * (2 * Cz_max + 1) + 1 := by
    have := mul_nonneg hCx_nn h2Cz1; linarith
  simp only [K]
  linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2) hinner]


/-- `0 ≤ 8 n C C0 (|ρ_s| + kmax_s)` when all factors are nonnegative. -/
lemma CxConst_nonneg (C C0 ρ_s kmax_s : ℝ) (n : ℕ)
    (hC_nn : 0 ≤ C) (hC0_nn : 0 ≤ C0) (hsum_nn : 0 ≤ |ρ_s| + kmax_s) :
    0 ≤ 8 * (n : ℝ) * C * C0 * (|ρ_s| + kmax_s) := by
  have h0 : 0 ≤ (8 : ℝ) * (n : ℝ) := by
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    exact Nat.cast_nonneg n
  apply mul_nonneg
  apply mul_nonneg
  apply mul_nonneg
  exact h0
  exact hC_nn
  exact hC0_nn
  exact hsum_nn

/-- `0 ≤ 1 + 2^mf + 2^mf |ρ_s|^mf`. -/
lemma C0f_nonneg (mf ρ_s : ℝ) :
    0 ≤ 1 + (2 : ℝ)^mf + (2 : ℝ)^mf * |ρ_s|^mf := by
  have h0 : 0 ≤ (2 : ℝ)^mf := Real.rpow_nonneg (by linarith : 0 ≤ (2 : ℝ)) mf
  have h1 : 0 ≤ (2 : ℝ)^mf * |ρ_s|^mf :=
    mul_nonneg h0 (Real.rpow_nonneg (abs_nonneg _) _)
  linarith [h0, h1]

/-- For `s > 0`, `0 ≤ |e^{-s}| + |e^{-2s} / √(1 - e^{-2s})|`. -/
lemma rho_kmax_sum_nonneg (s : ℝ) (hs_pos : 0 < s) :
    let σ_s := Real.sqrt (1 - Real.exp (-2 * s))
    let kmax_s := |Real.exp (-2 * s) / σ_s|
    0 ≤ |Real.exp (-s)| + kmax_s := by
  intro σ_s kmax_s
  have hσ_s_pos : 0 < σ_s := by
    have h : 0 < 1 - Real.exp (-2 * s) := one_sub_exp_neg_two_t_pos s hs_pos
    simpa [σ_s] using Real.sqrt_pos.mpr h
  have : 0 ≤ kmax_s := by
    have hpos : 0 < Real.exp (-2 * s) / σ_s := div_pos (Real.exp_pos _) hσ_s_pos
    exact le_of_lt (by simpa [kmax_s, abs_of_pos hpos] using hpos)
  exact add_nonneg (abs_nonneg _) this

/-- For `s ≥ t/2 > 0` and `0 ≤ mf ≤ m`, the constant
`CxConstf = 8 n Cf (1 + 2^mf + 2^mf |ρ_s|^mf) (|ρ_s| + |e^{-2s}/σ_s|)` at time `s` (with
`ρ_s = e^{-s}`, `σ_s = √(1 - e^{-2s})`) is at most the `s`-independent constant
`CxConst_max = 8 n max(Cf, Cg) (1 + 2·2^m) (e^{-t/2} + e^{-t}/√(1 - e^{-t}))`. -/
lemma CxConst_le_CxConst_max (s t Cf Cg mf m : ℝ) (n : ℕ)
    (hs_pos : 0 < s) (ht : 0 < t) (hs_ge : t / 2 ≤ s)
    (hCf_pos : 0 < Cf) (hmf_nonneg : 0 ≤ mf)
    (hmf_le_m : mf ≤ m) :
    let ρ_s := Real.exp (-s)
    let σ_s := Real.sqrt (1 - Real.exp (-2 * s))
    let kmax_s := |Real.exp (-2 * s) / σ_s|
    let C0f := 1 + (2 : ℝ)^mf + (2 : ℝ)^mf * |ρ_s|^mf
    let CxConstf := 8 * (n : ℝ) * Cf * C0f * (|ρ_s| + kmax_s)
    let C := max Cf Cg
    let ρ_max := Real.exp (-t/2)
    let σ_min := Real.sqrt (1 - Real.exp (-t))
    let kmax_max := Real.exp (-t) / σ_min
    let C0_max := 1 + 2 * (2 : ℝ)^m
    let CxConst_max := 8 * (n : ℝ) * C * C0_max * (ρ_max + kmax_max)
    CxConstf ≤ CxConst_max := by
  intro ρ_s σ_s kmax_s C0f CxConstf C ρ_max σ_min kmax_max C0_max CxConst_max
  have hσ_s_pos : 0 < σ_s := by
    have h : 0 < 1 - Real.exp (-2 * s) := one_sub_exp_neg_two_t_pos s hs_pos
    simpa [σ_s] using Real.sqrt_pos.mpr h
  have hρ_s_le_one : |ρ_s| ≤ 1 := rho_s_le_one s hs_pos
  have hC0f_le : C0f ≤ C0_max := C0_le_C0_max m mf hmf_nonneg hmf_le_m ρ_s hρ_s_le_one
  have hρ_s_le : |ρ_s| ≤ ρ_max := rho_s_le_rho_max s t hs_ge
  have hkmax_le : kmax_s ≤ kmax_max := kmax_le_kmax_max s t hs_pos ht hs_ge
  have hsum_le : |ρ_s| + kmax_s ≤ ρ_max + kmax_max := by linarith [hρ_s_le, hkmax_le]
  have hCf_le : Cf ≤ C := le_max_left _ _
  have hsum_nonneg : 0 ≤ |ρ_s| + kmax_s := rho_kmax_sum_nonneg s hs_pos
  have hsum_nonneg' : 0 ≤ ρ_max + kmax_max := by
    have hpos : 0 ≤ ρ_max := by linarith [Real.exp_pos (-t / 2)]
    have hσ_min_pos : 0 < σ_min := sigma_min_pos t ht
    have hpos2 : 0 ≤ kmax_max := le_of_lt (div_pos (Real.exp_pos _) hσ_min_pos)
    exact add_nonneg hpos hpos2
  have hC0_nonneg : 0 ≤ C0_max := by
    have h0 : 0 ≤ (2 : ℝ)^m := Real.rpow_nonneg (by linarith : 0 ≤ (2 : ℝ)) m
    linarith [h0]
  have hC0f_nonneg : 0 ≤ C0f := C0f_nonneg mf ρ_s
  have hABD_nonneg : 0 ≤ (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) := by
    have hA : 0 ≤ (8 : ℝ) * (n : ℝ) := by
      apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n)
    exact mul_nonneg (mul_nonneg hA hC0f_nonneg) hsum_nonneg
  have h1 : (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) * Cf ≤
            (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) * C :=
    mul_le_mul_of_nonneg_left hCf_le hABD_nonneg
  have hA : 0 ≤ (8 : ℝ) * (n : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n)
  have h1' : (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) ≤
             (8 * (n : ℝ)) * C0_max * (ρ_max + kmax_max) := by
    calc (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s)
        ≤ (8 * (n : ℝ)) * C0_max * (|ρ_s| + kmax_s) := by
          apply mul_le_mul_of_nonneg_right _ hsum_nonneg
          exact mul_le_mul_of_nonneg_left hC0f_le hA
      _ ≤ (8 * (n : ℝ)) * C0_max * (ρ_max + kmax_max) := by
          apply mul_le_mul_of_nonneg_left hsum_le
          exact mul_nonneg hA hC0_nonneg
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (le_of_lt hCf_pos)
  have h2 : (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) * C ≤
            (8 * (n : ℝ)) * C0_max * (ρ_max + kmax_max) * C :=
    mul_le_mul_of_nonneg_right h1' hC_nonneg
  have hCxConstf_eq : CxConstf = (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) * Cf := by ring
  have hCxConst_max_eq : CxConst_max = (8 * (n : ℝ)) * C0_max * (ρ_max + kmax_max) * C := by ring
  calc CxConstf = (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) * Cf := hCxConstf_eq
    _ ≤ (8 * (n : ℝ)) * C0f * (|ρ_s| + kmax_s) * C := h1
    _ ≤ (8 * (n : ℝ)) * C0_max * (ρ_max + kmax_max) * C := h2
    _ = CxConst_max := hCxConst_max_eq.symm

/-- `0 ≤ CxConstf (Czf + 1) + 1` when `CxConstf, Czf ≥ 0`. -/
lemma Cf'_nonneg (CxConstf Czf : ℝ) (hCxConstf_nn : 0 ≤ CxConstf) (hCzf_nn : 0 ≤ Czf) :
    0 ≤ CxConstf * (Czf + 1) + 1 := by
  have h2 : 0 ≤ Czf + 1 := by linarith
  linarith [mul_nonneg hCxConstf_nn h2]

/-- If `0 ≤ CxConstf ≤ CxConst_max`, `Czf ≤ 2 Cz_max` and `Cz_max ≥ 0`, then
`CxConstf (Czf + 1) + 1 ≤ CxConst_max (2 Cz_max + 1) + 1`. -/
lemma Cf'_le_bound (CxConstf Czf CxConst_max Cz_max : ℝ)
    (hCxConstf_le : CxConstf ≤ CxConst_max)
    (hCzf_le : Czf ≤ 2 * Cz_max)
    (hCxConstf_nn : 0 ≤ CxConstf)
    (hCz_max_nn : 0 ≤ Cz_max) :
    CxConstf * (Czf + 1) + 1 ≤ CxConst_max * (2 * Cz_max + 1) + 1 := by
  have hCz_le : Czf + 1 ≤ 2 * Cz_max + 1 := by linarith [hCzf_le]
  have hCz_nonneg : 0 ≤ 2 * Cz_max + 1 := by linarith [hCz_max_nn]
  have h1 : CxConstf * (Czf + 1) + 1 ≤ CxConstf * (2 * Cz_max + 1) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hCz_le hCxConstf_nn
    linarith
  have h2 : CxConstf * (2 * Cz_max + 1) + 1 ≤ CxConst_max * (2 * Cz_max + 1) + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hCxConstf_le hCz_nonneg
    linarith
  exact h1.trans h2

/-- If `Cf'` and `Cg'` are both at most `CxConst_max (2 Cz_max + 1) + 1`, then
`Cf' + Cg' ≤ K = 2 (CxConst_max (2 Cz_max + 1) + 1)`. -/
lemma Cf'_Cg'_le_K (Cf' Cg' CxConst_max Cz_max : ℝ)
    (hCf'_le : Cf' ≤ CxConst_max * (2 * Cz_max + 1) + 1)
    (hCg'_le : Cg' ≤ CxConst_max * (2 * Cz_max + 1) + 1) :
    let K := 2 * (CxConst_max * (2 * Cz_max + 1) + 1)
    Cf' + Cg' ≤ K := by
  intro K
  nlinarith [hCf'_le, hCg'_le, K]

/-- If `Cf' + Cg' ≤ K` with `Cf', Cg' ≥ 0`, and `1 + val^(m+1) ≤ (1 + ∑ᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`
for every `val`, then `Cf' (1 + x_val^(m+1)) + Cg' (1 + y_val^(m+1)) ≤
K (1 + ∑ᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`. -/
lemma F'_bound_by_K (Cf' Cg' K m : ℝ) (xy : Fin n → ℝ × ℝ)
    (hCf'_Cg'_le : Cf' + Cg' ≤ K)
    (h_x_bound : ∀ val, 1 + val^(m + 1) ≤ (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1))
    (h_y_bound : ∀ val, 1 + val^(m + 1) ≤ (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1))
    (hCf'_nn : 0 ≤ Cf') (hCg'_nn : 0 ≤ Cg')
    (x_val y_val : ℝ) :
    Cf' * (1 + x_val^(m + 1)) + Cg' * (1 + y_val^(m + 1)) ≤
    K * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
  have h_term_bound :
      Cf' * (1 + x_val^(m + 1)) + Cg' * (1 + y_val^(m + 1)) ≤
        Cf' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) +
          Cg' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h_x_bound x_val) hCf'_nn
    · exact mul_le_mul_of_nonneg_left (h_y_bound y_val) hCg'_nn
  have h_sum_eq :
      Cf' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) +
          Cg' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) =
        (Cf' + Cg') * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by ring
  have h_K_mul :
      (Cf' + Cg') * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) ≤
        K * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
    apply mul_le_mul_of_nonneg_right hCf'_Cg'_le
    exact Real.rpow_nonneg (one_add_sum_norms_nonneg xy) _
  calc Cf' * (1 + x_val^(m + 1)) + Cg' * (1 + y_val^(m + 1))
      ≤ Cf' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) +
          Cg' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := h_term_bound
    _ = (Cf' + Cg') * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := h_sum_eq
    _ ≤ K * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := h_K_mul




end Gaussian
