import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.ConstantControl

/-!
# Constant comparison for the domination of the `R_t` integrand derivative

Two steps of `R_t_deriv_helpers.F'_norm_le_bound`: the time-`s` constants `Cf'`, `Cg'` of the
Ornstein–Uhlenbeck time-derivative bounds for `f` and `g` sum to at most the `s`-independent
constant `K` when `s ≥ t/2` (`F'_constant_sum_le_K`), and the resulting pointwise bounds combine
into `K (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)` (`F'_final_combine`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-- For `s ≥ t/2 > 0`, `Cf, Cg > 0`, `mf, mg ≥ 0` and `m = max mf mg`, the time-`s` constants
`Cf' = CxConstf (Czf + 1) + 1` and `Cg' = CxConstg (Czg + 1) + 1` of the Ornstein–Uhlenbeck
time-derivative bounds for `f` and `g` satisfy `Cf' + Cg' ≤ K`, where `K` depends on `t` but not
on `s`. -/
lemma F'_constant_sum_le_K
    (s t Cf Cg mf mg m : ℝ) (n : ℕ)
    (hCf_pos : 0 < Cf) (hCg_pos : 0 < Cg)
    (hmf_nonneg : 0 ≤ mf) (hmg_nonneg : 0 ≤ mg)
    (hs_pos : 0 < s) (ht : 0 < t) (hs_ge : t / 2 ≤ s)
    (hm_eq : m = max mf mg) :
    let ρ_s := Real.exp (-s)
    let σ_s := Real.sqrt (1 - Real.exp (-2 * s))
    let kmax_s := |Real.exp (-2 * s) / σ_s|
    let C0f := 1 + (2 : ℝ)^mf + (2 : ℝ)^mf * |ρ_s|^mf
    let Czf := ∫ z, (1 + ‖z‖^(mf + 1)) ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
    let CxConstf := 8 * (n : ℝ) * Cf * C0f * (|ρ_s| + kmax_s)
    let Cf' := CxConstf * (Czf + 1) + 1
    let C0g := 1 + (2 : ℝ)^mg + (2 : ℝ)^mg * |ρ_s|^mg
    let Czg := ∫ z, (1 + ‖z‖^(mg + 1)) ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
    let CxConstg := 8 * (n : ℝ) * Cg * C0g * (|ρ_s| + kmax_s)
    let Cg' := CxConstg * (Czg + 1) + 1
    let C := max Cf Cg
    let ρ_max := Real.exp (-t / 2)
    let σ_min := Real.sqrt (1 - Real.exp (-t))
    let kmax_max := Real.exp (-t) / σ_min
    let C0_max := 1 + 2 * (2 : ℝ)^m
    let γn_unif := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Cz_max := ∫ z, (1 + ‖z‖^(m + 1)) ∂γn_unif
    let CxConst_max := 8 * (n : ℝ) * C * C0_max * (ρ_max + kmax_max)
    let K := 2 * (CxConst_max * (2 * Cz_max + 1) + 1)
    Cf' + Cg' ≤ K := by
  intro ρ_s σ_s kmax_s C0f Czf CxConstf Cf' C0g Czg CxConstg Cg' C ρ_max σ_min
    kmax_max C0_max γn_unif Cz_max CxConst_max K
  have hmf_le : mf ≤ m := by
    simp only [hm_eq]
    exact le_max_left _ _
  have hmg_le : mg ≤ m := by
    simp only [hm_eq]
    exact le_max_right _ _
  have hm_nonneg' : 0 ≤ m + 1 := by
    have hm_nonneg : 0 ≤ m := by
      simp only [hm_eq]
      exact le_max_iff.mpr (Or.inl hmf_nonneg)
    linarith
  have hCxConstf_le : CxConstf ≤ CxConst_max :=
    CxConst_le_CxConst_max s t Cf Cg mf m n hs_pos ht hs_ge hCf_pos hmf_nonneg hmf_le
  have hCxConstg_le : CxConstg ≤ CxConst_max := by
    have h :=
      CxConst_le_CxConst_max s t Cg Cf mg m n hs_pos ht hs_ge hCg_pos hmg_nonneg hmg_le
    simp only [max_comm Cg Cf] at h
    exact h
  have hCzf_le : Czf ≤ 2 * Cz_max := Cz_le_two_Cz_max m mf hmf_nonneg hmf_le hm_nonneg'
  have hCzg_le : Czg ≤ 2 * Cz_max := Cz_le_two_Cz_max m mg hmg_nonneg hmg_le hm_nonneg'
  have hCxConstf_nn : 0 ≤ CxConstf := by
    have hsum_nn := rho_kmax_sum_nonneg s hs_pos
    have hC0f_nn := C0f_nonneg mf ρ_s
    have hA : 0 ≤ (8 : ℝ) * (n : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n)
    simp only [CxConstf]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA (le_of_lt hCf_pos)) hC0f_nn) hsum_nn
  have hCxConstg_nn : 0 ≤ CxConstg := by
    have hsum_nn := rho_kmax_sum_nonneg s hs_pos
    have hC0g_nn := C0f_nonneg mg ρ_s
    have hA : 0 ≤ (8 : ℝ) * (n : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n)
    simp only [CxConstg]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA (le_of_lt hCg_pos)) hC0g_nn) hsum_nn
  have hCzf_nn : 0 ≤ Czf := Cz_max_nonneg (n := n) mf
  have hCzg_nn : 0 ≤ Czg := Cz_max_nonneg (n := n) mg
  have hCf'_le :=
    Cf'_le_bound CxConstf Czf CxConst_max Cz_max hCxConstf_le hCzf_le hCxConstf_nn
      (Cz_max_nonneg (n := n) m)
  have hCg'_le :=
    Cf'_le_bound CxConstg Czg CxConst_max Cz_max hCxConstg_le hCzg_le hCxConstg_nn
      (Cz_max_nonneg (n := n) m)
  exact Cf'_Cg'_le_K Cf' Cg' CxConst_max Cz_max hCf'_le hCg'_le

/-- If `|F'| ≤ |A| + |B|`, `|A| ≤ Cf' (1 + ‖x‖^(mf+1))`, `|B| ≤ Cg' (1 + ‖y‖^(mg+1))`, both
`1 + ‖x‖^(mf+1)` and `1 + ‖y‖^(mg+1)` are at most `(1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`, `Cf', Cg' ≥ 0`
and `Cf' + Cg' ≤ K`, then `|F'| ≤ K (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`. -/
lemma F'_final_combine
    (xy : Fin n → ℝ × ℝ)
    (mf mg m Cf' Cg' K F'_val A B : ℝ)
    (h_tri : |F'_val| ≤ |A| + |B|)
    (hf_deriv_bound :
      |A| ≤ Cf' * (1 + ‖(fun i => (xy i).1 : Fin n → ℝ)‖ ^ (mf + 1)))
    (hg_deriv_bound :
      |B| ≤ Cg' * (1 + ‖(fun i => (xy i).2 : Fin n → ℝ)‖ ^ (mg + 1)))
    (hCf'_nn : 0 ≤ Cf')
    (hCg'_nn : 0 ≤ Cg')
    (h_x_bound :
      1 + ‖(fun i => (xy i).1 : Fin n → ℝ)‖ ^ (mf + 1) ≤
        (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1))
    (h_y_bound :
      1 + ‖(fun i => (xy i).2 : Fin n → ℝ)‖ ^ (mg + 1) ≤
        (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1))
    (hCf'_Cg'_le : Cf' + Cg' ≤ K) :
    |F'_val| ≤ K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1) := by
  calc |F'_val|
      ≤ |A| + |B| := h_tri
    _ ≤ Cf' * (1 + ‖(fun i => (xy i).1 : Fin n → ℝ)‖ ^ (mf + 1)) +
        Cg' * (1 + ‖(fun i => (xy i).2 : Fin n → ℝ)‖ ^ (mg + 1)) :=
      add_le_add hf_deriv_bound hg_deriv_bound
    _ ≤ Cf' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1) +
        Cg' * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left h_x_bound hCf'_nn)
        (mul_le_mul_of_nonneg_left h_y_bound hCg'_nn)
    _ = (Cf' + Cg') * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1) := by
      ring
    _ ≤ K * (1 + ∑ i, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (m + 1) := by
      apply mul_le_mul_of_nonneg_right hCf'_Cg'_le
      exact Real.rpow_nonneg (one_add_sum_norms_nonneg xy) _

end Gaussian
