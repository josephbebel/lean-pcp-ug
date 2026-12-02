import Gaussian.KindlerODonnell.Cube.NoisySensitivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Kindler–O'Donnell §3.6: the Fourier tail bound (Lemma 3.18, Theorem 3.19)

This file proves the Boolean Fourier tail bound of G. Kindler and R. O'Donnell, *Gaussian noise
sensitivity and Fourier tails*, §3.6: Lemma 3.18 and Theorem 3.19, an improved form of Bourgain's
theorem.

## Main results

* Lemma 3.18: `NSderiv_ge` (`(γ/2) NS'_f(γ/2) ≥ (1/(2e)) NS_f(γ/2) - (1/(4e)) W^{>1/γ}[f]`), for
  every real-valued `f`; `W^{>1/γ}` is `Wgt ⌊1/γ⌋₊` (`|S| > 1/γ ⇔ |S| > ⌊1/γ⌋`; at `γ = 0` Lean's
  `1/0 = 0` makes the claim `-Var/(4e) ≤ 0`, still true).
* Theorem 3.19 (improved Bourgain): `Wgt_ge` with a universal `C` quantified first.
* The intermediate inequality of the proof: `NS_le_Wgt`
  (`Ω(NS_f(1/(2k))) ≤ W^{>k}[f] + O(κ^{1/(16k)})`).

## Notes on the paper's proof

* Lemma 3.18 is correct as stated *with the corrected* `NS'` (`NSderiv`, see
  `Gaussian/KindlerODonnell/ERRATA.md`); with the paper's literal `NS'` (no factor `j`) the last
  equality of its proof is false.  With the corrected `NS'` that last step reads
  `(γ/4) NS'(γ/2) ≤ (γ/2) NS'(γ/2)`.
* In the proof of Theorem 3.19, Theorem 3.16 is applied with `γ = 1/k` and Theorem 3.17 with
  `δ = 1/(2k)`; their noisy-influence hypotheses (`ρ = √(1-1/k)`, `√(1-1/(2k))`) follow from the
  theorem's `ρ = 1 - 1/(Ck)` once `C ≥ 4`, via `InfNoisy_mono` and `√(1-x) ≤ 1 - x/2`.
* The error term: the proof yields `W^{>k} ≥ c Var/(√k log₂^{1.5} k) - M κ^{1/(32k)}` for absolute
  `c, M`; the stated single-constant form `… - κ^{1/(Ck)}` follows for `C` large because
  `κ ≤ ½` (if `M κ^{1/(32k)} > κ^{1/(Ck)}` then `κ^{1/(Ck)} ≥ M^{-2}`, which beats the main term
  once `1/C ≤ M^{-2}`).  So the paper's form is true as stated; it is also non-vacuous: for fixed
  `C`, majority on many bits satisfies the hypotheses with tiny `κ`.

Constants as formalised: `δ₀ = 2^{-22}`, so `𝒬(δ₀) = 2^{-13}/5` exactly
(`Q_delta0`) and `δ₀ ≤ ½ · (1-e^{-1})/(4e) · 𝒬(δ₀)` (`delta0_le`, using `e ∈ (2.71, 2.72)`).
`NS_le_Wgt` holds with `c = 𝒬(δ₀)/(4e)`, `M = 1`; `Wgt_ge` with `C = 64 + 500/c + c + M`
(`C ≥ 4` for the noisy-influence transfer `√(1-x) ≤ 1 - x/2`, `C ≥ 64` so that
`κ^{1/(32k)} ≤ (κ^{1/(Ck)})²`, `cC ≥ 500` for the main term via `log₂(16k) ≤ 5 log₂ k`,
and `C ≥ c + M` for the error absorption).  Only `κ ≤ 1` is used, not `κ ≤ ½`.

Check of the paper's proof of Theorem 3.19 (10): with the corrected `NS'` every line is right.
The second line of (10) bounds the `j > k` part of `NS_f(δ₀/k)` by `½ W^{>k}`; the third uses
`1-(1-2δ₀/k)^j ≤ 2δ₀ j/k` (Bernoulli) and `½ + 𝒬(δ₀)/(4e) ≤ 1`; the "Observe" display uses
`1-(1-1/k)^j ≥ 1-e^{-j/k} ≥ (1-e^{-1}) j/k` for `j ≤ k` (convexity of `exp`); the "subtract"
step is exact: `(δ₀/k) ∑_{j≤k} j W^j ≤ ½ · (𝒬(δ₀)/(2e)) · ((1-e^{-1})/(2k)) ∑_{j≤k} j W^j` by the
choice of `δ₀`, and `1/γ = k`.  The only correction needed is Lemma 3.18's `NS'`.

The proof combines `NS_ge_noisy` (Theorem 3.16) and `NS_ge_sqrt_var` (Theorem 3.17) from
`Gaussian.KindlerODonnell.Cube.NoisySensitivity` with the `𝒬` estimates of
`Gaussian.KindlerODonnell.Cube.QFunction`.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

open NSAux

namespace FTAux

/-- `W^{>k}` as a sum over levels. -/
lemma Wgt_eq_levels (k : ℕ) (f : PM n → ℝ) :
    Wgt k f = ∑ j ∈ range (n + 1), if k < j then W j f else 0 := by
  have hmaps : ∀ S ∈ (univ : Finset (Finset (Fin n))), S.card ∈ range (n + 1) := fun S _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans (by simp)))
  have key := Finset.sum_fiberwise_of_maps_to hmaps
    (fun S => if k < S.card then Boolean.Cube.fhat f S ^ 2 else 0)
  unfold Wgt
  rw [Finset.sum_filter, ← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold W
  rw [Finset.sum_congr rfl (g := fun S => if k < j then Boolean.Cube.fhat f S ^ 2 else 0)
    (fun S hS => by rw [(Finset.mem_filter.mp hS).2])]
  split_ifs <;> simp

/-- `(1-γ)^m ≥ e^{-1}` when `m γ ≤ 1 - γ`. -/
lemma exp_neg_one_le_pow (γ : ℝ) (m : ℕ) (hm : (m : ℝ) * γ ≤ 1 - γ) :
    Real.exp (-1) ≤ (1 - γ) ^ m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp [Real.exp_le_one_iff]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have hγ1 : 0 < 1 - γ := by nlinarith
  set t := γ / (1 - γ)
  have ht : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h1t : 1 + t = 1 / (1 - γ) := by simp only [t]; field_simp; ring
  have hbase : Real.exp (-t) ≤ 1 - γ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hγ1]
    calc (1 - γ)⁻¹ = 1 / (1 - γ) := (one_div _).symm
      _ ≤ Real.exp t := by rw [← h1t]; exact ht
  have hmt : (m : ℝ) * t ≤ 1 := by
    simp only [t]; rw [mul_div_assoc', div_le_one hγ1]; exact hm
  calc Real.exp (-1) ≤ Real.exp (-((m : ℝ) * t)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-t) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - γ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hbase m

/-- Termwise inequality behind Lemma 3.18. -/
lemma lem318_term (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    1 / (2 * Real.exp 1) * (1 / 2 * ((1 - (1 - 2 * (γ / 2)) ^ j) * w)) -
        1 / (4 * Real.exp 1) * (if ⌊1 / γ⌋₊ < j then w else 0) ≤
      γ / 2 * ((j : ℝ) * (1 - 2 * (γ / 2)) ^ (j - 1) * w) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show 1 - 2 * (γ / 2) = 1 - γ by ring]
  have hb0 : 0 ≤ 1 - γ := by linarith [hγ.2]
  have hR : 0 ≤ γ / 2 * ((j : ℝ) * (1 - γ) ^ (j - 1) * w) := by
    have := hγ.1; positivity
  split_ifs with hK
  · -- high levels: the left side is `-(1-γ)^j w / (4e) ≤ 0`
    have : 1 / (2 * Real.exp 1) * (1 / 2 * ((1 - (1 - γ) ^ j) * w)) - 1 / (4 * Real.exp 1) * w
        = -((1 - γ) ^ j * w) / (4 * Real.exp 1) := by field_simp; ring
    rw [this]
    have : 0 ≤ (1 - γ) ^ j * w := by positivity
    have : -((1 - γ) ^ j * w) / (4 * Real.exp 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · push Not at hK
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    have hγpos : 0 < γ := by
      rcases hγ.1.eq_or_lt with h | h
      · rw [← h] at hK; simp at hK; omega
      · exact h
    have hjγ : (j : ℝ) * γ ≤ 1 := by
      have h1 : (j : ℝ) ≤ 1 / γ := (Nat.cast_le.mpr hK).trans (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hγpos] at h1; exact h1
    -- Bernoulli
    have hber : 1 - (1 - γ) ^ j ≤ j * γ := by
      have := one_add_mul_le_pow (a := -γ) (by linarith [hγ.2]) j
      rw [show 1 + -γ = 1 - γ by ring] at this; linarith
    have hexp : Real.exp (-1) ≤ (1 - γ) ^ (j - 1) := by
      apply exp_neg_one_le_pow γ
      rw [Nat.cast_sub hpos]; push_cast; linarith
    have hinv : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    have h1 : 1 / (2 * Real.exp 1) * (1 / 2 * ((1 - (1 - γ) ^ j) * w)) - 1 / (4 * Real.exp 1) * 0
        ≤ (j * γ * w / 4) * Real.exp (-1) := by
      rw [hinv]
      have : (1 - (1 - γ) ^ j) * w ≤ j * γ * w := mul_le_mul_of_nonneg_right hber hw
      rw [mul_zero, sub_zero, show 1 / (2 * Real.exp 1) * (1 / 2 * ((1 - (1 - γ) ^ j) * w)) =
        ((1 - (1 - γ) ^ j) * w) / 4 * (1 / Real.exp 1) by field_simp; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (j * γ * w / 4) * Real.exp (-1) ≤ (j * γ * w / 4) * (1 - γ) ^ (j - 1) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have h3 : (j * γ * w / 4) * (1 - γ) ^ (j - 1) ≤ γ / 2 * ((j : ℝ) * (1 - γ) ^ (j - 1) * w) := by
      have : 0 ≤ (j * γ * w / 4) * (1 - γ) ^ (j - 1) := by positivity
      nlinarith
    linarith

end FTAux

open FTAux

/-- **Lemma 3.18.** For `f : {-1,1}^n → ℝ` and `γ ∈ [0, 1]`,
`(γ/2) NS'_f(γ/2) ≥ (1/(2e)) NS_f(γ/2) - (1/(4e)) W^{>1/γ}[f]`. -/
theorem NSderiv_ge (f : PM n → ℝ) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    1 / (2 * Real.exp 1) * NS (γ / 2) f - 1 / (4 * Real.exp 1) * Wgt ⌊1 / γ⌋₊ f ≤
      γ / 2 * NSderiv (γ / 2) f := by
  rw [Wgt_eq_levels]
  unfold NS NSderiv
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := lem318_term γ hγ j (W j f) (W_nonneg j f)
  split_ifs at this ⊢ <;> simpa using this

namespace FTAux

/-- Termwise bound for `NS_f(δ₀/k) ≤ δ₀ A + ½ W^{>k}` (second line of (10)). -/
lemma term_upper (k : ℕ) (hk : 1 ≤ k) (δ₀ : ℝ) (hδ₀ : δ₀ ∈ Set.Icc (0 : ℝ) (1 / 2)) (j : ℕ)
    (w : ℝ) (hw : 0 ≤ w) :
    1 / 2 * ((1 - (1 - 2 * (1 / (k : ℝ) * δ₀)) ^ j) * w) ≤
      δ₀ * ((if j ≤ k then (j : ℝ) / k else 0) * w) + 1 / 2 * (if k < j then w else 0) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x := 2 * (1 / (k : ℝ) * δ₀) with hx
  have hx0 : 0 ≤ x := by have := hδ₀.1; positivity
  have hx1 : x ≤ 1 := by
    rw [hx, show 2 * (1 / (k : ℝ) * δ₀) = 2 * δ₀ / k by ring, div_le_one (by linarith)]
    linarith [hδ₀.2]
  split_ifs with h1 h2 h2
  · omega
  · -- `j ≤ k`: Bernoulli
    have hber := one_add_mul_le_pow (a := -x) (by linarith) j
    rw [show 1 + -x = 1 - x by ring] at hber
    have : (1 - (1 - x) ^ j) * w ≤ (j * x) * w := mul_le_mul_of_nonneg_right (by linarith) hw
    have e : δ₀ * ((j : ℝ) / k * w) = 1 / 2 * ((j * x) * w) := by rw [hx]; field_simp
    rw [e]; linarith
  · have : 0 ≤ (1 - x) ^ j := pow_nonneg (by linarith) j
    have : (1 - (1 - x) ^ j) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by linarith) hw
    linarith
  · omega

/-- `e^{-x} ≤ 1 - x(1 - e^{-1})` on `[0, 1]` (convexity of `exp`). -/
lemma exp_neg_le_chord (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x * (1 - Real.exp (-1)) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show (0 : ℝ) ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show x * -1 = -x by ring] at h
  linarith

/-- Termwise bound for the "Observe" display: `NS_f(1/(2k)) ≥ ((1-e^{-1})/2) A`. -/
lemma term_lower (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    (1 - Real.exp (-1)) / 2 * ((if j ≤ k then (j : ℝ) / k else 0) * w) ≤
      1 / 2 * ((1 - (1 - 2 * (1 / (2 * (k : ℝ)))) ^ j) * w) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [show 1 - 2 * (1 / (2 * (k : ℝ))) = 1 - 1 / k by field_simp]
  have hb0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hkR
  have hb1 : 1 - 1 / (k : ℝ) ≤ 1 := by have : 0 ≤ 1 / (k : ℝ) := by positivity
                                       linarith
  split_ifs with hj
  · have hjk : (j : ℝ) / k ≤ 1 := by
      rw [div_le_one (by linarith)]; exact_mod_cast hj
    have hpow : (1 - 1 / (k : ℝ)) ^ j ≤ Real.exp (-((j : ℝ) / k)) := by
      calc (1 - 1 / (k : ℝ)) ^ j ≤ Real.exp (-(1 / (k : ℝ))) ^ j :=
            pow_le_pow_left₀ hb0 (by linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]) j
        _ = Real.exp (-((j : ℝ) / k)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hch := exp_neg_le_chord ((j : ℝ) / k) (by positivity) hjk
    have : (1 - Real.exp (-1)) * ((j : ℝ) / k) ≤ 1 - (1 - 1 / (k : ℝ)) ^ j := by nlinarith
    have := mul_le_mul_of_nonneg_right this hw
    nlinarith
  · have : (1 - 1 / (k : ℝ)) ^ j ≤ 1 := pow_le_one₀ hb0 hb1
    have : 0 ≤ (1 - (1 - 1 / (k : ℝ)) ^ j) * w := mul_nonneg (by linarith) hw
    simp only [zero_mul, mul_zero]; linarith

/-- The explicit `δ₀ = 2^{-22}`: `𝒬(δ₀) = 2^{-13}/5`. -/
lemma Q_delta0 : Q ((1 / 2 : ℝ) ^ 22) = (1 / 2 : ℝ) ^ 13 / 5 := by
  unfold Q
  have h8 : (8 : ℝ) / (1 / 2) ^ 22 = 2 ^ 25 := by norm_num
  have hlog : Real.logb 2 ((2 : ℝ) ^ 25) = 25 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [h8, hlog, show (1 / 2 : ℝ) ^ 22 / 25 = ((1 / 2 : ℝ) ^ 11 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The choice of `δ₀`: `δ₀ ≤ ½ · (1-e^{-1})/(4e) · 𝒬(δ₀)`, written as
`δ₀ ≤ (1/(4e)) · ((1-e^{-1})/2) · 𝒬(δ₀)`. -/
lemma delta0_le :
    (1 / 2 : ℝ) ^ 22 ≤ 1 / (4 * Real.exp 1) * ((1 - Real.exp (-1)) / 2) * Q ((1 / 2 : ℝ) ^ 22) := by
  rw [Q_delta0]
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ he (by norm_num)]; linarith
  have h1 : 1 / 48 ≤ 1 / (4 * Real.exp 1) * ((1 - Real.exp (-1)) / 2) := by
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc (1 / 2 : ℝ) ^ 22 ≤ 1 / 48 * ((1 / 2 : ℝ) ^ 13 / 5) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by norm_num)

/-- Final linear combination in the proof of `NS_le_Wgt`. -/
lemma NS_le_Wgt_combine (a β q δ₀ NS1 N0 D A Wg κ' d4 : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hA : 0 ≤ A) (hWg : 0 ≤ Wg) (hκ' : 0 ≤ κ') (hd4 : d4 ≤ 1) (haq : a * q ≤ 1 / 2)
    (h1 : 2 * a * NS1 - a * Wg ≤ D) (h2 : D * q - d4 * κ' ≤ N0) (h3 : N0 ≤ δ₀ * A + 1 / 2 * Wg)
    (h4 : β * A ≤ NS1) (h5 : δ₀ ≤ a * β * q) :
    a * q * NS1 ≤ Wg + κ' := by
  have h1q := mul_le_mul_of_nonneg_right h1 hq
  have h5A := mul_le_mul_of_nonneg_right h5 hA
  have h4q := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha hq)
  have hW := mul_le_mul_of_nonneg_right haq hWg
  have hk := mul_le_mul_of_nonneg_right hd4 hκ'
  nlinarith

end FTAux

/-- Intermediate step in the proof of Theorem 3.19:
there are absolute `c, M > 0` with `c · NS_f(1/(2k)) ≤ W^{>k}[f] + M κ^{1/(16k)}` for every
Boolean-valued `f`, `k ≥ 2` and `κ ≥ 0` with `Inf_i^{(√(1-1/k))}[f] ≤ κ` for all `i`. -/
theorem NS_le_Wgt :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, 0 < M ∧
      ∀ (n k : ℕ) (f : PM n → ℝ) (κ : ℝ), 2 ≤ k → IsBooleanValued f → 0 ≤ κ →
        (∀ i, InfNoisy (Real.sqrt (1 - 1 / k)) i f ≤ κ) →
        c * NS (1 / (2 * k)) f ≤ Wgt k f + M * κ ^ (1 / (16 * (k : ℝ))) := by
  set δ₀ : ℝ := (1 / 2) ^ 22 with hδ₀
  set a : ℝ := 1 / (4 * Real.exp 1) with ha_def
  set β : ℝ := (1 - Real.exp (-1)) / 2 with hβ_def
  set q : ℝ := Q δ₀ with hq_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ha : 0 < a := by positivity
  have hq : q = (1 / 2 : ℝ) ^ 13 / 5 := Q_delta0
  have hqpos : 0 < q := by rw [hq]; norm_num
  refine ⟨a * q, mul_pos ha hqpos, 1, one_pos, ?_⟩
  intro n k f κ hk hf hκ hinf
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ₀I : δ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by rw [hδ₀]; norm_num⟩
  have hγI : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  have hhalf : 1 / (k : ℝ) / 2 = 1 / (2 * k) := by field_simp
  have hfloor : ⌊1 / (1 / (k : ℝ))⌋₊ = k := by rw [one_div_one_div, Nat.floor_natCast]
  -- Lemma 3.18 with `γ = 1/k`
  have h1 := NSderiv_ge f (1 / (k : ℝ)) hγI
  rw [hhalf, hfloor, show 1 / (2 * Real.exp 1) = 2 * a by rw [ha_def]; field_simp; ring,
    ← ha_def] at h1
  -- Theorem 3.16 with `δ = δ₀`, `γ = 1/k`
  have h2 := NS_ge_noisy f hf δ₀ (1 / (k : ℝ)) κ hδ₀I hγI hκ hinf
  rw [hhalf, show 1 / (k : ℝ) / 16 = 1 / (16 * k) by field_simp, ← hq_def] at h2
  -- levelwise comparisons
  set A : ℝ := ∑ j ∈ range (n + 1), (if j ≤ k then (j : ℝ) / k else 0) * W j f with hA_def
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by split_ifs <;> positivity) (W_nonneg j f)
  have h3 : NS (1 / (k : ℝ) * δ₀) f ≤ δ₀ * A + 1 / 2 * Wgt k f := by
    rw [Wgt_eq_levels, hA_def]
    unfold NS
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := term_upper k hk1 δ₀ hδ₀I j (W j f) (W_nonneg j f)
    split_ifs at this ⊢ <;> simpa using this
  have h4 : β * A ≤ NS (1 / (2 * k)) f := by
    rw [hA_def]
    unfold NS
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact term_lower k hk1 j (W j f) (W_nonneg j f)
  have h5 : δ₀ ≤ a * β * q := delta0_le
  have hWg : 0 ≤ Wgt k f := by unfold Wgt; positivity
  have hκ' : 0 ≤ κ ^ (1 / (16 * (k : ℝ))) := Real.rpow_nonneg hκ _
  have hd4 : δ₀ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hδ₀I.1 (by rw [hδ₀]; norm_num) (by norm_num)
  have haq : a * q ≤ 1 / 2 := by
    rw [hq, ha_def, div_mul_div_comm, one_mul,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 / 2 : ℝ) ^ 13 * 2 ≤ 1 := by norm_num
    have := Real.exp_one_gt_d9
    nlinarith
  have := NS_le_Wgt_combine a β q δ₀ _ _ _ A _ _ _ ha.le hqpos.le hA0 hWg hκ' hd4 haq h1 h2 h3 h4 h5
  linarith

namespace FTAux

/-- `√(1 - x) ≤ 1 - u` for `0 ≤ u ≤ x/2`, `x ≤ 1`. -/
lemma sqrt_one_sub_le (x u : ℝ) (hu0 : 0 ≤ u) (hux : u ≤ x / 2) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - u := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

/-- `log₂(16k) ≤ 5 log₂ k` for `k ≥ 2`. -/
lemma logb_sixteen_mul_le (k : ℝ) (hk : 2 ≤ k) :
    Real.logb 2 (8 / (1 / (2 * k))) ≤ 5 * Real.logb 2 k := by
  have hℓ : 1 ≤ Real.logb 2 k := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk
  rw [show 8 / (1 / (2 * k)) = (2 : ℝ) ^ 4 * k by field_simp; ring,
    Real.logb_mul (by norm_num) (by linarith), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast; linarith

/-- The main-term comparison in Theorem 3.19:
`(1/√k) · 1/(C log₂^{1.5} k) ≤ c · √(1/(2k)) / (10 log₂^{1.5}(16k))` once `c C ≥ 500`. -/
lemma main_coef_le (k c C : ℝ) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 < C) (hcC : 500 ≤ c * C) :
    1 / Real.sqrt k * (1 / (C * Real.logb 2 k ^ (3 / 2 : ℝ))) ≤
      c * (Real.sqrt (1 / (2 * k)) / (10 * Real.logb 2 (8 / (1 / (2 * k))) ^ (3 / 2 : ℝ))) := by
  set ℓ := Real.logb 2 k
  set L := Real.logb 2 (8 / (1 / (2 * k)))
  have hℓ : 1 ≤ ℓ := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk
  have hLℓ : L ≤ 5 * ℓ := logb_sixteen_mul_le k hk
  have hL0 : 0 ≤ L := by
    have : (1 : ℝ) ≤ 8 / (1 / (2 * k)) := by
      rw [show 8 / (1 / (2 * k)) = 16 * k by field_simp; ring]; linarith
    exact Real.logb_nonneg (by norm_num) this
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hℓ32 : 1 ≤ ℓ ^ (3 / 2 : ℝ) := Real.one_le_rpow hℓ (by norm_num)
  -- `L^{3/2} ≤ 25 ℓ^{3/2}`
  have hL32 : L ^ (3 / 2 : ℝ) ≤ 25 * ℓ ^ (3 / 2 : ℝ) := by
    calc L ^ (3 / 2 : ℝ) ≤ (5 * ℓ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hL0 hLℓ (by norm_num)
      _ = (5 : ℝ) ^ (3 / 2 : ℝ) * ℓ ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 25 * ℓ ^ (3 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (5 : ℝ) ^ (3 / 2 : ℝ) ≤ (5 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 25 := by norm_num
  -- `√(1/(2k)) ≥ 1/(2√k)`
  have hsq : 1 / (2 * Real.sqrt k) ≤ Real.sqrt (1 / (2 * k)) := by
    rw [Real.le_sqrt' (by positivity), div_pow, mul_pow, Real.sq_sqrt (by linarith),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set P := Real.sqrt k * ℓ ^ (3 / 2 : ℝ)
  have hP : 0 < P := by positivity
  have hB : 1 / Real.sqrt k * (1 / (C * ℓ ^ (3 / 2 : ℝ))) = 1 / (C * P) := by
    simp only [P]; field_simp
  have hA : 1 / (500 * P) ≤
      Real.sqrt (1 / (2 * k)) / (10 * L ^ (3 / 2 : ℝ)) := by
    have hLpos : 0 < 10 * L ^ (3 / 2 : ℝ) := by
      have : 0 < L := by linarith [show (1:ℝ) ≤ L from le_trans (by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (show (2:ℝ) ≤ 8 / (1 / (2 * k)) by
            rw [show 8 / (1 / (2 * k)) = 16 * k by field_simp; ring]; linarith)) le_rfl]
      positivity
    rw [le_div_iff₀ hLpos]
    calc 1 / (500 * P) * (10 * L ^ (3 / 2 : ℝ)) ≤ 1 / (500 * P) * (10 * (25 * ℓ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (2 * Real.sqrt k) := by simp only [P]; field_simp; ring
      _ ≤ Real.sqrt (1 / (2 * k)) := hsq
  rw [hB]
  calc 1 / (C * P) ≤ c * (1 / (500 * P)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hA hc.le

/-- `B ≤ 1/C` for the main coefficient `B = (1/√k) · 1/(C log₂^{1.5} k)`. -/
lemma main_coef_le_inv (k C : ℝ) (hk : 2 ≤ k) (hC : 0 < C) :
    1 / Real.sqrt k * (1 / (C * Real.logb 2 k ^ (3 / 2 : ℝ))) ≤ 1 / C := by
  have hℓ : 1 ≤ Real.logb 2 k := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk
  have hℓ32 : 1 ≤ Real.logb 2 k ^ (3 / 2 : ℝ) := Real.one_le_rpow hℓ (by norm_num)
  have hsk : 1 ≤ Real.sqrt k := by rw [Real.one_le_sqrt]; linarith
  have h := mul_le_mul hsk hℓ32 zero_le_one (by linarith)
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hC]
  nlinarith [mul_le_mul_of_nonneg_left h hC.le]

/-- Absorbing the error term: if `W ≥ a V - m e` with `e ≤ u²`, `m ≤ C`, `B ≤ a`, `B ≤ 1/C`,
`V ∈ [0,1]`, `W ≥ 0`, `u ≥ 0` then `W ≥ B V - u`. -/
lemma absorb (W V a B m C e u : ℝ) (hW0 : 0 ≤ W) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hC : 0 < C)
    (hm0 : 0 ≤ m) (hmC : m ≤ C) (hBa : B ≤ a) (hBC : B ≤ 1 / C) (hu : 0 ≤ u) (he : e ≤ u ^ 2)
    (hW : a * V - m * e ≤ W) : B * V - u ≤ W := by
  by_cases hu1 : 1 / C ≤ u
  · have : B * V ≤ u := by
      rcases le_or_gt 0 B with hB | hB
      · nlinarith
      · nlinarith
    linarith
  · push Not at hu1
    have hu2 : C * u ≤ 1 := by rw [lt_div_iff₀ hC] at hu1; linarith
    have h1 : m * e ≤ m * u ^ 2 := mul_le_mul_of_nonneg_left he hm0
    have h2 : m * u ^ 2 ≤ C * u ^ 2 := mul_le_mul_of_nonneg_right hmC (sq_nonneg u)
    have h3 : C * u ^ 2 ≤ u := by nlinarith
    have h4 : B * V ≤ a * V := mul_le_mul_of_nonneg_right hBa hV0
    linarith

end FTAux

/-- **Theorem 3.19.** There is a universal `C > 0` such that for `k ≥ 2`, Boolean-valued `f`, and
`0 ≤ κ ≤ ½` with `Inf_i^{(1 - 1/(Ck))}[f] ≤ κ` for all `i`,
`W^{>k}[f] ≥ (1/√k) · 1/(C log₂^{1.5} k) · Var[f] - κ^{1/(Ck)}`. -/
theorem Wgt_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ) (f : PM n → ℝ) (κ : ℝ), 2 ≤ k → IsBooleanValued f → 0 ≤ κ → κ ≤ 1 / 2 →
        (∀ i, InfNoisy (1 - 1 / (C * k)) i f ≤ κ) →
        1 / Real.sqrt k * (1 / (C * Real.logb 2 k ^ (3 / 2 : ℝ))) * Boolean.Cube.var f -
            κ ^ (1 / (C * k)) ≤ Wgt k f := by
  obtain ⟨c, hc, M, hM, hNS⟩ := NS_le_Wgt
  set C : ℝ := 64 + 500 / c + (c + M) with hC_def
  have h500 : 0 ≤ 500 / c := by positivity
  have hC0 : 0 < C := by positivity
  have hC64 : 64 ≤ C := by linarith
  have hcM : c + M ≤ C := by linarith
  have hcC : 500 ≤ c * C := by
    have : c * (500 / c) = 500 := by field_simp
    nlinarith
  refine ⟨C, hC0, ?_⟩
  intro n k f κ hk hf hκ hκ2 hinf
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hCk : 0 < C * k := by positivity
  -- the noisy-influence hypotheses needed by `NS_le_Wgt` and Theorem 3.17
  have hu0 : 0 ≤ 1 / (C * k) := by positivity
  have hρ1 : Real.sqrt (1 - 1 / k) ≤ 1 - 1 / (C * k) := by
    apply sqrt_one_sub_le _ _ hu0
    · rw [div_div, div_le_div_iff₀ hCk (by positivity)]
      nlinarith
    · rw [div_le_one hk0]; linarith
  have hρ2 : Real.sqrt (1 - 1 / (2 * k)) ≤ 1 - 1 / (C * k) := by
    apply sqrt_one_sub_le _ _ hu0
    · rw [div_div, div_le_div_iff₀ hCk (by positivity)]
      nlinarith
    · rw [div_le_one (by positivity)]; linarith
  have hinf1 : ∀ i, InfNoisy (Real.sqrt (1 - 1 / k)) i f ≤ κ := fun i =>
    (InfNoisy_mono i f (Real.sqrt_nonneg _) hρ1).trans (hinf i)
  have hinf2 : ∀ i, InfNoisy (Real.sqrt (1 - 1 / (2 * k))) i f ≤ κ := fun i =>
    (InfNoisy_mono i f (Real.sqrt_nonneg _) hρ2).trans (hinf i)
  have hδI : 1 / (2 * (k : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  have hA := hNS n k f κ hk hf hκ hinf1
  have hB := NS_ge_sqrt_var f hf (1 / (2 * k)) κ hδI hκ
    (by simpa [one_div, mul_comm] using hinf2)
  rw [show 1 / (2 * (k : ℝ)) / 16 = 1 / (32 * k) by field_simp; ring] at hB
  set V := Boolean.Cube.var f
  set a := Real.sqrt (1 / (2 * (k : ℝ))) / (10 * Real.logb 2 (8 / (1 / (2 * k))) ^ (3 / 2 : ℝ))
  set e32 := κ ^ (1 / (32 * (k : ℝ)))
  set e16 := κ ^ (1 / (16 * (k : ℝ)))
  set u := κ ^ (1 / (C * k))
  have hκ1 : κ ≤ 1 := by linarith
  have he32 : 0 ≤ e32 := Real.rpow_nonneg hκ _
  have he16 : e16 ≤ e32 := Real.rpow_le_rpow_of_exponent_ge' hκ hκ1 (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hd4 : (1 / (2 * (k : ℝ))) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one hδI.1 (by linarith [hδI.2]) (by norm_num)
  have hu2 : e32 ≤ u ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ]
    apply Real.rpow_le_rpow_of_exponent_ge' hκ hκ1 (by positivity)
    push_cast
    rw [show 1 / (C * k) * 2 = 2 / (C * k) by ring,
      div_le_div_iff₀ hCk (by positivity)]
    nlinarith
  -- `W ≥ c a V - (c + M) e32`
  have hW : c * a * V - (c + M) * e32 ≤ Wgt k f := by
    have h1 := mul_le_mul_of_nonneg_left hB hc.le
    have h2 : (1 / (2 * (k : ℝ))) ^ (1 / 4 : ℝ) * e32 ≤ e32 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 := mul_le_mul_of_nonneg_left he16 hM.le
    nlinarith
  have hWg : 0 ≤ Wgt k f := by unfold Wgt; positivity
  exact absorb (Wgt k f) V (c * a) _ (c + M) C e32 u hWg (var_nonneg f) (var_le_one f hf) hC0
    (by positivity) hcM (by rw [mul_comm c a, mul_comm a c]; exact main_coef_le k c C hkR hc hC0 hcC)
    (main_coef_le_inv k C hkR hC0) (Real.rpow_nonneg hκ _) hu2 hW

end Cube
end Gaussian.KindlerODonnell
