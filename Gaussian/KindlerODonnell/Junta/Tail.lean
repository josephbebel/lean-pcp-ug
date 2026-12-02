import Gaussian.KindlerODonnell.Junta.Noise

/-!
# Kindler–O'Donnell §3.7 (repair of Theorem 3.20): the dyadic argument off `J`

This file compares, level by level, the `J̄`-noise sensitivity
`Φ(x) = ∑_S (1 - (1-x)^{|S \ J|}) f̂(S)²` (`PhiJ`; `Φ(x) = 2 NS^{J̄}(x/2)`, `Φ(1) = Vr_{J̄}[f]`)
and the off-`J` level-1 mass of two-rate restrictions
`G(γ) = ∑_S |S \ J| γ (1-γ)^{|S \ J|-1} (1-θ)^{|S ∩ J|} f̂(S)²` (`GJ`), and combines the
two-rate Corollary 3.12 (`twoRate_noise_ge`) over dyadic scales into
`𝒬(2^{-m}) Vr_{J̄}[f] ≤ (m+2) 2^{20} (W^{>k}[f] + E)` (`tail_core`). In the junta version of
Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier tails*, this takes the place of the
proofs of Theorems 3.16, 3.17 and 3.19.

The dyadic step is a plain average over the scales `γ = 2^{-1}, …, 2^{-(m+1)}` (no case
split), and the comparison of `Φ` at the two scales `2^{-(m+1)}` and `2^{-(m+1)} δ₀` is levelwise,
with all frequencies `|S| > k` charged to `W^{>k}[f]`.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-! ### Scalar inequalities -/

/-- `(1-γ)^a - (1-2γ)^a ≤ a γ (1-γ)^{a-1}` for `γ ∈ [0, ½]`. -/
lemma pow_sub_pow_two_le (γ : ℝ) (h1 : γ ≤ 1 / 2) (a : ℕ) :
    (1 - γ) ^ a - (1 - 2 * γ) ^ a ≤ a * (γ * (1 - γ) ^ (a - 1)) := by
  rcases a with _ | c
  · simp
  · have := pow_succ_tangent c (x := 1 - 2 * γ) (a := 1 - γ) (by linarith) (by linarith)
    simp only [Nat.add_sub_cancel]
    push_cast
    nlinarith [this]

/-- Bernoulli: `1 - (1-x)^a ≤ a x` for `x ≤ 1`. -/
lemma one_sub_pow_le_mul (x : ℝ) (hx1 : x ≤ 1) (a : ℕ) :
    1 - (1 - x) ^ a ≤ a * x := by
  have := one_add_mul_le_pow (a := -x) (by linarith) a
  have e : (1 + -x) = 1 - x := by ring
  rw [e] at this
  linarith

/-- `(1-θ)^b ≥ ½` when `b θ ≤ ½`. -/
lemma half_le_pow (θ : ℝ) (b : ℕ) (hθ1 : θ ≤ 1) (hb : b * θ ≤ 1 / 2) :
    1 / 2 ≤ (1 - θ) ^ b := by
  have := one_sub_pow_le_mul θ hθ1 b
  linarith

/-- `a γ / 2 ≤ 1 - (1-γ)^a` when `a γ ≤ 1`, `γ ≥ 0`. -/
lemma half_mul_le_one_sub_pow (γ : ℝ) (h0 : 0 ≤ γ) (a : ℕ) (h : a * γ ≤ 1) :
    a * γ / 2 ≤ 1 - (1 - γ) ^ a := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hγ1 : γ ≤ 1 := by nlinarith
  have hP0 : 0 ≤ (1 - γ) ^ a := pow_nonneg (by linarith) a
  have hB : 1 + a * γ ≤ (1 + γ) ^ a := one_add_mul_le_pow (by linarith) a
  have hprod : (1 - γ) ^ a * (1 + γ) ^ a ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : (1 - γ) ^ a * (1 + a * γ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hB hP0) hprod
  have ht0 : 0 ≤ (a : ℝ) * γ := by positivity
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 + a * γ)
  nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 - a * γ)]

/-! ### The spectral quantities -/

/-- The `J̄`-noise sensitivity `Φ(x) = ∑_S (1 - (1-x)^{|S \ J|}) f̂(S)²`. -/
def PhiJ (J : Finset (Fin n)) (f : PM n → ℝ) (x : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (1 - (1 - x) ^ (S \ J).card) * Boolean.Cube.fhat f S ^ 2

/-- The off-`J` level-1 mass of two-rate restrictions (`twoRate_expect_W1`):
`G(γ) = ∑_S |S \ J| γ (1-γ)^{|S \ J|-1} (1-θ)^{|S ∩ J|} f̂(S)²`. -/
def GJ (J : Finset (Fin n)) (f : PM n → ℝ) (θ γ : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), ((S \ J).card * (γ * ((1 - γ) ^ ((S \ J).card - 1) *
    (1 - θ) ^ (S ∩ J).card))) * Boolean.Cube.fhat f S ^ 2

lemma card_sdiff_le_of (S J : Finset (Fin n)) {k : ℕ} (hS : S.card ≤ k) : (S \ J).card ≤ k :=
  (card_le_card sdiff_subset).trans hS

lemma card_inter_le_of (S J : Finset (Fin n)) {k : ℕ} (hS : S.card ≤ k) : (S ∩ J).card ≤ k :=
  (card_le_card inter_subset_left).trans hS

/-- `Φ(1) = Vr_{J̄}[f]`. -/
lemma PhiJ_one (J : Finset (Fin n)) (f : PM n → ℝ) : PhiJ J f 1 = Vr Jᶜ f := by
  classical
  rw [PhiJ, Vr_eq_fourier, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  have e : S ∩ Jᶜ = S \ J := by ext i; simp
  rw [e]
  by_cases hne : (S \ J).Nonempty
  · have : (S \ J).card ≠ 0 := (card_pos.mpr hne).ne'
    simp [hne, zero_pow this]
  · have : S \ J = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [this]

/-- `Φ(2γ) ≥ Φ(γ)` for `γ ∈ [0, ½]`. -/
lemma PhiJ_le_two_mul (J : Finset (Fin n)) (f : PM n → ℝ) (γ : ℝ) (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1 / 2) : PhiJ J f γ ≤ PhiJ J f (2 * γ) := by
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - 2 * γ) (by linarith : 1 - 2 * γ ≤ 1 - γ)
    (S \ J).card
  linarith

lemma PhiJ_nonneg (J : Finset (Fin n)) (f : PM n → ℝ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ PhiJ J f x := by
  refine sum_nonneg fun S _ => mul_nonneg ?_ (sq_nonneg _)
  have := pow_le_one₀ (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith : 1 - x ≤ 1) (n := (S \ J).card)
  linarith

lemma Wgt_nonneg_junta (k : ℕ) (f : PM n → ℝ) : 0 ≤ Wgt k f :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Dyadic increment bound: `G(γ) ≥ ½ (Φ(2γ) - Φ(γ)) - ½ W^{>k}[f]` for `γ ∈ [0, ½]`, `θ k ≤ ½`. -/
lemma GJ_ge_diff (J : Finset (Fin n)) (f : PM n → ℝ) (k : ℕ) (θ γ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hθk : k * θ ≤ 1 / 2) (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2) :
    (1 / 2) * (PhiJ J f (2 * γ) - PhiJ J f γ) - (1 / 2) * Wgt k f ≤ GJ J f θ γ := by
  classical
  rw [PhiJ, PhiJ, Wgt_eq_sum, GJ, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  set a := (S \ J).card
  set b := (S ∩ J).card
  have hw := sq_nonneg (Boolean.Cube.fhat f S)
  have hd := pow_sub_pow_two_le γ h1 a
  have hx1 : (1 - γ) ^ a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hx2 : 0 ≤ (1 - 2 * γ) ^ a := pow_nonneg (by linarith) a
  have hg0 : 0 ≤ (a : ℝ) * (γ * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b)) := by
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ) (a - 1)
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) b
    positivity
  split_ifs with hk
  · nlinarith
  · have hb : b ≤ k := card_inter_le_of S J (not_lt.mp hk)
    have hθb : (b : ℝ) * θ ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hθ0) hθk
    have hhalf := half_le_pow θ b hθ1 hθb
    have hP : 0 ≤ (a : ℝ) * (γ * (1 - γ) ^ (a - 1)) := by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ) (a - 1)
      positivity
    have : (1 / 2) * ((a : ℝ) * (γ * (1 - γ) ^ (a - 1))) ≤
        (a : ℝ) * (γ * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b)) := by
      have e : (a : ℝ) * (γ * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b)) =
          ((a : ℝ) * (γ * (1 - γ) ^ (a - 1))) * (1 - θ) ^ b := by ring
      rw [e]; nlinarith
    nlinarith

/-- Last-scale comparison: `G(γ) ≥ ¼ Φ(γ) - ¼ W^{>k}[f]` for `k γ ≤ ½`, `k θ ≤ ½`. -/
lemma GJ_ge_quarter (J : Finset (Fin n)) (f : PM n → ℝ) (k : ℕ) (θ γ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hθk : k * θ ≤ 1 / 2) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hγk : k * γ ≤ 1 / 2) :
    (1 / 4) * PhiJ J f γ - (1 / 4) * Wgt k f ≤ GJ J f θ γ := by
  classical
  rw [PhiJ, Wgt_eq_sum, GJ, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  set a := (S \ J).card
  set b := (S ∩ J).card
  have hw := sq_nonneg (Boolean.Cube.fhat f S)
  have hx2 : 0 ≤ (1 - γ) ^ a := pow_nonneg (by linarith) a
  have hg0 : 0 ≤ (a : ℝ) * (γ * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b)) := by
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ) (a - 1)
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) b
    positivity
  split_ifs with hk
  · nlinarith
  · have hb : b ≤ k := card_inter_le_of S J (not_lt.mp hk)
    have ha : a ≤ k := card_sdiff_le_of S J (not_lt.mp hk)
    have hθb : (b : ℝ) * θ ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hθ0) hθk
    have hγa : ((a - 1 : ℕ) : ℝ) * γ ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le a 1).trans ha) h0) hγk
    have hθh := half_le_pow θ b hθ1 hθb
    have hγh := half_le_pow γ (a - 1) h1 hγa
    have hB := one_sub_pow_le_mul γ h1 a
    have hP : (1 / 4) * ((a : ℝ) * γ) ≤ (a : ℝ) * (γ * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b)) := by
      have hag : 0 ≤ (a : ℝ) * γ := by positivity
      have e : (a : ℝ) * (γ * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b)) =
          ((a : ℝ) * γ) * ((1 - γ) ^ (a - 1) * (1 - θ) ^ b) := by ring
      rw [e]
      have : (1 / 4 : ℝ) ≤ (1 - γ) ^ (a - 1) * (1 - θ) ^ b := by nlinarith
      nlinarith
    nlinarith

/-- `Φ(γ δ₀) ≤ 2 δ₀ Φ(γ) + W^{>k}[f]` for `k γ ≤ ½`. -/
lemma PhiJ_small (J : Finset (Fin n)) (f : PM n → ℝ) (k : ℕ) (γ δ₀ : ℝ) (h0 : 0 ≤ γ)
    (h1 : γ ≤ 1) (hγk : k * γ ≤ 1 / 2) (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) :
    PhiJ J f (γ * δ₀) ≤ 2 * δ₀ * PhiJ J f γ + Wgt k f := by
  classical
  rw [PhiJ, PhiJ, Wgt_eq_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  set a := (S \ J).card
  have hw := sq_nonneg (Boolean.Cube.fhat f S)
  have hγδ0 : 0 ≤ γ * δ₀ := mul_nonneg h0 hδ0
  have hγδ1 : γ * δ₀ ≤ 1 := by nlinarith
  have hx2 : 0 ≤ (1 - γ * δ₀) ^ a := pow_nonneg (by linarith) a
  have hx3 : (1 - γ) ^ a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  split_ifs with hk
  · have : 1 - (1 - γ * δ₀) ^ a ≤ 2 * δ₀ * (1 - (1 - γ) ^ a) + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hw]
  · have ha : a ≤ k := card_sdiff_le_of S J (not_lt.mp hk)
    have hγa : (a : ℝ) * γ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ k by exact_mod_cast ha) h0)
        (by linarith)
    have hB := one_sub_pow_le_mul (γ * δ₀) hγδ1 a
    have hH := half_mul_le_one_sub_pow γ h0 a hγa
    have : 1 - (1 - γ * δ₀) ^ a ≤ 2 * δ₀ * (1 - (1 - γ) ^ a) := by nlinarith
    nlinarith

lemma logb_eight_div_half_pow (m : ℕ) : Real.logb 2 (8 / (1 / 2 : ℝ) ^ m) = m + 3 := by
  have e : (8 : ℝ) / (1 / 2) ^ m = 2 ^ (m + 3) := by
    rw [pow_add, one_div, inv_pow]
    field_simp
    norm_num
  rw [e, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

/-- `𝒬(2^{-m}) = ¼ √(2^{-m}/(m+3))`. -/
lemma Q_half_pow (m : ℕ) : Q ((1 / 2 : ℝ) ^ m) = (1 / 4) * Real.sqrt ((1 / 2 : ℝ) ^ m / (m + 3)) := by
  rw [Q, logb_eight_div_half_pow]

lemma Q_half_pow_22 : Q ((1 / 2 : ℝ) ^ 22) = (1 / 2 : ℝ) ^ 11 / 20 := by
  rw [Q_half_pow]
  have e : (1 / 2 : ℝ) ^ 22 / ((22 : ℕ) + 3) = ((1 / 2 : ℝ) ^ 11 / 5) ^ 2 := by norm_num
  rw [e, Real.sqrt_sq (by positivity)]
  ring

lemma half_pow_mem (m : ℕ) : (1 / 2 : ℝ) ^ m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

lemma half_pow_anti {i j : ℕ} (h : i ≤ j) : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma Q_le_one_of_mem (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : Q δ ≤ 1 := by
  have := Q_le_quarter_sqrt δ hδ
  have := Real.sqrt_le_one.mpr hδ.2
  linarith

lemma nat_mul_half_pow_le {k m : ℕ} (hkm : k ≤ 2 ^ m) (j : ℕ) :
    (k : ℝ) * (1 / 2 : ℝ) ^ (m + j) ≤ (1 / 2 : ℝ) ^ j := by
  have hk : (k : ℝ) ≤ 2 ^ m := by exact_mod_cast hkm
  have e : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + j) = (1 / 2 : ℝ) ^ j := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [← e]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

/-- **The dyadic argument off `J`.** Let `θ = 2^{-(m+2)}` and `E ≥ 0`, and suppose the two-rate
Corollary 3.12 holds with error `E`: `𝒬(δ) G(γ) - E ≤ Φ(γδ)` for every `γ ∈ [θ, 1]` and
`δ ∈ [0,1]` with `γ δ ≤ 2^{-(m+1)}`. If `k ≤ 2^m`, then
`𝒬(2^{-m}) Vr_{J̄}[f] ≤ (m+2) 2^{20} (W^{>k}[f] + E)`. -/
theorem tail_core (J : Finset (Fin n)) (f : PM n → ℝ) (k m : ℕ) (hkm : k ≤ 2 ^ m) (E : ℝ)
    (hE : 0 ≤ E)
    (HN : ∀ γ δ : ℝ, (1 / 2 : ℝ) ^ (m + 2) ≤ γ → γ ≤ 1 → 0 ≤ δ → δ ≤ 1 →
      γ * δ ≤ (1 / 2 : ℝ) ^ (m + 1) →
      Q δ * GJ J f ((1 / 2 : ℝ) ^ (m + 2)) γ - E ≤ PhiJ J f (γ * δ)) :
    Q ((1 / 2 : ℝ) ^ m) * Vr Jᶜ f ≤ (m + 2) * 2 ^ 20 * (Wgt k f + E) := by
  set h : ℝ := 1 / 2 with hh
  set θ := h ^ (m + 2) with hθ
  set Φ₁ := PhiJ J f (h ^ (m + 1)) with hΦ₁
  set Wk := Wgt k f with hWk
  set Q₁ := Q (h ^ m) with hQ₁
  have hWk0 : 0 ≤ Wk := Wgt_nonneg_junta k f
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (half_pow_mem _).2
  have hθk : (k : ℝ) * θ ≤ 1 / 2 :=
    (nat_mul_half_pow_le hkm 2).trans (by norm_num [hh])
  have hx1k : (k : ℝ) * h ^ (m + 1) ≤ 1 / 2 :=
    (nat_mul_half_pow_le hkm 1).trans (by norm_num [hh])
  have hQ₁0 : 0 ≤ Q₁ := Q_nonneg _
  have hQ₁1 : Q₁ ≤ 1 := Q_le_one_of_mem _ (half_pow_mem m)
  have hΦ₁0 : 0 ≤ Φ₁ := PhiJ_nonneg J f _ (half_pow_mem _).1 (half_pow_mem _).2
  -- (P1): the dyadic scales
  have hP1 : ∀ j ∈ range (m + 1),
      (1 / 2) * Q₁ * (PhiJ J f (h ^ j) - PhiJ J f (h ^ (j + 1))) - ((1 / 2) * Wk + E) ≤ Φ₁ := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hγθ : θ ≤ h ^ (j + 1) := half_pow_anti (by omega)
    have hγ1 : h ^ (j + 1) ≤ 1 := (half_pow_mem _).2
    have hδ := half_pow_mem (m - j)
    have hprod : h ^ (j + 1) * h ^ (m - j) = h ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hN := HN (h ^ (j + 1)) (h ^ (m - j)) hγθ hγ1 hδ.1 hδ.2 hprod.le
    rw [hprod] at hN
    have h2γ : 2 * h ^ (j + 1) = h ^ j := by rw [pow_succ]; norm_num [hh]; ring
    have hhalf : h ^ (j + 1) ≤ 1 / 2 := by
      have := half_pow_anti (show 1 ≤ j + 1 by omega); simpa [hh] using this
    have hG := GJ_ge_diff J f k θ (h ^ (j + 1)) hθ0 hθ1 hθk (by positivity) hhalf
    rw [h2γ] at hG
    have hD : 0 ≤ PhiJ J f (h ^ j) - PhiJ J f (h ^ (j + 1)) := by
      have := PhiJ_le_two_mul J f (h ^ (j + 1)) (by positivity) hhalf
      rw [h2γ] at this; linarith
    have hQmono : Q₁ ≤ Q (h ^ (m - j)) :=
      Q_monotoneOn (half_pow_mem m) hδ (half_pow_anti (Nat.sub_le m j))
    have hQ1' : Q (h ^ (m - j)) ≤ 1 := Q_le_one_of_mem _ hδ
    have hQ0' : 0 ≤ Q (h ^ (m - j)) := Q_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hG hQ0'
    have e2 := mul_le_mul_of_nonneg_right hQmono hD
    have e3 := mul_le_mul_of_nonneg_right hQ1' hWk0
    nlinarith
  have hsum := sum_le_sum hP1
  rw [sum_sub_distrib, ← mul_sum, sum_range_sub' (fun j => PhiJ J f (h ^ j)), sum_const,
    sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
  simp only [pow_zero] at hsum
  rw [PhiJ_one] at hsum
  push_cast at hsum
  rw [← hΦ₁] at hsum
  -- (P2): the last scale
  have hx1 : h ^ (m + 1) ∈ Set.Icc (0 : ℝ) 1 := half_pow_mem _
  have hd0 : h ^ 22 ∈ Set.Icc (0 : ℝ) 1 := half_pow_mem _
  have hN2 := HN (h ^ (m + 1)) (h ^ 22) (half_pow_anti (by omega)) hx1.2 hd0.1 hd0.2
    (by nlinarith [hx1.1, hd0.2])
  rw [Q_half_pow_22] at hN2
  have hG2 := GJ_ge_quarter J f k θ (h ^ (m + 1)) hθ0 hθ1 hθk hx1.1 hx1.2 hx1k
  have hS2 := PhiJ_small J f k (h ^ (m + 1)) (h ^ 22) hx1.1 hx1.2 hx1k hd0.1 hd0.2
  have hq0 : (0 : ℝ) ≤ h ^ 11 / 20 := by positivity
  have e4 := mul_le_mul_of_nonneg_left hG2 hq0
  have h11 : h ^ 11 = 1 / 2048 := by norm_num [hh]
  have h22 : h ^ 22 = 1 / 4194304 := by norm_num [hh]
  rw [h11] at e4 hN2
  rw [h22] at hS2
  have hΦbound : Φ₁ ≤ 204800 * (2 * Wk + E) := by nlinarith
  have hmc : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hQΦ := mul_le_mul_of_nonneg_right hQ₁1 hΦ₁0
  have hQΦ0 : 0 ≤ Q₁ * Φ₁ := mul_nonneg hQ₁0 hΦ₁0
  have hVr : Q₁ * Vr Jᶜ f ≤ 2 * ((m + 1) * Φ₁ + Q₁ * Φ₁ + (m + 1) * ((1 / 2) * Wk + E)) := by
    nlinarith
  have hfin : 2 * ((m + 1) * Φ₁ + Q₁ * Φ₁ + (m + 1) * ((1 / 2) * Wk + E)) ≤
      2 * ((m + 2) * Φ₁ + (m + 2) * (Wk + E)) := by nlinarith
  have hfin2 : 2 * ((m + 2) * Φ₁ + (m + 2) * (Wk + E)) ≤ (m + 2) * 2 ^ 20 * (Wk + E) := by
    have := mul_le_mul_of_nonneg_left hΦbound (by positivity : (0 : ℝ) ≤ m + 2)
    nlinarith
  linarith

end Cube
end Gaussian.KindlerODonnell
