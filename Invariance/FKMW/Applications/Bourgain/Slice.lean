import Invariance.FKMW.Applications.Bourgain.Levy

/-!
# Bourgain's theorem on the slice

Theorem 7.2 of Filmus–Kindler–Mossel–Wimmer (`bourgain_slice`): a `±1` function `f` on the
slice whose low-degree part `f^{≤k}` has small influences satisfies
`‖f^{>k}‖² ≥ c · Var[f]/√k`. The proof follows Section 7 of the paper:

1. `‖f^{>k}‖² ≥ ‖F - sg F‖²` for `F = f^{≤k}` (pointwise, since `f = ±1`);
2. the invariance principle (with `ψ = |·|`) and the `L²` comparison move `‖F - sg F‖²` to the
   Gaussian quantity `E_{𝒢_p} (P - sg P)²`;
3. Bourgain's Gaussian theorem bounds that below by `Ω(Var[sg P]/√k)` (`gaussian_tail_lower`,
   `gaussian_bourgain`);
4. the Lévy-distance corollary shows `Var[sg P] = Ω(Var f)`, or else the tail itself is
   `Ω(Var f)`.
-/

open Invariance.FKMW Invariance.FKMW Finset Probability.Finset MeasureTheory

namespace Invariance.FKMW

section

namespace Applications

attribute [local irreducible] IpPaper levyXp
open Slice Gaussian Probability Boolean

open scoped BigOperators

noncomputable section

lemma gaussianMeanP_eq_scaledPoly {n r : ℕ} (F : Slice n r → ℝ) (p : ℝ) (ψ : ℝ → ℝ) :
    gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) F x)) =
      Gaussian.gaussianMean n (fun z => ψ ((scaledHarmonicPoly (n := n) (r := r) F p).eval z)) := by
  rw [gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled]
  congr 1
  funext z
  simp [scaledHarmonicPoly_eval]

lemma abs_lipschitz_one : LipschitzWith 1 (fun x : ℝ => |x|) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

/-- If `0 < A ≤ W`, `0 < X ≤ Y`, `τ ≤ W⁻¹ X` and `W / X ≤ n`, then `τ ≤ A⁻¹ Y` and
`A / Y ≤ n`. -/
lemma regime_weaken {W A X Y τ n : ℝ} (hA : 0 < A) (hAW : A ≤ W) (hX : 0 < X) (hXY : X ≤ Y)
    (hτ : τ ≤ W⁻¹ * X) (hn : W / X ≤ n) : τ ≤ A⁻¹ * Y ∧ A / Y ≤ n := by
  have hW : 0 < W := lt_of_lt_of_le hA hAW
  have hY : 0 < Y := lt_of_lt_of_le hX hXY
  constructor
  · calc τ ≤ W⁻¹ * X := hτ
      _ ≤ A⁻¹ * Y := by
        apply mul_le_mul (inv_anti₀ hA hAW) hXY hX.le (inv_nonneg.2 hA.le)
  · calc A / Y ≤ A / X := div_le_div_of_nonneg_left hA.le hX hXY
      _ ≤ W / X := div_le_div_of_nonneg_right hAW hX.le
      _ ≤ n := hn

lemma eta_bound {k r m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℝ) (hn : 0 < n)
    (hr : (r : ℝ) = p * n) (hm : (m : ℝ) = (1 - p) * n)
    (hk_r : (k : ℝ) ^ 2 ≤ r) (hk_m : (k : ℝ) ^ 2 ≤ m) :
    (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / m) - 1 ≤ 2 * (k : ℝ) ^ 2 / (p * (1 - p) * n) := by
  have hq : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hrpos : (0 : ℝ) < r := by rw [hr]; positivity
  have hmpos : (0 : ℝ) < m := by rw [hm]; exact mul_pos (by linarith) hn
  have ha : (k : ℝ) ^ 2 / r ≤ 1 := (div_le_one hrpos).2 hk_r
  have hb : (k : ℝ) ^ 2 / m ≤ 1 := (div_le_one hmpos).2 hk_m
  have ha0 : 0 ≤ (k : ℝ) ^ 2 / r := by positivity
  have hb0 : 0 ≤ (k : ℝ) ^ 2 / m := by positivity
  have hsum : (k : ℝ) ^ 2 / r + (k : ℝ) ^ 2 / m = (k : ℝ) ^ 2 / (p * (1 - p) * n) := by
    have h1p : (1 - p) ≠ 0 := by linarith
    rw [hr, hm]
    field_simp
    ring
  have : (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / m) - 1 ≤
      2 * ((k : ℝ) ^ 2 / r + (k : ℝ) ^ 2 / m) := by nlinarith
  calc _ ≤ _ := this
    _ = _ := by rw [hsum]; ring

lemma eta_small_arith {c₁ V sq q n k2 : ℝ} (hc₁ : 0 < c₁) (hV : 0 < V) (hsq : 0 < sq)
    (hq : 0 < q) (hn : 0 < n) (_hk2 : 0 ≤ k2) (hA : 40 * k2 * sq / (c₁ * q) ≤ n * V) :
    2 * k2 / (q * n) ≤ c₁ * (V / sq) / 20 := by
  have h1 : 40 * k2 * sq ≤ n * V * (c₁ * q) := (div_le_iff₀ (by positivity)).1 hA
  have h2 : c₁ * (V / sq) / 20 = c₁ * V / (20 * sq) := by field_simp
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h1]

/-- The final arithmetic step of the proof of `bourgain_slice`: for `sq > 0` (there `sq = √k`),
`T = V/sq`, `δ = c₁ V / (40 (C_p + 1) sq)` and `η ≤ c₁ T / 20`,
`c₁ T / 5 - η - 2 C_p δ ≥ c₁ T / 10`. -/
lemma bourgain_final_arith {c₁ V sq Cp δ η T : ℝ} (hc₁ : 0 < c₁) (hV : 0 ≤ V) (hsq : 0 < sq)
    (hCp : 0 ≤ Cp) (hT : T = V / sq) (hδ : δ = c₁ / (40 * (Cp + 1) * sq) * V)
    (hη : η ≤ c₁ * T / 20) :
    c₁ * T / 5 - η - 2 * Cp * δ ≥ c₁ * T / 10 := by
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h2 : 2 * Cp * δ ≤ c₁ * T / 20 := by
    rw [hδ, hT]
    have hCp1 : 0 < Cp + 1 := by linarith
    have : 2 * Cp * (c₁ / (40 * (Cp + 1) * sq) * V) = (Cp / (Cp + 1)) * (c₁ * (V / sq) / 20) := by
      field_simp
      ring
    rw [this]
    have hfrac : Cp / (Cp + 1) ≤ 1 := by rw [div_le_one hCp1]; linarith
    have hnn : 0 ≤ c₁ * (V / sq) / 20 := by positivity
    calc (Cp / (Cp + 1)) * (c₁ * (V / sq) / 20) ≤ 1 * (c₁ * (V / sq) / 20) :=
          mul_le_mul_of_nonneg_right hfrac hnn
      _ = c₁ * (V / sq) / 20 := one_mul _
  linarith

set_option maxHeartbeats 2000000 in
/-- **Theorem 7.2 (Bourgain's theorem on the slice).** There are absolute constants `c, C > 0`
such that for `0 < p < 1` and `k ≥ 2` there is `W > 0` with the following property. If
`p = r/n`, `f` is a `±1` function on the slice with `Var[f] > 0`, every influence of the
low-degree part `f^{≤k}` is at most `τ`, `τ ≤ W⁻¹ Var[f]^C` and `n ≥ W / Var[f]^C`, then
`‖f^{>k}‖² ≥ c Var[f] / √k`. -/
theorem bourgain_slice :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 2 ≤ k →
      ∃ W : ℝ, 0 < W ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
        ∀ f : Slice n r → ℝ, IsPlusMinusOne f → 0 < sliceVar f →
        ∀ τ : ℝ, (∀ i : Fin n, sliceInfluence (lowPart k f) i ≤ τ) →
        τ ≤ W⁻¹ * sliceVar f ^ C → W / sliceVar f ^ C ≤ (n : ℝ) →
        c * (sliceVar f / Real.sqrt k) ≤ sliceNormSq (highPart k f) := by
  classical
  obtain ⟨c₀, hc₀, hGB⟩ := gaussian_bourgain
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min c₀ 1 := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁def]; exact lt_min hc₀ one_pos
  have hc₁1 : c₁ ≤ 1 := by rw [hc₁def]; exact min_le_right _ _
  have hc₁0 : c₁ ≤ c₀ := by rw [hc₁def]; exact min_le_left _ _
  refine ⟨min (1 / 72) (c₁ / 10), 240, lt_min (by norm_num) (by positivity), by norm_num, ?_⟩
  intro p hp_pos hp_lt_one k hk
  obtain ⟨Cp, hCp0, Hinv⟩ := thm_invariance p hp_pos hp_lt_one
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) hk)
  have hk0 : (0 : ℝ) < k := by linarith
  have hsq1 : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hk1
  have hsq0 : 0 < Real.sqrt k := by linarith
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = c₁ / (40 * (Cp + 1) * Real.sqrt k) := ⟨_, rfl⟩
  have hCp1 : 0 < Cp + 1 := by linarith
  have hδ₀pos : 0 < δ₀ := by rw [hδ₀def]; positivity
  have hδ₀le : δ₀ ≤ 1 := by
    rw [hδ₀def, div_le_one (by positivity)]
    nlinarith
  obtain ⟨Bc, hBcdef⟩ : ∃ Bc : ℝ, Bc = δ₀ ^ (120 : ℝ) := ⟨_, rfl⟩
  have hBc : 0 < Bc := by rw [hBcdef]; exact Real.rpow_pos_of_pos hδ₀pos _
  have hIp0 : 0 < IpPaper p := IpPaper_pos p
  have hXp0 : 0 < levyXp p := levyXp_pos p
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : ℝ, A₁ = IpPaper p ^ (k : ℝ) / Bc := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂def⟩ : ∃ A₂ : ℝ, A₂ = levyXp p ^ (k : ℝ) * (16 : ℝ) ^ (240 : ℝ) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃def⟩ : ∃ A₃ : ℝ,
      A₃ = 40 * (k : ℝ) ^ 2 * Real.sqrt k / (c₁ * (p * (1 - p))) := ⟨_, rfl⟩
  have hq : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hA₁ : 0 < A₁ := by rw [hA₁def]; exact div_pos (Real.rpow_pos_of_pos hIp0 _) hBc
  have hA₂ : 0 < A₂ := by
    rw [hA₂def]; exact mul_pos (Real.rpow_pos_of_pos hXp0 _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hA₃ : 0 < A₃ := by rw [hA₃def]; positivity
  refine ⟨max A₁ (max A₂ A₃), lt_max_of_lt_left hA₁, ?_⟩
  intro n r hrn hn_pos p_eq f hf hVpos τ hτinf hτ hn_large
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = sliceVar f := ⟨_, rfl⟩
  rw [← hVdef] at hVpos hτ hn_large ⊢
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso; rw [h] at p_eq; simp at p_eq; linarith
    · exact h
  have hrn' : r < n := by
    rcases lt_or_eq_of_le hrn with h | h
    · exact h
    · exfalso
      rw [h, div_self (ne_of_gt hn_posR)] at p_eq
      linarith
  have := nonempty_slice hr_pos hrn'
  have hr_eq : (r : ℝ) = p * n := by rw [p_eq]; field_simp
  have hm_eq : ((n - r : ℕ) : ℝ) = (1 - p) * n := by
    rw [Nat.cast_sub hrn, hr_eq]; ring
  have hV1 : V ≤ 1 := by
    have hf2 : ∀ S, f S ^ 2 = 1 := fun S => by rcases hf S with h | h <;> simp [h]
    have : avg (fun S => f S ^ 2) = 1 := by simp only [hf2]; exact avg_const 1
    rw [hVdef]; unfold sliceVar; rw [this]; nlinarith [sq_nonneg (avg f)]
  have hX0 : 0 < V ^ (240 : ℝ) := Real.rpow_pos_of_pos hVpos _
  have hX1 : V ^ (240 : ℝ) ≤ 1 := Real.rpow_le_one hVpos.le hV1 (by norm_num)
  have hXY : V ^ (240 : ℝ) ≤ V ^ (120 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hVpos hV1 (by norm_num)
  have hXV : V ^ (240 : ℝ) ≤ V := by
    have := Real.rpow_le_rpow_of_exponent_ge hVpos hV1 (show (1 : ℝ) ≤ 240 by norm_num)
    simpa using this
  have hWpos : 0 < max A₁ (max A₂ A₃) := lt_max_of_lt_left hA₁
  -- `n ≥ W` and `n ≥ A₃ / Var f`
  have hn_W : max A₁ (max A₂ A₃) ≤ (n : ℝ) := by
    have h := div_le_div_of_nonneg_left hWpos.le hX0 hX1
    rw [div_one] at h
    exact le_trans h hn_large
  have hn_A₃V : A₃ / V ≤ (n : ℝ) := by
    refine le_trans ?_ hn_large
    calc A₃ / V ≤ max A₁ (max A₂ A₃) / V :=
          div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hVpos.le
      _ ≤ max A₁ (max A₂ A₃) / V ^ (240 : ℝ) :=
          div_le_div_of_nonneg_left hWpos.le hX0 hXV
  -- k² ≤ r, k² ≤ n - r
  have hk2_A₃ : (k : ℝ) ^ 2 / (p * (1 - p)) ≤ A₃ := by
    rw [hA₃def, div_le_div_iff₀ hq (by positivity)]
    have h1 : c₁ ≤ 40 * Real.sqrt k := by linarith
    have h2 : 0 ≤ (k : ℝ) ^ 2 * (p * (1 - p)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith only [h3]
  have hk2_n : (k : ℝ) ^ 2 ≤ p * (1 - p) * n := by
    have hA₃W : A₃ ≤ max A₁ (max A₂ A₃) := le_trans (le_max_right _ _) (le_max_right _ _)
    have := (div_le_iff₀ hq).1 (le_trans hk2_A₃ (le_trans hA₃W hn_W))
    linarith only [this]
  have hk_r_R : (k : ℝ) ^ 2 ≤ r := by
    rw [hr_eq]
    have h1 : 0 < p * n := mul_pos hp_pos hn_posR
    have h2 : p * (1 - p) * n ≤ p * n := by nlinarith only [h1, hp_pos, hp_lt_one]
    linarith only [hk2_n, h2]
  have hk_m_R : (k : ℝ) ^ 2 ≤ ((n - r : ℕ) : ℝ) := by
    rw [hm_eq]
    have h1 : 0 < (1 - p) * n := mul_pos (sub_pos.2 hp_lt_one) hn_posR
    have h2 : p * (1 - p) * n ≤ (1 - p) * n := by nlinarith only [h1, hp_pos, hp_lt_one]
    linarith only [hk2_n, h2]
  have hk_r : k ^ 2 ≤ r := by exact_mod_cast hk_r_R
  have hk_nr : k ^ 2 ≤ n - r := by exact_mod_cast hk_m_R
  have hk_max : k ≤ maxDeg n r := by
    have hkk : k ≤ k ^ 2 := by
      have : 1 ≤ k := le_trans (by norm_num) hk
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * k := Nat.mul_le_mul_left k this
        _ = k ^ 2 := (sq k).symm
    exact le_min (le_trans hkk hk_r) (le_trans hkk hk_nr)
  -- the low-degree part
  obtain ⟨F, hFdef⟩ : ∃ F : Slice n r → ℝ, F = lowPart k f := ⟨_, rfl⟩
  have hFdeg : ∀ s : ℕ, k < s → degreeProj s F = 0 := by
    rw [hFdef]; exact lowPart_hasDegreeAtMost hr_pos hrn' hk_max f
  have hFvar : avg (fun S : Slice n r => F S ^ 2) - (avg F) ^ 2 ≤ 1 := by
    have := lowPart_sliceVar_le hr_pos hrn' hk_max f
    rw [← hFdef] at this
    unfold sliceVar at this
    unfold sliceVar at hVdef
    linarith
  have hFnorm : sliceNormSq F ≤ 1 := by
    have h1 := lowPart_sliceNormSq_le hr_pos hrn' hk_max f
    rw [← hFdef] at h1
    have hf2 : ∀ S, f S ^ 2 = 1 := fun S => by rcases hf S with h | h <;> simp [h]
    have : sliceNormSq f = 1 := by unfold sliceNormSq; simp only [hf2]; exact avg_const 1
    linarith
  have hFnorm0 : 0 ≤ sliceNormSq F := by
    unfold sliceNormSq; exact avg_nonneg (fun S => sq_nonneg _)
  have hd : k ≤ harmonicExtensionDegree F := by
    unfold harmonicExtensionDegree; exact hk_max
  have hτF : ∀ i : Fin n, sliceInfluence F i ≤ τ := by rw [hFdef]; exact hτinf
  have hc_le : min (1 / 72) (c₁ / 10) * (V / Real.sqrt k) ≤ V / 72 := by
    have h1 : V / Real.sqrt k ≤ V := by
      rw [div_le_iff₀ hsq0]; nlinarith
    calc min (1 / 72) (c₁ / 10) * (V / Real.sqrt k) ≤ (1 / 72) * V :=
          mul_le_mul (min_le_left _ _) h1 (by positivity) (by norm_num)
      _ = V / 72 := by ring
  have hhigh_eq : sliceNormSq (highPart k f) = sliceNormSq (fun S => f S - F S) := by
    rw [hFdef]; rfl
  -- Lévy distance
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = V / 16 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hε16 : ε ≤ 1 / 16 := by rw [hεdef]; linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hε240 : ε ^ (240 : ℝ) = V ^ (240 : ℝ) / (16 : ℝ) ^ (240 : ℝ) := by
    rw [hεdef]; exact Real.div_rpow hVpos.le (by norm_num) _
  have hlev := regime_weaken (A := A₂) (X := V ^ (240 : ℝ)) (Y := V ^ (240 : ℝ)) hA₂
    (le_trans (le_max_left _ _) (le_max_right _ _)) hX0 le_rfl hτ hn_large
  have hlevτ : τ ≤ (levyXp p) ^ (-(k : ℝ)) * ε ^ (240 : ℝ) := by
    refine le_trans hlev.1 (le_of_eq ?_)
    rw [hε240, Real.rpow_neg hXp0.le, hA₂def, mul_inv]
    ring
  have hlevn : (levyXp p) ^ (k : ℝ) / ε ^ (240 : ℝ) ≤ (n : ℝ) := by
    refine le_trans (le_of_eq ?_) hlev.2
    rw [hε240, hA₂def]
    field_simp
  have hLev := cor_levy_distance_explicit (n := n) (r := r) hrn hn_pos F k hd hFdeg p p_eq hp_pos
    hp_lt_one τ hFvar hτF ε hε0 hε2 hlevτ hlevn
  -- invariance for |·|
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = δ₀ * V := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef]; nlinarith
  have hδ120 : δ ^ (120 : ℝ) = Bc * V ^ (120 : ℝ) := by
    rw [hδdef, Real.mul_rpow hδ₀pos.le hVpos.le, hBcdef]
  have hinv := regime_weaken (A := A₁) (X := V ^ (240 : ℝ)) (Y := V ^ (120 : ℝ)) hA₁
    (le_max_left _ _) hX0 hXY hτ hn_large
  have hinvτ : τ ≤ (IpPaper p) ^ (-(k : ℝ)) * δ ^ (120 : ℝ) := by
    refine le_trans hinv.1 (le_of_eq ?_)
    rw [hδ120, Real.rpow_neg hIp0.le, hA₁def, inv_div]
    ring
  have hinvn : (IpPaper p) ^ (k : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) := by
    refine le_trans (le_of_eq ?_) hinv.2
    rw [hδ120, hA₁def]
    field_simp
  have habs := Hinv hrn hn_pos F k hd hFdeg p_eq (fun x : ℝ => |x|) 1 zero_le_one
    abs_lipschitz_one hFvar τ hτF δ hδpos hδ1 hinvτ hinvn Endpoint.gaussian
  -- Gaussian objects
  obtain ⟨Q, hQdef⟩ : ∃ Q : MultilinearPoly n, Q = scaledHarmonicPoly (n := n) (r := r) F p :=
    ⟨_, rfl⟩
  have hQdeg : Q.hasDegreeAtMost k := by
    rw [hQdef]; exact scaledHarmonicPoly_hasDegreeAtMost F k hd hFdeg p
  have hEM : ∀ ψ : ℝ → ℝ, endpointMean (n := n) (r := r) Endpoint.gaussian p F ψ =
      Gaussian.gaussianMean n (fun z => ψ (Q.eval z)) := by
    intro ψ
    rw [hQdef]
    exact gaussianMeanP_eq_scaledPoly F p ψ
  -- mass dichotomies
  have hpos := pos_mass_or_tail f F hf (1 / 3 + ε) (by linarith)
  have hneg := neg_mass_or_tail f F hf (-(1 / 3) - ε) (by linarith)
  by_cases htail : V / 72 ≤ sliceNormSq (fun S => f S - F S)
  · rw [hhigh_eq]; exact le_trans hc_le htail
  have hpos' : V / 8 ≤ avg (fun S => 1 - cdfIndicator (1 / 3 + ε) (F S)) := by
    rw [← hVdef] at hpos; rcases hpos with h | h
    · exact h
    · exact absurd h htail
  have hneg' : V / 8 ≤ avg (fun S => cdfIndicator (-(1 / 3) - ε) (F S)) := by
    rw [← hVdef] at hneg; rcases hneg with h | h
    · exact h
    · exact absurd h htail
  -- sign bounds on u
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = Gaussian.gaussianMean n (fun z => sg (Q.eval z)) := ⟨_, rfl⟩
  have hm₁ := (hLev Endpoint.gaussian (1 / 3)).2
  have hm₂ := (hLev Endpoint.gaussian (-(1 / 3))).1
  rw [hEM] at hm₁ hm₂
  have havg1 : avg (fun S => 1 - cdfIndicator (1 / 3 + ε) (F S)) =
      1 - avg (fun S => cdfIndicator (1 / 3 + ε) (F S)) := by
    rw [avg_sub, avg_const]
  have hu_up := gaussian_sg_upper Q
  have hu_lo := gaussian_sg_lower Q
  rw [← hudef] at hu_up hu_lo
  have hu1 : u ≤ 1 - V / 8 := by
    have : V / 8 - ε ≤ Gaussian.gaussianMean n (fun z => cdfIndicator (-(1 / 3)) (Q.eval z)) := by
      have h := hm₂; linarith
    rw [hεdef] at this
    linarith
  have hu2 : -1 + V / 8 ≤ u := by
    rw [havg1] at hpos'
    have : Gaussian.gaussianMean n (fun z => cdfIndicator (1 / 3) (Q.eval z)) ≤ 1 - V / 16 := by
      have h := hm₁; rw [hεdef] at h; linarith
    linarith
  have hvar := var_lower_of_sign_bounds hVpos.le hV1 hu1 hu2
  -- Gaussian Bourgain
  have hgm : Measurable (fun z : Fin n → ℝ => sg (Q.eval z)) :=
    measurable_sg.comp (MultilinearPoly.measurable_eval Q)
  have hg1 : ∀ z : Fin n → ℝ, sg (Q.eval z) = 1 ∨ sg (Q.eval z) = -1 := fun z => sg_eq_one_or _
  have htl := gaussian_tail_lower Q hQdeg (fun z => sg (Q.eval z)) hgm hg1
  have hgb := hGB n k (le_trans (by norm_num) hk) (fun z => sg (Q.eval z)) hgm hg1
  have hg0 : hermiteCoeff (fun z : Fin n → ℝ => sg (Q.eval z)) 0 = u := by
    rw [hermiteCoeff_zero, hudef]
  rw [hg0] at hgb
  have hgauss : c₁ * (V / 5 / Real.sqrt k) ≤
      Gaussian.gaussianMean n (fun z => (Q.eval z - sg (Q.eval z)) ^ 2) := by
    refine le_trans ?_ (le_trans hgb htl)
    have h1 : V / 5 / Real.sqrt k ≤ (1 - u ^ 2) / Real.sqrt k :=
      div_le_div_of_nonneg_right hvar hsq0.le
    have h2 : 0 ≤ V / 5 / Real.sqrt k := by positivity
    calc c₁ * (V / 5 / Real.sqrt k) ≤ c₀ * (V / 5 / Real.sqrt k) :=
          mul_le_mul_of_nonneg_right hc₁0 h2
      _ ≤ c₀ * ((1 - u ^ 2) / Real.sqrt k) := mul_le_mul_of_nonneg_left h1 hc₀.le
  rw [gaussianMean_sub_sg_sq Q] at hgauss
  -- L² comparison
  have hEQ2 : Gaussian.gaussianMean n (fun z => Q.eval z ^ 2) ≤
      (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / ((n : ℝ) - r)) * sliceNormSq F := by
    have h := gaussian_sq_lowPart_le hr_pos hrn' hk_max hk_r hk_nr p p_eq hp_pos hp_lt_one f
    rw [← hFdef] at h
    have := gaussianMeanP_eq_scaledPoly F p (fun y => y ^ 2)
    have hEQ : Gaussian.gaussianMean n (fun z => Q.eval z ^ 2) =
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) F x) ^ 2) := by
      rw [this, hQdef]
    rw [hEQ]; exact h
  have hnr_cast : (n : ℝ) - r = ((n - r : ℕ) : ℝ) := by rw [Nat.cast_sub hrn]
  have hη := eta_bound (k := k) (r := r) (m := n - r) hp_pos hp_lt_one (n : ℝ) hn_posR hr_eq hm_eq
    hk_r_R hk_m_R
  rw [← hnr_cast] at hη
  have hB1 : 0 ≤ (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / ((n : ℝ) - r)) - 1 := by
    have h1 : 1 ≤ 1 + (k : ℝ) ^ 2 / r := by
      have : 0 ≤ (k : ℝ) ^ 2 / r := by positivity
      linarith
    have h2 : 1 ≤ 1 + (k : ℝ) ^ 2 / ((n : ℝ) - r) := by
      have : 0 ≤ (k : ℝ) ^ 2 / ((n : ℝ) - r) := by rw [hnr_cast]; positivity
      linarith
    nlinarith
  -- η small
  have hη_small : 2 * (k : ℝ) ^ 2 / (p * (1 - p) * n) ≤ c₁ * (V / Real.sqrt k) / 20 := by
    have hA : A₃ ≤ (n : ℝ) * V := by
      have := (div_le_iff₀ hVpos).1 hn_A₃V
      linarith only [this]
    rw [hA₃def] at hA
    exact eta_small_arith hc₁ hVpos hsq0 hq hn_posR (by positivity) hA
  -- slice side
  have hpt : ∀ S, (F S - sg (F S)) ^ 2 ≤ (f S - F S) ^ 2 := fun S =>
    sub_sg_sq_le_of_pm_one (hf S)
  have hslice : avg (fun S : Slice n r => (F S - sg (F S)) ^ 2) ≤ sliceNormSq (fun S => f S - F S) :=
    avg_le_avg hpt
  have hexp : avg (fun S : Slice n r => (F S - sg (F S)) ^ 2) =
      sliceNormSq F + 1 - 2 * avg (fun S => |F S|) := by
    have : (fun S : Slice n r => (F S - sg (F S)) ^ 2) =
        fun S => (F S ^ 2 + 1) + (-2) * |F S| := by
      funext S; rw [sub_sg_sq]; ring
    rw [this, avg_add, avg_add, avg_const, avg_mul_left]
    unfold sliceNormSq; ring
  have habs' : |Gaussian.gaussianMean n (fun z => |Q.eval z|) - avg (fun S => |F S|)| ≤ Cp * 1 * δ := by
    have := habs
    rw [hEM] at this
    simpa using this
  have habs'' : -(Cp * 1 * δ) ≤ Gaussian.gaussianMean n (fun z => |Q.eval z|) - avg (fun S => |F S|) :=
    (abs_le.1 habs').1
  have hfin : c₁ * (V / Real.sqrt k) / 5 - (2 * (k : ℝ) ^ 2 / (p * (1 - p) * n)) - 2 * Cp * δ ≥
      c₁ * (V / Real.sqrt k) / 10 :=
    bourgain_final_arith (V := V) hc₁ hVpos.le hsq0 hCp0 rfl (by rw [hδdef, hδ₀def]) hη_small
  have hcomb : c₁ * (V / Real.sqrt k) / 10 ≤ sliceNormSq (fun S => f S - F S) := by
    obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ, Bf = (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / ((n : ℝ) - r)) :=
      ⟨_, rfl⟩
    rw [← hBf] at hEQ2 hB1 hη
    have hmul : (Bf - 1) * sliceNormSq F ≤ Bf - 1 := mul_le_of_le_one_right hB1 hFnorm
    have hs : Gaussian.gaussianMean n (fun z => Q.eval z ^ 2) - (Bf - 1) ≤ sliceNormSq F := by
      have : Bf * sliceNormSq F = sliceNormSq F + (Bf - 1) * sliceNormSq F := by ring
      linarith only [hEQ2, hmul, this]
    have hst : c₁ * (V / 5 / Real.sqrt k) = c₁ * (V / Real.sqrt k) / 5 := by ring
    rw [hst] at hgauss
    linarith only [hgauss, hs, hslice, hexp, habs'', hη, hfin]
  rw [hhigh_eq]
  refine le_trans ?_ hcomb
  calc min (1 / 72) (c₁ / 10) * (V / Real.sqrt k) ≤ c₁ / 10 * (V / Real.sqrt k) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = c₁ * (V / Real.sqrt k) / 10 := by ring

end

end Applications

end

end Invariance.FKMW
