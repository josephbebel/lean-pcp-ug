import Invariance.FKMW.Applications.Majority.Core

/-!
# Majority is Stablest on the slice: choice of parameters

`stab_le_of_eps` is the form reached at the end of the proof of Theorem 6.3 of Filmus, Kindler,
Mossel and Wimmer, *Invariance principle on the slice*: with constants `Z, K` depending only on
`p, ρ`, for every `0 < ε ≤ 1/2`, if `τ ≤ ε^{Z/ε}` and `1/n ≤ ε^{Z/ε}` (written
`exp(-Z log(1/ε)/ε)`), then `stab^s_ρ[f] ≤ Γ_ρ(E f) + K ε`.  The truncation degree is
`D = ⌈2 log(1/ε)/(ε min(log(1/√ρ), 1))⌉`.  It is derived from `stab_le_of_eps_trunc`, which only
asks the influence bound of the low-degree dampings of `f`; that form is also used for the
cube-influence version of the theorem.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority

attribute [local irreducible] IpPaper
set_option maxRecDepth 4096
open Slice Gaussian Probability

open Slice.Fourier
open Invariance.FKMW

noncomputable section

/-- `log(1/ε)/ε ≥ 1` for `0 < ε ≤ 1/2`. -/
lemma one_le_logInv_div (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ Real.log (1 / ε) / ε ∧ Real.log 2 ≤ Real.log (1 / ε) := by
  have hl : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨?_, hl⟩
  rw [le_div_iff₀ hε0]
  linarith

/-- `u³ ≤ 6 e^u` for `u ≥ 0`. -/
lemma cube_le_six_exp (u : ℝ) (hu : 0 ≤ u) : u ^ 3 ≤ 6 * Real.exp u := by
  have := Real.pow_div_factorial_le_exp u hu 3
  norm_num [Nat.factorial] at this
  linarith

lemma kappa_D_sq_le (κ M u ε Dr nr : ℝ) (hκ0 : 0 < κ) (hu1 : 1 ≤ u) (h2uε : 1 ≤ 2 * (u * ε))
    (hε0 : 0 < ε) (hD0 : 0 ≤ Dr) (hDle : Dr ≤ M * u)
    (hn : Real.exp ((12 * κ * M ^ 2 + 1) * u) ≤ nr) : κ * Dr ^ 2 ≤ ε * nr := by
  have hu0 : 0 ≤ u := by linarith
  have hcube := cube_le_six_exp u hu0
  obtain ⟨c, hc⟩ : ∃ c, c = κ * M ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hexpB : 12 * c * Real.exp u ≤ Real.exp ((12 * κ * M ^ 2 + 1) * u) := by
    have h1 : 12 * c + u ≤ (12 * κ * M ^ 2 + 1) * u := by
      have := mul_nonneg (by positivity : (0:ℝ) ≤ 12 * κ * M ^ 2) (by linarith : (0:ℝ) ≤ u - 1)
      rw [hc]; nlinarith
    calc 12 * c * Real.exp u ≤ (12 * c + 1) * Real.exp u :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le
      _ ≤ Real.exp (12 * c) * Real.exp u :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (12 * c)]) (Real.exp_pos u).le
      _ = Real.exp (12 * c + u) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  have hD2 : κ * Dr ^ 2 ≤ c * u ^ 2 := by
    rw [hc, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDle 2) hκ0.le
  have hkey : c * u ^ 2 ≤ ε * (12 * c * Real.exp u) := by
    have h0 : 0 ≤ c * u ^ 2 := mul_nonneg hc0 (sq_nonneg u)
    have h1 : c * u ^ 2 ≤ c * u ^ 2 * (2 * (u * ε)) := by nlinarith
    have h2 : c * u ^ 2 * (2 * (u * ε)) = 2 * c * ε * u ^ 3 := by ring
    have h3 : 2 * c * ε * u ^ 3 ≤ 2 * c * ε * (6 * Real.exp u) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    nlinarith
  calc κ * Dr ^ 2 ≤ c * u ^ 2 := hD2
    _ ≤ ε * (12 * c * Real.exp u) := hkey
    _ ≤ ε * Real.exp ((12 * κ * M ^ 2 + 1) * u) := mul_le_mul_of_nonneg_left hexpB hε0.le
    _ ≤ ε * nr := mul_le_mul_of_nonneg_left hn hε0.le

/-- **Majority is Stablest in the paper's final parametrized form, truncation form.**  As
`stab_le_of_eps`, but the influence bound is only asked of the dampings `∑_{s ≤ d} c_s f^{=s}`
(`|c_s| ≤ 1`) of degree `d ≤ M log(1/ε)/ε`, `M` depending only on `ρ`. -/
theorem stab_le_of_eps_trunc (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ Z K M : ℝ, 0 ≤ Z ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ d : ℕ, (d : ℝ) ≤ M * (Real.log (1 / ε) / ε) →
        ∀ c : ℕ → ℝ, (∀ s, |c s| ≤ 1) → (∀ s, d < s → c s = 0) →
        ∀ i, sliceInfluence (dampOp c f) i ≤ τ) →
      τ ≤ Real.exp (-(Z * (Real.log (1 / ε) / ε))) →
      Real.exp (Z * (Real.log (1 / ε) / ε)) ≤ n →
      sliceNoiseStability (n := n) (m := r) ρ f ≤ borelGamma ρ (avg f) + K * ε := by
  obtain ⟨K, hK, hcore⟩ := stab_le_of_params_trunc p hp0 hp1 ρ hρ0 hρ1
  set x : ℝ := Real.sqrt ρ with hx
  have hx0 : 0 < x := Real.sqrt_pos.mpr hρ0
  have hx1 : x < 1 := by rw [hx, Real.sqrt_lt' one_pos]; simpa using hρ1
  set κ : ℝ := -Real.log x with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith [Real.log_neg hx0 hx1]
  set κ' : ℝ := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ0 one_pos
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  set M : ℝ := 2 / κ' + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; have : 0 ≤ 2 / κ' := by positivity
                         linarith
  set I : ℝ := IpPaper p with hI
  have hI1 : 1 ≤ I := one_le_IpPaper p
  have hlogI : 0 ≤ Real.log I := Real.log_nonneg hI1
  refine ⟨M * Real.log I + 120 + 12 * κ * M ^ 2 + 1, K, M, by positivity, hK, by positivity, ?_⟩
  intro ε hε0 hε12 n r hrn hn hp f hf τ hτ hτZ hnZ
  set u : ℝ := Real.log (1 / ε) / ε with hu
  obtain ⟨hu1, hl2⟩ := one_le_logInv_div ε hε0 hε12
  have hlogε : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.log_pos one_lt_two) hl2
  have hlog_le_u : Real.log (1 / ε) ≤ u := by
    rw [hu, le_div_iff₀ hε0]; nlinarith
  set D : ℕ := ⌈2 * u / κ'⌉₊ with hD
  have hDge : 2 * u / κ' ≤ D := Nat.le_ceil _
  have hDle : (D : ℝ) ≤ M * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * u / κ' by positivity)
    rw [← hD] at this
    have : (D : ℝ) ≤ 2 * u / κ' + 1 := this.le
    calc (D : ℝ) ≤ 2 * u / κ' + 1 := this
      _ ≤ 2 * u / κ' + u := by linarith
      _ = M * u := by rw [hM]; ring
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  -- (i) `x^t ≤ ε` for `t ≥ D/2`
  have hxD : ∀ t : ℝ, (D : ℝ) / 2 ≤ t → x ^ t ≤ ε := by
    intro t ht
    rw [Real.rpow_def_of_pos hx0]
    have h1 : u ≤ κ * t := by
      have : κ' * (2 * u / κ') ≤ κ' * D := mul_le_mul_of_nonneg_left hDge hκ'0.le
      rw [mul_div_cancel₀ _ hκ'0.ne'] at this
      have ht0 : 0 ≤ t := le_trans (by positivity) ht
      nlinarith
    have : Real.log x * t ≤ Real.log ε := by
      have hle : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv]; ring
      rw [hle]; rw [hκ] at h1; linarith
    calc Real.exp (Real.log x * t) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε0
  -- (ii) `(1-ε)^t ≤ ε` for `t ≥ D/2`
  have hyD : ∀ t : ℝ, (D : ℝ) / 2 ≤ t → (1 - ε) ^ t ≤ ε := by
    intro t ht
    have hy0 : 0 < 1 - ε := by linarith
    rw [Real.rpow_def_of_pos hy0]
    have hlog1 : Real.log (1 - ε) ≤ -ε := by
      have := Real.log_le_sub_one_of_pos hy0; linarith
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    have h1 : Real.log (1 / ε) ≤ ε * t := by
      have : ε * (2 * u / κ') ≤ ε * D := mul_le_mul_of_nonneg_left hDge hε0.le
      have hεu : ε * u = Real.log (1 / ε) := by rw [hu]; field_simp
      have h2 : ε * (2 * u / κ') = 2 * Real.log (1 / ε) / κ' := by rw [← hεu]; ring
      have h3 : 2 * Real.log (1 / ε) ≤ 2 * Real.log (1 / ε) / κ' := by
        rw [le_div_iff₀ hκ'0]; nlinarith
      nlinarith
    have : Real.log (1 - ε) * t ≤ Real.log ε := by
      have hle : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv]; ring
      rw [hle]; nlinarith
    calc Real.exp (Real.log (1 - ε) * t) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 ≤ u := by linarith
  have hA0 : 0 ≤ M * Real.log I + 120 := by positivity
  have hB0 : 0 ≤ 12 * κ * M ^ 2 + 1 := by positivity
  have hexpZ : Real.exp ((M * Real.log I + 120) * u) ≤ n ∧
      Real.exp ((12 * κ * M ^ 2 + 1) * u) ≤ n := by
    constructor
    · refine le_trans (Real.exp_le_exp.mpr ?_) hnZ
      have h := mul_nonneg hB0 hu0
      have e : (M * Real.log I + 120 + 12 * κ * M ^ 2 + 1) * u =
          (M * Real.log I + 120) * u + (12 * κ * M ^ 2 + 1) * u := by ring
      linarith
    · refine le_trans (Real.exp_le_exp.mpr ?_) hnZ
      have h := mul_nonneg hA0 hu0
      have e : (M * Real.log I + 120 + 12 * κ * M ^ 2 + 1) * u =
          (M * Real.log I + 120) * u + (12 * κ * M ^ 2 + 1) * u := by ring
      linarith
  -- (iii) `κ D²/n ≤ ε`
  have hnD : κ * (D : ℝ) ^ 2 / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have huε : u * ε = Real.log (1 / ε) := by rw [hu]; field_simp
    have hl2' : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h2uε : 1 ≤ 2 * (u * ε) := by rw [huε]; linarith
    exact kappa_D_sq_le κ M u ε D n hκ0 hu1 h2uε hε0 hD0 hDle hexpZ.2
  -- (iv) the invariance regime
  have hIpD : I ^ (D : ℝ) / ε ^ (120 : ℝ) ≤ Real.exp ((M * Real.log I + 120) * u) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < I), Real.rpow_def_of_pos hε0,
      ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hle : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv]; ring
    rw [hle]
    have := mul_le_mul_of_nonneg_left hDle hlogI
    have e2 : Real.log I * (M * u) = (M * Real.log I) * u := by ring
    linarith
  have hτD : τ ≤ I ^ (-(D : ℝ)) * ε ^ (120 : ℝ) := by
    refine hτZ.trans ?_
    have hpos : 0 < I ^ (D : ℝ) / ε ^ (120 : ℝ) := by positivity
    have e : I ^ (-(D : ℝ)) * ε ^ (120 : ℝ) = (I ^ (D : ℝ) / ε ^ (120 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by linarith), inv_div]; ring
    rw [e]
    calc Real.exp (-((M * Real.log I + 120 + 12 * κ * M ^ 2 + 1) * u))
        ≤ Real.exp (-((M * Real.log I + 120) * u)) := by
          apply Real.exp_le_exp.mpr
          have h := mul_nonneg hB0 hu0
          have e : (M * Real.log I + 120 + 12 * κ * M ^ 2 + 1) * u =
              (M * Real.log I + 120) * u + (12 * κ * M ^ 2 + 1) * u := by ring
          linarith
      _ = (Real.exp ((M * Real.log I + 120) * u))⁻¹ := Real.exp_neg _
      _ ≤ (I ^ (D : ℝ) / ε ^ (120 : ℝ))⁻¹ := inv_anti₀ hpos hIpD
  exact hcore ε hε0 (by linarith) D hxD hyD hrn hn hp hnD
    ((hIpD.trans hexpZ.1)) f hf τ (hτ D hDle) hτD

/-- **Majority is Stablest in the paper's final parametrized form.**  For `0 < p, ρ < 1` there
are `Z, K ≥ 0` such that for `0 < ε ≤ 1/2`, every `f : ([n] choose pn) → [0,1]` with
`Inf^s_i[f] ≤ τ ≤ ε^{Z/ε}` for all `i` and `n ≥ ε^{-Z/ε}` satisfies
`stab^s_ρ[f] ≤ Γ_ρ(E f) + Kε`. -/
theorem stab_le_of_eps (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ Z K : ℝ, 0 ≤ Z ∧ 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, sliceInfluence f i ≤ τ) →
      τ ≤ Real.exp (-(Z * (Real.log (1 / ε) / ε))) →
      Real.exp (Z * (Real.log (1 / ε) / ε)) ≤ n →
      sliceNoiseStability (n := n) (m := r) ρ f ≤ borelGamma ρ (avg f) + K * ε := by
  obtain ⟨Z, K, M, hZ, hK, -, h⟩ := stab_le_of_eps_trunc p hp0 hp1 ρ hρ0 hρ1
  refine ⟨Z, K, hZ, hK, fun ε hε0 hε12 n r hrn hn hp f hf τ hτ hτZ hnZ => ?_⟩
  obtain ⟨hr, hrn'⟩ := r_pos_lt_of_p hrn hn p hp0 hp1 hp
  exact h ε hε0 hε12 hrn hn hp f hf τ
    (fun _ _ c hc _ i => (sliceInfluence_dampOp_le hr hrn' c hc f i).trans (hτ i)) hτZ hnZ

end

end Majority

end Applications

end

end Invariance.FKMW
