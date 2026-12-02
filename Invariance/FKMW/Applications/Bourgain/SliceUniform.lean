import Invariance.FKMW.Applications.Bourgain.UniformConst

/-!
# Bourgain's theorem on the slice, uniform in the density `p`

`bourgain_slice_uniform` is Theorem 7.2 of Filmus–Kindler–Mossel–Wimmer (`bourgain_slice`) with
the constant `W` depending only on a lower bound `p₀ ≤ min(p, 1-p)`. The paper's proof of the
Kindler–Safra theorem applies Bourgain's theorem on the restricted slices
`Slice (n-|J|) (r-|x|)`, whose density `p_x = (r-|x|)/(n-|J|)` differs slightly from `p`; the
paper writes `p_x = p ± O(|J|/n) = Θ(p)`, which needs a `W` uniform for `p ∈ [p₀, 1-p₀]`. (The
formalized `kindler_safra` uses `bourgain_weak_uniform`, which does not rely on Bourgain's
theorem, instead.)

The proof is that of `bourgain_slice`, with the `p`-dependent constants `IpPaper p`,
`CpPaperCubeGauss p + CpPaperGaussian p` and `levyXp p` replaced by a common upper bound `M`
(`uniform_constants`) and `p(1-p)` by `p₀(1-p₀)`.
-/

open Invariance.FKMW Invariance.FKMW Finset Probability.Finset MeasureTheory

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability Boolean Gaussian

open scoped BigOperators

noncomputable section

attribute [local irreducible] IpPaper levyXp

lemma inv_rpow_mono {a M : ℝ} (ha : 0 < a) (hM : a ≤ M) (k : ℕ) :
    (M ^ (k : ℝ))⁻¹ ≤ a ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hM (Nat.cast_nonneg k))

/-- The invariance principle `thm_invariance` with its constant made explicit: for `f` of degree
at most `d` (with `d ≤ harmonicExtensionDegree f`) and variance at most `1`, influences at most
`τ ≤ I_p^{-d} δ^{120}` and `n ≥ I_p^d / δ^{120}`, the mean of `ψ ∘ f` under either endpoint
distribution (product Bernoulli or Gaussian) differs from its slice mean by at most
`(CpPaperCubeGauss p + CpPaperGaussian p) · C · δ`, for `C`-Lipschitz `ψ`. -/
theorem inv_explicit {n r : ℕ} (hrn : r ≤ n) (hn_pos : 0 < n) (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f) (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    {p : ℝ} (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hψ_lip : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1) (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) (ep : Endpoint) :
    |endpointMean (n := n) (r := r) ep p f ψ - avg (fun S : Slice n r => ψ (f S))| ≤
      (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
  classical
  have havg :
      sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
        avg (fun S : Slice n r => ψ (f S)) := by
    simpa using
      (avg_psi_eq_sliceAvgBool_harmonicExtensionBool (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (ψ := ψ)).symm
  have hbound :=
    thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f) (d := d) (hd := hd)
      (hdeg := hdeg) (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip) (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence) (δ := δ) (hδ_pos := hδ_pos)
      (hδ_le_one := hδ_le_one) (hτ_paper := hτ_paper) (hn_paper := hn_paper)
  simpa [havg] using (hbound ep)

set_option maxHeartbeats 4000000 in
/-- Bourgain's theorem on the slice with `W` depending only on `k` and a lower bound
`p₀ ≤ 1/2` with `p₀ ≤ r/n ≤ 1 - p₀`: under the hypotheses of `bourgain_slice`,
`‖f^{>k}‖² ≥ c Var[f] / √k` with absolute `c, C`. -/
theorem bourgain_slice_uniform :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (p₀ : ℝ), 0 < p₀ → p₀ ≤ 1 / 2 → ∀ k : ℕ, 2 ≤ k →
      ∃ W : ℝ, 0 < W ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n →
        p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 - p₀ →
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
  intro p₀ hp₀ hp₀2 k hk
  obtain ⟨M, hM1, hM⟩ := uniform_constants hp₀ hp₀2
  have hM0 : 0 < M := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) hk)
  have hk0 : (0 : ℝ) < k := by linarith
  have hsq1 : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hk1
  have hsq0 : 0 < Real.sqrt k := by linarith
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = c₁ / (40 * (M + 1) * Real.sqrt k) := ⟨_, rfl⟩
  have hCp1 : 0 < M + 1 := by linarith
  have hδ₀pos : 0 < δ₀ := by rw [hδ₀def]; positivity
  have hδ₀le : δ₀ ≤ 1 := by
    rw [hδ₀def, div_le_one (by positivity)]
    nlinarith
  obtain ⟨Bc, hBcdef⟩ : ∃ Bc : ℝ, Bc = δ₀ ^ (120 : ℝ) := ⟨_, rfl⟩
  have hBc : 0 < Bc := by rw [hBcdef]; exact Real.rpow_pos_of_pos hδ₀pos _
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : ℝ, A₁ = M ^ (k : ℝ) / Bc := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂def⟩ : ∃ A₂ : ℝ, A₂ = M ^ (k : ℝ) * (16 : ℝ) ^ (240 : ℝ) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃def⟩ : ∃ A₃ : ℝ,
      A₃ = 40 * (k : ℝ) ^ 2 * Real.sqrt k / (c₁ * (p₀ * (1 - p₀))) := ⟨_, rfl⟩
  have hq₀ : 0 < p₀ * (1 - p₀) := mul_pos hp₀ (by linarith)
  have hA₁ : 0 < A₁ := by rw [hA₁def]; exact div_pos (Real.rpow_pos_of_pos hM0 _) hBc
  have hA₂ : 0 < A₂ := by
    rw [hA₂def]; exact mul_pos (Real.rpow_pos_of_pos hM0 _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hA₃ : 0 < A₃ := by rw [hA₃def]; positivity
  refine ⟨max A₁ (max A₂ A₃), lt_max_of_lt_left hA₁, ?_⟩
  intro n r hrn hn_pos hp₀r hrp₀ f hf hVpos τ hτinf hτ hn_large
  obtain ⟨p, p_eq⟩ : ∃ p : ℝ, p = (r : ℝ) / n := ⟨_, rfl⟩
  have hp_mem : p ∈ Set.Icc p₀ (1 - p₀) := by rw [p_eq]; exact ⟨hp₀r, hrp₀⟩
  have hp_pos : 0 < p := by linarith [hp_mem.1]
  have hp_lt_one : p < 1 := by linarith [hp_mem.2]
  have hq : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hqq : p₀ * (1 - p₀) ≤ p * (1 - p) := by
    nlinarith only [hp_mem.1, hp_mem.2, mul_nonneg (sub_nonneg.2 hp_mem.1) (by linarith [hp_mem.2] : (0:ℝ) ≤ 1 - p - p₀)]
  obtain ⟨hIpM, hCpM, hXpM⟩ := hM p hp_mem
  have hIp0 : 0 < IpPaper p := IpPaper_pos p
  have hXp0 : 0 < levyXp p := levyXp_pos p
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
  have hk2_A₃ : (k : ℝ) ^ 2 / (p₀ * (1 - p₀)) ≤ A₃ := by
    rw [hA₃def, div_le_div_iff₀ hq₀ (by positivity)]
    have h1 : c₁ ≤ 40 * Real.sqrt k := by linarith
    have h2 : 0 ≤ (k : ℝ) ^ 2 * (p₀ * (1 - p₀)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith only [h3]
  have hk2_n : (k : ℝ) ^ 2 ≤ p * (1 - p) * n := by
    have hA₃W : A₃ ≤ max A₁ (max A₂ A₃) := le_trans (le_max_right _ _) (le_max_right _ _)
    have := (div_le_iff₀ hq₀).1 (le_trans hk2_A₃ (le_trans hA₃W hn_W))
    have h2 : p₀ * (1 - p₀) * n ≤ p * (1 - p) * n := mul_le_mul_of_nonneg_right hqq hn_posR.le
    linarith only [this, h2]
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
    refine le_trans hlev.1 ?_
    rw [hε240, hA₂def, mul_inv]
    have := inv_rpow_mono hXp0 hXpM k
    have hx : 0 ≤ ((16 : ℝ) ^ (240 : ℝ))⁻¹ * V ^ (240 : ℝ) := by positivity
    calc (M ^ (k : ℝ))⁻¹ * ((16 : ℝ) ^ (240 : ℝ))⁻¹ * V ^ (240 : ℝ)
        = (M ^ (k : ℝ))⁻¹ * (((16 : ℝ) ^ (240 : ℝ))⁻¹ * V ^ (240 : ℝ)) := by ring
      _ ≤ (levyXp p) ^ (-(k : ℝ)) * (((16 : ℝ) ^ (240 : ℝ))⁻¹ * V ^ (240 : ℝ)) :=
          mul_le_mul_of_nonneg_right this hx
      _ = (levyXp p) ^ (-(k : ℝ)) * (V ^ (240 : ℝ) / (16 : ℝ) ^ (240 : ℝ)) := by ring
  have hlevn : (levyXp p) ^ (k : ℝ) / ε ^ (240 : ℝ) ≤ (n : ℝ) := by
    have hε240p : 0 < ε ^ (240 : ℝ) := Real.rpow_pos_of_pos hε0 _
    calc (levyXp p) ^ (k : ℝ) / ε ^ (240 : ℝ) ≤ M ^ (k : ℝ) / ε ^ (240 : ℝ) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hXp0.le hXpM hk0.le) hε240p.le
      _ = A₂ / V ^ (240 : ℝ) := by rw [hε240, hA₂def]; field_simp
      _ ≤ n := hlev.2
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
    refine le_trans hinv.1 ?_
    rw [hδ120, hA₁def, inv_div]
    have := inv_rpow_mono hIp0 hIpM k
    have hx : 0 ≤ Bc * V ^ (120 : ℝ) := by positivity
    calc Bc / M ^ (k : ℝ) * V ^ (120 : ℝ) = (M ^ (k : ℝ))⁻¹ * (Bc * V ^ (120 : ℝ)) := by ring
      _ ≤ (IpPaper p) ^ (-(k : ℝ)) * (Bc * V ^ (120 : ℝ)) :=
          mul_le_mul_of_nonneg_right this hx
  have hinvn : (IpPaper p) ^ (k : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) := by
    have hδp : 0 < δ ^ (120 : ℝ) := Real.rpow_pos_of_pos hδpos _
    calc (IpPaper p) ^ (k : ℝ) / δ ^ (120 : ℝ) ≤ M ^ (k : ℝ) / δ ^ (120 : ℝ) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hIp0.le hIpM hk0.le) hδp.le
      _ = A₁ / V ^ (120 : ℝ) := by rw [hδ120, hA₁def]; field_simp
      _ ≤ n := hinv.2
  have habs := inv_explicit hrn hn_pos F k hd hFdeg p_eq hp_pos hp_lt_one (fun x : ℝ => |x|) 1
    zero_le_one abs_lipschitz_one hFvar τ hτF δ hδpos hδ1 hinvτ hinvn Endpoint.gaussian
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
    have hA' : 40 * (k : ℝ) ^ 2 * Real.sqrt k / (c₁ * (p * (1 - p))) ≤ (n : ℝ) * V := by
      refine le_trans ?_ hA
      rw [hA₃def]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hqq hc₁.le)
    exact eta_small_arith hc₁ hVpos hsq0 hq hn_posR (by positivity) hA'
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
  have habs' : |Gaussian.gaussianMean n (fun z => |Q.eval z|) - avg (fun S => |F S|)| ≤
      (CpPaperCubeGauss p + CpPaperGaussian p) * 1 * δ := by
    have := habs
    rw [hEM] at this
    simpa using this
  have habs'' : -(M * 1 * δ) ≤ Gaussian.gaussianMean n (fun z => |Q.eval z|) - avg (fun S => |F S|) := by
    have h1 := (abs_le.1 habs').1
    have h2 : (CpPaperCubeGauss p + CpPaperGaussian p) * 1 * δ ≤ M * 1 * δ := by
      have := mul_le_mul_of_nonneg_right hCpM hδpos.le
      linarith only [this]
    linarith only [h1, h2]
  have hfin : c₁ * (V / Real.sqrt k) / 5 - (2 * (k : ℝ) ^ 2 / (p * (1 - p) * n)) - 2 * M * δ ≥
      c₁ * (V / Real.sqrt k) / 10 :=
    bourgain_final_arith (V := V) hc₁ hVpos.le hsq0 hM0.le rfl (by rw [hδdef, hδ₀def]) hη_small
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
