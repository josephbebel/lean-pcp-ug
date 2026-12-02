import Gaussian.Isoperimetry.Profile
import Gaussian.Isoperimetry.StdNormalPDF
import Gaussian.Isoperimetry.StdNormalQuantile

/-!
# Calculus of the Gaussian isoperimetric profile

Limits of `I = φ ∘ Φ⁻¹` at `0` and `1`, its first and second derivatives on `(0,1)`, the ODE
`I · I'' = -1`, continuity on `[0,1]`, concavity, monotonicity on each half of `[0,1]`, and the
maximum `I(u) ≤ I(1/2)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical


/-- The composition φ ∘ Φ⁻¹ tends to 0 as u → 0⁺. -/
lemma gaussianIsoProfile_tendsto_zero_nhdsWithin_zero :
    Filter.Tendsto (fun u => stdNormalPDF (stdNormalQuantile u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  exact stdNormalPDF_tendsto_zero_atBot.comp stdNormalQuantile_tendsto_atBot_nhdsWithin_zero

/-- The composition φ ∘ Φ⁻¹ tends to 0 as u → 1⁻. -/
lemma gaussianIsoProfile_tendsto_zero_nhdsWithin_one :
    Filter.Tendsto (fun u => stdNormalPDF (stdNormalQuantile u))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  exact stdNormalPDF_tendsto_zero_atTop.comp stdNormalQuantile_tendsto_atTop_nhdsWithin_one

/-- On `(0,1)` the profile has derivative `I'(u) = -Φ⁻¹(u)`. -/
lemma gaussianIsoProfile_hasDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianIsoProfile (-stdNormalQuantile u) u := by
  -- Near u ∈ (0,1), gaussianIsoProfile = stdNormalPDF ∘ stdNormalQuantile
  set t := stdNormalQuantile u with ht
  -- The derivative of stdNormalQuantile at u is (gaussianPDF01 t)⁻¹ = (stdNormalPDF t)⁻¹
  have hq_deriv : HasDerivAt stdNormalQuantile (gaussianPDF01 t)⁻¹ u :=
    stdNormalQuantile_hasDerivAt hu.1 hu.2
  -- `gaussianPDF01 = stdNormalPDF`
  have hpdf_eq : gaussianPDF01 t = stdNormalPDF t := by
    unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal stdNormalPDF
    simp only [sub_zero, NNReal.coe_one, mul_one]
  -- The derivative of stdNormalPDF at t is -t * stdNormalPDF t
  have hp_deriv : HasDerivAt stdNormalPDF (-t * stdNormalPDF t) t := stdNormalPDF_hasDerivAt t
  have hchain : HasDerivAt (stdNormalPDF ∘ stdNormalQuantile)
      ((-t * stdNormalPDF t) * (gaussianPDF01 t)⁻¹) u := by
    exact HasDerivAt.comp u hp_deriv hq_deriv
  -- (-t · stdNormalPDF t) · (stdNormalPDF t)⁻¹ = -t
  have hsimp : (-t * stdNormalPDF t) * (gaussianPDF01 t)⁻¹ = -t := by
    rw [hpdf_eq]
    have hpos : 0 < stdNormalPDF t := stdNormalPDF_pos t
    have hne : stdNormalPDF t ≠ 0 := ne_of_gt hpos
    field_simp [hne]
  rw [hsimp] at hchain
  have heq : ∀ᶠ v in nhds u, gaussianIsoProfile v = (stdNormalPDF ∘ stdNormalQuantile) v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    simp only [Function.comp_apply]
    exact gaussianIsoProfile_of_mem_Ioo hv
  have heq' : gaussianIsoProfile =ᶠ[nhds u] (stdNormalPDF ∘ stdNormalQuantile) := heq
  exact hchain.congr_of_eventuallyEq heq'

/-- The second derivative of the isoperimetric profile at u ∈ (0,1).

Since I'(u) = -Φ⁻¹(u) and (Φ⁻¹)'(u) = 1/φ(Φ⁻¹(u)) = 1/I(u), we have:
  I''(u) = -1/I(u) = -1/gaussianIsoProfile(u)

This identity is used in the Bakry-Ledoux subsolution inequality. -/
lemma gaussianIsoProfile_iteratedDeriv2 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 gaussianIsoProfile u = -(gaussianIsoProfile u)⁻¹ := by
  -- I'(u) = -Φ⁻¹(u), so I''(u) = -d/du[Φ⁻¹(u)] = -(Φ⁻¹)'(u)
  -- and (Φ⁻¹)'(u) = 1/φ(Φ⁻¹(u)) = 1/I(u)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h_deriv_eq : deriv gaussianIsoProfile u = -stdNormalQuantile u :=
    (gaussianIsoProfile_hasDerivAt hu).deriv

  have h_eq_near : ∀ᶠ v in nhds u, deriv gaussianIsoProfile v = -stdNormalQuantile v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (gaussianIsoProfile_hasDerivAt hv).deriv

  have h_deriv_deriv : deriv (deriv gaussianIsoProfile) u = deriv (fun v => -stdNormalQuantile v) u := by
    apply Filter.EventuallyEq.deriv_eq
    exact h_eq_near

  rw [h_deriv_deriv]
  have h_fun_eq : (fun v => -stdNormalQuantile v) = -stdNormalQuantile := rfl
  rw [h_fun_eq]
  rw [deriv.neg]
  have h_quant_deriv : deriv stdNormalQuantile u = (gaussianPDF01 (stdNormalQuantile u))⁻¹ :=
    (stdNormalQuantile_hasDerivAt hu.1 hu.2).deriv
  rw [h_quant_deriv]
  have h_pdf_eq : gaussianPDF01 (stdNormalQuantile u) = stdNormalPDF (stdNormalQuantile u) := by
    unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal stdNormalPDF
    simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [h_pdf_eq]
  have h_iso_eq : stdNormalPDF (stdNormalQuantile u) = gaussianIsoProfile u :=
    (gaussianIsoProfile_of_mem_Ioo hu).symm
  rw [h_iso_eq]

/-- The ODE identity for the Gaussian isoperimetric profile:
  I(u) · I''(u) = -1 for u ∈ (0,1).

It follows from the explicit formulas
  I(u) = φ(Φ⁻¹(u)),
  I'(u) = -Φ⁻¹(u),
  I''(u) = -1/I(u),
and is used in the Bakry–Ledoux subsolution inequality. -/
lemma gaussianIsoProfile_mul_iteratedDeriv2_eq_neg_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianIsoProfile u * iteratedDeriv 2 gaussianIsoProfile u = -1 := by
  rw [gaussianIsoProfile_iteratedDeriv2 hu]
  have hI_pos : 0 < gaussianIsoProfile u := by
    rw [gaussianIsoProfile_of_mem_Ioo hu]
    exact stdNormalPDF_pos (stdNormalQuantile u)
  have hI_ne : gaussianIsoProfile u ≠ 0 := ne_of_gt hI_pos
  field_simp [hI_ne]

/-- The profile is continuous on `[0,1]`. -/
lemma gaussianIsoProfile_continuousOn :
    ContinuousOn gaussianIsoProfile (Set.Icc (0 : ℝ) 1) := by
  -- Continuity within `[0,1]` at each point:
  -- - Interior (0,1): continuous composition
  -- - At 0: limit from right matches boundary value 0
  -- - At 1: limit from left matches boundary value 0
  intro x hx
  by_cases hx_interior : x ∈ Set.Ioo (0 : ℝ) 1
  · have h_cont_at : ContinuousAt (stdNormalPDF ∘ stdNormalQuantile) x := by
      apply ContinuousAt.comp
      · exact stdNormalPDF_continuous.continuousAt
      · exact stdNormalQuantile_continuousAt hx_interior.1 hx_interior.2
    have h_eq : ∀ᶠ v in nhds x, gaussianIsoProfile v = (stdNormalPDF ∘ stdNormalQuantile) v := by
      filter_upwards [Ioo_mem_nhds hx_interior.1 hx_interior.2] with v hv
      exact gaussianIsoProfile_of_mem_Ioo hv
    have h_eq' : (stdNormalPDF ∘ stdNormalQuantile) =ᶠ[nhds x] gaussianIsoProfile :=
      Filter.EventuallyEq.symm h_eq
    exact (h_cont_at.congr h_eq').continuousWithinAt
  · -- x ∈ {0, 1}
    have hx_bd : x = 0 ∨ x = 1 := by
      simp only [Set.mem_Ioo, not_and, not_lt] at hx_interior
      rcases le_or_gt x 0 with hle0 | hgt0
      · left; exact le_antisymm hle0 hx.1
      · right
        have h1 := hx_interior hgt0
        exact le_antisymm hx.2 h1
    rcases hx_bd with rfl | rfl
    · -- x = 0
      rw [ContinuousWithinAt, gaussianIsoProfile_eq_zero_of_le (Or.inl (le_refl 0))]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      -- φ(Φ⁻¹(u)) → 0 as u → 0⁺
      have h_tendsto := gaussianIsoProfile_tendsto_zero_nhdsWithin_zero
      rw [Metric.tendsto_nhdsWithin_nhds] at h_tendsto
      obtain ⟨δ, hδ, hδ_spec⟩ := h_tendsto ε hε
      use δ, hδ
      intro y hy_mem hy_dist
      by_cases hy0 : y = 0
      · simp [hy0, gaussianIsoProfile_eq_zero_of_le (Or.inl (le_refl 0)), hε]
      · have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 (Ne.symm hy0)
        by_cases hy1 : y < 1
        · -- y ∈ (0,1): use the limit lemma
          rw [gaussianIsoProfile_of_mem_Ioo ⟨hy_pos, hy1⟩]
          exact hδ_spec hy_pos hy_dist
        · -- y ≥ 1: gaussianIsoProfile = 0
          push Not at hy1
          simp [gaussianIsoProfile_eq_zero_of_le (Or.inr hy1), hε]
    · -- x = 1
      rw [ContinuousWithinAt, gaussianIsoProfile_eq_zero_of_le (Or.inr (le_refl 1))]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have h_tendsto := gaussianIsoProfile_tendsto_zero_nhdsWithin_one
      rw [Metric.tendsto_nhdsWithin_nhds] at h_tendsto
      obtain ⟨δ, hδ, hδ_spec⟩ := h_tendsto ε hε
      use δ, hδ
      intro y hy_mem hy_dist
      by_cases hy1 : y = 1
      · simp [hy1, gaussianIsoProfile_eq_zero_of_le (Or.inr (le_refl 1)), hε]
      · have hy_lt1 : y < 1 := lt_of_le_of_ne hy_mem.2 hy1
        by_cases hy0 : 0 < y
        · -- y ∈ (0,1): use the limit lemma
          rw [gaussianIsoProfile_of_mem_Ioo ⟨hy0, hy_lt1⟩]
          exact hδ_spec hy_lt1 hy_dist
        · -- y ≤ 0: gaussianIsoProfile = 0
          push Not at hy0
          simp [gaussianIsoProfile_eq_zero_of_le (Or.inl hy0), hε]

/-- The profile is concave on `[0,1]`. -/
lemma gaussianIsoProfile_concaveOn :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) gaussianIsoProfile := by
  -- the derivative -Φ⁻¹ is antitone because Φ⁻¹ is increasing
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
  · exact gaussianIsoProfile_continuousOn
  · intro x hx
    simp only [interior_Icc] at hx
    exact (gaussianIsoProfile_hasDerivAt hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    simp only [interior_Icc] at hx hy
    rw [(gaussianIsoProfile_hasDerivAt hx).deriv, (gaussianIsoProfile_hasDerivAt hy).deriv]
    apply neg_le_neg
    exact stdNormalQuantile_monotone_on x y hx.1 hx.2 hy.1 hy.2 hxy

/-- The profile is monotone on `[0, 1/2]`. -/
lemma gaussianIsoProfile_monotoneOn_left :
    MonotoneOn gaussianIsoProfile (Set.Icc (0 : ℝ) (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/2))
  · apply ContinuousOn.mono gaussianIsoProfile_continuousOn
    intro x hx
    exact ⟨hx.1, le_trans hx.2 (by norm_num : (1:ℝ)/2 ≤ 1)⟩
  · intro x hx
    simp only [interior_Icc] at hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
    exact (gaussianIsoProfile_hasDerivAt hx').differentiableAt.differentiableWithinAt
  · -- the derivative -Φ⁻¹(u) is ≥ 0 on (0, 1/2)
    intro x hx
    simp only [interior_Icc] at hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
    rw [(gaussianIsoProfile_hasDerivAt hx').deriv]
    -- Φ⁻¹(x) ≤ Φ⁻¹(1/2) = 0 by monotonicity
    have h_half : stdNormalQuantile (1/2) = 0 := stdNormalQuantile_half
    have h_mono := stdNormalQuantile_monotone_on x (1/2) hx.1 hx'.2 (by norm_num) (by norm_num) (le_of_lt hx.2)
    rw [h_half] at h_mono
    linarith

/-- The profile is antitone on `[1/2, 1]`. -/
lemma gaussianIsoProfile_antitoneOn_right :
    AntitoneOn gaussianIsoProfile (Set.Icc (1 / 2) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1/2) 1)
  · apply ContinuousOn.mono gaussianIsoProfile_continuousOn
    intro x hx
    exact ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/2) hx.1, hx.2⟩
  · intro x hx
    simp only [interior_Icc] at hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hx.1, hx.2⟩
    exact (gaussianIsoProfile_hasDerivAt hx').differentiableAt.differentiableWithinAt
  · -- the derivative -Φ⁻¹(u) is ≤ 0 on (1/2, 1)
    intro x hx
    simp only [interior_Icc] at hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hx.1, hx.2⟩
    rw [(gaussianIsoProfile_hasDerivAt hx').deriv]
    -- Φ⁻¹(x) ≥ Φ⁻¹(1/2) = 0 by monotonicity
    have h_half : stdNormalQuantile (1/2) = 0 := stdNormalQuantile_half
    have h_mono := stdNormalQuantile_monotone_on (1/2) x (by norm_num) (by norm_num) hx'.1 hx'.2 (le_of_lt hx.1)
    rw [h_half] at h_mono
    linarith

/-- The profile attains its maximum on `[0,1]` at `1/2`: `I(u) ≤ I(1/2)`. -/
lemma gaussianIsoProfile_le_at_half {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    gaussianIsoProfile u ≤ gaussianIsoProfile (1 / 2) := by
  by_cases h : u ≤ 1/2
  · -- u ≤ 1/2: monotone on [0, 1/2]
    have h_half_mem : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) := ⟨by norm_num, le_refl _⟩
    exact gaussianIsoProfile_monotoneOn_left ⟨hu.1, h⟩ h_half_mem h
  · -- u > 1/2: antitone on [1/2, 1]
    push Not at h
    have h_half_mem : (1/2 : ℝ) ∈ Set.Icc (1/2 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
    exact gaussianIsoProfile_antitoneOn_right h_half_mem ⟨le_of_lt h, hu.2⟩ (le_of_lt h)

end Gaussian
