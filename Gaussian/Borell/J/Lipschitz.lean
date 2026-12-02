import Gaussian.Borell.J.Basic
import Gaussian.Borell.J.Range
import Gaussian.Borell.J.Monotone
import Gaussian.Borell.J.Symmetric
import Gaussian.CDF.Basic
import Gaussian.CDF.Interval
open Finset

/-! # Lipschitz continuity of Borell's `Γ` function

`Γ_ρ(μ) = J(μ, μ; ρ)` is `2`-Lipschitz in `μ` for `0 < ρ < 1` (`borelGamma_lipschitz`). This
is Proposition 6.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*
(Lemma B.6 of Mossel–O'Donnell–Oleszkiewicz, *Noise stability of functions with low
influences*). For `a ≤ b` the difference of the two diagonal quadrants
`{z₁, z₂ ≤ Φ⁻¹(b)} \ {z₁, z₂ ≤ Φ⁻¹(a)}` is covered by two marginal strips, each of Gaussian
mass `b - a`. The file also proves the consequence `borelGamma_close_of_mean_close`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-- Proposition 6.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*: for
`0 < ρ < 1`, Borell's `Γ_ρ` is Lipschitz, `|Γ_ρ(μ₁) - Γ_ρ(μ₂)| ≤ L |μ₁ - μ₂|` for some `L > 0`
(the proof gives `L = 2`). -/
lemma borelGamma_lipschitz (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ (L : ℝ), 0 < L ∧ ∀ μ₁ μ₂, |borelGamma ρ μ₁ - borelGamma ρ μ₂| ≤ L * |μ₁ - μ₂| := by
  use 2
  constructor
  · linarith
  intro μ₁ μ₂
  -- Γ_ρ(μ) = 0 for μ ≤ 0 and Γ_ρ(μ) = 1 for μ ≥ 1
  have hg_nonpos : ∀ μ, μ ≤ 0 → borelGamma ρ μ = 0 := by
    intro μ hμ
    unfold borelGamma borellJ
    simp only [hμ, true_or, ↓reduceIte]
  have hg_ge_one : ∀ μ, μ ≥ 1 → borelGamma ρ μ = 1 := by
    intro μ hμ
    unfold borelGamma borellJ
    have h1 : ¬(μ ≤ 0 ∨ μ ≤ 0) := by simp; linarith
    simp only [h1, hμ, and_self, ↓reduceIte]
  -- Γ_ρ takes values in [0,1]
  have h_range : ∀ μ, 0 ≤ borelGamma ρ μ ∧ borelGamma ρ μ ≤ 1 := by
    intro μ
    by_cases h1 : μ ≤ 0
    · simp [hg_nonpos μ h1]
    push Not at h1
    by_cases h2 : μ ≥ 1
    · simp [hg_ge_one μ h2]
    push Not at h2
    -- μ ∈ (0, 1): bivariate Gaussian CDF
    unfold borelGamma borellJ
    have hn1 : ¬(μ ≤ 0 ∨ μ ≤ 0) := by simp; linarith
    have hn2 : ¬(μ ≥ 1 ∧ μ ≥ 1) := by simp; linarith
    have hn3 : ¬(μ ≥ 1) := by linarith
    simp only [hn1, hn3, ↓reduceIte]
    constructor
    · exact MeasureTheory.measureReal_nonneg
    · have h_subset : Set.Iic (stdNormalQuantile μ) ×ˢ Set.Iic (stdNormalQuantile μ) ⊆ Set.univ :=
        Set.subset_univ _
      calc (bivariateGaussian ρ).real _ ≤ (bivariateGaussian ρ).real Set.univ :=
            MeasureTheory.measureReal_mono h_subset (MeasureTheory.measure_ne_top _ _)
        _ = 1 := MeasureTheory.probReal_univ
  -- For a ≤ b in [0,1], the difference of the two diagonal rectangles lies
  -- in two marginal strips of mass b-a, giving a 2-Lipschitz bound.
  have h_unit_lipschitz : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |borelGamma ρ x - borelGamma ρ y| ≤ 2 * |x - y| := by
    intro x y hx_lo hx_hi hy_lo hy_hi
    -- 2-Lipschitz on [0,1]; the endpoint cases use complementary strips
    have h_lip : LipschitzOnWith 2 (borelGamma ρ) (Set.Icc 0 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      simp only [Real.dist_eq, NNReal.coe_ofNat]
      -- Diagonal monotonicity
      have h_diag_mono : ∀ x y, x ≤ y → borellJ x x ρ ≤ borellJ y y ρ := by
        intro x y hxy
        have h1 : borellJ x x ρ ≤ borellJ y x ρ := borellJ_monotone_left x ρ hρ hxy
        have h2 : borellJ y x ρ = borellJ x y ρ := borellJ_symmetric y x ρ (by nlinarith [hρ.2])
        have h3 : borellJ x y ρ ≤ borellJ y y ρ := borellJ_monotone_left y ρ hρ hxy
        linarith
      wlog hab : a ≤ b generalizing a b with H
      · push Not at hab
        rw [abs_sub_comm, abs_sub_comm a b]
        exact H b hb a ha (le_of_lt hab)
      -- Now a ≤ b
      have h_mono : borelGamma ρ a ≤ borelGamma ρ b := by
        unfold borelGamma; exact h_diag_mono a b hab
      rw [abs_sub_comm a b, abs_of_nonneg (by linarith : b - a ≥ 0)]
      rw [abs_sub_comm, abs_of_nonneg (by linarith : borelGamma ρ b - borelGamma ρ a ≥ 0)]
      -- Core bound: borelGamma ρ b - borelGamma ρ a ≤ 2 * (b - a)
      have ha_lo : 0 ≤ a := ha.1
      have ha_hi : a ≤ 1 := ha.2
      have hb_lo : 0 ≤ b := hb.1
      have hb_hi : b ≤ 1 := hb.2
      have hg_a_range : 0 ≤ borelGamma ρ a ∧ borelGamma ρ a ≤ a := by
        unfold borelGamma
        have h := borellJ_range a a ρ ⟨ha_lo, ha_hi⟩ ⟨ha_lo, ha_hi⟩ hρ
        simp only [min_self] at h; exact h
      have hg_b_range : 0 ≤ borelGamma ρ b ∧ borelGamma ρ b ≤ b := by
        unfold borelGamma
        have h := borellJ_range b b ρ ⟨hb_lo, hb_hi⟩ ⟨hb_lo, hb_hi⟩ hρ
        simp only [min_self] at h; exact h
      by_cases h_large_gap : b - a ≥ 1/2
      · -- Case b - a ≥ 1/2: the difference is at most 1 ≤ 2(b - a)
        calc borelGamma ρ b - borelGamma ρ a
            ≤ borelGamma ρ b := by linarith [hg_a_range.1]
          _ ≤ 1 := by linarith [hg_b_range.2]
          _ ≤ 2 * (b - a) := by linarith
      push Not at h_large_gap
      -- Case b - a < 1/2
      by_cases h_a_small : a ≤ b / 2
      · -- Case a ≤ b/2: Γ_ρ(b) - Γ_ρ(a) ≤ b ≤ 2(b - a)
        calc borelGamma ρ b - borelGamma ρ a
            ≤ borelGamma ρ b := by linarith [hg_a_range.1]
          _ ≤ b := hg_b_range.2
          _ ≤ 2 * (b - a) := by linarith
      push Not at h_a_small
      -- Case a > b/2: first the endpoint cases a = 0 and b = 1
      by_cases h_a_zero : a = 0
      · -- a = 0: borelGamma ρ b - 0 ≤ b ≤ 2b = 2(b - 0)
        subst h_a_zero
        simp only [sub_zero]
        have hg_0 : borelGamma ρ 0 = 0 := by
          unfold borelGamma borellJ
          simp only [le_refl, true_or, ↓reduceIte]
        rw [hg_0]
        simp only [sub_zero]
        calc borelGamma ρ b ≤ b := hg_b_range.2
          _ ≤ 2 * b := by linarith [hb_lo]
      by_cases h_b_one : b = 1
      · -- b = 1: it suffices that Γ_ρ(a) ≥ 2a - 1, where a ∈ (1/2, 1]
        subst h_b_one
        -- Case a = 1
        by_cases ha_one : a = 1
        · subst ha_one; simp
        have hg_1 : borelGamma ρ 1 = 1 := hg_ge_one 1 (le_refl 1)
        rw [hg_1]
        -- The complement of the lower-left rectangle is covered by the two
        -- upper marginal strips, each of probability 1-a.
        have ha_interior : 0 < a ∧ a < 1 := by
          constructor
          · by_contra hn; push Not at hn; exact h_a_zero (le_antisymm hn ha_lo)
          · exact lt_of_le_of_ne ha_hi ha_one
        have h_bound : 1 - borelGamma ρ a ≤ 2 * (1 - a) := by
          -- The union bound on the complement gives Γρ(a) ≥ 2a-1.
          let μ_bvn := bivariateGaussian ρ
          let q_a := stdNormalQuantile a
          let rect_a := Set.Iic q_a ×ˢ Set.Iic q_a
          have h_borel_a : borelGamma ρ a = μ_bvn.real rect_a := by
            unfold borelGamma borellJ μ_bvn rect_a q_a
            have hn1 : ¬(a ≤ 0 ∨ a ≤ 0) := by simp; linarith [ha_interior.1]
            have hn3 : ¬(a ≥ 1) := by linarith [ha_interior.2]
            simp only [hn1, hn3, ↓reduceIte, and_self]
          -- rect_aᶜ ⊆ strip₁ ∪ strip₂
          let strip₁ : Set (ℝ × ℝ) := Set.Ioi q_a ×ˢ Set.univ
          let strip₂ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi q_a
          have h_compl_subset : rect_aᶜ ⊆ strip₁ ∪ strip₂ := by
            intro ⟨x, y⟩ h_mem
            simp only [Set.mem_compl_iff] at h_mem
            by_cases hx : q_a < x
            · left; exact ⟨hx, Set.mem_univ y⟩
            · push Not at hx
              have hy : q_a < y := by
                by_contra hny; push Not at hny
                exact h_mem ⟨hx, hny⟩
              right; exact ⟨Set.mem_univ x, hy⟩
          -- Each strip has marginal measure ≤ 1 - a using stdNormalCDF_Ioi
          have h_strip1_meas : μ_bvn.real strip₁ ≤ 1 - a := by
            show μ_bvn.real (Set.Ioi q_a ×ˢ Set.univ) ≤ 1 - a
            calc μ_bvn.real (Set.Ioi q_a ×ˢ Set.univ)
                = μ_bvn.real (Prod.fst ⁻¹' Set.Ioi q_a) := by rw [Set.prod_univ]
              _ = μ_bvn.fst.real (Set.Ioi q_a) := by
                  rw [MeasureTheory.Measure.fst, MeasureTheory.map_measureReal_apply measurable_fst measurableSet_Ioi]
              _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi q_a) := by
                  rw [bivariateGaussian_fst_marginal ρ]
              _ = 1 - stdNormalCDF q_a := stdNormalCDF_Ioi q_a
              _ ≤ 1 - a := by rw [stdNormalQuantile_spec a ha_interior.1 ha_interior.2]
          have h_strip2_meas : μ_bvn.real strip₂ ≤ 1 - a := by
            show μ_bvn.real (Set.univ ×ˢ Set.Ioi q_a) ≤ 1 - a
            calc μ_bvn.real (Set.univ ×ˢ Set.Ioi q_a)
                = μ_bvn.real (Prod.snd ⁻¹' Set.Ioi q_a) := by rw [Set.univ_prod]
              _ = μ_bvn.snd.real (Set.Ioi q_a) := by
                  rw [MeasureTheory.Measure.snd, MeasureTheory.map_measureReal_apply measurable_snd measurableSet_Ioi]
              _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi q_a) := by
                  rw [bivariateGaussian_snd_marginal ρ (by
                    rw [abs_of_pos hρ.1]
                    exact hρ.2.le)]
              _ = 1 - stdNormalCDF q_a := stdNormalCDF_Ioi q_a
              _ ≤ 1 - a := by rw [stdNormalQuantile_spec a ha_interior.1 ha_interior.2]
          have h_prob : μ_bvn.real rect_a + μ_bvn.real rect_aᶜ = 1 := by
            rw [MeasureTheory.measureReal_add_measureReal_compl (measurableSet_Iic.prod measurableSet_Iic)]
            exact probReal_univ
          calc 1 - borelGamma ρ a = 1 - μ_bvn.real rect_a := by rw [h_borel_a]
            _ = μ_bvn.real rect_aᶜ := by linarith
            _ ≤ μ_bvn.real (strip₁ ∪ strip₂) := by
                exact MeasureTheory.measureReal_mono h_compl_subset (MeasureTheory.measure_ne_top _ _)
            _ ≤ μ_bvn.real strip₁ + μ_bvn.real strip₂ :=
                MeasureTheory.measureReal_union_le strip₁ strip₂
            _ ≤ (1 - a) + (1 - a) := by linarith
            _ = 2 * (1 - a) := by ring
        linarith
      -- Interior case: 0 < a < b < 1 with b - a < 1/2 and a > b/2
      have ha_pos : 0 < a := by
        by_contra hn; push Not at hn; exact h_a_zero (le_antisymm hn ha_lo)
      have hb_lt_one : b < 1 := by
        by_contra hn; push Not at hn; exact h_b_one (le_antisymm hb_hi hn)
      have ha_lt_one : a < 1 := by linarith
      have hb_pos : 0 < b := by linarith
      -- Γ_ρ(b) - Γ_ρ(a) = P(A_b \ A_a) with A_μ = {z₁ ≤ Φ⁻¹(μ), z₂ ≤ Φ⁻¹(μ)}, and
      -- P(A_b \ A_a) ≤ P(Φ⁻¹(a) < z₁ ≤ Φ⁻¹(b)) + P(Φ⁻¹(a) < z₂ ≤ Φ⁻¹(b)) = 2(b - a)
      unfold borelGamma borellJ
      have hn1a : ¬(a ≤ 0 ∨ a ≤ 0) := by simp; linarith
      have hn2a : ¬(a ≥ 1 ∧ a ≥ 1) := by simp; linarith
      have hn3a : ¬(a ≥ 1) := by linarith
      have hn1b : ¬(b ≤ 0 ∨ b ≤ 0) := by simp; linarith
      have hn2b : ¬(b ≥ 1 ∧ b ≥ 1) := by simp; linarith
      have hn3b : ¬(b ≥ 1) := by linarith
      simp only [hn1a, hn3a, hn1b, hn3b, ↓reduceIte, false_and]
      let rect_a := Set.Iic (stdNormalQuantile a) ×ˢ Set.Iic (stdNormalQuantile a)
      let rect_b := Set.Iic (stdNormalQuantile b) ×ˢ Set.Iic (stdNormalQuantile b)
      let μ_bvn := bivariateGaussian ρ
      -- Monotonicity: rect_a ⊆ rect_b
      have h_quant_mono : stdNormalQuantile a ≤ stdNormalQuantile b :=
        stdNormalQuantile_monotone_on a b ha_pos ha_lt_one hb_pos hb_lt_one hab
      have h_subset : rect_a ⊆ rect_b := by
        intro ⟨x, y⟩ ⟨hx, hy⟩
        simp only [Set.mem_Iic] at hx hy ⊢
        constructor
        · exact le_trans hx h_quant_mono
        · exact le_trans hy h_quant_mono
      have h_meas_diff : μ_bvn.real rect_b - μ_bvn.real rect_a =
          μ_bvn.real (rect_b \ rect_a) := by
        have h_measurable_a : MeasurableSet rect_a := MeasurableSet.prod measurableSet_Iic measurableSet_Iic
        have h_finite_b : μ_bvn rect_b ≠ ⊤ := MeasureTheory.measure_ne_top _ _
        rw [← MeasureTheory.measureReal_sdiff h_subset h_measurable_a h_finite_b]
      rw [h_meas_diff]
      -- rect_b \ rect_a ⊆ strip₁ ∪ strip₂ where:
      -- strip₁ = {Φ⁻¹(a) < z₁ ≤ Φ⁻¹(b)} × Set.Iic (Φ⁻¹(b))
      -- strip₂ = Set.Iic (Φ⁻¹(b)) × {Φ⁻¹(a) < z₂ ≤ Φ⁻¹(b)}
      let strip₁ := Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b) ×ˢ Set.Iic (stdNormalQuantile b)
      let strip₂ := Set.Iic (stdNormalQuantile b) ×ˢ Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)
      have h_diff_subset : rect_b \ rect_a ⊆ strip₁ ∪ strip₂ := by
        intro ⟨x, y⟩ h_mem
        simp only [Set.mem_sdiff] at h_mem
        obtain ⟨⟨hx_b, hy_b⟩, h_not_a⟩ := h_mem
        by_cases hx_a : x ≤ stdNormalQuantile a
        · -- x ≤ Φ⁻¹(a), so y > Φ⁻¹(a)
          right
          refine ⟨hx_b, ?_, hy_b⟩
          by_contra hy_a
          push Not at hy_a
          exact h_not_a ⟨hx_a, hy_a⟩
        · -- x > Φ⁻¹(a)
          left
          push Not at hx_a
          exact ⟨⟨hx_a, hx_b⟩, hy_b⟩
      have h_union_bound : μ_bvn.real (strip₁ ∪ strip₂) ≤ μ_bvn.real strip₁ + μ_bvn.real strip₂ :=
        MeasureTheory.measureReal_union_le strip₁ strip₂
      -- Each strip has marginal measure b - a
      have h_strip1_bound : μ_bvn.real strip₁ ≤ b - a := by
        have h_strip1_subset : strip₁ ⊆ Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b) ×ˢ Set.univ := by
          intro ⟨x, y⟩ ⟨hx, _⟩; exact ⟨hx, Set.mem_univ y⟩
        calc μ_bvn.real strip₁
            ≤ μ_bvn.real (Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b) ×ˢ Set.univ) := by
              exact MeasureTheory.measureReal_mono h_strip1_subset (MeasureTheory.measure_ne_top _ _)
          _ = μ_bvn.real (Prod.fst ⁻¹' Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              rw [Set.prod_univ]
          _ = μ_bvn.fst.real (Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              rw [MeasureTheory.Measure.fst, MeasureTheory.map_measureReal_apply measurable_fst measurableSet_Ioc]
          _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              rw [bivariateGaussian_fst_marginal ρ]
          _ = stdNormalCDF (stdNormalQuantile b) - stdNormalCDF (stdNormalQuantile a) := by
              rw [stdNormalCDF_Ioc _ _ h_quant_mono]
          _ = b - a := by
              rw [stdNormalQuantile_spec b hb_pos hb_lt_one, stdNormalQuantile_spec a ha_pos ha_lt_one]
      have h_strip2_bound : μ_bvn.real strip₂ ≤ b - a := by
        have h_strip2_subset : strip₂ ⊆ Set.univ ×ˢ Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b) := by
          intro ⟨x, y⟩ ⟨_, hy⟩; exact ⟨Set.mem_univ x, hy⟩
        calc μ_bvn.real strip₂
            ≤ μ_bvn.real (Set.univ ×ˢ Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              exact MeasureTheory.measureReal_mono h_strip2_subset (MeasureTheory.measure_ne_top _ _)
          _ = μ_bvn.real (Prod.snd ⁻¹' Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              rw [Set.univ_prod]
          _ = μ_bvn.snd.real (Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              rw [MeasureTheory.Measure.snd, MeasureTheory.map_measureReal_apply measurable_snd measurableSet_Ioc]
          _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (stdNormalQuantile a) (stdNormalQuantile b)) := by
              rw [bivariateGaussian_snd_marginal ρ (by
                rw [abs_of_pos hρ.1]
                exact hρ.2.le)]
          _ = stdNormalCDF (stdNormalQuantile b) - stdNormalCDF (stdNormalQuantile a) := by
              rw [stdNormalCDF_Ioc _ _ h_quant_mono]
          _ = b - a := by
              rw [stdNormalQuantile_spec b hb_pos hb_lt_one, stdNormalQuantile_spec a ha_pos ha_lt_one]
      calc μ_bvn.real (rect_b \ rect_a)
          ≤ μ_bvn.real (strip₁ ∪ strip₂) := by
            exact MeasureTheory.measureReal_mono h_diff_subset (MeasureTheory.measure_ne_top _ _)
        _ ≤ μ_bvn.real strip₁ + μ_bvn.real strip₂ := h_union_bound
        _ ≤ (b - a) + (b - a) := by linarith
        _ = 2 * (b - a) := by ring
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_lo, hx_hi⟩
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy_lo, hy_hi⟩
    have h_dist := h_lip.dist_le_mul x hx_mem y hy_mem
    simp only [NNReal.coe_ofNat, Real.dist_eq] at h_dist
    exact h_dist
  -- Extend from [0,1] to ℝ, using Γ_ρ = 0 on (-∞, 0] and Γ_ρ = 1 on [1, ∞)
  by_cases h_eq : μ₁ = μ₂
  · simp [h_eq]
  -- Case 1: μ₁ ≤ 0
  by_cases h1_lo : μ₁ ≤ 0
  · rw [hg_nonpos μ₁ h1_lo]
    by_cases h2_lo : μ₂ ≤ 0
    · simp [hg_nonpos μ₂ h2_lo]
    push Not at h2_lo
    -- μ₁ ≤ 0 < μ₂
    by_cases h2_hi : μ₂ ≥ 1
    · -- μ₁ ≤ 0, μ₂ ≥ 1: |0 - 1| = 1 ≤ 2|μ₁ - μ₂| since |μ₁ - μ₂| ≥ 1
      rw [hg_ge_one μ₂ h2_hi]
      simp only [zero_sub, abs_neg, abs_one]
      have : |μ₁ - μ₂| ≥ 1 := by
        rw [abs_sub_comm, abs_of_pos (by linarith : μ₂ - μ₁ > 0)]
        linarith
      linarith
    push Not at h2_hi
    -- μ₁ ≤ 0, μ₂ ∈ (0, 1): use Lipschitz on [0, μ₂]
    have h_key : |borelGamma ρ 0 - borelGamma ρ μ₂| ≤ 2 * |0 - μ₂| :=
      h_unit_lipschitz 0 μ₂ (le_refl 0) zero_le_one (le_of_lt h2_lo) (le_of_lt h2_hi)
    rw [hg_nonpos 0 (le_refl 0)] at h_key
    simp only [zero_sub, abs_neg] at h_key
    calc |0 - borelGamma ρ μ₂| = |borelGamma ρ μ₂| := by simp
      _ ≤ 2 * |μ₂| := h_key
      _ = 2 * μ₂ := by rw [abs_of_pos h2_lo]
      _ ≤ 2 * (μ₂ - μ₁) := by linarith
      _ = 2 * |μ₂ - μ₁| := by rw [abs_of_pos (by linarith : μ₂ - μ₁ > 0)]
      _ = 2 * |μ₁ - μ₂| := by rw [abs_sub_comm]
  push Not at h1_lo
  -- Case 2: μ₁ ≥ 1
  by_cases h1_hi : μ₁ ≥ 1
  · rw [hg_ge_one μ₁ h1_hi]
    by_cases h2_hi : μ₂ ≥ 1
    · simp [hg_ge_one μ₂ h2_hi]
    push Not at h2_hi
    by_cases h2_lo : μ₂ ≤ 0
    · -- μ₁ ≥ 1, μ₂ ≤ 0: |1 - 0| = 1 ≤ 2|μ₁ - μ₂| since |μ₁ - μ₂| ≥ 1
      rw [hg_nonpos μ₂ h2_lo]
      simp only [sub_zero, abs_one]
      have : |μ₁ - μ₂| ≥ 1 := by
        rw [abs_of_pos (by linarith : μ₁ - μ₂ > 0)]
        linarith
      linarith
    push Not at h2_lo
    -- μ₁ ≥ 1, μ₂ ∈ (0, 1): use Lipschitz on [μ₂, 1]
    have h_key : |borelGamma ρ 1 - borelGamma ρ μ₂| ≤ 2 * |1 - μ₂| :=
      h_unit_lipschitz 1 μ₂ zero_le_one (le_refl 1) (le_of_lt h2_lo) (le_of_lt h2_hi)
    rw [hg_ge_one 1 (le_refl 1)] at h_key
    calc |1 - borelGamma ρ μ₂| ≤ 2 * |1 - μ₂| := h_key
      _ = 2 * (1 - μ₂) := by rw [abs_of_pos (by linarith : 1 - μ₂ > 0)]
      _ ≤ 2 * (μ₁ - μ₂) := by linarith
      _ = 2 * |μ₁ - μ₂| := by rw [abs_of_pos (by linarith : μ₁ - μ₂ > 0)]
  push Not at h1_hi
  -- Case 3: μ₁ ∈ (0, 1)
  by_cases h2_lo : μ₂ ≤ 0
  · -- μ₁ ∈ (0, 1), μ₂ ≤ 0: use Lipschitz on [0, μ₁]
    rw [hg_nonpos μ₂ h2_lo]
    have h_key : |borelGamma ρ μ₁ - borelGamma ρ 0| ≤ 2 * |μ₁ - 0| :=
      h_unit_lipschitz μ₁ 0 (le_of_lt h1_lo) (le_of_lt h1_hi) (le_refl 0) zero_le_one
    rw [hg_nonpos 0 (le_refl 0)] at h_key
    simp only [sub_zero] at h_key
    calc |borelGamma ρ μ₁ - 0| = |borelGamma ρ μ₁| := by simp
      _ ≤ 2 * |μ₁| := h_key
      _ = 2 * μ₁ := by rw [abs_of_pos h1_lo]
      _ ≤ 2 * (μ₁ - μ₂) := by linarith
      _ = 2 * |μ₁ - μ₂| := by rw [abs_of_pos (by linarith : μ₁ - μ₂ > 0)]
  push Not at h2_lo
  by_cases h2_hi : μ₂ ≥ 1
  · -- μ₁ ∈ (0, 1), μ₂ ≥ 1: use Lipschitz on [μ₁, 1]
    rw [hg_ge_one μ₂ h2_hi]
    have h_key : |borelGamma ρ μ₁ - borelGamma ρ 1| ≤ 2 * |μ₁ - 1| :=
      h_unit_lipschitz μ₁ 1 (le_of_lt h1_lo) (le_of_lt h1_hi) zero_le_one (le_refl 1)
    rw [hg_ge_one 1 (le_refl 1)] at h_key
    calc |borelGamma ρ μ₁ - 1| ≤ 2 * |μ₁ - 1| := h_key
      _ = 2 * (1 - μ₁) := by rw [abs_sub_comm, abs_of_pos (by linarith : 1 - μ₁ > 0)]
      _ ≤ 2 * (μ₂ - μ₁) := by linarith
      _ = 2 * |μ₂ - μ₁| := by rw [abs_of_pos (by linarith : μ₂ - μ₁ > 0)]
      _ = 2 * |μ₁ - μ₂| := by rw [abs_sub_comm]
  push Not at h2_hi
  -- Case 4: Both μ₁, μ₂ ∈ (0, 1)
  exact h_unit_lipschitz μ₁ μ₂ (le_of_lt h1_lo) (le_of_lt h1_hi) (le_of_lt h2_lo) (le_of_lt h2_hi)

/-- If `|μ₁ - μ₂| ≤ ε` and `0 < ρ < 1`, then `|Γ_ρ(μ₁) - Γ_ρ(μ₂)| ≤ L ε` for some `L > 0`
(with `L` the constant of `borelGamma_lipschitz`).

This is the step "Γ_ρ(E[g̃]) ≤ Γ_ρ(μ) + O_p(ε)" in the proof of the Majority is Stablest
theorem of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. -/
lemma borelGamma_close_of_mean_close (ρ μ₁ μ₂ ε : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (h : |μ₁ - μ₂| ≤ ε) :
    ∃ (L : ℝ), 0 < L ∧ |borelGamma ρ μ₁ - borelGamma ρ μ₂| ≤ L * ε := by
  obtain ⟨L, hL_pos, hL_lip⟩ := borelGamma_lipschitz ρ hρ
  use L, hL_pos
  calc |borelGamma ρ μ₁ - borelGamma ρ μ₂|
      ≤ L * |μ₁ - μ₂| := hL_lip μ₁ μ₂
    _ ≤ L * ε := by nlinarith [abs_nonneg (μ₁ - μ₂)]

end Gaussian
