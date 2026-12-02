import Gaussian.CDF.Derivatives
import Gaussian.CDF.Quantile
import Gaussian.CDF.ContDiff
import Gaussian.Borell.BivariateIBP.Measurability
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Limits and smoothness of the standard normal quantile

The quantile `Φ⁻¹ = stdNormalQuantile` tends to `-∞` at `0⁺` and to `+∞` at `1⁻`, and is `C^n`
on `(0, 1)` for every `n`, by the inverse function theorem applied to `Φ`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical


/-- The standard normal quantile tends to -∞ as u → 0⁺. -/
lemma stdNormalQuantile_tendsto_atBot_nhdsWithin_zero :
    Filter.Tendsto stdNormalQuantile (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  -- Φ⁻¹(u) → -∞ as u → 0⁺ because Φ maps -∞ to 0
  rw [Filter.tendsto_atBot]
  intro b
  -- Use that Φ(b) > 0 (since CDF is positive), so for u < Φ(b), Φ⁻¹(u) < b
  have hb : 0 < stdNormalCDF b := stdNormalCDF_pos b
  -- Choose δ = Φ(b), then for 0 < u < δ, Φ⁻¹(u) < b
  -- nhdsWithin 0 (Set.Ioi 0) = 𝓝[>] 0, and Ioo 0 (Φ b) ∈ 𝓝[>] 0
  filter_upwards [Ioo_mem_nhdsGT hb] with u hu
  have hu_pos : 0 < u := hu.1
  have hu_lt : u < stdNormalCDF b := hu.2
  have hu_lt_one : u < 1 := lt_trans hu_lt (stdNormalCDF_lt_one b)
  -- Since Φ⁻¹ is strictly monotone and Φ(b) > u, we have Φ⁻¹(u) < Φ⁻¹(Φ(b)) = b
  have h_inv : stdNormalQuantile (stdNormalCDF b) = b := stdNormalCDF_quantile b
  rw [← h_inv]
  have hu_mem : u ∈ Set.Ioo 0 1 := ⟨hu_pos, hu_lt_one⟩
  have hCDF_mem : stdNormalCDF b ∈ Set.Ioo 0 1 := ⟨stdNormalCDF_pos b, stdNormalCDF_lt_one b⟩
  exact le_of_lt (stdNormalQuantile_strictMono_on hu_mem hCDF_mem hu_lt)

/-- The standard normal quantile tends to +∞ as u → 1⁻. -/
lemma stdNormalQuantile_tendsto_atTop_nhdsWithin_one :
    Filter.Tendsto stdNormalQuantile (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  -- Φ⁻¹(u) → +∞ as u → 1⁻ because Φ maps +∞ to 1
  rw [Filter.tendsto_atTop]
  intro b
  -- Use that Φ(b) < 1 (since CDF is < 1), so for u > Φ(b), Φ⁻¹(u) > b
  have hb : stdNormalCDF b < 1 := stdNormalCDF_lt_one b
  -- Choose δ = 1 - Φ(b) > 0, then for Φ(b) < u < 1, Φ⁻¹(u) > b
  -- nhdsWithin 1 (Set.Iio 1) = 𝓝[<] 1, and Ioo (Φ b) 1 ∈ 𝓝[<] 1
  filter_upwards [Ioo_mem_nhdsLT hb] with u hu
  have hu_gt : stdNormalCDF b < u := hu.1
  have hu_lt_one : u < 1 := hu.2
  have hu_pos : 0 < u := lt_trans (stdNormalCDF_pos b) hu_gt
  -- Since Φ⁻¹ is strictly monotone and u > Φ(b), we have Φ⁻¹(u) > Φ⁻¹(Φ(b)) = b
  have h_inv : stdNormalQuantile (stdNormalCDF b) = b := stdNormalCDF_quantile b
  rw [← h_inv]
  have hu_mem : u ∈ Set.Ioo 0 1 := ⟨hu_pos, hu_lt_one⟩
  have hCDF_mem : stdNormalCDF b ∈ Set.Ioo 0 1 := ⟨stdNormalCDF_pos b, stdNormalCDF_lt_one b⟩
  exact le_of_lt (stdNormalQuantile_strictMono_on hCDF_mem hu_mem hu_gt)

/-- The standard normal quantile is `C^n` at each point of `(0,1)`.

This follows from the inverse function theorem: `stdNormalCDF` is `C^n` with non-vanishing
derivative `gaussianPDF01`, so its inverse `stdNormalQuantile` is also `C^n`. -/
lemma stdNormalQuantile_contDiffAt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ContDiffAt ℝ n stdNormalQuantile p := by
  -- Handle n = 0 case (just continuity) separately
  cases n with
  | zero =>
    -- ContDiffAt ℝ 0 is equivalent to ∃ u ∈ 𝓝 p, ContinuousOn f u
    simp only [Nat.cast_zero] at *
    rw [contDiffAt_zero]
    -- Use the open interval (0,1) which is in the neighborhood of p
    refine ⟨Set.Ioo 0 1, Ioo_mem_nhds hp.1 hp.2, ?_⟩
    exact stdNormalQuantile_continuousOn.mono (fun _ h => h)
  | succ m =>
    -- For n ≥ 1, use the inverse function theorem
    -- Let q = Φ⁻¹(p), so Φ(q) = p
    set q := stdNormalQuantile p with hq_def
    have hCDF_q : stdNormalCDF q = p := stdNormalQuantile_spec p hp.1 hp.2
    -- stdNormalCDF is C^(m+1) at q
    have hCDF_smooth : ContDiffAt ℝ (m + 1) stdNormalCDF q := (contDiff_stdNormalCDF (m + 1)).contDiffAt
    -- gaussianPDF01 is never zero
    have hpdf_ne : gaussianPDF01 q ≠ 0 := gaussianPDF01_ne_zero q
    -- Build the linear equivalence: scalar multiplication by a non-zero element
    let c := Units.mk0 (gaussianPDF01 q) hpdf_ne
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft c
    -- The coercion to ContinuousLinearMap matches the derivative
    have hf'_eq : (f' : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gaussianPDF01 q) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self]
      show f' x = x * gaussianPDF01 q
      have hc_smul : c • x = gaussianPDF01 q * x := by
        simp only [c, Units.smul_def, Units.val_mk0, smul_eq_mul]
      simp only [f', ContinuousLinearEquiv.smulLeft_apply_apply, hc_smul]
      ring
    -- The derivative of stdNormalCDF at q matches f'
    have hCDF_deriv : HasFDerivAt stdNormalCDF (f' : ℝ →L[ℝ] ℝ) q := by
      rw [hf'_eq]
      have h := stdNormalCDF_hasDerivAt q
      rwa [hasDerivAt_iff_hasFDerivAt] at h
    have h_one_le : (↑m + 1 : WithTop ℕ∞) ≠ 0 := by
      have hm_nonneg : (0 : WithTop ℕ∞) ≤ ↑m := by
        exact zero_le
      have h1 : (1 : WithTop ℕ∞) ≤ ↑m + 1 := le_add_of_nonneg_left hm_nonneg
      have h01 : (0 : WithTop ℕ∞) < 1 := by norm_num
      exact ne_of_gt (lt_of_lt_of_le h01 h1)
    -- Apply inverse function theorem: local inverse is C^(m+1)
    have h_local_inv : ContDiffAt ℝ (m + 1) (ContDiffAt.localInverse hCDF_smooth hCDF_deriv h_one_le) p := by
      rw [← hCDF_q]
      exact ContDiffAt.to_localInverse hCDF_smooth hCDF_deriv h_one_le
    -- The local inverse agrees with stdNormalQuantile near p
    have h_agree : ∀ᶠ u in nhds p, stdNormalQuantile u =
        ContDiffAt.localInverse hCDF_smooth hCDF_deriv h_one_le u := by
      -- Use the partial homeomorphism to get the neighborhood
      let hph := hCDF_smooth.toOpenPartialHomeomorph stdNormalCDF hCDF_deriv h_one_le
      -- p is in the target (image of q = Φ⁻¹(p))
      have htgt : p ∈ hph.target := by
        rw [← hCDF_q]
        exact hCDF_smooth.image_mem_toOpenPartialHomeomorph_target hCDF_deriv h_one_le
      have htgt_open : IsOpen hph.target := hph.open_target
      have h_tgt_nhds : hph.target ∈ nhds p := htgt_open.mem_nhds htgt
      have h_Ioo_nhds : Set.Ioo (0 : ℝ) 1 ∈ nhds p := Ioo_mem_nhds hp.1 hp.2
      filter_upwards [h_tgt_nhds, h_Ioo_nhds] with u hu_tgt hu_Ioo
      -- The symm of partial homeomorphism is exactly the localInverse
      have h_symm_eq : hph.symm u = ContDiffAt.localInverse hCDF_smooth hCDF_deriv h_one_le u := rfl
      rw [← h_symm_eq]
      -- Both functions are characterized by Φ(f(u)) = u
      have h_CDF_symm : stdNormalCDF (hph.symm u) = u := hph.right_inv hu_tgt
      have h_CDF_quant : stdNormalCDF (stdNormalQuantile u) = u :=
        stdNormalQuantile_spec u hu_Ioo.1 hu_Ioo.2
      -- By injectivity of stdNormalCDF
      exact stdNormalCDF_strictMono.injective (h_CDF_quant.trans h_CDF_symm.symm)
    exact h_local_inv.congr_of_eventuallyEq h_agree

/-- The standard normal quantile is C^n on the open interval (0,1). -/
lemma stdNormalQuantile_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n stdNormalQuantile (Set.Ioo 0 1) := by
  rw [isOpen_Ioo.contDiffOn_iff]
  intro p hp
  exact stdNormalQuantile_contDiffAt hp n

end Gaussian
