import Gaussian.Isoperimetry.LipschitzApprox
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open scoped Convolution

open Classical

variable {n : ℕ}

local notation "E" => GaussianSpaceEuc n

/-!
# Bobkov's inequality for Lipschitz functions

`bobkov_functional_inequality_lipschitz_unconditional`: Bobkov's functional inequality
`I(∫ f dγ) ≤ ∫ √(I(f)² + ‖∇f‖²) dγ` for every Lipschitz `f` with values in `[0,1]`, where
`I = gaussianIsoProfile`. It is deduced from the smooth case by cutting off, mollifying and
passing to the limit, and is the form used by the set-level isoperimetric inequality.
-/

set_option maxHeartbeats 1000000 in
/-- **Bobkov's functional inequality for Lipschitz functions.** For Lipschitz
`f : ℝⁿ → [0,1]` (Euclidean metric),
`I(∫ f dγₙ) ≤ ∫ √(I(f)² + ‖∇f‖²) dγₙ`, where `‖∇f‖ = eGradNorm f`.

The approximants are `g k = ε_k + (1 - 2ε_k) · mollify k (cutoff_k · f)` with `ε_k = 1/(k+2)`;
the smooth inequality `bobkov_functional_inequality_smooth_unconditional` holds for each `g k`,
and dominated convergence passes both sides to the limit. -/
theorem bobkov_functional_inequality_lipschitz_unconditional {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_lip : ∃ L : NNReal, LipschitzWith L f) :
    gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n) ≤
      ∫ x, Real.sqrt ((gaussianIsoProfile (f x))^2 + (eGradNorm f x)^2) ∂gaussianMeasureEuc n := by
  classical
  obtain ⟨L, hfL⟩ := hf_lip
  have hf_cont : Continuous f := hfL.continuous
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  have : MeasureTheory.IsProbabilityMeasure μ := by
    -- `gaussianMeasureEuc n` is the pushforward of a product Gaussian, hence a probability measure.
    dsimp only [μ, gaussianMeasureEuc, gaussianPiEuclidean]
    infer_instance
  have : IsFiniteMeasure μ := by infer_instance
  -- smoothing / interior parameters
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := by
    intro k
    have : 0 < (k : ℝ) + 2 := by positivity
    simpa [ε] using one_div_pos.mpr this
  have hε_le_half : ∀ k, ε k ≤ (1 / 2 : ℝ) := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ (1 : ℝ) / 2 := by
      simpa [div_eq_mul_inv] using (one_div_le_one_div_of_le (a := (2 : ℝ)) (b := (k : ℝ) + 2) (by
        norm_num) hk)
    simpa [ε, one_div] using this
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) := by
    -- `k ↦ 1/(k+2)` tends to 0.
    -- Shift `tendsto_one_div_add_atTop_nhds_zero_nat` by `+1`.
    have h :
        Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h' :
        Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
      (Filter.tendsto_add_atTop_iff_nat (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
          (l := nhds (0 : ℝ)) 1).2 h
    simpa [ε, Nat.cast_add, add_assoc, add_left_comm, add_comm, one_add_one_eq_two] using h'

  -- cutoff + mollification sequence
  let h : ℕ → GaussianSpaceEuc n → ℝ := fun k x => cutoffLip (n := n) (R := (k : ℝ)) x * f x
  let u : ℕ → GaussianSpaceEuc n → ℝ := fun k => mollify (n := n) k (h k)
  let g : ℕ → GaussianSpaceEuc n → ℝ := fun k x => ε k + (1 - 2 * ε k) * u k x

  have h_cut_range : ∀ k x, 0 ≤ cutoffLip (n := n) (R := (k : ℝ)) x ∧
      cutoffLip (n := n) (R := (k : ℝ)) x ≤ 1 := by
    intro k x; simpa using cutoffLip_range (n := n) (R := (k : ℝ)) x

  have hh_range : ∀ k x, 0 ≤ h k x ∧ h k x ≤ 1 := by
    intro k x
    have hc := h_cut_range k x
    have hf := hf_range x
    constructor
    · have : 0 ≤ cutoffLip (n := n) (R := (k : ℝ)) x * f x := by nlinarith
      simpa [h] using this
    · have : cutoffLip (n := n) (R := (k : ℝ)) x * f x ≤ 1 := by
        -- both factors in `[0,1]`
        nlinarith
      simpa [h] using this

  have hh_cont : ∀ k, Continuous (h k) := by
    intro k
    have hcut_cont : Continuous (cutoffLip (n := n) (R := (k : ℝ))) := by
      -- Lipschitz implies continuous.
      exact (lipschitzWith_cutoffLip (n := n) (R := (k : ℝ))).continuous
    exact hcut_cont.mul hf_cont

  have hh_comp : ∀ k, HasCompactSupport (h k) := by
    intro k
    have hcut_comp : HasCompactSupport (cutoffLip (n := n) (R := (k : ℝ))) :=
      hasCompactSupport_cutoffLip (n := n) (R := (k : ℝ))
    -- multiply by an arbitrary function preserves compact support if one factor has it
    have hprod : HasCompactSupport (f * cutoffLip (n := n) (R := (k : ℝ))) :=
      hcut_comp.mul_left (f := f)
    convert hprod using 1
    funext x
    simp [h, mul_comm]

  have hh_lip : ∀ k : ℕ, LipschitzWith (L + 1) (h k) := by
    intro k
    simpa [h] using
      (lipschitzWith_cutoffLip_mul (n := n) f L (k : ℝ) hf_range hfL)
  have hu_comp : ∀ k, HasCompactSupport (u k) := by
    intro k
    exact hasCompactSupport_mollify (n := n) (f := h k) (hh_comp k) k

  have hu_contDiff : ∀ k, ContDiff ℝ 5 (u k) := by
    intro k
    have hh_locInt : LocallyIntegrable (h k) (volume : Measure (GaussianSpaceEuc n)) :=
      (hh_cont k).locallyIntegrable
    -- mollification is `C^∞`
    exact (mollify_contDiff (n := n) k (f := h k) hh_locInt).of_le (by decide)

  have hu_range : ∀ k x, 0 ≤ u k x ∧ u k x ≤ 1 := by
    intro k x
    exact mollify_range (n := n) (f := h k) (hf_cont := hh_cont k) (hf_range := fun y => hh_range k y) k x

  have hε_nonneg : ∀ k : ℕ, 0 ≤ ε k := fun k => le_of_lt (hε_pos k)
  have h_affine_scale_abs_le_one : ∀ k : ℕ, |1 - 2 * ε k| ≤ 1 := by
    intro k
    exact Gaussian.abs_one_sub_two_mul_le_one (hε_nonneg k) (hε_le_half k)

  have hg_lip : ∀ k : ℕ, LipschitzWith (L + 1) (g k) := by
    intro k
    have hu_lip : LipschitzWith (L + 1) (u k) :=
      lipschitzWith_mollify_of_lipschitzWith (n := n) (f := h k) (hf := hh_lip k) k
    let a : ℝ := 1 - 2 * ε k
    have ha_abs : |a| ≤ 1 := by
      simpa [a] using h_affine_scale_abs_le_one k
    have hscale : LipschitzWith (L + 1) fun x => a * u k x := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have huxy : dist (u k x) (u k y) ≤ ((L + 1 : NNReal) : ℝ) * dist x y :=
        hu_lip.dist_le_mul x y
      have h0 : 0 ≤ ((L + 1 : NNReal) : ℝ) * dist x y :=
        mul_nonneg (by positivity) dist_nonneg
      have hdist :
          dist (a * u k x) (a * u k y) = |a| * dist (u k x) (u k y) := by
        simp only [Real.dist_eq, abs_mul, a, ← mul_sub]
      calc
        dist (a * u k x) (a * u k y)
            = |a| * dist (u k x) (u k y) := hdist
        _ ≤ |a| * (((L + 1 : NNReal) : ℝ) * dist x y) := by
          exact mul_le_mul_of_nonneg_left huxy (abs_nonneg a)
        _ ≤ 1 * (((L + 1 : NNReal) : ℝ) * dist x y) := by
          exact mul_le_mul_of_nonneg_right ha_abs h0
        _ = ((L + 1 : NNReal) : ℝ) * dist x y := by ring
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have htrans :
        dist (g k x) (g k y) = dist (a * u k x) (a * u k y) := by
      simp only [dist_add_left, g, a]
    calc
      dist (g k x) (g k y) = dist (a * u k x) (a * u k y) := htrans
      _ ≤ ((L + 1 : NNReal) : ℝ) * dist x y := hscale.dist_le_mul x y

  have hg_range : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1 := by
    intro k x
    have hu := hu_range k x
    have hbound :
        0 ≤ ε k + (1 - 2 * ε k) * u k x ∧
          ε k + (1 - 2 * ε k) * u k x ≤ 1 :=
      Gaussian.affine01_range (hε_nonneg k) (hε_le_half k) hu.1 hu.2
    simpa [g] using hbound

  have hg_uniform_interior :
      ∀ k, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x, δ ≤ g k x ∧ g k x ≤ 1 - δ := by
    intro k
    refine ⟨ε k, hε_pos k, hε_le_half k, ?_⟩
    intro x
    have hu := hu_range k x
    have hbound :
        ε k ≤ ε k + (1 - 2 * ε k) * u k x ∧
          ε k + (1 - 2 * ε k) * u k x ≤ 1 - ε k :=
      Gaussian.affine01_interior (hε_le_half k) hu.1 hu.2
    simpa [g] using hbound

  have hg_interior : ∀ k x, 0 < g k x ∧ g k x < 1 := by
    intro k x
    rcases hg_uniform_interior k with ⟨δ, hδ, _hδle, hδall⟩
    have hx := hδall x
    refine ⟨lt_of_lt_of_le hδ hx.1, lt_of_le_of_lt hx.2 ?_⟩
    have : 1 - δ < 1 := by linarith [hδ]
    exact this

  have hg_smooth : ∀ k, ContDiff ℝ 5 (g k) := by
    intro k
    -- affine combination of a smooth function
    have hu5 : ContDiff ℝ 5 (u k) := hu_contDiff k
    have hscale : ContDiff ℝ 5 fun x => (1 - 2 * ε k) * u k x := by
      simpa [smul_eq_mul] using (ContDiff.const_smul (c := (1 - 2 * ε k)) hu5)
    simpa [g, add_assoc, add_left_comm, add_comm, sub_eq_add_neg, two_mul] using (contDiff_const.add hscale)

  -- Step 1: apply the smooth inequality to each `g k`.
  have hk_ineq :
      ∀ k,
        gaussianIsoProfile (∫ x, g k x ∂μ) ≤
          ∫ x, Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2) ∂μ := by
    intro k
    have hg_sub_comp : HasCompactSupport (fun x => g k x - ε k) := by
      have h_eq : (fun x => g k x - ε k) = fun x => (1 - 2 * ε k) * u k x := by
        funext x
        simp only [sub_eq_add_neg, add_comm, add_left_comm, add_neg_cancel_left, g]
      rw [h_eq]
      change HasCompactSupport ((fun _ : GaussianSpaceEuc n => 1 - 2 * ε k) * u k)
      exact (hu_comp k).mul_left (f := fun _ => (1 - 2 * ε k))
    have hData : BobkovHardAnalysisData (g k) :=
      bobkov_hard_analysis_data_of_compactSupport (g := g k) (ε := ε k)
        (hg_range k) (hg_uniform_interior k) (hg_smooth k) hg_sub_comp
    have hg_eGrad_bdd : HasBoundedEGrad (n := n) (g k) :=
      HasBoundedEGrad.of_lipschitzWith_contDiff (n := n) (f := g k) (hg_lip k)
        ((hg_smooth k).of_le (show (1 : WithTop ℕ∞) ≤ 5 by norm_num))
    have h := bobkov_functional_inequality_smooth_unconditional (n := n) (f := g k)
      hData hg_eGrad_bdd
    simpa [μ] using h
  -- Step 2: pass to the limit `k → ∞` by dominated convergence: `g k → f` a.e., and the
  -- right-hand integrand converges a.e. under a uniform bound.
  have hf_locInt : LocallyIntegrable f (volume : Measure (GaussianSpaceEuc n)) :=
    hf_cont.locallyIntegrable
  have h_ae_mollify : ∀ᵐ x ∂μ, Filter.Tendsto (fun k : ℕ => mollify (n := n) k f x) Filter.atTop (nhds (f x)) :=
    ae_tendsto_mollify_of_locallyIntegrable_gaussian (n := n) (f := f) hf_locInt

  -- A useful bound for the mollifier radius.
  have hrOut_le_one : ∀ k : ℕ, (mollifierBump (n := n) k).rOut ≤ (1 : ℝ) := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    -- `1 / (k+1) ≤ 1` since `1 ≤ k+1`.
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / 1 := by
      simpa [div_eq_mul_inv] using (one_div_le_one_div_of_le (a := (1 : ℝ)) (b := (k : ℝ) + 1)
        (by norm_num) hk1)
    simpa [mollifierBump_rOut, mollifierRadius] using hle

  -- `h k` agrees with `f` on a neighborhood of `x` for large `k` (because the cutoff is `1` there).
  have h_eventually_mollify_h_eq_mollify_f :
      ∀ x : GaussianSpaceEuc n, ∀ᶠ k : ℕ in Filter.atTop, mollify (n := n) k (h k) x = mollify (n := n) k f x := by
    intro x
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖x‖ + 2 ≤ (N : ℝ) := exists_nat_ge (‖x‖ + 2)
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro k hk
    have hk' : ‖x‖ + 2 ≤ (k : ℝ) := le_trans hN (by exact_mod_cast hk)
    have hx1 : ‖x‖ + 1 ≤ (k : ℝ) := by linarith
    have hEqOn : Set.EqOn (h k) f (Metric.ball x ((mollifierBump (n := n) k).rOut)) := by
      intro y hy
      have hyx : ‖y - x‖ < (mollifierBump (n := n) k).rOut := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hyx1 : ‖y - x‖ < (1 : ℝ) := lt_of_lt_of_le hyx (hrOut_le_one k)
      have hy_le : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        -- `y = (y - x) + x`
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (norm_add_le (y - x) x)
      have hy_lt : ‖y‖ < ‖x‖ + 1 := by
        have h' : ‖y‖ < (1 : ℝ) + ‖x‖ :=
          lt_of_le_of_lt hy_le (by simpa [add_comm, add_left_comm, add_assoc] using (add_lt_add_right hyx1 ‖x‖))
        simpa [add_comm, add_left_comm, add_assoc] using h'
      have hy0 : ‖y‖ ≤ (k : ℝ) := by
        have : ‖y‖ ≤ ‖x‖ + 1 := le_of_lt (by simpa [add_comm] using hy_lt)
        exact le_trans this hx1
      have hcut : cutoffLip (n := n) (R := (k : ℝ)) y = 1 :=
        cutoffLip_eq_one_of_norm_le (n := n) (R := (k : ℝ)) (x := y) hy0
      simp only [hcut, one_mul, h]
    simpa [u] using (mollify_congr_of_eqOn_ball (n := n) (k := k) (f := h k) (g := f) (x := x) hEqOn)

  -- Consequently, `u k x → f x` a.e.
  have h_ae_u :
      ∀ᵐ x ∂μ, Filter.Tendsto (fun k : ℕ => u k x) Filter.atTop (nhds (f x)) := by
    filter_upwards [h_ae_mollify] with x hx
    exact hx.congr' ((h_eventually_mollify_h_eq_mollify_f x).mono fun k hk => hk.symm)

  -- Hence `g k x → f x` a.e.
  have hcoeff : Filter.Tendsto (fun k : ℕ => (1 - 2 * ε k)) Filter.atTop (nhds (1 : ℝ)) := by
    have h2ε : Filter.Tendsto (fun k : ℕ => 2 * ε k) Filter.atTop (nhds (2 * (0 : ℝ))) :=
      (tendsto_const_nhds.mul hε_tendsto)
    simpa using (tendsto_const_nhds.sub h2ε)
  have h_ae_g :
      ∀ᵐ x ∂μ, Filter.Tendsto (fun k : ℕ => g k x) Filter.atTop (nhds (f x)) := by
    filter_upwards [h_ae_u] with x hx
    have hmul :
        Filter.Tendsto (fun k : ℕ => (1 - 2 * ε k) * u k x) Filter.atTop (nhds ((1 : ℝ) * f x)) :=
      hcoeff.mul hx
    have hadd :
        Filter.Tendsto (fun k : ℕ => ε k + (1 - 2 * ε k) * u k x) Filter.atTop (nhds ((0 : ℝ) + (1 : ℝ) * f x)) :=
      hε_tendsto.add hmul
    simpa [g] using hadd

  -- Integral convergence: `∫ g k → ∫ f`.
  have h_integral_g :
      Filter.Tendsto (fun k : ℕ => ∫ x, g k x ∂μ) Filter.atTop (nhds (∫ x, f x ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (F := fun k x => g k x)
      (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ h_ae_g
    · intro k
      exact (hg_smooth k).continuous.aestronglyMeasurable
    · simp
    · intro k
      refine Filter.Eventually.of_forall ?_
      intro x
      have hx := hg_range k x
      -- `|g k x| ≤ 1` since `0 ≤ g k x ≤ 1`.
      simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

  -- Pass the LHS through `gaussianIsoProfile` by continuity on `[0,1]`.
  have hf_int_mem : (∫ x, f x ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
    exact Gaussian.BobkovHelpers.integral_mem_Icc_zero_one_of_ae
      (μ := μ)
      (Filter.Eventually.of_forall fun x => (hf_range x).1)
      (Filter.Eventually.of_forall fun x => (hf_range x).2)
  have hg_int_mem : ∀ k, (∫ x, g k x ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    exact Gaussian.BobkovHelpers.integral_mem_Icc_zero_one_of_ae
      (μ := μ)
      (Filter.Eventually.of_forall fun x => (hg_range k x).1)
      (Filter.Eventually.of_forall fun x => (hg_range k x).2)
  have h_lhs_tendsto :
      Filter.Tendsto (fun k : ℕ => gaussianIsoProfile (∫ x, g k x ∂μ)) Filter.atTop
        (nhds (gaussianIsoProfile (∫ x, f x ∂μ))) := by
    have hcont : ContinuousWithinAt gaussianIsoProfile (Set.Icc (0 : ℝ) 1) (∫ x, f x ∂μ) :=
      gaussianIsoProfile_continuousOn (x := ∫ x, f x ∂μ) hf_int_mem
    have h_within :
        Filter.Tendsto (fun k : ℕ => ∫ x, g k x ∂μ) Filter.atTop
          (nhdsWithin (∫ x, f x ∂μ) (Set.Icc (0 : ℝ) 1)) := by
      refine (tendsto_nhdsWithin_iff.2 ⟨h_integral_g, ?_⟩)
      refine Filter.Eventually.of_forall ?_
      intro k
      exact hg_int_mem k
    exact hcont.tendsto.comp h_within

  -- Now handle gradients: show `eGradNorm (g k) → eGradNorm f` a.e.
  have habs : μ ≪ (volume : Measure (GaussianSpaceEuc n)) := gaussianMeasureEuc_absolutelyContinuous_volume n
  have hdiff_vol : ∀ᵐ x ∂(volume : Measure (GaussianSpaceEuc n)), DifferentiableAt ℝ f x :=
    hfL.ae_differentiableAt (μ := volume)
  have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x :=
    (Filter.Eventually.filter_mono habs.ae_le) hdiff_vol

  -- Convergence of the line derivatives of the cutoff/mollifier sequence.
  have h_lineDeriv :
      ∀ i : Fin n, ∀ᵐ x ∂μ,
        Filter.Tendsto (fun k : ℕ => lineDeriv ℝ (u k) x (basisVec (n := n) i)) Filter.atTop
          (nhds (lineDeriv ℝ f x (basisVec (n := n) i))) := by
    intro i
    simpa [μ, h, u] using
      (ae_tendsto_lineDeriv_cutoff_mollify (n := n) f hf_range L hfL i)
  have h_lineDeriv_all :
      ∀ᵐ x ∂μ, ∀ i : Fin n,
        Filter.Tendsto (fun k : ℕ => lineDeriv ℝ (u k) x (basisVec (n := n) i)) Filter.atTop
          (nhds (lineDeriv ℝ f x (basisVec (n := n) i))) :=
    (MeasureTheory.ae_all_iff.2 h_lineDeriv)

  have hu_diff : ∀ k : ℕ, ∀ x, DifferentiableAt ℝ (u k) x := by
    intro k x
    exact ((hu_contDiff k).differentiable (by norm_num)).differentiableAt
  have h_eGradNorm_u := ae_tendsto_eGradNorm_of_lineDeriv_tendsto
    (μ := μ) (f := f) (u := u) hdiff hu_diff h_lineDeriv_all

  -- Relate `eGradNorm (g k)` and `eGradNorm (u k)` by scaling.
  have h_eGradNorm_g :
      ∀ᵐ x ∂μ, Filter.Tendsto (fun k : ℕ => eGradNorm (g k) x) Filter.atTop (nhds (eGradNorm f x)) := by
    filter_upwards [h_eGradNorm_u] with x hx
    have ha_abs' :
        Filter.Tendsto (fun k : ℕ => |1 - 2 * ε k|) Filter.atTop (nhds (1 : ℝ)) := by
      simpa using hcoeff.abs
    have hscale : ∀ k : ℕ, eGradNorm (g k) x = |1 - 2 * ε k| * eGradNorm (u k) x := by
      intro k
      have hu' : ContDiff ℝ 5 (u k) := hu_contDiff k
      have hg' : ContDiff ℝ 5 (g k) := hg_smooth k
      have hdu : DifferentiableAt ℝ (u k) x := ((hu'.differentiable (by norm_num)).differentiableAt)
      have hdg : DifferentiableAt ℝ (g k) x := ((hg'.differentiable (by norm_num)).differentiableAt)
      have hfu : eGradNorm (u k) x = ‖fderiv ℝ (u k) x‖ :=
        eGradNorm_eq_norm_fderiv' (n := n) (u k) x hdu
      have hfg : eGradNorm (g k) x = ‖fderiv ℝ (g k) x‖ :=
        eGradNorm_eq_norm_fderiv' (n := n) (g k) x hdg
      -- `g k = ε k + a * u k` with `a = 1 - 2ε k`
      let a : ℝ := 1 - 2 * ε k
      have hfderiv : fderiv ℝ (g k) x = a • fderiv ℝ (u k) x := by
        -- compute `fderiv` through the definition of `g`.
        simp only [fderiv_const_add, fderiv_const_mul hdu, g, a]
      calc
        eGradNorm (g k) x
            = ‖fderiv ℝ (g k) x‖ := hfg
        _ = ‖a • fderiv ℝ (u k) x‖ := by simp only [hfderiv]
        _ = |a| * ‖fderiv ℝ (u k) x‖ := by simp only [norm_smul, norm_eq_abs]
        _ = |1 - 2 * ε k| * eGradNorm (u k) x := by simp only [a, hfu]
    have hmul :
        Filter.Tendsto (fun k : ℕ => |1 - 2 * ε k| * eGradNorm (u k) x) Filter.atTop
          (nhds ((1 : ℝ) * eGradNorm f x)) := ha_abs'.mul hx
    have ht :
        Filter.Tendsto (fun k : ℕ => eGradNorm (g k) x) Filter.atTop (nhds (eGradNorm f x)) := by
      have := hmul.congr' (Filter.Eventually.of_forall fun k => (hscale k).symm)
      simpa [one_mul] using this
    exact ht

  -- Pointwise a.e. convergence of the full RHS integrand.
  have h_ae_rhs :
      ∀ᵐ x ∂μ,
        Filter.Tendsto
            (fun k : ℕ =>
              Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2))
            Filter.atTop
            (nhds (Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2))) := by
    filter_upwards [h_ae_g, h_eGradNorm_g] with x hxg hxgrad
    have hxg_within :
        Filter.Tendsto (fun k : ℕ => g k x) Filter.atTop (nhdsWithin (f x) (Set.Icc (0 : ℝ) 1)) := by
      refine (tendsto_nhdsWithin_iff.2 ⟨hxg, ?_⟩)
      refine Filter.Eventually.of_forall ?_
      intro k
      have hk := hg_range k x
      exact ⟨hk.1, hk.2⟩
    have hI :
        Filter.Tendsto (fun k : ℕ => gaussianIsoProfile (g k x)) Filter.atTop
          (nhds (gaussianIsoProfile (f x))) :=
      (gaussianIsoProfile_continuousOn (x := f x) ⟨(hf_range x).1, (hf_range x).2⟩).tendsto.comp hxg_within
    -- assemble using continuity of algebraic operations
    have hI2 : Filter.Tendsto (fun k : ℕ => (gaussianIsoProfile (g k x)) ^ 2) Filter.atTop
        (nhds ((gaussianIsoProfile (f x)) ^ 2)) :=
      hI.pow 2
    have hG2 : Filter.Tendsto (fun k : ℕ => (eGradNorm (g k) x) ^ 2) Filter.atTop
        (nhds ((eGradNorm f x) ^ 2)) :=
      hxgrad.pow 2
    have hadd : Filter.Tendsto (fun k : ℕ => (gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2)
        Filter.atTop (nhds ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2)) :=
      hI2.add hG2
    simpa [Function.comp_def] using (continuous_sqrt.continuousAt.tendsto.comp hadd)

  -- Dominated convergence for the RHS integral.
  have h_integral_rhs :
      Filter.Tendsto
          (fun k : ℕ =>
            ∫ x, Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2) ∂μ)
          Filter.atTop
          (nhds (∫ x, Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2) ∂μ)) := by
    -- uniform domination by a constant, using `‖∇gk‖ ≤ (L+1)` and `|I| ≤ 1`
    let B : ℝ := Real.sqrt (1 + ((L : ℝ) + 1) ^ 2)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2))
      (f := fun x => Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2))
      (bound := fun _x : GaussianSpaceEuc n => B) ?_ ?_ ?_ h_ae_rhs
    · intro k
      -- The integrand is continuous for each `k` since `g k` is `C^1`.
      have hg5 : ContDiff ℝ 5 (g k) := hg_smooth k
      have hg_cont : Continuous (g k) := hg5.continuous
      have hI_cont : Continuous fun x => gaussianIsoProfile (g k x) := by
        apply ContinuousOn.comp_continuous gaussianIsoProfile_continuousOn hg_cont
        intro x
        exact ⟨(hg_range k x).1, (hg_range k x).2⟩
      have hfd_cont : Continuous (fderiv ℝ (g k)) := hg5.continuous_fderiv (by norm_num)
      have hnorm_cont : Continuous fun x => ‖fderiv ℝ (g k) x‖ := continuous_norm.comp hfd_cont
      have hgrad_cont : Continuous fun x => eGradNorm (g k) x := by
        refine hnorm_cont.congr ?_
        intro x
        have hdg : DifferentiableAt ℝ (g k) x := ((hg5.differentiable (by norm_num)).differentiableAt)
        simpa using (eGradNorm_eq_norm_fderiv' (n := n) (g k) x hdg).symm
      -- conclude strong measurability
      have h_inside : Continuous fun x =>
          (gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2 :=
        (hI_cont.pow 2).add (hgrad_cont.pow 2)
      exact (continuous_sqrt.comp h_inside).aestronglyMeasurable
    · simp only [ne_eq, enorm_ne_top, not_false_eq_true, integrable_const_enorm, B]
    · intro k
      refine Filter.Eventually.of_forall ?_
      intro x
      have hI : |gaussianIsoProfile (g k x)| ≤ 1 := gaussianIsoProfile_abs_le_one
      -- bound `‖∇(g k)‖` using Lipschitz regularity (all `g k` are `(L+1)`-Lipschitz).
      have hg5 : ContDiff ℝ 5 (g k) := hg_smooth k
      have hdu : DifferentiableAt ℝ (g k) x := ((hg5.differentiable (by norm_num)).differentiableAt)
      have hg_lip_k : LipschitzWith (L + 1) (g k) := hg_lip k
      have hgrad_le : eGradNorm (g k) x ≤ (L + 1 : NNReal) := by
        have hnorm : ‖fderiv ℝ (g k) x‖ ≤ (L + 1 : NNReal) := by
          simpa using (norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hg_lip_k)
        -- `eGradNorm = ‖fderiv‖` for differentiable points.
        have : eGradNorm (g k) x = ‖fderiv ℝ (g k) x‖ :=
          (eGradNorm_eq_norm_fderiv' (n := n) (g k) x hdu)
        simpa [this] using hnorm
      have hgrad_le' : (eGradNorm (g k) x) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
        have : eGradNorm (g k) x ≤ (L : ℝ) + 1 := by
          simpa using hgrad_le
        have hneg : -((L : ℝ) + 1) ≤ eGradNorm (g k) x := by
          have : 0 ≤ eGradNorm (g k) x := eGradNorm_nonneg (f := g k) x
          linarith
        exact sq_le_sq' hneg this
      have hI2 : (gaussianIsoProfile (g k x)) ^ 2 ≤ 1 := by
        have habs : |gaussianIsoProfile (g k x)| ≤ |(1 : ℝ)| := by simpa using hI
        have : (gaussianIsoProfile (g k x)) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 habs
        simpa using this
      have hsum :
          (gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2 ≤ 1 + ((L : ℝ) + 1) ^ 2 :=
        add_le_add hI2 hgrad_le'
      have hpos : 0 ≤ (gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2 := by positivity
      have : Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2) ≤
          Real.sqrt (1 + ((L : ℝ) + 1) ^ 2) := by
        exact Real.sqrt_le_sqrt hsum
      simpa [B, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using this

  -- Finally, take limits in the inequality for each `k`.
  have hineq_limit :
      gaussianIsoProfile (∫ x, f x ∂μ) ≤
        ∫ x, Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2) ∂μ := by
    -- The difference of the two sides is `≥ 0` for each `k`; pass to the limit.
    have hsub :
        Filter.Tendsto
            (fun k : ℕ =>
              gaussianIsoProfile (∫ x, g k x ∂μ) -
                (∫ x, Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2) ∂μ))
            Filter.atTop
            (nhds (gaussianIsoProfile (∫ x, f x ∂μ) -
              (∫ x, Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2) ∂μ))) := by
      exact h_lhs_tendsto.sub h_integral_rhs
    have hsub_le : ∀ k : ℕ,
        gaussianIsoProfile (∫ x, g k x ∂μ) -
            (∫ x, Real.sqrt ((gaussianIsoProfile (g k x)) ^ 2 + (eGradNorm (g k) x) ^ 2) ∂μ) ≤ 0 := by
      intro k
      have := hk_ineq k
      linarith
    have hlim_le :
        gaussianIsoProfile (∫ x, f x ∂μ) -
            (∫ x, Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2) ∂μ) ≤ 0 :=
      le_of_tendsto hsub (Filter.Eventually.of_forall hsub_le)
    linarith
  simpa [μ] using hineq_limit


end Gaussian
