import Mathlib

/-!
# The cone lemma for convex bodies

If `K` is a bounded convex set, `x₀ ∈ K` and `A ⊆ K` meets every segment `[x₀, x]`, `x ∈ K`, in
a set of relative length at most `τ`, then `|A| ≤ n τ |K|`. Proof in polar coordinates around
`x₀` (Mathlib's `homeomorphUnitSphereProd`): on each ray, `A` has length at most `τ ρ` in `(0, ρ]`,
`ρ` the length of the ray inside `K`, and the weight `r^(n-1)` is at most `ρ^(n-1)`, while `K`
carries weight `ρ^n / n`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

/-- Polar coordinates for the Lebesgue integral of a nonnegative measurable function:
`∫ g dμ = ∫_{θ ∈ S} ∫_{r > 0} g(r θ) r^(dim E - 1) dr dμ.toSphere(θ)`. -/
theorem lintegral_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ∫⁻ θ : sphere (0 : E) 1,
      ∫⁻ r : Ioi (0 : ℝ), g (r.1 • θ.1) ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        ∂μ.toSphere := by
  have hmeas : Measurable fun b : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (b.2.1 • b.1.1) := by
    refine hg.comp ?_
    exact (measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst)
  have h := (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun b : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (b.2.1 • b.1.1))
  have e1 : ∀ a : ({0}ᶜ : Set E), g ((homeomorphUnitSphereProd E a).2.1 •
      (homeomorphUnitSphereProd E a).1.1) = g a.1 := by
    intro a
    have : (a.1 : E) ≠ 0 := a.2
    simp [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr this)]
  simp only [e1] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => g x),
    restrict_compl_singleton] at h
  rw [h, lintegral_prod _ hmeas.aemeasurable]

theorem lintegral_Ioo_pow (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ r in Ioo (0 : ℝ) ρ, ENNReal.ofReal (r ^ m) = ENNReal.ofReal (ρ ^ (m + 1) / (m + 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1, ← intervalIntegral.integral_of_le hρ]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg hy.1.le _


/-- One ray: if `Ra ⊆ Rk` and `Ra` has length at most `τ r₁` in `(0, r₁]` for every `r₁ ∈ Rk`,
`Rk` a bounded initial segment of `(0, ∞)`, then the `r^m`-weight of `Ra` is at most
`(m + 1) τ` times that of `Rk`. -/
theorem ray_lemma (m : ℕ) {Rk Ra : Set ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hRk : Rk ⊆ Ioi 0) (hdown : ∀ r ∈ Rk, ∀ r' ∈ Ioc 0 r, r' ∈ Rk) (hbdd : BddAbove Rk)
    (hRa : Ra ⊆ Rk) (hRam : MeasurableSet Ra) (hlen : ∀ r1 ∈ Rk, volume (Ra ∩ Ioc 0 r1) ≤ ENNReal.ofReal (τ * r1)) :
    ∫⁻ r in Ra, ENNReal.ofReal (r ^ m) ≤
      ENNReal.ofReal ((m + 1) * τ) * ∫⁻ r in Rk, ENNReal.ofReal (r ^ m) := by
  rcases Rk.eq_empty_or_nonempty with hempty | hne
  · have : Ra = ∅ := eq_empty_of_subset_empty (hempty ▸ hRa)
    simp [this]
  set ρ := sSup Rk with hρ
  obtain ⟨r0, hr0⟩ := hne
  have hρpos : 0 < ρ := lt_of_lt_of_le (hRk hr0) (le_csSup hbdd hr0)
  have hsub1 : Rk ⊆ Ioc 0 ρ := fun r hr => ⟨hRk hr, le_csSup hbdd hr⟩
  have hsub2 : Ioo 0 ρ ⊆ Rk := by
    intro r hr
    obtain ⟨r1, hr1, hlt⟩ := exists_lt_of_lt_csSup ⟨r0, hr0⟩ hr.2
    exact hdown r1 hr1 r ⟨hr.1, hlt.le⟩
  -- the length of `Ra`
  have hvol : volume Ra ≤ ENNReal.ofReal (τ * ρ) := by
    have h1 : Ra ⊆ (⋃ k : ℕ, Ra ∩ Ioc 0 (ρ - ρ / (k + 2))) ∪ {ρ} := by
      intro r hr
      have hr' := hsub1 (hRa hr)
      by_cases hrρ : r = ρ
      · exact Or.inr hrρ
      · left
        have hlt : r < ρ := lt_of_le_of_ne hr'.2 hrρ
        obtain ⟨k, hk⟩ := exists_nat_gt (ρ / (ρ - r))
        have hpos : 0 < ρ - r := by linarith
        refine mem_iUnion.mpr ⟨k, hr, hr'.1, ?_⟩
        have : ρ / (k + 2) ≤ ρ - r := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hk
          nlinarith
        linarith
    have hmono : Monotone fun k : ℕ => Ra ∩ Ioc 0 (ρ - ρ / (k + 2)) := by
      intro j k hjk
      refine inter_subset_inter_right _ (Ioc_subset_Ioc_right ?_)
      have : ρ / ((k : ℝ) + 2) ≤ ρ / ((j : ℝ) + 2) :=
        div_le_div_of_nonneg_left hρpos.le (by positivity) (by
          have : (j : ℝ) ≤ k := by exact_mod_cast hjk
          linarith)
      linarith
    calc volume Ra ≤ volume ((⋃ k : ℕ, Ra ∩ Ioc 0 (ρ - ρ / (k + 2))) ∪ {ρ}) := measure_mono h1
      _ ≤ volume (⋃ k : ℕ, Ra ∩ Ioc 0 (ρ - ρ / (k + 2))) + volume ({ρ} : Set ℝ) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (τ * ρ) := by
          rw [Real.volume_singleton, add_zero, hmono.measure_iUnion]
          refine iSup_le fun k => ?_
          have hmem : ρ - ρ / ((k : ℝ) + 2) ∈ Rk := by
            refine hsub2 ⟨?_, ?_⟩
            · have : ρ / ((k : ℝ) + 2) < ρ := div_lt_self hρpos (by
                have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                linarith)
              linarith
            · have : 0 < ρ / ((k : ℝ) + 2) := by positivity
              linarith
          refine (hlen _ hmem).trans (ENNReal.ofReal_le_ofReal ?_)
          have : 0 ≤ ρ / ((k : ℝ) + 2) := by positivity
          nlinarith
  -- upper bound of the left side
  have hL : ∫⁻ r in Ra, ENNReal.ofReal (r ^ m) ≤ ENNReal.ofReal (ρ ^ m) * volume Ra := by
    calc ∫⁻ r in Ra, ENNReal.ofReal (r ^ m) ≤ ∫⁻ r in Ra, ENNReal.ofReal (ρ ^ m) := by
          refine setLIntegral_mono' hRam ?_
          intro r hr
          have hr' := hsub1 (hRa hr)
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr'.1.le hr'.2 m)
      _ = _ := by rw [setLIntegral_const]
  -- lower bound of the right side
  have hR : ENNReal.ofReal (ρ ^ (m + 1) / (m + 1)) ≤ ∫⁻ r in Rk, ENNReal.ofReal (r ^ m) := by
    rw [← lintegral_Ioo_pow m hρpos.le]
    exact lintegral_mono_set hsub2
  calc ∫⁻ r in Ra, ENNReal.ofReal (r ^ m)
      ≤ ENNReal.ofReal (ρ ^ m) * volume Ra := hL
    _ ≤ ENNReal.ofReal (ρ ^ m) * ENNReal.ofReal (τ * ρ) := by gcongr
    _ = ENNReal.ofReal ((m + 1) * τ) * ENNReal.ofReal (ρ ^ (m + 1) / (m + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ _ := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The inner (radial) integral of an indicator in polar coordinates. -/
theorem radial_indicator_lintegral (m : ℕ) {S : Set E} (hS : MeasurableSet S) (θ : E) :
    ∫⁻ r : Ioi (0 : ℝ), S.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • θ)
        ∂(Measure.volumeIoiPow m) =
      ∫⁻ r in {r : ℝ | 0 < r ∧ r • θ ∈ S}, ENNReal.ofReal (r ^ m) := by
  have hmeasS : Measurable fun r : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (r • θ) :=
    (measurable_const.indicator hS).comp (measurable_id.smul_const θ)
  have hset : MeasurableSet {r : ℝ | 0 < r ∧ r • θ ∈ S} :=
    (measurableSet_Ioi (a := (0 : ℝ))).inter
      (((measurable_id : Measurable (fun r : ℝ => r)).smul_const θ) hS)
  have hmeasS' : Measurable fun r : Ioi (0 : ℝ) => S.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • θ) :=
    hmeasS.comp measurable_subtype_coe
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ m)) hmeasS']
  have h2 := lintegral_subtype_comap (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
    (fun r : ℝ => ENNReal.ofReal (r ^ m) * S.indicator (fun _ => (1 : ℝ≥0∞)) (r • θ))
  simp only [Pi.mul_apply]
  rw [h2, ← lintegral_indicator hset]
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases h0 : 0 < r <;> by_cases h1 : r • θ ∈ S <;> simp [indicator, h0, h1]

/-- **Cone lemma.** `K` a bounded measurable convex set, `x₀ ∈ K`, `A ⊆ K` measurable such that
every segment `[x₀, x]`, `x ∈ K`, meets `A` in relative length at most `τ`. Then
`|A| ≤ (dim E) τ |K|`. -/
theorem cone_lemma [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K A : Set E} (hKm : MeasurableSet K) (hKb : Bornology.IsBounded K) (hK : Convex ℝ K)
    {x0 : E} (hx0 : x0 ∈ K) (hAK : A ⊆ K) (hAm : MeasurableSet A) {τ : ℝ} (hτ : 0 ≤ τ)
    (hseg : ∀ x ∈ K, volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ x0 + s • (x - x0) ∈ A} ≤
      ENNReal.ofReal τ) :
    μ A ≤ ENNReal.ofReal ((Module.finrank ℝ E) * τ) * μ K := by
  set K' : Set E := (fun y => x0 + y) ⁻¹' K with hK'
  set A' : Set E := (fun y => x0 + y) ⁻¹' A with hA'
  have hμK : μ K' = μ K := measure_preimage_add μ x0 K
  have hμA : μ A' = μ A := measure_preimage_add μ x0 A
  have hK'm : MeasurableSet K' := (measurable_const_add x0) hKm
  have hA'm : MeasurableSet A' := (measurable_const_add x0) hAm
  have hconv : Convex ℝ K' := hK.translate_preimage_right x0
  have h0K : (0 : E) ∈ K' := by simpa [hK'] using hx0
  have hA'K' : A' ⊆ K' := fun y hy => hAK hy
  obtain ⟨R, hR⟩ := hKb.subset_closedBall x0
  have hRK : ∀ y ∈ K', ‖y‖ ≤ R := by
    intro y hy
    have := hR hy
    simpa [mem_closedBall, dist_eq_norm] using this
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rw [← hμA, ← hμK]
  have e1 : μ A' = ∫⁻ x, A'.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
    rw [lintegral_indicator_const hA'm, one_mul]
  have e2 : μ K' = ∫⁻ x, K'.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
    rw [lintegral_indicator_const hK'm, one_mul]
  rw [e1, e2, lintegral_polar μ _ (measurable_const.indicator hA'm),
    lintegral_polar μ _ (measurable_const.indicator hK'm), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  rw [radial_indicator_lintegral _ hA'm, radial_indicator_lintegral _ hK'm]
  have hmN : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := Nat.sub_add_cancel hpos
  have hcast : (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast hmN
  have := ray_lemma (Module.finrank ℝ E - 1) (Rk := {r : ℝ | 0 < r ∧ r • θ.1 ∈ K'})
    (Ra := {r : ℝ | 0 < r ∧ r • θ.1 ∈ A'}) hτ (fun r hr => hr.1) ?_ ?_ ?_ ?_ ?_
  · rwa [hcast] at this
  · intro r hr r' hr'
    refine ⟨hr'.1, ?_⟩
    have hrpos : 0 < r := hr.1
    have h := hconv hr.2 h0K (div_nonneg hr'.1.le hrpos.le) (sub_nonneg.mpr ((div_le_one hrpos).mpr hr'.2))
      (by ring : r' / r + (1 - r' / r) = 1)
    simpa [smul_smul, div_mul_cancel₀ _ hrpos.ne'] using h
  · refine ⟨R, fun r hr => ?_⟩
    have := hRK _ hr.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, mem_sphere_zero_iff_norm.mp θ.2, mul_one] at this
    exact this
  · exact fun r hr => ⟨hr.1, hA'K' hr.2⟩
  · exact (measurableSet_Ioi (a := (0 : ℝ))).inter
      (((measurable_id : Measurable (fun r : ℝ => r)).smul_const θ.1) hA'm)
  · intro r1 hr1
    have hx : x0 + r1 • θ.1 ∈ K := hr1.2
    have hs := hseg _ hx
    have hr1pos : 0 < r1 := hr1.1
    calc volume ({r : ℝ | 0 < r ∧ r • θ.1 ∈ A'} ∩ Ioc 0 r1)
        ≤ volume ((fun r : ℝ => r1⁻¹ * r) ⁻¹'
            {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ x0 + s • ((x0 + r1 • θ.1) - x0) ∈ A}) := by
          refine measure_mono fun r hr => ?_
          obtain ⟨⟨hr0, hrA⟩, _, hrle⟩ := hr
          refine ⟨⟨by positivity, ?_⟩, ?_⟩
          · rw [inv_mul_le_iff₀ hr1pos]; linarith
          · simp only [add_sub_cancel_left, smul_smul]
            have : r1⁻¹ * r * r1 = r := by field_simp
            rw [this]; exact hrA
      _ = ENNReal.ofReal |(r1⁻¹)⁻¹| * volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
            x0 + s • ((x0 + r1 • θ.1) - x0) ∈ A} := Real.volume_preimage_mul_left (by positivity) _
      _ ≤ ENNReal.ofReal r1 * ENNReal.ofReal τ := by
          rw [inv_inv, abs_of_pos hr1pos]; gcongr
      _ = ENNReal.ofReal (τ * r1) := by
          rw [← ENNReal.ofReal_mul hr1pos.le, mul_comm]

end

end CarberyWright
end
end Gaussian
