import Gaussian.KindlerODonnell.Subadditivity
import Gaussian.KindlerODonnell.HermiteFormula
import Gaussian.KindlerODonnell.LedouxTools
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Kindler–O'Donnell §2.3 and Appendix A: Gaussian surface area

This file defines the two notions of Gaussian surface area used in Kindler–O'Donnell, *Gaussian
noise sensitivity and Fourier tails*, proves the Gaussian isoperimetric inequality for volume-½
sets from Theorem 2.5, and proves Ledoux's comparison between the two notions (Theorem A.1).

## Main definitions and results

* Definition (1): `gaussMinkowski d A = γ⁺(A) = liminf_{δ→0⁺} (γ(A^{+δ}) - γ(A))/δ ∈ [0, ∞]`
  (with `A^{+δ}` the open `δ`-thickening).
* Definition (2): `surf d A = √(π/2) · limsup_{ε→0⁺} RS_A(ε)/ε ∈ [0, ∞]`.
* Gaussian Isoperimetric Inequality for volume-½ sets, via Theorem 2.5 with `ℓ → ∞`:
  `surf_ge_of_vol_half` (`surf A ≥ 1/√(2π)`).
* Appendix A, final note: `RS_f` is monotone on `[0, π/2]` (`rotSens_monotoneOn`), and the
  `limsup` in (2) is a limit (`tendsto_rotSensSet_div`).
* Theorem A.1 (Ledoux [17, Prop. 8.5], extended to Borel sets in [18]), for every measurable `A`
  and every `ε > 0`: `ledoux_surf_le_gaussMinkowski`, via the rotation argument of
  `Gaussian.KindlerODonnell.LedouxTools`. It is not used by any other result of the paper; it
  only justifies that `surf` is a formally stronger notion than `γ⁺`. `γ⁺` uses the Euclidean
  thickening (`euclidThickening`), as in the paper.

## Implementation notes

Monotonicity comes from formula (3) (`rotSens_eq_tsum`, in
`Gaussian.KindlerODonnell.HermiteFormula`): for `ε ∈ [0, π/2]`, `cos ε ∈ [0, 1]` is decreasing,
so each `1 - cos^j ε` is increasing. The limit claim is a Fekete-type argument: `RS_f` is
subadditive (`rotSens_sum_le`) and monotone on `[0, π/2]`, so
`lim_{ε→0⁺} RS(ε)/ε = sup_{ε ∈ (0, π/2)} RS(ε)/ε`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- Definition (2): the Gaussian surface area via rotation sensitivity,
`surf(A) = √(π/2) · limsup_{ε → 0⁺} RS_A(ε)/ε`, valued in `[0, ∞]`. -/
def surf (d : ℕ) (A : Set (Fin d → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
    limsup (fun ε : ℝ => ENNReal.ofReal (rotSensSet d A ε / ε)) (𝓝[>] (0 : ℝ))

/-- Definition (1): Gaussian Minkowski content
`γ⁺(A) = liminf_{δ → 0⁺} (γ(A^{+δ}) - γ(A))/δ`, valued in `[0, ∞]`, where `A^{+δ}` is the
**Euclidean** open `δ`-thickening (`euclidThickening`; the ambient `Fin d → ℝ` carries the sup
metric, whose thickening is larger and would give a weaker `γ⁺`). -/
def gaussMinkowski (d : ℕ) (A : Set (Fin d → ℝ)) : ℝ≥0∞ :=
  liminf (fun δ : ℝ =>
      (_root_.gaussianPi d (euclidThickening d δ A) - _root_.gaussianPi d A) / ENNReal.ofReal δ)
    (𝓝[>] (0 : ℝ))

/-- Appendix A: `RS_f` is monotone on `[0, π/2]` for Boolean-valued measurable `f`. -/
theorem rotSens_monotoneOn (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) :
    MonotoneOn (rotSens d f) (Set.Icc 0 (Real.pi / 2)) := by
  have hL2 : MemLp f 2 (_root_.gaussianPi d) :=
    MemLp.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rcases hb x with h | h <;> simp [h])
  have hsum : Summable (hermiteWeight d f) := (tsum_hermiteWeight d f hL2).summable
  have hW := hermiteWeight_nonneg d f
  -- each summand `(1 - c^j) W^j` with `c ∈ [0, 1]` is summable (dominated by `W^j`)
  have hsumc : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      Summable (fun j : ℕ => (1 - c ^ j) * hermiteWeight d f j) := fun c hc0 hc1 =>
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (by linarith [pow_le_one₀ hc0 hc1 (n := j)]) (hW j))
      (fun j => by nlinarith [pow_nonneg hc0 j, hW j]) hsum
  intro x hx y hy hxy
  rw [rotSens_eq_tsum d f hf hb x, rotSens_eq_tsum d f hf hb y]
  have hpi := Real.pi_pos
  have hcy0 : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hy.2⟩
  have hcyx : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2]) hxy
  have hcx0 : 0 ≤ Real.cos x := hcy0.trans hcyx
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Summable.tsum_le_tsum (fun j => ?_) (hsumc _ hcx0 (Real.cos_le_one x))
    (hsumc _ hcy0 (Real.cos_le_one y))
  exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hcy0 hcyx j]) (hW j)

private lemma measurable_pmIndicator' {d : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measurable (pmIndicator A) :=
  Measurable.ite hA measurable_const measurable_const

/-- Fekete-type lower bound: for `0 < t < π/2` and `0 < ε < π/2 - t`,
`RS_A(t)/(t + ε) ≤ RS_A(ε)/ε` (monotonicity + subadditivity, with `ℓ = ⌈t/ε⌉`). -/
private lemma rotSensSet_div_lower (d : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (t : ℝ) (ht0 : 0 < t) (ε : ℝ) (hε0 : 0 < ε) (hεt : ε < Real.pi / 2 - t) :
    rotSensSet d A t / (t + ε) ≤ rotSensSet d A ε / ε := by
  unfold rotSensSet
  have hmeas := measurable_pmIndicator' hA
  have hbool := isBooleanValued_pmIndicator A
  set ℓ := ⌈t / ε⌉₊ with hℓdef
  have hℓ1 : t / ε ≤ ℓ := Nat.le_ceil _
  have hℓ2 : (ℓ : ℝ) < t / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : t ≤ ℓ * ε := by rwa [div_le_iff₀ hε0] at hℓ1
  have h2 : ℓ * ε < t + ε := by
    have := mul_lt_mul_of_pos_right hℓ2 hε0
    rwa [add_mul, div_mul_cancel₀ _ hε0.ne', one_mul] at this
  have hℓpos : (0 : ℝ) < ℓ := lt_of_lt_of_le (div_pos ht0 hε0) hℓ1
  have hmono := rotSens_monotoneOn d (pmIndicator A) hmeas hbool
    ⟨ht0.le, by linarith⟩ ⟨by positivity, by linarith⟩ h1
  have hsub := rotSens_mul_le d (pmIndicator A) hmeas ε ℓ
  rw [one_div, inv_mul_le_iff₀ hℓpos] at hsub
  have h3 := hmono.trans hsub
  have hRS0 := rotSens_nonneg d (pmIndicator A) ε
  rw [div_le_div_iff₀ (by linarith) hε0]
  nlinarith [mul_le_mul_of_nonneg_right h3 hε0.le, mul_le_mul_of_nonneg_right h2.le hRS0]

/-- Appendix A: the `limsup` in the definition of `surf` is a limit.

This holds for every measurable `A` (the limit may be `∞`): by monotonicity on `[0, π/2]`
and subadditivity, `liminf_{ε→0⁺} RS(ε)/ε ≥ RS(t)/t` for every `t ∈ (0, π/2)`, while trivially
`limsup_{ε→0⁺} RS(ε)/ε ≤ sup_{t ∈ (0, π/2)} RS(t)/t`. -/
theorem tendsto_rotSensSet_div (d : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (rotSensSet d A ε / ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (limsup (fun ε : ℝ => ENNReal.ofReal (rotSensSet d A ε / ε)) (𝓝[>] (0 : ℝ)))) := by
  set g := fun ε : ℝ => ENNReal.ofReal (rotSensSet d A ε / ε) with hg
  set S := ⨆ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (rotSensSet d A t / t) with hS
  have hpi := Real.pi_pos
  have hlimsup : limsup g (𝓝[>] 0) ≤ S := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (Real.pi / 2) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [this] with ε hε
    exact le_iSup₂ (f := fun t (_ : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) =>
      ENNReal.ofReal (rotSensSet d A t / t)) ε hε
  have hliminf : S ≤ liminf g (𝓝[>] 0) := by
    refine iSup₂_le fun t ht => ?_
    have htend : Tendsto (fun ε => ENNReal.ofReal (rotSensSet d A t / (t + ε))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (rotSensSet d A t / t))) := by
      apply ENNReal.tendsto_ofReal
      have : Tendsto (fun ε : ℝ => rotSensSet d A t / (t + ε)) (𝓝 0)
          (𝓝 (rotSensSet d A t / (t + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using ht.1.ne')
      simpa using this.mono_left nhdsWithin_le_nhds
    rw [← htend.liminf_eq]
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (Real.pi / 2 - t) :=
      Ioo_mem_nhdsGT (by linarith [ht.2])
    filter_upwards [this] with ε hε
    exact ENNReal.ofReal_le_ofReal (rotSensSet_div_lower d A hA t ht.1 ε hε.1 hε.2)
  have hle : liminf g (𝓝[>] 0) ≤ limsup g (𝓝[>] 0) := liminf_le_limsup
  exact tendsto_of_liminf_eq_limsup (le_antisymm hle (hlimsup.trans hliminf)) rfl

/-- `ε_ℓ = π/(2ℓ) → 0⁺`. -/
private lemma tendsto_pi_div_two_mul_nhdsGT :
    Tendsto (fun ℓ : ℕ => Real.pi / (2 * ℓ)) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)).congr' ?_
    filter_upwards with ℓ
    rw [div_div]
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hℓ)
    exact div_pos Real.pi_pos (mul_pos zero_lt_two hpos)

private lemma one_div_sqrt_two_pi_eq :
    1 / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) * (1 / Real.pi) := by
  have hpi := Real.pi_pos
  have h2 : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (Real.pi / 2) = Real.pi ^ 2 by ring,
      Real.sqrt_sq hpi.le]
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp
  linarith

/-- **Gaussian Isoperimetric Inequality, volume-½ case** (§2.3, via Theorem 2.5 with `ℓ → ∞`):
if `vol(A) = ½` then `surf(A) ≥ 1/√(2π)`. -/
theorem surf_ge_of_vol_half (d : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (hvol : gaussVol d A = 1 / 2) :
    ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) ≤ surf d A := by
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 / Real.pi) ≤ ENNReal.ofReal (rotSensSet d A ε / ε) := by
    apply tendsto_pi_div_two_mul_nhdsGT.frequently
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    apply ENNReal.ofReal_le_ofReal
    have h := rotSensSet_ge_of_vol_half d A hA hvol ℓ hℓ
    have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hεpos : 0 < Real.pi / (2 * ℓ) := div_pos Real.pi_pos (by positivity)
    rw [le_div_iff₀ hεpos]
    calc 1 / Real.pi * (Real.pi / (2 * ℓ)) = Real.pi / (2 * ℓ) / Real.pi := by ring
      _ ≤ _ := h
  have hls := le_limsup_of_frequently_le hfreq
  unfold surf
  rw [one_div_sqrt_two_pi_eq, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  gcongr

/-- **Theorem A.1 (Ledoux).** For a Borel set `A ⊆ ℝ^d` and `ε > 0`,
`√(π/2) · RS_A(ε)/ε ≤ γ⁺(A)`; taking the `limsup` as `ε → 0⁺` gives `surf(A) ≤ γ⁺(A)`.
The paper cites [17, Prop. 8.5] for sets with smooth boundary and [18] (personal communication,
via the method of [2, Thm 1.1]) for all Borel sets, and states the bound for `ε ∈ (0, π/2)`.
We prove it directly for every measurable `A` by the rotation argument of
`Gaussian.KindlerODonnell.LedouxTools`: with the Lipschitz cutoff
`f_δ = max 0 (1 - dist₂(·, A)/δ)`, `RS_A(ε) ≤ γ(A^{+δ} \ A) (ε √(2/π)/δ + 2)`
(`rotSensSet_le_thickening`), then `δ → 0⁺`. The argument does not need `ε < π/2`, so the
statement covers every `ε > 0`. The theorem is not used anywhere else in the paper. -/
theorem ledoux_surf_le_gaussMinkowski (d : ℕ) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (ε : ℝ) (hε0 : 0 < ε) :
    ENNReal.ofReal (Real.sqrt (Real.pi / 2) * (rotSensSet d A ε / ε)) ≤ gaussMinkowski d A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have h0 : rotSensSet d (∅ : Set (Fin d → ℝ)) ε = 0 := by
      simp [rotSensSet, rotSens, pmIndicator]
    simp [h0]
  set c := Real.sqrt (Real.pi / 2) * (rotSensSet d A ε / ε) with hc
  set κ := 2 * Real.sqrt (Real.pi / 2) / ε with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm Real.pi 2,
      div_self (by positivity), Real.sqrt_one]
  have key : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (c / (1 + κ * δ)) ≤
      (_root_.gaussianPi d (euclidThickening d δ A) - _root_.gaussianPi d A) / ENNReal.ofReal δ := by
    intro δ hδ
    set m := (_root_.gaussianPi d).real (euclidThickening d δ A \ A) with hm
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hRS := rotSensSet_le_thickening d hA hne hδ hε0
    have hreal : c / (1 + κ * δ) ≤ m / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ, hc, hκ]
      have h1 : Real.sqrt (Real.pi / 2) * (rotSensSet d A ε / ε) * δ ≤
          Real.sqrt (Real.pi / 2) * (m * (ε * Real.sqrt (2 / Real.pi) / δ + 2) / ε) * δ := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      field_simp
      linear_combination (m * ε) * hsq
    have hdiff : _root_.gaussianPi d (euclidThickening d δ A) - _root_.gaussianPi d A =
        ENNReal.ofReal m := by
      rw [hm, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
        measure_sdiff (subset_euclidThickening hδ) hA.nullMeasurableSet (measure_ne_top _ _)]
    rw [hdiff, ← ENNReal.ofReal_div_of_pos hδ]
    exact ENNReal.ofReal_le_ofReal hreal
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (c / (1 + κ * δ))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal c)) := by
    apply ENNReal.tendsto_ofReal
    have : Tendsto (fun δ : ℝ => c / (1 + κ * δ)) (𝓝 0) (𝓝 (c / (1 + κ * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id))
        (by simp)
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [← ht.liminf_eq, gaussMinkowski]
  exact liminf_le_liminf (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
    (by isBoundedDefault) (by isBoundedDefault)

end
end Gaussian.KindlerODonnell
