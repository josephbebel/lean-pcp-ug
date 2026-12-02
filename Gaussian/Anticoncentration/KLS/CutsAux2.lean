import Mathlib

/-!
# Analytic lemmas for hyperplane cuts

Continuity of halfspace integrals in a parameter when the boundary slice is null, the barycenter
`bary` and the formula `∫ ℓ dν = ℓ (bary ν)` for linear functionals, positivity of both halfspaces
through the barycenter, the characterization of a probability measure carried by one point as a
Dirac mass, and a pair of linear functionals separating two linearly independent vectors.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Filter Topology

noncomputable section

variable {n : ℕ}

/-- `θ ↦ ∫_{q θ ≥ 0} u dν` is continuous at `θ₀` when the slice `{q θ₀ = 0}` is `ν`-null. -/
theorem continuousAt_setIntegral_nonneg {ι : Type*} [TopologicalSpace ι]
    [FirstCountableTopology ι] {ν : Measure (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hu : Integrable u ν) (q : ι → (Fin n → ℝ) → ℝ) (hq : ∀ θ, Continuous (q θ))
    (hq' : ∀ a, Continuous fun θ => q θ a) (θ₀ : ι) (hnull : ν {a | q θ₀ a = 0} = 0) :
    ContinuousAt (fun θ => ∫ a in {a | 0 ≤ q θ a}, u a ∂ν) θ₀ := by
  have hmeas : ∀ θ, MeasurableSet {a | 0 ≤ q θ a} := fun θ =>
    (isClosed_le continuous_const (hq θ)).measurableSet
  have e : (fun θ => ∫ a in {a | 0 ≤ q θ a}, u a ∂ν) =
      fun θ => ∫ a, {a | 0 ≤ q θ a}.indicator u a ∂ν := by
    funext θ; rw [integral_indicator (hmeas θ)]
  rw [e]
  refine continuousAt_of_dominated (bound := fun a => ‖u a‖) ?_ ?_ hu.norm ?_
  · exact Eventually.of_forall fun θ => hu.1.indicator (hmeas θ)
  · exact Eventually.of_forall fun θ => Eventually.of_forall fun a => norm_indicator_le_norm_self _ _
  · have hae : ∀ᵐ a ∂ν, a ∉ {a | q θ₀ a = 0} := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hae] with a ha
    have ha' : q θ₀ a ≠ 0 := ha
    rcases lt_or_gt_of_ne ha' with h | h
    · have hev : ∀ᶠ θ in 𝓝 θ₀, q θ a < 0 := (hq' a).continuousAt.eventually (gt_mem_nhds h)
      refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hev] with θ hθ
      simp [Set.indicator, not_le.mpr hθ]
    · have hev : ∀ᶠ θ in 𝓝 θ₀, 0 < q θ a := (hq' a).continuousAt.eventually (lt_mem_nhds h)
      refine ContinuousAt.congr (f := fun _ => u a) continuousAt_const ?_
      filter_upwards [hev] with θ hθ
      simp [Set.indicator, hθ.le]

/-- The barycenter of a measure on `ℝⁿ`, coordinatewise. -/
def bary (ν : Measure (Fin n → ℝ)) : Fin n → ℝ := fun i => ∫ a, a i ∂ν

theorem linear_apply_eq_sum (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : Fin n → ℝ, ∀ x, ℓ x = ∑ i, x i * c i :=
  ⟨fun i => ℓ (fun j => if i = j then 1 else 0), fun x => by
    have := LinearMap.pi_apply_eq_sum_univ ℓ x
    simpa only [smul_eq_mul] using this⟩

theorem integrable_linear {ν : Measure (Fin n → ℝ)}
    (hint : ∀ i, Integrable (fun a : Fin n → ℝ => a i) ν) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    Integrable (fun a => ℓ a) ν := by
  obtain ⟨c, hc⟩ := linear_apply_eq_sum ℓ
  have : (fun a => ℓ a) = fun a => ∑ i, a i * c i := funext hc
  rw [this]
  exact integrable_finsetSum _ (fun i _ => (hint i).mul_const _)

theorem integral_linear_eq_bary {ν : Measure (Fin n → ℝ)}
    (hint : ∀ i, Integrable (fun a : Fin n → ℝ => a i) ν) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∫ a, ℓ a ∂ν = ℓ (bary ν) := by
  obtain ⟨c, hc⟩ := linear_apply_eq_sum ℓ
  have : (fun a => ℓ a) = fun a => ∑ i, a i * c i := funext hc
  rw [this, integral_finsetSum _ (fun i _ => (hint i).mul_const _), hc (bary ν)]
  simp [bary, integral_mul_const]

/-- Both closed halfspaces through the barycenter have positive mass when the slice is null. -/
theorem pos_halfspaces_bary {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hint : ∀ i, Integrable (fun a : Fin n → ℝ => a i) ν) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hnull : ν {a | ℓ a = ℓ (bary ν)} = 0) :
    0 < ν {a | ℓ (bary ν) ≤ ℓ a} ∧ 0 < ν {a | ℓ a ≤ ℓ (bary ν)} := by
  have hc : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hℓi : Integrable (fun a => ℓ a) ν := integrable_linear hint ℓ
  have hm := integral_linear_eq_bary hint ℓ
  set m := ℓ (bary ν)
  have key : ∀ (f : (Fin n → ℝ) → ℝ), Integrable f ν → ∫ a, f a ∂ν = 0 →
      (∀ᵐ a ∂ν, 0 ≤ f a) → ∀ᵐ a ∂ν, f a = 0 := fun f hf h0 hnn => by
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hf).mp h0
    exact this
  have hne : ∀ᵐ a ∂ν, ℓ a ≠ m := by
    have := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [this] with a ha using ha
  constructor
  · by_contra hcon
    have h0 : ν {a | m ≤ ℓ a} = 0 := le_antisymm (not_lt.mp hcon) bot_le
    have hlt : ∀ᵐ a ∂ν, ℓ a < m := by
      have : ∀ᵐ a ∂ν, a ∉ {a | m ≤ ℓ a} := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with a ha using not_le.mp ha
    have hz := key (fun a => m - ℓ a) ((integrable_const m).sub hℓi) (by
      rw [integral_sub (integrable_const m) hℓi, hm]; simp) (by
      filter_upwards [hlt] with a ha using by simpa using ha.le)
    have : ∀ᵐ a ∂ν, False := by
      filter_upwards [hz, hlt] with a h1 h2 using by linarith
    have := (ae_iff.mp this)
    simp at this
  · by_contra hcon
    have h0 : ν {a | ℓ a ≤ m} = 0 := le_antisymm (not_lt.mp hcon) bot_le
    have hlt : ∀ᵐ a ∂ν, m < ℓ a := by
      have : ∀ᵐ a ∂ν, a ∉ {a | ℓ a ≤ m} := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with a ha using not_le.mp ha
    have hz := key (fun a => ℓ a - m) (hℓi.sub (integrable_const m)) (by
      rw [integral_sub hℓi (integrable_const m), hm]; simp) (by
      filter_upwards [hlt] with a ha using by simpa using ha.le)
    have : ∀ᵐ a ∂ν, False := by
      filter_upwards [hz, hlt] with a h1 h2 using by linarith
    have := (ae_iff.mp this)
    simp at this

/-- A probability measure carried by a single point is a Dirac mass. -/
theorem eq_dirac_of_compl_null {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν] {p : Fin n → ℝ}
    (h : ν ({p} : Set (Fin n → ℝ))ᶜ = 0) : ν = Measure.dirac p := by
  have h1 : ν {p} = 1 := by
    have := measure_add_measure_compl (μ := ν) (measurableSet_singleton p)
    rw [h, add_zero] at this
    rw [this]; exact measure_univ
  ext A hA
  by_cases hp : p ∈ A
  · rw [Measure.dirac_apply_of_mem hp]
    refine le_antisymm prob_le_one ?_
    calc (1 : ENNReal) = ν {p} := h1.symm
      _ ≤ ν A := measure_mono (Set.singleton_subset_iff.mpr hp)
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem hp]
    refine measure_mono_null (t := ({p} : Set (Fin n → ℝ))ᶜ) ?_ h
    intro x hx hxp
    exact hp (by rw [Set.mem_singleton_iff] at hxp; rw [← hxp]; exact hx)

/-- The two closed halves of a continuous function with null zero set split the integral. -/
theorem integral_halves {ν : Measure (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} (hu : Integrable u ν)
    (q : (Fin n → ℝ) → ℝ) (hq : Continuous q) (hnull : ν {a | q a = 0} = 0) :
    (∫ a in {a | 0 ≤ q a}, u a ∂ν) + ∫ a in {a | q a ≤ 0}, u a ∂ν = ∫ a, u a ∂ν := by
  have hm : MeasurableSet {a | 0 ≤ q a} := (isClosed_le continuous_const hq).measurableSet
  have h1 := integral_add_compl hm hu
  have hae : {a | q a ≤ 0} =ᵐ[ν] ({a | 0 ≤ q a}ᶜ : Set (Fin n → ℝ)) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hnull
      intro a ha
      have h1 : q a ≤ 0 := ha.1
      have h2 : ¬ ¬ (0 ≤ q a) := ha.2
      exact le_antisymm h1 (not_not.mp h2)
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      intro a ha
      have h1 : ¬ 0 ≤ q a := ha.1
      have h2 : ¬ q a ≤ 0 := ha.2
      exact absurd (not_le.mp h2).le h1
  rw [setIntegral_congr_set hae, add_comm]
  rw [add_comm]; exact h1

/-- For `a ≠ 0` and `b ∉ span {a}` there are linear functionals `ℓ₁, ℓ₂` with
`ℓ₁ a ≠ 0`, `ℓ₁ b = 0`, `ℓ₂ b ≠ 0` and `ℓ₂ a = 0`. -/
theorem exists_two_functionals (a b : Fin n → ℝ) (ha : a ≠ 0)
    (hb : b ∉ Submodule.span ℝ {a}) :
    ∃ ℓ₁ ℓ₂ : (Fin n → ℝ) →ₗ[ℝ] ℝ, ℓ₁ a ≠ 0 ∧ ℓ₁ b = 0 ∧ ℓ₂ b ≠ 0 ∧ ℓ₂ a = 0 := by
  have ha' : a ∉ Submodule.span ℝ {b} := by
    intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have ht0 : t ≠ 0 := by
      rintro rfl; simp at ht; exact ha ht.symm
    apply hb
    refine Submodule.mem_span_singleton.mpr ⟨t⁻¹, ?_⟩
    rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  obtain ⟨ℓ₁, h1, h1'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha' inferInstance
  obtain ⟨ℓ₂, h2, h2'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  refine ⟨ℓ₁, ℓ₂, h1, ?_, h2, ?_⟩
  · have : ℓ₁ b ∈ (Submodule.span ℝ {b}).map ℓ₁ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self b)
    rw [h1'] at this; simpa using this
  · have : ℓ₂ a ∈ (Submodule.span ℝ {a}).map ℓ₂ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    rw [h2'] at this; simpa using this

theorem setIntegral_eq_integral_of_compl_null {ν : Measure (Fin n → ℝ)} {A : Set (Fin n → ℝ)}
    (h : ν Aᶜ = 0) (u : (Fin n → ℝ) → ℝ) : ∫ a in A, u a ∂ν = ∫ a, u a ∂ν := by
  rw [Measure.restrict_eq_self_of_ae_mem]
  exact mem_ae_iff.mpr h

theorem setIntegral_eq_zero_of_null {ν : Measure (Fin n → ℝ)} {A : Set (Fin n → ℝ)}
    (h : ν A = 0) (u : (Fin n → ℝ) → ℝ) : ∫ a in A, u a ∂ν = 0 := by
  rw [Measure.restrict_eq_zero.mpr h]; simp

end

end CarberyWright
end
end Gaussian
