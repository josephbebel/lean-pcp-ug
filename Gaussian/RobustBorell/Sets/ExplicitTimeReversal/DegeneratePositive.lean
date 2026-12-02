import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Payload
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Helpers

/-!
# The time-reversal witness for a constant approximant in positive dimension

If `P_{t₀} 1_A` is `L²`-close to a constant `Φ(m)`, then it is close to the constant `γ(A)`, and
by the partial pull-back inequality so is `P_t 1_A` at the base time `t = -log ρ`. This bounds the
noise stability of `A` at correlation `ρ`, which gives the third case of the time-reversal
witness (small noise stability), with the halfspace `{x₀ ≥ b}` of measure `γ(A)` as witness.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- `ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ` in dimension `n' + 1`, when `P_{t₀} 1_A` is
within `section6PaperEcloseExpr ηreg ρ t₀ r δ'` in `L²` of a constant `Φ(m)`. The witness is the
third case: `S_ρ(A) ≤ J(μ, μ; ρ) + εcloseTR` with `εcloseTR = (2E)^(1/(1+α))`, where `E` is that
`L²` bound. -/
theorem explicitTimeReversalWitness_of_zeroSlope_succ_of_mean
    {n' : ℕ}
    (μ α : ℝ) (hμ : 0 < μ ∧ μ < 1) (hα : 0 < α)
    (A : Set (Fin (Nat.succ n') → ℝ))
    (hA : MeasurableSet A)
    (hμA : gaussianMeasure' (Nat.succ n') A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ)
    (η ηreg : ℝ)
    (f : (Fin (Nat.succ n') → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := Nat.succ n') A)
    (t₀ r δ' m : ℝ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (gAff : (Fin (Nat.succ n') → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff_const : gAff = fun _ : Fin (Nat.succ n') → ℝ => stdNormalCDF m)
    (hL2_aff :
      gaussianL2Distance' (Nat.succ n') (ornsteinUhlenbeck' (Nat.succ n') t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ') :
    ExplicitTimeReversalWitnessOfMean (n := Nat.succ n') A μ ρ α t₀ η δ := by
  let i0 : Fin (Nat.succ n') := 0
  let a0 : Fin (Nat.succ n') → ℝ := fun i => if i = i0 then 1 else 0
  let b0 : ℝ := Section6.meanMatchedThreshold (n := Nat.succ n') a0 μ
  let s0 : ℝ := 0
  have hσ_pos : 0 < ∑ i : Fin (Nat.succ n'), (a0 i) ^ 2 := by
    classical
    have : (a0 i0) ^ 2 = 1 := by simp [a0, i0]
    have hmem : i0 ∈ (Finset.univ : Finset (Fin (Nat.succ n'))) := Finset.mem_univ _
    have hle : (a0 i0) ^ 2 ≤ ∑ i : Fin (Nat.succ n'), (a0 i) ^ 2 := by
      simpa using Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
    have : (1 : ℝ) ≤ ∑ i : Fin (Nat.succ n'), (a0 i) ^ 2 := by
      simpa [this] using hle
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) this
  have hμB0 :
      gaussianMeasure' (Nat.succ n') ({x : Fin (Nat.succ n') → ℝ | ∑ i, a0 i * x i ≥ b0}) = μ := by
    simpa [b0, section6TargetHalfspace] using
      (Section6.gaussianMeasure'_meanMatched_halfspace (n := Nat.succ n')
        (a := a0) (m := μ) hσ_pos hμ.1 hμ.2)
  let Eclose0 : ℝ := section6PaperEcloseExpr ηreg ρ t₀ r δ'
  have hEclose0_nonneg : 0 ≤ Eclose0 := by
    simpa [Eclose0] using section6PaperEcloseExpr_nonneg ηreg ρ t₀ r δ'
  have hclose_t0_mu :
      l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') t₀ (gaussianIndicator (n := Nat.succ n') A))
          (fun _ => μ) ≤
        2 * Eclose0 := by
    have hL2_aff' :
        l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') t₀ (gaussianIndicator (n := Nat.succ n') A)) gAff ≤ Eclose0 := by
      simpa [hf_def, Eclose0, section6PaperEcloseExpr, l2Dist] using hL2_aff
    simpa using close_const_t0_of_l2_close_const_model_of_mean
      (n := Nat.succ n') (A := A) hA hμA t₀ Eclose0 (stdNormalCDF m) ht0pos.le gAff
      hgAff_const hgAff01 hgAff_meas hL2_aff'
  have hclose_base_mu :
      l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') (section6_paperBaseTime ρ)
            (gaussianIndicator (n := Nat.succ n') A))
          (fun _ => μ) ≤
        (2 * Eclose0) ^ (1 / (1 + α)) := by
    have ht0_le : t₀ ≤ (1 + α) * section6_paperBaseTime ρ := ht₀.2.le
    simpa using close_const_base_of_close_t0_of_mean
      (n := Nat.succ n') (f := gaussianIndicator (n := Nat.succ n') A)
      (μ := μ) (tBase := section6_paperBaseTime ρ) (t₀ := t₀) (α := α)
      (E := 2 * Eclose0) (measurable_gaussianIndicator (n := Nat.succ n') A hA)
      (gaussianIndicator_range01 (n := Nat.succ n') A)
      ⟨hμ.1.le, hμ.2.le⟩
      (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
      ht0pos ht₀.1 hα ht0_le hclose_t0_mu
  let εcloseTR : ℝ :=
    (2 * Eclose0) ^ (1 / (1 + α))
  have hclose_base_mu' :
      l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') (section6_paperBaseTime ρ)
            (gaussianIndicator (n := Nat.succ n') A))
          (fun _ => μ) ≤ εcloseTR := by
    simpa [εcloseTR] using hclose_base_mu
  have hstab_le :
      gaussianNoiseStabilitySet (n := Nat.succ n') A ρ ≤ borellJ μ μ ρ + εcloseTR := by
    simpa [εcloseTR]
      using gaussianNoiseStabilitySet_le_borellJ_add_l2Dist_to_const_baseTime
        (n := Nat.succ n') (A := A) hA hμA hμ ρ hρ hclose_base_mu'
  have hsymm_le_one :
      gaussianMeasure' (Nat.succ n')
          (symmDiff A ({x : Fin (Nat.succ n') → ℝ | ∑ i, a0 i * x i ≥ b0})) ≤ 1 :=
    gaussianMeasure'_le_one (n := Nat.succ n') _
  refine ⟨a0, b0, s0, εcloseTR, ht₀.1, ht₀.2, le_rfl, hμB0, ?_⟩
  exact Or.inr (Or.inr ⟨hstab_le, hsymm_le_one⟩)

/-- `ExplicitTimeReversalWitness A ρ α t₀ η δ` in dimension `n' + 1` for `γ(A) = 1/2`, when
`P_{t₀} 1_A` is within `section6PaperEcloseExpr ηreg ρ t₀ r δ'` in `L²` of a constant `Φ(m)`. The
witness is the halfspace `{x₀ ≥ 0}` with `s = 0`, in the third case
`S_ρ(A) ≤ 1/4 + εcloseTR / 2`. -/
theorem explicitTimeReversalWitness_of_zeroSlope_succ
    {n' : ℕ}
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin (Nat.succ n') → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' (Nat.succ n') A = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ)
    (η ηreg : ℝ) (hηreg_def : ηreg = min η (1 / 4 : ℝ))
    (f : (Fin (Nat.succ n') → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := Nat.succ n') A)
    (t₀ r δ' Δ m : ℝ)
    (hr : section6_paperR ρ = r)
    (hΔ : section6_paperDelta α ρ δ η = Δ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (gAff : (Fin (Nat.succ n') → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff_const : gAff = fun _ : Fin (Nat.succ n') → ℝ => stdNormalCDF m)
    (hL2_aff :
      gaussianL2Distance' (Nat.succ n') (ornsteinUhlenbeck' (Nat.succ n') t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (hδ'_explicit :
      δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r (section6_paperBaseTime ρ) ηreg Δ) :
    ExplicitTimeReversalWitness (n := Nat.succ n') A ρ α t₀ η δ := by
  let i0 : Fin (Nat.succ n') := 0
  let a0 : Fin (Nat.succ n') → ℝ := fun i => if i = i0 then 1 else 0
  let b0 : ℝ := 0
  have hσ_pos : 0 < ∑ i : Fin (Nat.succ n'), (a0 i) ^ 2 := by
    classical
    have : (a0 i0) ^ 2 = 1 := by simp [a0, i0]
    have hmem : i0 ∈ (Finset.univ : Finset (Fin (Nat.succ n'))) := Finset.mem_univ _
    have hle : (a0 i0) ^ 2 ≤ ∑ i : Fin (Nat.succ n'), (a0 i) ^ 2 := by
      simpa using Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
    have : (1 : ℝ) ≤ ∑ i : Fin (Nat.succ n'), (a0 i) ^ 2 := by
      simpa [this] using hle
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) this
  have hμB0 :
      gaussianMeasure' (Nat.succ n') ({x : Fin (Nat.succ n') → ℝ | ∑ i, a0 i * x i ≥ b0}) =
        (1 / 2 : ℝ) := by
    have hmeas :=
      GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := Nat.succ n')
        (a := a0) (b := b0) hσ_pos
    have hhalf : (1 : ℝ) - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) := by norm_num
    simpa [GaussianHalfspace.linearForm, GaussianHalfspace.sigma, b0, stdNormalCDF_zero, hhalf]
      using hmeas
  let Eclose0 : ℝ := section6PaperEcloseExpr ηreg ρ t₀ r δ'
  have hEclose0_nonneg : 0 ≤ Eclose0 := by
    simpa [Eclose0] using section6PaperEcloseExpr_nonneg ηreg ρ t₀ r δ'
  have hclose_t0_half :
      l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') t₀ (gaussianIndicator (n := Nat.succ n') A))
          (fun _ => (1 / 2 : ℝ)) ≤
        2 * Eclose0 := by
    have hL2_aff' :
        l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') t₀ (gaussianIndicator (n := Nat.succ n') A)) gAff ≤ Eclose0 := by
      simpa [hf_def, Eclose0, section6PaperEcloseExpr, l2Dist] using hL2_aff
    simpa using close_const_half_t0_of_l2_close_const_model
      (n := Nat.succ n') (A := A) hA hμ t₀ Eclose0 (stdNormalCDF m) ht0pos.le gAff
      hgAff_const hgAff01 hgAff_meas hL2_aff'
  have hclose_base_half :
      l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') (section6_paperBaseTime ρ)
            (gaussianIndicator (n := Nat.succ n') A))
          (fun _ => (1 / 2 : ℝ)) ≤
        (2 * Eclose0) ^ (1 / (1 + α)) := by
    have ht0_le : t₀ ≤ (1 + α) * section6_paperBaseTime ρ := ht₀.2.le
    have hbase' := close_const_half_base_of_close_t0
      (n := Nat.succ n') (f := gaussianIndicator (n := Nat.succ n') A)
      (tBase := section6_paperBaseTime ρ) (t₀ := t₀) (α := α)
      (E := 2 * Eclose0) (measurable_gaussianIndicator (n := Nat.succ n') A hA)
      (gaussianIndicator_range01 (n := Nat.succ n') A)
      (by simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2)
      ht0pos ht₀.1 hα ht0_le hclose_t0_half
    simpa using hbase'
  let s0 : ℝ := 0
  let εcloseTR : ℝ :=
    section6SameTimePrefactor t₀ s0 α *
      section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ
  have hclose_base_half' :
      l2Dist (n := Nat.succ n')
          (ornsteinUhlenbeck' (Nat.succ n') (section6_paperBaseTime ρ)
            (gaussianIndicator (n := Nat.succ n') A))
          (fun _ => (1 / 2 : ℝ)) ≤ εcloseTR := by
    have hEclose_def : Eclose0 = section6_paperMomentEclose ηreg ρ t₀ r δ' := by
      simpa [Eclose0] using section6PaperEcloseExpr_eq_paperMomentEclose ηreg ρ t₀ r δ'
    simpa [εcloseTR, s0, section6SameTimePrefactor]
      using close_const_half_le_explicit_sameTimeWitnessKminMixed
        (n := Nat.succ n') (f := gaussianIndicator (n := Nat.succ n') A)
        (tBase := section6_paperBaseTime ρ) (α := α)
        (η := η) (ηreg := ηreg) (ρ := ρ) (t₀ := t₀) (r := r)
        (δ := δ) (Δ := Δ) (δ' := δ') (Eclose := Eclose0)
        hα hδ'_explicit hEclose_def hEclose0_nonneg hηreg_def
        rfl hr hΔ hclose_base_half
  have hstab_le :
      gaussianNoiseStabilitySet (n := Nat.succ n') A ρ ≤ (1 / 4 : ℝ) + εcloseTR / 2 := by
    simpa using
      gaussianNoiseStabilitySet_le_quarter_add_half_mul_l2Dist_to_const_half_baseTime
        (n := Nat.succ n') (A := A) hA hμ ρ hρ εcloseTR hclose_base_half'
  have hsymm_le_one :
      gaussianMeasure' (Nat.succ n')
          (symmDiff A ({x : Fin (Nat.succ n') → ℝ | ∑ i, a0 i * x i ≥ b0})) ≤ 1 :=
    gaussianMeasure'_le_one (n := Nat.succ n') _
  refine ⟨a0, b0, s0, εcloseTR, ht₀.1, ht₀.2, le_rfl, ?_, rfl, ?_⟩
  · simpa using hμB0
  · exact Or.inr (Or.inr ⟨hstab_le, hsymm_le_one⟩)

end

end Gaussian.RobustBorell
