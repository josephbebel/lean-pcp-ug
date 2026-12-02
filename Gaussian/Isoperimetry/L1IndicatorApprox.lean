import Gaussian.NoiseStability.CompactSupport
import Gaussian.Calculus.Gradient.Continuity
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.Borell.J.Measurability
import Gaussian.Isoperimetry.SharedLemmas
import Gaussian.NoiseOp.L1Contraction

/-!
# `L¹` approximation of indicators by the Ornstein–Uhlenbeck semigroup

Limit lemmas for passing from the functional Borell inequality to sets:

* `ornsteinUhlenbeck'_tendsto_L1_at_zero`: strong continuity of the Ornstein–Uhlenbeck (O-U)
  semigroup on `L¹` at `t = 0`, for bounded measurable `f`;
* `clamp_mean_tendsto`, `noiseStability_clamp_tendsto`: for measurable `[0,1]`-valued `g`, the
  means and noise stabilities of the clamped functions `max δ (min (1-δ) g)` converge as `δ → 0`;
* `tendstoInMeasure_comp_of_l1_tendsto`: `L¹` convergence transfers to convergence in measure
  along a measure-preserving map;
* `contDiff3_affine_compactSupport_deriv_bounds`: uniform bounds on the first three derivatives
  of `a · s + b` for compactly supported `C³` `s`.

The file begins with elementary arithmetic inequalities used in these proofs.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ### Arithmetic helpers -/

lemma eps_div_three_pos (ε : ℝ) (hε : 0 < ε) : 0 < ε / 3 := by linarith

lemma exp_sq_le_one_of_neg (t : ℝ) (ht : 0 < t) :
    (Real.exp (-t)) ^ 2 ≤ 1 := by
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  have h0 : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
  simpa [pow_two] using mul_le_mul h2 h2 h0 (by linarith)

lemma eps_seq_pos (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by
  have : (0 : ℝ) < (k : ℝ) + 1 := by nlinarith
  exact one_div_pos.2 this

lemma delta_seq_pos (k : ℕ) : 0 < 1 / ((k : ℝ) + 4) := by
  have : (0 : ℝ) < (k : ℝ) + 4 := by nlinarith
  exact one_div_pos.2 this

lemma delta_seq_le_half (k : ℕ) : 1 / ((k : ℝ) + 4) ≤ 1 / 2 := by
  have hk : (2 : ℝ) ≤ (k : ℝ) + 4 := by nlinarith
  have hk' : (0 : ℝ) < 2 := by norm_num
  exact one_div_le_one_div_of_le hk' hk

lemma eta_pos_of_delta_pos (δ : ℝ) (hδ : 0 < δ) : 0 < δ / 2 := by linarith

lemma max_add_one_pos_of_nonneg (M : ℝ) (hM : 0 ≤ max M 0) : 0 < max M 0 + 1 := by linarith

lemma max_le_max_add_one (M : ℝ) : max M 0 ≤ max M 0 + 1 := by linarith

lemma max_add_one_le_mul_two (M : ℝ) (hM : 0 ≤ max M 0) :
    max M 0 + 1 ≤ (max M 0 + 1) * 2 := by nlinarith

lemma max_le_mul_two {α : Type*} [SeminormedAddCommGroup α] (M : ℝ) (hM : 0 ≤ max M 0)
    (y : α) (hy : (1 + ‖y‖ ^ (0 : ℝ)) = 2) :
    max M 0 ≤ (max M 0 + 1) * (1 + ‖y‖ ^ (0 : ℝ)) := by
  have h₁ : max M 0 ≤ max M 0 + 1 := max_le_max_add_one M
  have h₂ : max M 0 + 1 ≤ (max M 0 + 1) * 2 := max_add_one_le_mul_two M hM
  rw [hy]; linarith

lemma a_nonneg (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1/2) :
    0 ≤ (1 - 2 * δ) / (1 + δ) := by
  have hnum : 0 ≤ 1 - 2 * δ := by linarith
  have hden : 0 < 1 + δ := by linarith
  exact div_nonneg hnum (le_of_lt hden)

lemma a_le_one (δ : ℝ) (hδ : 0 < δ) :
    (1 - 2 * δ) / (1 + δ) ≤ 1 := by
  have hnum_le : 1 - 2 * δ ≤ 1 + δ := by linarith
  have hden : 0 < 1 + δ := by linarith
  exact (div_le_one hden).2 hnum_le

lemma one_sub_delta_pos (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1/2) : 0 < 1 - δ := by linarith

lemma delta_le_one_minus_delta (δ : ℝ) (hδ_half : δ ≤ 1/2) : δ ≤ 1 - δ := by linarith

lemma clamp_upper_bound (δ v : ℝ) (hδ_pos : 0 < δ) (hδ_half : δ < 1/2) :
    max δ (min (1 - δ) v) ≤ 1 := by
  apply max_le
  · linarith
  · have h : 1 - δ < 1 := by linarith
    exact le_trans (min_le_left _ _) (le_of_lt h)

lemma indicator_range01_arith (h : Bool) :
    (if h then (1 : ℝ) else 0) ≥ 0 ∧ (if h then (1 : ℝ) else 0) ≤ 1 := by
  cases h <;> simp

lemma abs_sub_le_one_of_01 (a b : ℝ) (ha1 : 0 ≤ a) (ha2 : a ≤ 1) (hb1 : 0 ≤ b) (hb2 : b ≤ 1) :
    |a - b| ≤ 1 := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith

lemma delta_seq_le_eps_seq (k : ℕ) : 1 / ((k : ℝ) + 4) ≤ 1 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by nlinarith
  have hk_le : (k : ℝ) + 1 ≤ (k : ℝ) + 4 := by linarith
  exact one_div_le_one_div_of_le hk_pos hk_le

lemma three_mul_delta_nonneg (δ : ℝ) (hδ : 0 < δ) : 0 ≤ 3 * δ := by nlinarith

lemma one_plus_delta_pos' (δ : ℝ) (hδ : 0 < δ) : 0 < 1 + δ := by linarith

lemma one_sub_delta_lt_one' (δ : ℝ) (hδ : 0 < δ) : 1 - δ < 1 := by linarith

lemma rho_sq_lt_one_of_bounds (ρ : ℝ) (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1) : ρ ^ 2 < 1 := by
  nlinarith

lemma one_sub_rho_sq_pos (ρ : ℝ) (hρ_sq_lt : ρ ^ 2 < 1) : 0 < 1 - ρ ^ 2 := by linarith

lemma norm_01_abs_le (v : ℝ) (hv1 : 0 ≤ v) (hv2 : v ≤ 1) : |v| ≤ 1 := by
  rw [abs_of_nonneg hv1]; exact hv2

lemma norm_sub_le_two_mul (a b M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖a - b‖ ≤ 2 * M := by
  calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ M + M := by linarith
    _ = 2 * M := by ring

lemma abs_add_le_l1_approximation (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  simpa [Real.norm_eq_abs] using (norm_add_le a b)

lemma abs_a_expr_le_one (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    |(1 - 2 * δ) / (1 + δ)| ≤ 1 := by
  have ha0 : 0 ≤ (1 - 2 * δ) / (1 + δ) := a_nonneg δ hδ hδ_half
  have ha1 : (1 - 2 * δ) / (1 + δ) ≤ 1 := a_le_one δ hδ
  simpa [abs_of_nonneg ha0] using ha1

lemma abs_a_expr_sub_one_le_three_delta (δ : ℝ) (hδ : 0 < δ) :
    |((1 - 2 * δ) / (1 + δ)) - 1| ≤ 3 * δ := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have hden_pos : 0 < 1 + δ := one_plus_delta_pos' δ hδ
  have hden_ge : (1 : ℝ) ≤ 1 + δ := by linarith
  have hnum_nonneg : 0 ≤ 3 * δ := by nlinarith
  have h_nonpos : ((1 - 2 * δ) / (1 + δ)) - 1 ≤ 0 := by
    have hle : (1 - 2 * δ) / (1 + δ) ≤ 1 := a_le_one δ hδ
    linarith
  have h_one_sub : 1 - ((1 - 2 * δ) / (1 + δ)) = (3 * δ) / (1 + δ) := by
    have hden : (1 + δ) ≠ 0 := ne_of_gt hden_pos
    field_simp [hden]
    ring
  have hdiv : (3 * δ) / (1 + δ) ≤ 3 * δ := div_le_self hnum_nonneg hden_ge
  calc
    |((1 - 2 * δ) / (1 + δ)) - 1|
        = 1 - ((1 - 2 * δ) / (1 + δ)) := by
            have : -(((1 - 2 * δ) / (1 + δ)) - 1) = 1 - ((1 - 2 * δ) / (1 + δ)) := by ring
            rw [abs_of_nonpos h_nonpos, this]
    _ = (3 * δ) / (1 + δ) := h_one_sub
    _ ≤ 3 * δ := hdiv

lemma abs_b_expr_le_three_half_delta (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    |δ + ((1 - 2 * δ) / (1 + δ)) * (δ / 2)| ≤ (3 / 2) * δ := by
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  have habs_a : |(1 - 2 * δ) / (1 + δ)| ≤ 1 := abs_a_expr_le_one δ hδ hδ_half
  have hδ2_nonneg : 0 ≤ δ / 2 := by nlinarith [hδ0]
  calc
    |δ + ((1 - 2 * δ) / (1 + δ)) * (δ / 2)|
        ≤ |δ| + |((1 - 2 * δ) / (1 + δ)) * (δ / 2)| :=
          abs_add_le_l1_approximation _ _
    _ = δ + (|(1 - 2 * δ) / (1 + δ)| * (δ / 2)) := by
          simp [abs_of_nonneg hδ0, abs_mul, abs_of_nonneg hδ2_nonneg]
    _ ≤ δ + (1 * (δ / 2)) := by gcongr
    _ = (3 / 2) * δ := by ring

/-! ### L¹ continuity at t = 0 for the O-U semigroup -/

lemma ornsteinUhlenbeck'_abs_le_of_bdd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (M : ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    |ornsteinUhlenbeck' n t f x| ≤ M := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  set ρ : ℝ := Real.exp (-t)
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  set γn : MeasureTheory.Measure (Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_aff : Measurable fun z : Fin n → ℝ => fun i => ρ * x i + σ * z i := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have h_comp :
      Measurable (fun z : Fin n → ℝ => f (fun i => ρ * x i + σ * z i)) :=
    hf_meas.comp h_aff
  have h_int :
      MeasureTheory.Integrable (fun z : Fin n → ℝ => f (fun i => ρ * x i + σ * z i)) γn := by
    apply MeasureTheory.Integrable.of_bound (h_comp.aestronglyMeasurable) M
    filter_upwards with z
    simpa [Real.norm_eq_abs] using hf_bdd (fun i => ρ * x i + σ * z i)
  have h1 :
      |∫ z : Fin n → ℝ, f (fun i => ρ * x i + σ * z i) ∂γn| ≤
        ∫ z : Fin n → ℝ, |f (fun i => ρ * x i + σ * z i)| ∂γn :=
    MeasureTheory.abs_integral_le_integral_abs
  have h2 :
      (∫ z : Fin n → ℝ, |f (fun i => ρ * x i + σ * z i)| ∂γn) ≤
        ∫ _z : Fin n → ℝ, (M : ℝ) ∂γn := by
    refine MeasureTheory.integral_mono_ae (μ := γn) ?_ ?_ ?_
    · exact h_int.abs
    · exact MeasureTheory.integrable_const M
    · refine Filter.Eventually.of_forall (fun z => ?_)
      have := hf_bdd (fun i => ρ * x i + σ * z i)
      simpa using this
  have h3 : (∫ _z : Fin n → ℝ, (M : ℝ) ∂γn) = M := by
    have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
    simp [MeasureTheory.probReal_univ, γn]
  simpa [γn, ρ, σ] using (h1.trans (h2.trans_eq h3))

lemma ornsteinUhlenbeck'_tendsto_L1_at_zero_of_bdd_cont {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ x, |g x| ≤ M) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Filter.Tendsto (fun t => ∫ x, ‖ornsteinUhlenbeck' n t g x - g x‖ ∂μn)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  classical
  intro μn
  rcases hg_bdd with ⟨M, hM⟩
  have hg_bdd' : ∃ M, ∀ x, |g x| ≤ M := ⟨M, hM⟩
  have h_meas : Measurable g := hg_cont.measurable
  have h_tendsto_pointwise : ∀ x, Filter.Tendsto
      (fun t => ‖ornsteinUhlenbeck' n t g x - g x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro x
    have h1 := ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont g hg_cont hg_bdd' x
    have hsub : Filter.Tendsto (fun t => ornsteinUhlenbeck' n t g x - g x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x - g x)) := by
      have htconst : Filter.Tendsto (fun _ : ℝ => g x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) :=
        tendsto_const_nhds
      simpa using (h1.sub htconst)
    have hsub' : Filter.Tendsto (fun t => ornsteinUhlenbeck' n t g x - g x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      simpa [sub_self] using hsub
    simpa using hsub'.norm
  -- Bound: |P_t g - g| ≤ 2M
  have h_bound : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ x ∂μn, ‖ornsteinUhlenbeck' n t g x - g x‖ ≤ 2 * M := by
    refine Filter.Eventually.of_forall ?_
    intro t
    refine Filter.Eventually.of_forall ?_
    intro x
    have hPg : ‖ornsteinUhlenbeck' n t g x‖ ≤ M := by
      simpa [Real.norm_eq_abs] using ornsteinUhlenbeck'_abs_le_of_bdd g t x M hg_cont.measurable hM
    have hMg : ‖g x‖ ≤ M := by simpa [Real.norm_eq_abs] using hM x
    exact norm_sub_le_two_mul _ _ M hPg hMg
  -- Dominated convergence in x
  have h_pointwise : ∀ᵐ x ∂μn, Filter.Tendsto
      (fun t => ‖ornsteinUhlenbeck' n t g x - g x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
    exact Filter.Eventually.of_forall h_tendsto_pointwise
  have h_meas_t : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      MeasureTheory.AEStronglyMeasurable
        (fun x => ‖ornsteinUhlenbeck' n t g x - g x‖) μn := by
    refine Filter.Eventually.of_forall ?_
    intro t
    have hP_meas : Measurable (ornsteinUhlenbeck' n t g) :=
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g h_meas).measurable
    exact (hP_meas.sub h_meas).norm.aestronglyMeasurable
  have h_integrable_const : MeasureTheory.Integrable (fun _ : Fin n → ℝ => (2 * M : ℝ)) μn :=
    MeasureTheory.integrable_const (2 * M)
  have h_bound' : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ x ∂μn, ‖(‖ornsteinUhlenbeck' n t g x - g x‖ : ℝ)‖ ≤ 2 * M := by
    simpa [norm_norm] using h_bound
  have h_tendsto :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μn) (l := nhdsWithin 0 (Set.Ioi 0))
      (F := fun t x => ‖ornsteinUhlenbeck' n t g x - g x‖)
      (f := fun _ : Fin n → ℝ => (0 : ℝ))
      (bound := fun _ : Fin n → ℝ => (2 * M : ℝ))
      h_meas_t h_bound' h_integrable_const h_pointwise
  simpa using h_tendsto

/-- Pointwise 4-point triangle inequality specialized to `ℝ`. -/
lemma norm_sub_le_three_terms (a b c d : ℝ) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  have h₁ : ‖a - d‖ ≤ ‖a - b‖ + ‖b - d‖ := by
    have : ‖(a - b) + (b - d)‖ ≤ ‖a - b‖ + ‖b - d‖ := norm_add_le _ _
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have h₂ : ‖b - d‖ ≤ ‖b - c‖ + ‖c - d‖ := by
    have : ‖(b - c) + (c - d)‖ ≤ ‖b - c‖ + ‖c - d‖ := norm_add_le _ _
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  linarith

/-- Split an integral of three summands. -/
lemma integral_add3 {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (A B C : α → ℝ)
    (hA : MeasureTheory.Integrable A μ)
    (hB : MeasureTheory.Integrable B μ)
    (hC : MeasureTheory.Integrable C μ) :
    (∫ x, A x + B x + C x ∂μ) = ((∫ x, A x ∂μ) + (∫ x, B x ∂μ)) + (∫ x, C x ∂μ) := by
  have hAB : MeasureTheory.Integrable (fun x => A x + B x) μ := hA.add hB
  calc
    (∫ x, A x + B x + C x ∂μ)
        = (∫ x, A x + B x ∂μ) + (∫ x, C x ∂μ) := by
            simpa using (MeasureTheory.integral_add hAB hC)
    _ = ((∫ x, A x ∂μ) + (∫ x, B x ∂μ)) + (∫ x, C x ∂μ) := by
          rw [MeasureTheory.integral_add hA hB]

/-- L¹-contraction for `ornsteinUhlenbeck'` at positive times. -/
lemma ornsteinUhlenbeck'_contraction_L1_of_pos {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) (hg_bdd : ∃ M, ∀ x, |g x| ≤ M) :
    ∀ t, 0 < t →
      (∫ x, ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖
          ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
        ≤ ∫ x, ‖f x - g x‖
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  intro t ht
  have hρ_sq : (Real.exp (-t)) ^ 2 ≤ 1 := exp_sq_le_one_of_neg t ht
  have hP :=
    gaussianNoiseOp_contraction_L1 n (Real.exp (-t)) f (g := g) hρ_sq
      hf_meas hg_meas hf_bdd hg_bdd
  change gaussianMean n
      (fun x => ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖) ≤
    gaussianMean n (fun x => ‖f x - g x‖)
  simpa [ornsteinUhlenbeck', gaussianNoiseOp, Real.norm_eq_abs] using hP

/-- Integrability of `x ↦ ‖P_t f x - f x‖` from boundedness. -/
lemma integrable_norm_ou_sub_self_of_bdd {n : ℕ}
    (μn : MeasureTheory.Measure (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure μn]
    (f : (Fin n → ℝ) → ℝ) (t M : ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M) :
    MeasureTheory.Integrable (fun x => ‖ornsteinUhlenbeck' n t f x - f x‖) μn := by
  have hOuf : ∀ x, |ornsteinUhlenbeck' n t f x| ≤ M := by
    intro x
    exact ornsteinUhlenbeck'_abs_le_of_bdd (n := n) (f := f) (t := t) (x := x) (M := M) hf_meas hf_bdd
  refine MeasureTheory.Integrable.of_bound
      ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).aestronglyMeasurable.sub
        (hf_meas.aestronglyMeasurable)).norm (2 * M) ?_
  filter_upwards with x
  have h2 : ‖ornsteinUhlenbeck' n t f x‖ ≤ M := by simpa [Real.norm_eq_abs] using hOuf x
  have h3 : ‖f x‖ ≤ M := by simpa [Real.norm_eq_abs] using hf_bdd x
  have h4 : ‖ornsteinUhlenbeck' n t f x - f x‖ ≤ 2 * M := norm_sub_le_two_mul _ _ M h2 h3
  calc
    ‖‖ornsteinUhlenbeck' n t f x - f x‖‖ = ‖ornsteinUhlenbeck' n t f x - f x‖ := by
      exact Real.norm_of_nonneg (norm_nonneg _)
    _ ≤ 2 * M := h4

/-- Integrability of `x ↦ ‖P_t f x - P_t g x‖` from boundedness. -/
lemma integrable_norm_ou_sub_ou_of_bdd {n : ℕ}
    (μn : MeasureTheory.Measure (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure μn]
    (f g : (Fin n → ℝ) → ℝ) (t Mf Mg : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ x, |f x| ≤ Mf) (hg_bdd : ∀ x, |g x| ≤ Mg) :
    MeasureTheory.Integrable
      (fun x => ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖) μn := by
  have hOuf : ∀ x, |ornsteinUhlenbeck' n t f x| ≤ Mf := by
    intro x
    exact ornsteinUhlenbeck'_abs_le_of_bdd (n := n) (f := f) (t := t) (x := x) (M := Mf) hf_meas hf_bdd
  have hOug : ∀ x, |ornsteinUhlenbeck' n t g x| ≤ Mg := by
    intro x
    exact ornsteinUhlenbeck'_abs_le_of_bdd (n := n) (f := g) (t := t) (x := x) (M := Mg) hg_meas hg_bdd
  have h_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun x => ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖) μn := by
    simpa [ornsteinUhlenbeck'] using
      ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).aestronglyMeasurable.sub
        (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g hg_meas).aestronglyMeasurable).norm
  refine MeasureTheory.Integrable.of_bound h_meas (Mf + Mg) ?_
  filter_upwards with x
  have h_fg :
      ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖ ≤
        ‖ornsteinUhlenbeck' n t f x‖ + ‖ornsteinUhlenbeck' n t g x‖ :=
    norm_sub_le _ _
  have hOu_f : ‖ornsteinUhlenbeck' n t f x‖ ≤ Mf := by simpa [Real.norm_eq_abs] using hOuf x
  have hOu_g : ‖ornsteinUhlenbeck' n t g x‖ ≤ Mg := by simpa [Real.norm_eq_abs] using hOug x
  have h_bound : ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖ ≤ Mf + Mg :=
    h_fg.trans (add_le_add hOu_f hOu_g)
  calc
    ‖‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖‖ =
        ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t g x‖ := by
          exact Real.norm_of_nonneg (norm_nonneg _)
    _ ≤ Mf + Mg := h_bound

/-- Integrability of `x ↦ ‖f x - g x‖` from boundedness. -/
lemma integrable_norm_sub_of_bdd
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsFiniteMeasure μ]
    (f g : α → ℝ) (Mf Mg : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ x, |f x| ≤ Mf) (hg_bdd : ∀ x, |g x| ≤ Mg) :
    MeasureTheory.Integrable (fun x => ‖f x - g x‖) μ := by
  refine MeasureTheory.Integrable.of_bound
    ((hf_meas.aestronglyMeasurable.sub hg_meas.aestronglyMeasurable).norm) (Mf + Mg) ?_
  filter_upwards with x
  have h_fg : ‖f x - g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
  have hf_norm : ‖f x‖ ≤ Mf := by simpa [Real.norm_eq_abs] using hf_bdd x
  have hg_norm : ‖g x‖ ≤ Mg := by simpa [Real.norm_eq_abs] using hg_bdd x
  have h_bound : ‖f x - g x‖ ≤ Mf + Mg := h_fg.trans (add_le_add hf_norm hg_norm)
  calc
    ‖‖f x - g x‖‖ = ‖f x - g x‖ := by exact Real.norm_of_nonneg (norm_nonneg _)
    _ ≤ Mf + Mg := h_bound

/-- Positivity of Gaussian product measure on nonempty open norm balls. -/
lemma gaussianPi_real_ball_norm_lt_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real
      {w : Fin n → ℝ | ‖w‖ < r} := by
  have hopen : IsOpen {w : Fin n → ℝ | ‖w‖ < r} :=
    isOpen_lt continuous_norm continuous_const
  have hnonempty : (0 : Fin n → ℝ) ∈ {w : Fin n → ℝ | ‖w‖ < r} := by
    have : ‖(0 : Fin n → ℝ)‖ = (0 : ℝ) := by simp
    simpa [this] using hr
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hgauss_openPos : MeasureTheory.Measure.IsOpenPosMeasure
      (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have : ∀ i : Fin n, MeasureTheory.Measure.IsOpenPosMeasure
      (ProbabilityTheory.gaussianReal 0 1) := fun _ => hgauss_openPos
  have hpi_openPos : MeasureTheory.Measure.IsOpenPosMeasure
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    MeasureTheory.Measure.pi.isOpenPosMeasure _
  have hball_pos : (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
      {w : Fin n → ℝ | ‖w‖ < r} ≠ 0 :=
    MeasureTheory.Measure.IsOpenPosMeasure.open_pos _ hopen ⟨0, hnonempty⟩
  exact ENNReal.toReal_pos hball_pos (MeasureTheory.measure_ne_top _ _)

lemma thickening_compl_split_subset {n : ℕ} (A : Set (Fin n → ℝ)) (s R : ℝ) :
    (Metric.thickening s A)ᶜ ⊆ {x | R < ‖x‖} ∪ ({x : Fin n → ℝ | ‖x‖ ≤ R} ∩ (Metric.thickening s A)ᶜ) := by
  intro x hx
  by_cases hxR : ‖x‖ ≤ R
  · right; exact ⟨hxR, hx⟩
  · left; push Not at hxR; exact hxR

lemma measurableSet_pair_coords_mem {n : ℕ}
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (x_coords y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ)) :
    Measurable x_coords → Measurable y_coords →
    MeasurableSet {xy : Fin n → ℝ × ℝ | x_coords xy ∈ A ∧ y_coords xy ∈ A} := by
  intro hx_meas hy_meas
  exact (hA.preimage hx_meas).inter (hA.preimage hy_meas)

/-- Strong continuity of the Ornstein–Uhlenbeck semigroup on `L¹` at `0`: for bounded
measurable `f`, `∫ ‖P_t f - f‖ dγₙ → 0` as `t → 0⁺`.

Pointwise convergence fails for general bounded `f` (indicators can oscillate on a
positive-measure boundary), so the convergence is stated in `L¹`. The proof approximates `f` in
`L¹` by a bounded continuous `g` within `ε/3`, uses the `L¹` contraction of `P_t` and the
continuous case `ornsteinUhlenbeck'_tendsto_L1_at_zero_of_bdd_cont`. -/
lemma ornsteinUhlenbeck'_tendsto_L1_at_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Filter.Tendsto (fun t => ∫ x, ‖ornsteinUhlenbeck' n t f x - f x‖ ∂μn)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  classical
  intro μn
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_int : MeasureTheory.Integrable f μn := by
    apply MeasureTheory.Integrable.of_bound (hf_meas.aestronglyMeasurable) M
    filter_upwards with x
    simpa [Real.norm_eq_abs] using hM x
  have : MeasureTheory.IsFiniteMeasure μn := inferInstance
  have : μn.WeaklyRegular := inferInstance
  refine (tendsto_order.2 ?_)
  constructor
  · intro a ha
    refine Filter.Eventually.of_forall (fun t => ?_)
    have hnonneg : 0 ≤ ∫ x, ‖ornsteinUhlenbeck' n t f x - f x‖ ∂μn :=
      MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    exact lt_of_lt_of_le ha hnonneg
  · intro ε hε
    have hε3 : 0 < ε / 3 := eps_div_three_pos ε hε
    obtain ⟨g, hfg, -⟩ :=
      MeasureTheory.Integrable.exists_boundedContinuous_integral_sub_le (μ := μn) hf_int hε3
    have hg_cont : Continuous (g : (Fin n → ℝ) → ℝ) := g.continuous
    have hg_bdd : ∃ M, ∀ x, |(g : (Fin n → ℝ) → ℝ) x| ≤ M := by
      refine ⟨‖g‖, fun x => ?_⟩
      simpa [Real.norm_eq_abs] using (g.norm_coe_le_norm x)
    have hg_meas : Measurable (g : (Fin n → ℝ) → ℝ) := hg_cont.measurable
    have h_g_tendsto :
        Filter.Tendsto (fun t => ∫ x, ‖ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x - g x‖ ∂μn)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      ornsteinUhlenbeck'_tendsto_L1_at_zero_of_bdd_cont (g := g) hg_cont hg_bdd
    have h_g_event : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ∫ x, ‖ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x - g x‖ ∂μn < ε / 3 :=
      (tendsto_order.1 h_g_tendsto).2 (ε / 3) hε3

    have hfg' : ∫ x, ‖(g : (Fin n → ℝ) → ℝ) x - f x‖ ∂μn ≤ ε / 3 := by
      simpa [norm_sub_rev] using hfg

    have h_contract :
        ∀ t, 0 < t →
          (∫ x, ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x‖ ∂μn)
            ≤ ∫ x, ‖f x - g x‖ ∂μn := by
      simpa [μn] using
        ornsteinUhlenbeck'_contraction_L1_of_pos (n := n) f (g : (Fin n → ℝ) → ℝ)
          hf_meas hg_meas ⟨M, hM⟩ hg_bdd

    have h_main :
        ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
          (∫ x, ‖ornsteinUhlenbeck' n t f x - f x‖ ∂μn) < ε := by
      filter_upwards [self_mem_nhdsWithin, h_g_event] with t ht_mem ht_g
      have ht : 0 < t := ht_mem
      have hPfPg :
          (∫ x, ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x‖ ∂μn)
            ≤ ε / 3 := (h_contract t ht).trans hfg
      let A : (Fin n → ℝ) → ℝ :=
        fun x => ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x‖
      let B : (Fin n → ℝ) → ℝ :=
        fun x => ‖ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x - g x‖
      let C : (Fin n → ℝ) → ℝ := fun x => ‖(g : (Fin n → ℝ) → ℝ) x - f x‖
      have h_tri : ∀ x, ‖ornsteinUhlenbeck' n t f x - f x‖ ≤ A x + B x + C x := by
        intro x
        have htri :=
          norm_sub_le_three_terms
            (ornsteinUhlenbeck' n t f x)
            (ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x)
            (g x) (f x)
        simpa [A, B, C]
          using htri
      have h_mono :
          (fun x => ‖ornsteinUhlenbeck' n t f x - f x‖) ≤ᵐ[μn] fun x =>
            A x + B x + C x :=
        Filter.Eventually.of_forall h_tri
      have h_int_lhs :
          MeasureTheory.Integrable (fun x => ‖ornsteinUhlenbeck' n t f x - f x‖) μn :=
        integrable_norm_ou_sub_self_of_bdd (n := n) μn f t M hf_meas hM
      have hg_bdd' : ∀ x, |(g : (Fin n → ℝ) → ℝ) x| ≤ ‖g‖ := by
        intro x
        simpa [Real.norm_eq_abs] using (g.norm_coe_le_norm x)
      have hA_int :
          MeasureTheory.Integrable
            (fun x =>
              ‖ornsteinUhlenbeck' n t f x - ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x‖) μn :=
        integrable_norm_ou_sub_ou_of_bdd (n := n) μn f (g : (Fin n → ℝ) → ℝ) t M ‖g‖
          hf_meas hg_meas hM hg_bdd'
      have hB_int :
          MeasureTheory.Integrable
            (fun x => ‖ornsteinUhlenbeck' n t (g : (Fin n → ℝ) → ℝ) x - g x‖) μn :=
        integrable_norm_ou_sub_self_of_bdd (n := n) μn (g : (Fin n → ℝ) → ℝ) t ‖g‖ hg_meas hg_bdd'
      have hC_int :
          MeasureTheory.Integrable (fun x => ‖(g : (Fin n → ℝ) → ℝ) x - f x‖) μn :=
        integrable_norm_sub_of_bdd μn (g : (Fin n → ℝ) → ℝ) f ‖g‖ M hg_meas hf_meas hg_bdd' hM
      have h_int_rhs :
          MeasureTheory.Integrable (fun x => A x + B x + C x) μn :=
        (hA_int.add hB_int).add hC_int
      have h_le :
          (∫ x, ‖ornsteinUhlenbeck' n t f x - f x‖ ∂μn) ≤
            ∫ x, A x + B x + C x ∂μn :=
        MeasureTheory.integral_mono_ae (μ := μn) h_int_lhs h_int_rhs h_mono
      have h_split :
          (∫ x, A x + B x + C x ∂μn) =
            ((∫ x, A x ∂μn) + (∫ x, B x ∂μn)) + (∫ x, C x ∂μn) :=
        integral_add3 A B C hA_int hB_int hC_int
      have hsum :
          (∫ x, ‖ornsteinUhlenbeck' n t f x - f x‖ ∂μn) <
            ((ε / 3) + (ε / 3)) + (ε / 3) := by
        refine lt_of_le_of_lt (h_le.trans_eq h_split) ?_
        have hAB :
            (∫ x, A x ∂μn) + (∫ x, B x ∂μn) < (ε / 3) + (ε / 3) :=
          add_lt_add_of_le_of_lt hPfPg ht_g
        have hC' : (∫ x, C x ∂μn) ≤ ε / 3 := hfg'
        exact add_lt_add_of_lt_of_le hAB hC'
      have hthree : ((ε / 3) + (ε / 3)) + (ε / 3) = ε := by nlinarith
      exact lt_of_lt_of_eq hsum hthree
    filter_upwards [h_main] with t ht
    exact ht

/-- For `g` with values in `[0,1]`, the clamp `max δ (min (1-δ) (g x))` tends to `g x` as
`δ → 0⁺`. -/
lemma clamp_tendsto_pointwise {α : Type*} (g : α → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (x : α) :
    Filter.Tendsto (fun δ : ℝ => max δ (min (1 - δ) (g x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
  -- As δ → 0+, max(δ, min(1-δ, g(x))) → g(x)
  by_cases hg0 : g x = 0
  · -- Case g(x) = 0: For δ < 1, max(δ, min(1-δ, 0)) = max(δ, 0) = δ → 0
    rw [hg0]
    apply Filter.Tendsto.congr' _ (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
    simp only [Set.mem_Ioo] at hδ
    have h1 : (0 : ℝ) ≤ 1 - δ := by linarith
    simp only [min_eq_right h1, max_eq_left (le_of_lt hδ.1), id]
  · by_cases hg1 : g x = 1
    · -- Case g(x) = 1: For δ < 1/2, max(δ, min(1-δ, 1)) = max(δ, 1-δ) = 1-δ → 1
      rw [hg1]
      have hlim : Filter.Tendsto (fun δ : ℝ => 1 - δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h1 : Filter.Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
        have h2 : Filter.Tendsto (fun δ : ℝ => 1 - δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
          tendsto_const_nhds.sub h1
        simp at h2
        exact h2
      apply Filter.Tendsto.congr' _ hlim
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with δ hδ
      simp only [Set.mem_Ioo] at hδ
      simp only [min_eq_left (by linarith : 1 - δ ≤ 1),
                 max_eq_right (by linarith : δ ≤ 1 - δ)]
    · -- case 0 < g x < 1: for small δ, δ < g x < 1 - δ, so the clamp is g x
      have hgx_pos : 0 < g x := lt_of_le_of_ne (hg x).1 (Ne.symm hg0)
      have hgx_lt1 : g x < 1 := lt_of_le_of_ne (hg x).2 hg1
      have hε : 0 < min (g x) (1 - g x) := lt_min hgx_pos (by linarith)
      have heq : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), max δ (min (1 - δ) (g x)) = g x := by
        filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
        simp only [Set.mem_Ioo] at hδ
        have hδ_lt_gx : δ < g x := lt_of_lt_of_le hδ.2 (min_le_left _ _)
        have hδ_lt_1mgx : δ < 1 - g x := lt_of_lt_of_le hδ.2 (min_le_right _ _)
        simp only [min_eq_right (by linarith : g x ≤ 1 - δ), max_eq_right (le_of_lt hδ_lt_gx)]
      exact tendsto_nhds_of_eventually_eq heq

/-- For measurable `g : ℝⁿ → [0,1]`, the Gaussian mean of the clamp
`max δ (min (1-δ) g)` tends to the Gaussian mean of `g` as `δ → 0⁺` (dominated convergence). -/
lemma clamp_mean_tendsto {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hg_meas : Measurable g) :
    Filter.Tendsto (fun δ : ℝ => gaussianMean n (fun x => max δ (min (1 - δ) (g x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianMean n g)) := by
  unfold gaussianMean
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- dominated convergence: the clamp tends to g pointwise and is bounded by 1
  have h_pointwise : ∀ x, Filter.Tendsto (fun δ => max δ (min (1 - δ) (g x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := fun x => clamp_tendsto_pointwise g hg x
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
  · filter_upwards with δ
    exact (Measurable.max measurable_const
      (Measurable.min measurable_const hg_meas)).aestronglyMeasurable
  · -- domination by 1 for δ < 1/2
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with δ hδ
    simp only [Set.mem_Ioo] at hδ
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : max δ (min (1 - δ) (g x)) ≥ δ := le_max_left _ _
      linarith [hδ.1]
    · have h1 : max δ (min (1 - δ) (g x)) ≤ max (1 - δ) (min (1 - δ) (g x)) := by
        apply max_le_max_right; linarith [hδ.2]
      have h2 : max (1 - δ) (min (1 - δ) (g x)) ≤ 1 - δ := max_le (le_refl _) (min_le_left _ _)
      linarith [hδ.2]
  · exact MeasureTheory.integrable_const 1
  · -- Pointwise convergence
    filter_upwards with x
    exact h_pointwise x

/-- For `0 < ρ < 1` and measurable `g : ℝⁿ → [0,1]`, the Borell noise stability
`gaussianNoiseStabilityJ' n ρ g_δ g_δ` of the clamp `g_δ = max δ (min (1-δ) g)` tends to
`gaussianNoiseStabilityJ' n ρ g g` as `δ → 0⁺`, by dominated convergence on the correlated
Gaussian space and continuity of `borellJ` on `[0,1]²`. -/
lemma noiseStability_clamp_tendsto {n : ℕ} (g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hg_meas : Measurable g) :
    Filter.Tendsto (fun δ : ℝ => gaussianNoiseStabilityJ' n ρ
        (fun x => max δ (min (1 - δ) (g x))) (fun x => max δ (min (1 - δ) (g x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianNoiseStabilityJ' n ρ g g)) := by
  unfold gaussianNoiseStabilityJ'
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  let clamp : ℝ → ℝ → ℝ := fun δ v => max δ (min (1 - δ) v)
  -- Pointwise convergence of the clamp
  have h_clamp_tendsto : ∀ x, Filter.Tendsto (fun δ => clamp δ (g x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := fun x => clamp_tendsto_pointwise g hg x
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
  · filter_upwards with δ
    refine Measurable.aestronglyMeasurable ?_
    have hclamp_x_meas : Measurable (fun xy : Fin n → ℝ × ℝ => clamp δ (g (x_coords xy))) :=
      Measurable.max measurable_const (Measurable.min measurable_const
        (hg_meas.comp (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))))
    have hclamp_y_meas : Measurable (fun xy : Fin n → ℝ × ℝ => clamp δ (g (y_coords xy))) :=
      Measurable.max measurable_const (Measurable.min measurable_const
        (hg_meas.comp (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))))
    exact (borellJ_measurable ρ hρ).comp (hclamp_x_meas.prodMk hclamp_y_meas)
  · -- domination: |borellJ(clamp (g x), clamp (g y), ρ)| ≤ 1 for δ < 1/2
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with δ hδ
    rw [Set.mem_Ioo] at hδ
    filter_upwards with xy
    rw [Real.norm_eq_abs, abs_le]
    have hclamp_x : 0 ≤ clamp δ (g (x_coords xy)) ∧ clamp δ (g (x_coords xy)) ≤ 1 := by
      constructor
      · exact le_max_of_le_left (le_of_lt hδ.1)
      · apply max_le; linarith; exact le_trans (min_le_left _ _) (by linarith)
    have hclamp_y : 0 ≤ clamp δ (g (y_coords xy)) ∧ clamp δ (g (y_coords xy)) ≤ 1 := by
      constructor
      · exact le_max_of_le_left (le_of_lt hδ.1)
      · apply max_le; linarith; exact le_trans (min_le_left _ _) (by linarith)
    have hJ := borellJ_range (clamp δ (g (x_coords xy))) (clamp δ (g (y_coords xy))) ρ
        hclamp_x hclamp_y hρ
    constructor <;> linarith [hJ.1, hJ.2, min_le_left (clamp δ (g (x_coords xy))) (clamp δ (g (y_coords xy)))]
  · exact MeasureTheory.integrable_const 1
  · -- Pointwise convergence of the integrand
    filter_upwards with xy
    -- `borellJ` is continuous on `[0,1]²` for fixed `ρ`, so
    -- `borellJ(clamp(g x), clamp(g y), ρ) → borellJ(g x, g y, ρ)`.
    have hx := hg (x_coords xy)
    have hy := hg (y_coords xy)
    have h_cont : ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (g (x_coords xy), g (y_coords xy)) := by
      by_cases hx_pos : 0 < g (x_coords xy)
      · by_cases hx_lt1 : g (x_coords xy) < 1
        · by_cases hy_pos : 0 < g (y_coords xy)
          · by_cases hy_lt1 : g (y_coords xy) < 1
            · have hρ_abs : |ρ| < 1 := by rw [abs_lt]; exact ⟨by linarith [hρ.1], hρ.2⟩
              exact (borellJ_continuousOn ρ hρ).continuousAt
                (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_Ioo) ⟨⟨hx_pos, hx_lt1⟩, ⟨hy_pos, hy_lt1⟩⟩)
            · have hy_eq1 : g (y_coords xy) = 1 := le_antisymm hy.2 (not_lt.mp hy_lt1)
              simp only [hy_eq1]; exact borellJ_continuousAt_y_one _ hx_pos hx_lt1 ρ hρ
          · have hy_eq0 : g (y_coords xy) = 0 := le_antisymm (not_lt.mp hy_pos) hy.1
            simp only [hy_eq0]; exact borellJ_continuousAt_y_zero _ ⟨le_of_lt hx_pos, le_of_lt hx_lt1⟩ ρ hρ
        · have hx_eq1 : g (x_coords xy) = 1 := le_antisymm hx.2 (not_lt.mp hx_lt1)
          simp only [hx_eq1]
          by_cases hy_pos' : 0 < g (y_coords xy)
          · by_cases hy_lt1' : g (y_coords xy) < 1
            · exact borellJ_continuousAt_x_one _ hy_pos' hy_lt1' ρ hρ
            · -- Corner (1, 1): borellJ(1, 1, ρ) = 1
              have hy_eq1 : g (y_coords xy) = 1 := le_antisymm hy.2 (not_lt.mp hy_lt1')
              simp only [hy_eq1]
              exact borellJ_continuousAt_corner_11 ρ hρ
          · -- Corner (1, 0): borellJ(1, 0, ρ) = 0
            have hy_eq0 : g (y_coords xy) = 0 := le_antisymm (not_lt.mp hy_pos') hy.1
            simp only [hy_eq0]
            exact borellJ_continuousAt_y_zero 1 ⟨zero_le_one, le_refl 1⟩ ρ hρ
      · have hx_eq0 : g (x_coords xy) = 0 := le_antisymm (not_lt.mp hx_pos) hx.1
        simp only [hx_eq0]; exact borellJ_continuousAt_x_zero _ hy ρ hρ
    exact h_cont.tendsto.comp (Filter.Tendsto.prodMk_nhds
      (h_clamp_tendsto (x_coords xy)) (h_clamp_tendsto (y_coords xy)))

/-- L¹ convergence transfers through a measurable map with prescribed
    pushforward, yielding convergence in measure on the source space. -/
lemma tendstoInMeasure_comp_of_l1_tendsto
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β)
    [MeasureTheory.IsFiniteMeasure ν]
    (f : ℕ → α → ℝ) (g : α → ℝ) (coords : β → α)
    (hf_meas : ∀ k, Measurable (f k)) (hg_meas : Measurable g)
    (hcoords_meas : Measurable coords)
    (hcoords_map : MeasureTheory.Measure.map coords ν = μ)
    (hbound : ∀ k x, ‖f k x - g x‖ ≤ 1)
    (hL1 : Filter.Tendsto (fun k => ∫ x, ‖f k x - g x‖ ∂μ)
      Filter.atTop (nhds 0)) :
    MeasureTheory.TendstoInMeasure ν (fun k y => f k (coords y)) Filter.atTop
      (fun y => g (coords y)) := by
  refine (MeasureTheory.tendstoInMeasure_iff_measureReal_norm
    (μ := ν) (f := fun k y => f k (coords y))
    (g := fun y => g (coords y))).2 ?_
  intro ε0 hε0
  have hbound_measure : ∀ k,
      ν.real {y | ε0 ≤ ‖f k (coords y) - g (coords y)‖} ≤
        (∫ x, ‖f k x - g x‖ ∂μ) / ε0 := by
    intro k
    have h_int : MeasureTheory.Integrable
        (fun y => ‖f k (coords y) - g (coords y)‖) ν := by
      refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
      · exact (((hf_meas k).comp hcoords_meas).sub (hg_meas.comp hcoords_meas)).norm.aestronglyMeasurable
      · filter_upwards with y
        simpa [norm_norm] using hbound k (coords y)
    have h_nonneg :
        0 ≤ᶠ[ae ν] (fun y => ‖f k (coords y) - g (coords y)‖) :=
      Filter.Eventually.of_forall (fun _ => norm_nonneg _)
    have hmul := MeasureTheory.mul_meas_ge_le_integral_of_nonneg h_nonneg h_int ε0
    have hdiv :
        ν.real {y | ε0 ≤ ‖f k (coords y) - g (coords y)‖} ≤
          (∫ y, ‖f k (coords y) - g (coords y)‖ ∂ν) / ε0 := by
      have hmul' :
          ν.real {y | ε0 ≤ ‖f k (coords y) - g (coords y)‖} * ε0 ≤
            ∫ y, ‖f k (coords y) - g (coords y)‖ ∂ν := by
        simpa [mul_comm] using hmul
      exact (le_div_iff₀ hε0).2 hmul'
    have hint_eq :
        (∫ y, ‖f k (coords y) - g (coords y)‖ ∂ν) =
          ∫ x, ‖f k x - g x‖ ∂μ := by
      have hφ : AEMeasurable coords ν := hcoords_meas.aemeasurable
      have hfm : AEStronglyMeasurable (fun x => ‖f k x - g x‖)
          (MeasureTheory.Measure.map coords ν) := by
        exact (((hf_meas k).sub hg_meas).norm).aestronglyMeasurable
      have hmap := MeasureTheory.integral_map (μ := ν) (φ := coords) hφ hfm
      simpa [hcoords_map] using hmap.symm
    calc
      ν.real {y | ε0 ≤ ‖f k (coords y) - g (coords y)‖}
          ≤ (∫ y, ‖f k (coords y) - g (coords y)‖ ∂ν) / ε0 := hdiv
      _ = (∫ x, ‖f k x - g x‖ ∂μ) / ε0 := by rw [hint_eq]
  have hdiv_tendsto : Filter.Tendsto
      (fun k => (∫ x, ‖f k x - g x‖ ∂μ) / ε0)
      Filter.atTop (nhds 0) := by
    have h := hL1.div_const ε0
    simpa only [zero_div] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hdiv_tendsto ?_ ?_
  · intro k
    exact MeasureTheory.measureReal_nonneg
  · intro k
    exact hbound_measure k

/-- For compactly supported `C³` `s : ℝⁿ → ℝ` and constants `a, b`, the first, second and third
partial derivatives of `x ↦ a · s x + b` are uniformly bounded. -/
lemma contDiff3_affine_compactSupport_deriv_bounds {n : ℕ}
    (s : (Fin n → ℝ) → ℝ) (a b : ℝ)
    (hs_cd : ContDiff ℝ 3 s) (hs_comp : HasCompactSupport s) :
    ∃ M1 M2 M3 : ℝ,
      (∀ i y, ‖gradient' (fun x => a * s x + b) y i‖ ≤ M1) ∧
      (∀ i j y,
        ‖gradient' (fun x => gradient' (fun x => a * s x + b) x i) y j‖ ≤ M2) ∧
      (∀ i j k' y,
        ‖gradient' (fun x => gradient' (fun x => gradient' (fun x => a * s x + b) x i) x j)
            y k'‖ ≤ M3) := by
  let g : (Fin n → ℝ) → ℝ := a • s
  have hg_comp : HasCompactSupport g := hs_comp.smul_left
  have hg_cd : ContDiff ℝ 3 g := by
    simpa [g, Pi.smul_def] using hs_cd.const_smul a
  rcases contDiff3_hasCompactSupport_deriv_bounds (n := n) g hg_cd hg_comp with
    ⟨M1, M2, M3, hM1, hM2, hM3⟩
  have hgrad_fun : ∀ x i,
      gradient' (fun y => a * s y + b) x i = gradient' g x i := by
    intro x i
    have hg_diff : DifferentiableAt ℝ g x :=
      (hg_cd.contDiffAt.differentiableAt (by decide : (3 : WithTop ℕ∞) ≠ 0))
    have hconst_diff : DifferentiableAt ℝ (fun _ : (Fin n → ℝ) => b) x := differentiableAt_const _
    have hf_eq : (fun y => a * s y + b) = g + fun _ => b := by
      funext y
      simp [g, Pi.smul_apply]
    have hgrad := gradient'_add (n := n) g (fun _ : (Fin n → ℝ) => b) x
      hg_diff hconst_diff i
    simpa [hf_eq, gradient_const] using hgrad
  refine ⟨M1, M2, M3, ?_, ?_, ?_⟩
  · intro i y
    simpa [hgrad_fun y i] using hM1 i y
  · intro i j y
    have h_eq :
        (fun x => gradient' (fun y => a * s y + b) x i) =
          fun x => gradient' g x i := by
      funext x
      exact hgrad_fun x i
    simpa [h_eq] using hM2 i j y
  · intro i j k' y
    have h_eq :
        (fun x => gradient' (fun y => a * s y + b) x i) =
          fun x => gradient' g x i := by
      funext x
      exact hgrad_fun x i
    have hhess_eq :
        (fun x => gradient' (fun x => gradient' (fun y => a * s y + b) x i) x j) =
          fun x => gradient' (fun x => gradient' g x i) x j := by
      funext x
      simp [h_eq]
    simpa [hhess_eq] using hM3 i j k' y


end Gaussian
