import UniqueGames.LongCode.Soundness.LocalReduction
import Gaussian.NoiseStability.Coupling
import Gaussian.NoiseStability.Clamped
import Gaussian.Borell.J.Lipschitz
import Gaussian.Borell.Nonrobust

/-!
# Single-function local soundness from a Gaussian approximation

Single-function reduction lemmas for the local-soundness argument.

This file does not prove the `q`-ary invariance principle. It formalizes the deterministic part
of the argument:

* if a discrete long-code function is approximated by a Gaussian function `s`,
* and `s` is quantitatively close to its clamping to `[0,1]`,

then Borell's inequality for the clamped Gaussian function implies the single-function local
soundness bound `SingleFunctionLocalSoundnessQary` on the discrete side, for `0 < ρ < 1`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The Gaussian approximation hypothesis at noise rate `ρ`: for every `η > 0` there are `τ > 0`
and `L` such that every `h : (Fin R → ZMod q) → [0, 1]` of mean `1/q` with all degree-`≤ L`
influences at most `τ` admits a measurable Gaussian function `s` on some `ℝⁿ` whose noise
stability is within `η` of that of `h`, whose distance to its clamping to `[0, 1]` is at most `η`
in both `L¹` and squared `L²`, and whose mean is within `η` of `1/q`. This is the conclusion of
an invariance principle, taken as a hypothesis. -/
def SingleFunctionGaussianApproxQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) L h i ≤ τ) →
        ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
          Measurable s ∧
          MeasureTheory.Integrable
            (fun x => s x - Gaussian.clampFunction s x)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          |longCodeInner (q := q) (R := R) h
              (longCodeNoise (q := q) (R := R) ρ h) -
              Gaussian.gaussianNoiseStability n ρ s| ≤ η ∧
          gaussianMean n (fun x => |s x - Gaussian.clampFunction s x|) ≤ η ∧
          gaussianMean n (fun x => (s x - Gaussian.clampFunction s x) ^ 2) ≤ η ∧
          |gaussianMean n s - 1 / q| ≤ η

lemma measurable_clampFunction
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) :
    Measurable (Gaussian.clampFunction f) := by
  unfold Gaussian.clampFunction Gaussian.clamp01
  exact measurable_const.max (hf_meas.min measurable_const)

lemma integrable_clampFunction
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) :
    MeasureTheory.Integrable
      (Gaussian.clampFunction f)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine MeasureTheory.Integrable.of_bound (measurable_clampFunction hf_meas).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have hx := Gaussian.clampFunction_bounded f x
  have habs : |Gaussian.clampFunction f x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [hx.1]
    · exact hx.2
  simpa [Real.norm_eq_abs] using habs

lemma abs_gaussianMean_sub_gaussianMean_clamp_le
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hdiff_int : MeasureTheory.Integrable
      (fun x => f x - Gaussian.clampFunction f x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    |gaussianMean n f - gaussianMean n (Gaussian.clampFunction f)|
      ≤
    gaussianMean n (fun x => |f x - Gaussian.clampFunction f x|) := by
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hclamp_int :
      MeasureTheory.Integrable (Gaussian.clampFunction f) γn :=
    integrable_clampFunction hf_meas
  have hf_int : MeasureTheory.Integrable f γn := by
    have hfun :
        ((fun x => f x - Gaussian.clampFunction f x) + Gaussian.clampFunction f) = f := by
      funext x
      simp [Pi.add_apply]
    simpa [γn, hfun] using hdiff_int.add hclamp_int
  have htri :
      |∫ x, f x ∂γn - ∫ x, Gaussian.clampFunction f x ∂γn|
        ≤
      ∫ x, |f x - Gaussian.clampFunction f x| ∂γn := by
    rw [← MeasureTheory.integral_sub hf_int hclamp_int]
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (f := fun x => f x - Gaussian.clampFunction f x)
  simpa [gaussianMean, γn]
    using htri

lemma abs_gaussianMean_clamp_sub_inv_le
    {q n : ℕ} [NeZero q] {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hdiff_int : MeasureTheory.Integrable
      (fun x => f x - Gaussian.clampFunction f x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hmean : |gaussianMean n f - 1 / q| ≤ η)
    (hL1 : gaussianMean n (fun x => |f x - Gaussian.clampFunction f x|) ≤ η) :
    |gaussianMean n (Gaussian.clampFunction f) - 1 / q| ≤ 2 * η := by
  have hclamp :
      |gaussianMean n (Gaussian.clampFunction f) - gaussianMean n f|
        ≤
      gaussianMean n (fun x => |f x - Gaussian.clampFunction f x|) := by
    simpa [abs_sub_comm]
      using abs_gaussianMean_sub_gaussianMean_clamp_le
        (hf_meas := hf_meas) (hdiff_int := hdiff_int)
  have hclamp' :
      |gaussianMean n (Gaussian.clampFunction f) - gaussianMean n f| ≤ η :=
    le_trans hclamp hL1
  have htri :
      |gaussianMean n (Gaussian.clampFunction f) - 1 / q|
        ≤
      |gaussianMean n (Gaussian.clampFunction f) - gaussianMean n f| +
        |gaussianMean n f - 1 / q| := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using abs_sub_le
        (gaussianMean n (Gaussian.clampFunction f))
        (gaussianMean n f)
        (1 / q)
  linarith

/-- For `0 < ρ < 1`, the Gaussian approximation hypothesis implies the single-function stability
bound `SingleFunctionLocalSoundnessQary q ρ`, via Borell's inequality for the clamped Gaussian
function. -/
theorem singleFunctionLocalSoundness_qary_of_gaussianApprox
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : SingleFunctionGaussianApproxQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  intro ε hε
  obtain ⟨K, hK_pos, hK_lip⟩ := Gaussian.borelGamma_lipschitz ρ hρ
  let η : ℝ := ε / (4 + 2 * K)
  have hη : 0 < η := by
    have hden : 0 < 4 + 2 * K := by linarith
    unfold η
    exact div_pos hε hden
  rcases happrox η hη with ⟨τ, L, hτ, happrox'⟩
  refine ⟨τ, L, hτ, ?_⟩
  intro R _ h h0 h1 hmean hinf
  rcases happrox' (R := R) h h0 h1 hmean hinf with
    ⟨n, s, hs_meas, hs_diff_int, hs_diff_sq_int, hstab_disc, hL1, hL2, hs_mean⟩
  have hs_clamp_meas : Measurable (Gaussian.clampFunction s) :=
    measurable_clampFunction hs_meas
  have hs_clamp_range : ∀ x, 0 ≤ Gaussian.clampFunction s x ∧ Gaussian.clampFunction s x ≤ 1 := by
    intro x
    exact Gaussian.clampFunction_bounded s x
  have hstab_clamp :
      |Gaussian.gaussianNoiseStability n ρ s -
          Gaussian.gaussianNoiseStability n ρ (Gaussian.clampFunction s)| ≤ 3 * η := by
    have haux :=
      Gaussian.gaussian_clamp_preserves_noise_L1
        n s ρ hρ hs_meas η hL1 η hL2 hs_diff_int hs_diff_sq_int
    linarith
  have hmean_clamp :
      |gaussianMean n (Gaussian.clampFunction s) - 1 / q| ≤ 2 * η := by
    exact abs_gaussianMean_clamp_sub_inv_le
      (q := q) (hf_meas := hs_meas) (hdiff_int := hs_diff_int)
      hs_mean hL1
  have hstab_borell :
      Gaussian.gaussianNoiseStability n ρ (Gaussian.clampFunction s)
        ≤
      Gaussian.borelGamma ρ (gaussianMean n (Gaussian.clampFunction s)) := by
    exact Gaussian.borell_gaussian_stability_bound_measurable
      n (Gaussian.clampFunction s) ρ hρ hs_clamp_meas hs_clamp_range
      (gaussianMean n (Gaussian.clampFunction s)) rfl
  have hgamma :
      |Gaussian.borelGamma ρ (gaussianMean n (Gaussian.clampFunction s)) -
          Gaussian.borelGamma ρ (1 / q)| ≤ K * (2 * η) := by
    calc
      |Gaussian.borelGamma ρ (gaussianMean n (Gaussian.clampFunction s)) -
          Gaussian.borelGamma ρ (1 / q)|
        ≤ K * |gaussianMean n (Gaussian.clampFunction s) - 1 / q| := by
            exact hK_lip _ _
      _ ≤ K * (2 * η) := by
            gcongr
  have hη_formula : (4 + 2 * K) * η = ε := by
    unfold η
    field_simp [hK_pos.ne']
  have hstab_disc' := abs_sub_le_iff.mp hstab_disc
  have hstab_clamp' := abs_sub_le_iff.mp hstab_clamp
  have hgamma' := abs_sub_le_iff.mp hgamma
  calc
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h)
      ≤ Gaussian.gaussianNoiseStability n ρ s + η := by
          linarith [hstab_disc'.2]
    _ ≤ Gaussian.gaussianNoiseStability n ρ (Gaussian.clampFunction s) + 4 * η := by
          linarith [hstab_clamp'.1]
    _ ≤ Gaussian.borelGamma ρ (gaussianMean n (Gaussian.clampFunction s)) + 4 * η := by
          linarith
    _ ≤ Gaussian.borelGamma ρ (1 / q) + (2 * K * η + 4 * η) := by
          have : Gaussian.borelGamma ρ (gaussianMean n (Gaussian.clampFunction s))
              ≤ Gaussian.borelGamma ρ (1 / q) + K * (2 * η) := by
                linarith [hgamma'.1]
          linarith
    _ = Gaussian.borelGamma ρ (1 / q) + ε := by
          have hfactor : 2 * K * η + 4 * η = (4 + 2 * K) * η := by ring
          rw [hfactor, hη_formula]

theorem localSoundness_partition_qary_of_gaussianApprox
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : SingleFunctionGaussianApproxQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : LongCodePartitionFamily q R),
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ a : LongCodeValue q, ∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i ≤ τ) →
        ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h a)
            (longCodeNoise (q := q) (R := R) ρ (h a))
          ≤
        (q : ℝ) * Gaussian.borelGamma ρ (1 / q) + δ := by
  exact localSoundness_partition_qary_of_singleFunction (q := q) ρ
    (singleFunctionLocalSoundness_qary_of_gaussianApprox
      (q := q) ρ hρ happrox)
    δ hδ

theorem foldedLongCodeLocalSoundness_of_gaussianApprox
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : SingleFunctionGaussianApproxQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_singleFunction (q := q) (R := R) ρ
    (singleFunctionLocalSoundness_qary_of_gaussianApprox
      (q := q) ρ hρ happrox)
    δ hδ

/-- For `0 < ρ < 1`, under the Gaussian approximation hypothesis, a left cloud of a folded proof
family accepting with probability above `q · Γ_ρ(1/q) + δ` has a nonempty candidate list for some
threshold `τ > 0` and degree `L`. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_gaussianApprox
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : SingleFunctionGaussianApproxQary q ρ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc :
      ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) + δ <
        longCodeCloudAcceptance (q := q) G ρ F u) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      (longCodeCandidateSet
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_singleFunction
    (q := q) (R := R) G ρ
    (singleFunctionLocalSoundness_qary_of_gaussianApprox
      (q := q) ρ hρ happrox)
    δ hδ F hF hacc

end

end
end UniqueGames
