import Gaussian.NoiseStability.Basic
import Gaussian.NoiseStability.Squared
import Gaussian.Measure.Mean
import Gaussian.NoiseOp.L1Contraction
import Gaussian.NoiseOp.StronglyMeasurable

/-!
# Noise stability is Lipschitz in `L¹`

For `0 ≤ ρ ≤ 1` and measurable `[0, 1]`-valued `f, g`, `|Stab_ρ(f) - Stab_ρ(g)| ≤ 2 E|f - g|`.
-/

namespace Gaussian
open _root_.MeasureTheory Gaussian

/-- **Gaussian noise stability is `2`-Lipschitz in `L¹`** (Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*). For `0 ≤ ρ ≤ 1` and measurable `f, g` with values in
`[0, 1]`,
  `|Stab_ρ(f) - Stab_ρ(g)| ≤ 2 · E[|f - g|]`.

Proof:
1. `gaussianNoiseStability_as_Sq`: `Stab_ρ(f) = E[clampedSq(U_{√ρ} f)]`;
2. `clampedSq_lipschitz`: `clampedSq` is `2`-Lipschitz;
3. `gaussianNoiseOp_contraction_L1`: the noise operator is an `L¹` contraction. -/
lemma gaussianNoiseStability_lipschitz (n : ℕ) (ρ : ℝ) (f g : (Fin n → ℝ) → ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    |gaussianNoiseStability n ρ f - gaussianNoiseStability n ρ g| ≤
    2 * _root_.gaussianMean n (fun x => |f x - g x|) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  -- Rewrite both stabilities with `gaussianNoiseStability_as_Sq`.
  have hf_eq := gaussianNoiseStability_as_Sq n ρ f hρ hρ1 hf hf_meas
  have hg_eq := gaussianNoiseStability_as_Sq n ρ g hρ hρ1 hg hg_meas
  rw [hf_eq, hg_eq]

  have hf_bdd : ∃ M, ∀ x, |f x| ≤ M := ⟨1, fun x => by rw [abs_le]; exact ⟨by linarith [(hf x).1], (hf x).2⟩⟩
  have hg_bdd : ∃ M, ∀ x, |g x| ≤ M := ⟨1, fun x => by rw [abs_le]; exact ⟨by linarith [(hg x).1], (hg x).2⟩⟩

  -- Noise operator values are also in [0,1]
  have hUf_bdd : ∀ x, 0 ≤ gaussianNoiseOp n (Real.sqrt ρ) f x ∧ gaussianNoiseOp n (Real.sqrt ρ) f x ≤ 1 :=
    gaussianNoiseOp_mem_Icc01 n (Real.sqrt ρ) f hf
  have hUg_bdd : ∀ x, 0 ≤ gaussianNoiseOp n (Real.sqrt ρ) g x ∧ gaussianNoiseOp n (Real.sqrt ρ) g x ≤ 1 :=
    gaussianNoiseOp_mem_Icc01 n (Real.sqrt ρ) g hg

  unfold _root_.gaussianMean

  -- Boundedness of clampedSq ∘ noiseOp
  have hSqf_bdd : ∀ x, 0 ≤ clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) ∧
                        clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) ≤ 1 :=
    fun x => clampedSq_bounded _
  have hSqg_bdd : ∀ x, 0 ≤ clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x) ∧
                        clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x) ≤ 1 :=
    fun x => clampedSq_bounded _

  -- |E[Sq(Uf)] - E[Sq(Ug)]| ≤ E[|Sq(Uf) - Sq(Ug)|]  (triangle)
  --                         ≤ 2·E[|Uf - Ug|]        (Lipschitz)
  --                         ≤ 2·E[|f - g|]          (contraction)

  -- (√ρ)² = ρ ≤ 1 when ρ ≥ 0
  have h_sqrt_sq : (Real.sqrt ρ)^2 ≤ 1 := by
    rw [Real.sq_sqrt hρ]
    exact hρ1
  have h_contract := gaussianNoiseOp_contraction_L1 n (Real.sqrt ρ) f g h_sqrt_sq hf_meas hg_meas hf_bdd hg_bdd

  -- Main inequality via Lipschitz bound on clampedSq
  have h_pointwise_lip : ∀ x, |clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) -
                               clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x)| ≤
      2 * |gaussianNoiseOp n (Real.sqrt ρ) f x - gaussianNoiseOp n (Real.sqrt ρ) g x| := by
    intro x
    have := clampedSq_lipschitz.dist_le_mul (gaussianNoiseOp n (Real.sqrt ρ) f x)
                                             (gaussianNoiseOp n (Real.sqrt ρ) g x)
    simp only [Real.dist_eq, NNReal.coe_ofNat] at this
    exact this

  -- Upper bound: |E[Sqf] - E[Sqg]| ≤ 2 * E[|Uf - Ug|] ≤ 2 * E[|f - g|]
  calc |∫ (x : Fin n → ℝ), clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) ∂γn -
        ∫ (x : Fin n → ℝ), clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x) ∂γn|
      ≤ 2 * ∫ x, |f x - g x| ∂γn := by
        -- AEStronglyMeasurable for compositions with clampedSq
        have hasm_f : MeasureTheory.AEStronglyMeasurable
            (fun x => clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x)) γn :=
          continuous_clampedSq.comp_aestronglyMeasurable
            (aestronglyMeasurable_gaussianNoiseOp n (Real.sqrt ρ) f hf_meas γn)
        have hasm_g : MeasureTheory.AEStronglyMeasurable
            (fun x => clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x)) γn :=
          continuous_clampedSq.comp_aestronglyMeasurable
            (aestronglyMeasurable_gaussianNoiseOp n (Real.sqrt ρ) g hg_meas γn)
        have hint_f : MeasureTheory.Integrable
            (fun x => clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x)) γn := by
          apply MeasureTheory.Integrable.of_bound hasm_f 1
          apply Filter.Eventually.of_forall
          intro x
          simp only [Real.norm_eq_abs]
          have := clampedSq_bounded (gaussianNoiseOp n (Real.sqrt ρ) f x)
          rw [abs_le]
          exact ⟨by linarith [this.1], this.2⟩
        have hint_g : MeasureTheory.Integrable
            (fun x => clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x)) γn := by
          apply MeasureTheory.Integrable.of_bound hasm_g 1
          apply Filter.Eventually.of_forall
          intro x
          simp only [Real.norm_eq_abs]
          have := clampedSq_bounded (gaussianNoiseOp n (Real.sqrt ρ) g x)
          rw [abs_le]
          exact ⟨by linarith [this.1], this.2⟩
        have h1 : |∫ (x : Fin n → ℝ), clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) ∂γn -
              ∫ (x : Fin n → ℝ), clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x) ∂γn| ≤
            ∫ x, |clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) -
                  clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x)| ∂γn := by
          rw [← MeasureTheory.integral_sub hint_f hint_g]
          simp_rw [← Real.norm_eq_abs]
          exact MeasureTheory.norm_integral_le_integral_norm _
        -- AEStronglyMeasurable for the difference
        have hasm_diff : MeasureTheory.AEStronglyMeasurable
            (fun x => |gaussianNoiseOp n (Real.sqrt ρ) f x - gaussianNoiseOp n (Real.sqrt ρ) g x|) γn := by
          simp only [← Real.norm_eq_abs]
          exact ((aestronglyMeasurable_gaussianNoiseOp n (Real.sqrt ρ) f hf_meas γn).sub
                (aestronglyMeasurable_gaussianNoiseOp n (Real.sqrt ρ) g hg_meas γn)).norm
        have hint_diff : MeasureTheory.Integrable
            (fun x => |gaussianNoiseOp n (Real.sqrt ρ) f x - gaussianNoiseOp n (Real.sqrt ρ) g x|) γn := by
          apply MeasureTheory.Integrable.of_bound hasm_diff 2
          apply Filter.Eventually.of_forall
          intro x
          simp only [Real.norm_eq_abs, abs_abs]
          have h1 := hUf_bdd x
          have h2 := hUg_bdd x
          calc |gaussianNoiseOp n (Real.sqrt ρ) f x - gaussianNoiseOp n (Real.sqrt ρ) g x|
              ≤ |gaussianNoiseOp n (Real.sqrt ρ) f x| + |gaussianNoiseOp n (Real.sqrt ρ) g x| :=
                abs_sub_le _ 0 _ |>.trans (by simp [abs_of_nonneg h1.1, abs_of_nonneg h2.1])
            _ ≤ 1 + 1 := by simp only [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith [h1.2, h2.2]
            _ = 2 := by ring
        have h2 : ∫ x, |clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) -
                        clampedSq (gaussianNoiseOp n (Real.sqrt ρ) g x)| ∂γn ≤
            2 * ∫ x, |gaussianNoiseOp n (Real.sqrt ρ) f x -
                      gaussianNoiseOp n (Real.sqrt ρ) g x| ∂γn := by
          rw [← MeasureTheory.integral_const_mul]
          apply MeasureTheory.integral_mono_of_nonneg
          · apply Filter.Eventually.of_forall; intro x; exact abs_nonneg _
          · exact hint_diff.const_mul 2
          · exact Filter.Eventually.of_forall h_pointwise_lip
        have h3 : ∫ x, |gaussianNoiseOp n (Real.sqrt ρ) f x -
                        gaussianNoiseOp n (Real.sqrt ρ) g x| ∂γn ≤
            ∫ x, |f x - g x| ∂γn := by
          unfold _root_.gaussianMean at h_contract
          exact h_contract
        linarith [h1, mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)]
end Gaussian
