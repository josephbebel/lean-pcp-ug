import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measures on a compact set and a strictly convex functional

Probability measures on a compact `K ⊂ ℝⁿ`, viewed on the compact subtype `K` (where
`ProbabilityMeasure K` is a compact space), their push-forward `toE` to `ℝⁿ`, continuity of the
pairings with continuous functions, and the continuous strictly convex functional `psi` used in
`Gaussian.Anticoncentration.KLS.Maximizer` to select an indecomposable maximizer.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory BoundedContinuousFunction

noncomputable section

section Aux

variable {n : ℕ}

/-- Push a probability measure on the subtype `K` forward to `ℝⁿ`. -/
def toE (K : Set (Fin n → ℝ)) (ρ : ProbabilityMeasure K) : Measure (Fin n → ℝ) :=
  (ρ : Measure K).map Subtype.val

theorem toE_isProbabilityMeasure (K : Set (Fin n → ℝ)) (ρ : ProbabilityMeasure K) :
    IsProbabilityMeasure (toE K ρ) :=
  by unfold toE; infer_instance

theorem toE_compl (K : Set (Fin n → ℝ)) (hK : IsCompact K) (ρ : ProbabilityMeasure K) :
    toE K ρ (K)ᶜ = 0 := by
  unfold toE
  rw [Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
  have : (Subtype.val : K → Fin n → ℝ) ⁻¹' (K)ᶜ = ∅ := by
    ext x; simp
  rw [this]; simp

/-- Every probability measure on `ℝⁿ` giving full mass to `K` is the push-forward of one on `K`. -/
theorem exists_toE_eq (K : Set (Fin n → ℝ)) (hK : IsCompact K) (ν : Measure (Fin n → ℝ))
    (hν : IsProbabilityMeasure ν) (hKν : ν (K)ᶜ = 0) :
    ∃ ρ : ProbabilityMeasure K, toE K ρ = ν := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : K → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe hKm
  have hK1 : ν K = 1 := by
    have := prob_compl_eq_zero_iff hKm |>.mp hKν
    exact this
  have hprob : IsProbabilityMeasure (ν.comap (Subtype.val : K → Fin n → ℝ)) := by
    constructor
    rw [Measure.comap_apply _ Subtype.val_injective hemb.measurableSet_image' ν MeasurableSet.univ]
    simpa [Set.image_univ, Subtype.range_coe] using hK1
  refine ⟨⟨_, hprob⟩, ?_⟩
  show (ν.comap (Subtype.val : K → Fin n → ℝ)).map Subtype.val = ν
  rw [map_comap_subtype_coe hKm]
  exact Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hKν)


/-- Integral against `ρ` of the restriction of `F` to `K`. -/
def pairing (K : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (ρ : ProbabilityMeasure K) : ℝ :=
  ∫ x, F x.val ∂(ρ : Measure K)

theorem integral_toE (K : Set (Fin n → ℝ)) (ρ : ProbabilityMeasure K) {F : (Fin n → ℝ) → ℝ}
    (hF : Continuous F) : ∫ x, F x ∂(toE K ρ) = pairing K F ρ := by
  unfold toE pairing
  exact integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable

theorem continuous_pairing (K : Set (Fin n → ℝ)) (hK : IsCompact K) {F : (Fin n → ℝ) → ℝ}
    (hF : Continuous F) : Continuous (pairing K F) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => F x.val, hF.comp continuous_subtype_val⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction B

end Aux

section Psi

variable (K : Set (Fin n → ℝ)) [CompactSpace K]

/-- A normalized dense sequence of `C(K, ℝ)`: `‖eSeq j‖ ≤ 1`. -/
def eSeq (j : ℕ) : C(K, ℝ) :=
  (1 / (1 + ‖TopologicalSpace.denseSeq C(K, ℝ) j‖)) • TopologicalSpace.denseSeq C(K, ℝ) j

theorem norm_eSeq_le (j : ℕ) : ‖eSeq K j‖ ≤ 1 := by
  unfold eSeq
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h0 := norm_nonneg (TopologicalSpace.denseSeq C(K, ℝ) j)
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The `j`-th coordinate `∫ eSeq j dρ` of a measure on `K`. -/
def coord (j : ℕ) (ρ : Measure K) : ℝ := ∫ x, eSeq K j x ∂ρ

theorem abs_coord_le (j : ℕ) (ρ : ProbabilityMeasure K) : |coord K j ρ| ≤ 1 := by
  unfold coord
  have := norm_integral_le_of_norm_le_const (μ := (ρ : Measure K)) (f := fun x => eSeq K j x)
    (C := 1) (Filter.Eventually.of_forall fun x => (ContinuousMap.norm_coe_le_norm _ x).trans
      (norm_eSeq_le K j))
  simpa using this

/-- The functional `Ψ ρ = ∑ⱼ 2^{-(j+1)} (coord j ρ)²`; it is continuous (`continuous_psi`) and
strictly convex on probability measures on `K` (`eq_of_psi_mix`). -/
def psi (ρ : ProbabilityMeasure K) : ℝ := ∑' j, (1 / 2 : ℝ) ^ (j + 1) * coord K j ρ ^ 2

theorem summable_half_pow : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) :=
  (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr (fun j => by rw [pow_succ]; ring)

theorem summable_psi_terms (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * f j ^ 2 := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) summable_half_pow
  have h1 : f j ^ 2 ≤ 1 := by
    have := hf j
    nlinarith [abs_nonneg (f j), sq_abs (f j)]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
  calc (1 / 2 : ℝ) ^ (j + 1) * f j ^ 2 ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = (1 / 2 : ℝ) ^ (j + 1) := mul_one _

theorem continuous_coord (j : ℕ) :
    Continuous fun ρ : ProbabilityMeasure K => coord K j ρ := by
  let B : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (eSeq K j)
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction B

theorem continuous_psi : Continuous (psi K) := by
  unfold psi
  refine continuous_tsum (u := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1))
    (fun j => (continuous_const.mul ((continuous_coord K j).pow 2))) summable_half_pow ?_
  intro j ρ
  have h1 : coord K j ρ ^ 2 ≤ 1 := by
    have := abs_coord_le K j ρ
    nlinarith [abs_nonneg (coord K j ρ), sq_abs (coord K j ρ)]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ (j + 1) * coord K j ρ ^ 2 ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = (1 / 2 : ℝ) ^ (j + 1) := mul_one _

/-- The coordinates separate probability measures on `K`. -/
theorem coord_injective (ρ₁ ρ₂ : ProbabilityMeasure K) (h : ∀ j, coord K j ρ₁ = coord K j ρ₂) :
    ρ₁ = ρ₂ := by
  have hd : ∀ j, ∫ x, TopologicalSpace.denseSeq C(K, ℝ) j x ∂(ρ₁ : Measure K) =
      ∫ x, TopologicalSpace.denseSeq C(K, ℝ) j x ∂(ρ₂ : Measure K) := by
    intro j
    have hj := h j
    unfold coord eSeq at hj
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] at hj
    have hc : (1 / (1 + ‖TopologicalSpace.denseSeq C(K, ℝ) j‖)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hc hj
  have key : ∀ F : C(K, ℝ), ∫ x, F x ∂(ρ₁ : Measure K) = ∫ x, F x ∂(ρ₂ : Measure K) := by
    intro F
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq C(K, ℝ)).exists_dist_lt F
      (half_pos hε)
    have hb : ∀ ρ : ProbabilityMeasure K,
        dist (∫ x, F x ∂(ρ : Measure K)) (∫ x, TopologicalSpace.denseSeq C(K, ℝ) j x ∂(ρ : Measure K))
          ≤ ε / 2 := by
      intro ρ
      have hi1 : Integrable (fun x => F x) (ρ : Measure K) :=
        (BoundedContinuousFunction.mkOfCompact F).integrable _
      have hi2 : Integrable (fun x => TopologicalSpace.denseSeq C(K, ℝ) j x) (ρ : Measure K) :=
        (BoundedContinuousFunction.mkOfCompact _).integrable _
      rw [dist_eq_norm, ← integral_sub hi1 hi2]
      have := norm_integral_le_of_norm_le_const (μ := (ρ : Measure K))
        (f := fun x => F x - TopologicalSpace.denseSeq C(K, ℝ) j x) (C := ε / 2)
        (Filter.Eventually.of_forall fun x => by
          have := ContinuousMap.norm_coe_le_norm (F - TopologicalSpace.denseSeq C(K, ℝ) j) x
          rw [dist_eq_norm] at hj
          simpa using this.trans hj.le)
      simpa using this
    have h1 := hb ρ₁
    have h2 := hb ρ₂
    rw [hd j] at h1
    calc dist (∫ x, F x ∂(ρ₁ : Measure K)) (∫ x, F x ∂(ρ₂ : Measure K))
        ≤ dist (∫ x, F x ∂(ρ₁ : Measure K))
            (∫ x, TopologicalSpace.denseSeq C(K, ℝ) j x ∂(ρ₂ : Measure K)) +
          dist (∫ x, TopologicalSpace.denseSeq C(K, ℝ) j x ∂(ρ₂ : Measure K))
            (∫ x, F x ∂(ρ₂ : Measure K)) := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add h1 ?_
          rw [dist_comm]; exact h2
      _ = ε := by ring
  have := ρ₁.prop
  have := ρ₂.prop
  apply Subtype.ext
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  exact key f.toContinuousMap

theorem coord_mix (j : ℕ) (ρ ρ₁ ρ₂ : ProbabilityMeasure K) (t : ℝ)
    (hmix : (ρ : Measure K) =
      ENNReal.ofReal t • (ρ₁ : Measure K) + ENNReal.ofReal (1 - t) • (ρ₂ : Measure K))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    coord K j ρ = t * coord K j ρ₁ + (1 - t) * coord K j ρ₂ := by
  unfold coord
  rw [hmix]
  have h1 : Integrable (fun x => eSeq K j x) (ρ₁ : Measure K) :=
    (BoundedContinuousFunction.mkOfCompact (eSeq K j)).integrable _
  have h2 : Integrable (fun x => eSeq K j x) (ρ₂ : Measure K) :=
    (BoundedContinuousFunction.mkOfCompact (eSeq K j)).integrable _
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)]
  simp

theorem summable_diff_terms (f g : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (hg : ∀ j, |g j| ≤ 1) :
    Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (f j - g j) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (summable_half_pow.mul_left 4)
  have h1 : (f j - g j) ^ 2 ≤ 4 := by
    have a := hf j
    have b := hg j
    rw [abs_le] at a b
    nlinarith
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
  calc (1 / 2 : ℝ) ^ (j + 1) * (f j - g j) ^ 2 ≤ (1 / 2 : ℝ) ^ (j + 1) * 4 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = 4 * (1 / 2 : ℝ) ^ (j + 1) := by ring

/-- If `ρ` is a mixture of `ρ₁, ρ₂` and `Ψ ρ₁, Ψ ρ₂ ≤ Ψ ρ`, then `ρ₁ = ρ₂`. -/
theorem eq_of_psi_mix (ρ ρ₁ ρ₂ : ProbabilityMeasure K) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hmix : (ρ : Measure K) =
      ENNReal.ofReal t • (ρ₁ : Measure K) + ENNReal.ofReal (1 - t) • (ρ₂ : Measure K))
    (h₁ : psi K ρ₁ ≤ psi K ρ) (h₂ : psi K ρ₂ ≤ psi K ρ) : ρ₁ = ρ₂ := by
  have S0 := summable_psi_terms (fun j => coord K j ρ) (fun j => abs_coord_le K j ρ)
  have S1 := summable_psi_terms (fun j => coord K j ρ₁) (fun j => abs_coord_le K j ρ₁)
  have S2 := summable_psi_terms (fun j => coord K j ρ₂) (fun j => abs_coord_le K j ρ₂)
  have Sd := summable_diff_terms (fun j => coord K j ρ₁) (fun j => coord K j ρ₂)
    (fun j => abs_coord_le K j ρ₁) (fun j => abs_coord_le K j ρ₂)
  set D := ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (coord K j ρ₁ - coord K j ρ₂) ^ 2 with hD
  have hid : psi K ρ + t * (1 - t) * D = t * psi K ρ₁ + (1 - t) * psi K ρ₂ := by
    have hterm : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * coord K j ρ ^ 2 +
        t * (1 - t) * ((1 / 2 : ℝ) ^ (j + 1) * (coord K j ρ₁ - coord K j ρ₂) ^ 2) =
        t * ((1 / 2 : ℝ) ^ (j + 1) * coord K j ρ₁ ^ 2) +
          (1 - t) * ((1 / 2 : ℝ) ^ (j + 1) * coord K j ρ₂ ^ 2) := by
      intro j
      rw [coord_mix K j ρ ρ₁ ρ₂ t hmix ht0.le ht1.le]
      ring
    unfold psi
    rw [hD, ← tsum_mul_left, ← S0.tsum_add (Sd.mul_left _), tsum_congr hterm,
      (S1.mul_left _).tsum_add (S2.mul_left _), tsum_mul_left, tsum_mul_left]
  have hD0 : 0 ≤ D := tsum_nonneg fun j => by positivity
  have hle : D ≤ 0 := by
    have hpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have : t * (1 - t) * D ≤ 0 := by
      nlinarith [h₁, h₂, hid, ht0, ht1]
    nlinarith
  have hDz : D = 0 := le_antisymm hle hD0
  refine coord_injective K ρ₁ ρ₂ fun j => ?_
  by_contra hne
  have hpos : 0 < (1 / 2 : ℝ) ^ (j + 1) * (coord K j ρ₁ - coord K j ρ₂) ^ 2 := by
    have : coord K j ρ₁ - coord K j ρ₂ ≠ 0 := sub_ne_zero.mpr hne
    positivity
  have := Sd.tsum_pos (fun i => by positivity) j hpos
  rw [← hD] at this
  linarith

end Psi

theorem toE_apply_image (K : Set (Fin n → ℝ)) (hK : IsCompact K) (ρ : ProbabilityMeasure K)
    {s : Set K} (hs : MeasurableSet s) : toE K ρ (Subtype.val '' s) = (ρ : Measure K) s := by
  have hemb : MeasurableEmbedding (Subtype.val : K → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  unfold toE
  rw [Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hs),
    Set.preimage_image_eq _ Subtype.val_injective]

/-- A decomposition of `toE K ρ` as a mixture of two push-forwards lifts to `K`. -/
theorem mix_of_toE (K : Set (Fin n → ℝ)) (hK : IsCompact K) (ρ ρ₁ ρ₂ : ProbabilityMeasure K)
    (t : ℝ)
    (h : toE K ρ = ENNReal.ofReal t • toE K ρ₁ + ENNReal.ofReal (1 - t) • toE K ρ₂) :
    (ρ : Measure K) =
      ENNReal.ofReal t • (ρ₁ : Measure K) + ENNReal.ofReal (1 - t) • (ρ₂ : Measure K) := by
  ext s hs
  have := congrArg (fun m : Measure (Fin n → ℝ) => m (Subtype.val '' s)) h
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at this
  rw [toE_apply_image K hK ρ hs, toE_apply_image K hK ρ₁ hs, toE_apply_image K hK ρ₂ hs] at this
  simpa using this

theorem pairing_mix (K : Set (Fin n → ℝ)) (ρ ρ₁ ρ₂ : ProbabilityMeasure K) (t : ℝ)
    (hK : IsCompact K) {F : (Fin n → ℝ) → ℝ} (hF : Continuous F)
    (hmix : (ρ : Measure K) =
      ENNReal.ofReal t • (ρ₁ : Measure K) + ENNReal.ofReal (1 - t) • (ρ₂ : Measure K))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pairing K F ρ = t * pairing K F ρ₁ + (1 - t) * pairing K F ρ₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold pairing
  rw [hmix]
  let B : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => F x.val, hF.comp continuous_subtype_val⟩
  have h1 : Integrable (fun x : K => F x.val) (ρ₁ : Measure K) := B.integrable _
  have h2 : Integrable (fun x : K => F x.val) (ρ₂ : Measure K) := B.integrable _
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)]
  simp

end

end CarberyWright
end
end Gaussian
