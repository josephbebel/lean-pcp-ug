import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.Coordinates.TailBasis.Hypercontractive
import UniqueGames.ConstantRegime.Coordinates.TailBasis.NoisyHeadSupportBlocks
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.GroupedHeadSupportReduction

Bridge from the older abstract tail-basis noisy `(2,3)` theorem to the grouped head-support
surface.

The grouped-block cubic frontier is an exact fixed-`x` Gaussian `L²` quantity.  This file shows
that the existing abstract product-space `L³` tail-basis theorem already implies the grouped-block
surface, with the same Wolff-stage `η` assumptions used elsewhere on the cubic route.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

lemma uniformOfFintype_toMeasure_singleton_ne_zero
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) :
    Measure.uniformOfFinset (Finset.univ : Finset α) ({x} : Set α) ≠ 0 := by
  simp

lemma pow_three_rpow_twoThird_eq_sq
    (x : ℝ)
    (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = x ^ (2 : ℕ) := by
  calc
    (x ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = (x ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by
      congr 1
      symm
      exact Real.rpow_natCast x 3
    _ = x ^ ((3 : ℝ) * (2 / 3 : ℝ)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ (2 : ℝ) := by
      congr 1
      norm_num
    _ = x ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]

theorem mooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisy23At_of_hypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q η) :
    MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisy23At q η := by
  intro R d k
  by_cases hd0 : d = 0
  · subst d
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp
    · intro c
      simp [Probability.avg, longCodePaperCoordinateTailDegreeSupport]
  · rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨d0, rfl⟩
    refine ⟨1, by positivity, ?_, ?_⟩
    · have hsqrt : Real.sqrt q + 2 ≤ 8 * Real.sqrt q := by
        have hsq : (1 : ℝ) ≤ Real.sqrt q := by
          have hq : (1 : ℝ) ≤ q := by
            exact_mod_cast (show 1 ≤ q from Nat.succ_le_of_lt (Nat.pos_of_neZero q))
          nlinarith [Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity), Real.sqrt_nonneg (q : ℝ)]
        linarith
      calc
        (Real.sqrt q + 2) * (1 : ℝ)
            ≤ 8 * Real.sqrt q := by
              simpa using hsqrt
        _ = (η⁻¹ : ℝ) ^ (3 : ℕ) := by
              rw [hηcube]
        _ ≤ (η⁻¹ : ℝ) ^ (3 * (d0 + 1) : ℕ) := by
              have hηinv_ge_one : 1 ≤ (η⁻¹ : ℝ) := by
                exact (one_le_inv₀ hη0).2 hη1
              have hpow_mono :
                  (η⁻¹ : ℝ) ^ (3 : ℕ) ≤ (η⁻¹ : ℝ) ^ (3 * (d0 + 1) : ℕ) := by
                exact pow_le_pow_right₀ hηinv_ge_one (by omega)
              exact hpow_mono
    · intro c
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ : Measure (LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ)) :=
        μx.prod μz
      let F :
          LongCodePoint q (R + 1) →
            (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) → ℂ :=
        fun x z =>
          longCodePaperCoordinateTailBasisSumC (q := q) (R := R) (d0 + 1) k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            x z
      have : IsProbabilityMeasure μx := by
        dsimp [μx]
        infer_instance
      have : IsProbabilityMeasure μz := by
        dsimp [μz]
        infer_instance
      have : IsProbabilityMeasure μ := by
        dsimp [μ]
        infer_instance
      have hmem : MemLp
          (fun p : LongCodePoint q (R + 1) ×
              (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            F p.1 p.2)
          3
          μ := by
        simpa [μx, μz, μ, F] using (hHC (d0 + 1) k c).1
      have hcube_prod :
          Integrable
            (fun p : LongCodePoint q (R + 1) ×
                (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
              ‖F p.1 p.2‖ ^ (3 : ℕ))
            μ := by
        simpa [F] using hmem.integrable_norm_pow'
      have hcube_sec_ae :
          ∀ᵐ x : LongCodePoint q (R + 1) ∂μx,
            Integrable (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
              ‖F x z‖ ^ (3 : ℕ)) μz := by
        simpa [μ, F] using hcube_prod.prod_right_ae
      have hcube_sec :
          ∀ x : LongCodePoint q (R + 1),
            Integrable (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
              ‖F x z‖ ^ (3 : ℕ)) μz := by
        rw [MeasureTheory.ae_iff_of_countable] at hcube_sec_ae
        intro x
        exact hcube_sec_ae x (uniformOfFintype_toMeasure_singleton_ne_zero x)
      have hpoint :
          ∀ x : LongCodePoint q (R + 1),
            (∑ S ∈
                (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) (d0 + 1)).image
                  (fun β =>
                    longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β),
                ((η ^ S.card) ^ (2 : ℕ)) *
                  Complex.normSq
                    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                      (q := q) (R := R) η (d0 + 1) k c S x)) ^ (3 / 2 : ℝ)
              ≤
            Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
              (fun z => ‖F x z‖ ^ (3 : ℕ)) := by
        intro x
        have hgroup :
            Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
              (fun z => Complex.normSq (F x z))
            =
            ∑ S ∈
              (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) (d0 + 1)).image
                (fun β =>
                  longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β),
              ((η ^ S.card) ^ (2 : ℕ)) *
                Complex.normSq
                  (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                    (q := q) (R := R) η (d0 + 1) k c S x) := by
          have hgroupC :=
            gaussianMeanC_normSq_longCodePaperCoordinateTailBasisNoisySumC_eq_sum_weighted_normSq_tailNoisyBlocks
              (q := q) (R := R) η (d0 + 1) k c x
          rw [gaussianMeanC_ofReal] at hgroupC
          apply Complex.ofReal_injective
          simpa [F] using hgroupC
        have hcube_nonneg :
            ∀ z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ, 0 ≤ ‖F x z‖ ^ (3 : ℕ) := by
          intro z
          positivity
        have hineq :=
          gaussianMean_rpow_threeHalves_gaussianMean_rpow_twoThird_le_gaussianMean
            (longCodePaperGaussianDim q (R + 1))
            (fun z => ‖F x z‖ ^ (3 : ℕ))
            (hcube_sec x)
            hcube_nonneg
        have hpow :
            (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
              (‖F x z‖ ^ (3 : ℕ)) ^ (2 / 3 : ℝ))
              =
            (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
              Complex.normSq (F x z)) := by
          funext z
          rw [pow_three_rpow_twoThird_eq_sq _ (norm_nonneg _), Complex.sq_norm]
        rw [← hgroup]
        simpa [hpow]
          using hineq
      have havg_point :
          Probability.avg
            (fun x : LongCodePoint q (R + 1) =>
              (∑ S ∈
                  (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) (d0 + 1)).image
                    (fun β =>
                      longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β),
                  ((η ^ S.card) ^ (2 : ℕ)) *
                    Complex.normSq
                      (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                        (q := q) (R := R) η (d0 + 1) k c S x)) ^ (3 / 2 : ℝ))
            ≤
          Probability.avg
            (fun x : LongCodePoint q (R + 1) =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
                (fun z => ‖F x z‖ ^ (3 : ℕ))) := by
        exact Slice.avg_le_avg_of_mono (fun x _ => hpoint x)
      have havg_cube_eq_prod :
          Probability.avg
            (fun x : LongCodePoint q (R + 1) =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
                (fun z => ‖F x z‖ ^ (3 : ℕ)))
            =
          ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
              ‖F p.1 p.2‖ ^ (3 : ℕ)
            ∂μ := by
        rw [← integral_uniformOfFintype_eq_avg
          (f := fun x : LongCodePoint q (R + 1) =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
              (fun z => ‖F x z‖ ^ (3 : ℕ)))]
        symm
        simpa [μx, μz, μ, Gaussian.gaussianMean, _root_.gaussianMean, F] using
          (MeasureTheory.integral_prod
            (μ := μx)
            (ν := μz)
            (f := fun p : LongCodePoint q (R + 1) ×
                (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
              ‖F p.1 p.2‖ ^ (3 : ℕ))
            hcube_prod)
      calc
        Probability.avg
          (fun x : LongCodePoint q (R + 1) =>
            (∑ S ∈
                (longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) (d0 + 1)).image
                  (fun β =>
                    longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β),
                ((η ^ S.card) ^ (2 : ℕ)) *
                  Complex.normSq
                    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
                      (q := q) (R := R) η (d0 + 1) k c S x)) ^ (3 / 2 : ℝ))
            ≤
        Probability.avg
          (fun x : LongCodePoint q (R + 1) =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
              (fun z => ‖F x z‖ ^ (3 : ℕ))) := havg_point
        _ =
        ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            ‖F p.1 p.2‖ ^ (3 : ℕ)
          ∂μ := havg_cube_eq_prod
        _ ≤
        (∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
            simpa [μx, μz, μ, F] using (hHC (d0 + 1) k c).2
        _ = 1 *
          (∑ β : LongCodePoint q R,
            if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
            ring

theorem mooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisyWolff_of_hypercontractiveAt
    {q : ℕ} [NeZero q]
    (hHC : MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q (mooPaperWolffEta q)) :
    MooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisyWolff q := by
  exact
    mooUniformQaryPaperCoordinateTailBasisGroupedHeadSupportNoisy23At_of_hypercontractiveAt
      (q := q)
      (hη0 := mooPaperWolffEta_pos q)
      (hη1 := mooPaperWolffEta_le_one q)
      (hηcube := mooPaperWolffEta_inv_cube q)
      hHC

end

end UniqueGames.ConstantRegime
