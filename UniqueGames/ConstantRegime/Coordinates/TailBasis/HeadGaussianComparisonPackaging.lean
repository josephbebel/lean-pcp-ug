import UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadGaussianComparisonWolff
import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedComparison
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadGaussianComparisonPackaging

Package the fixed-`x` head-Gaussian comparison into the public product-space theorem
`MooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt`.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

lemma measurable_longCodePaperGaussianTail_prod
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    Measurable
      (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
        longCodePaperGaussianTail (q := q) (R := R) k p.2) := by
  refine Measurable.of_eval ?_
  intro i
  change Measurable
    (((fun f : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
        f ((longCodePaperGaussianEquiv q (R + 1))
          (k.succAbove ((longCodePaperGaussianEquiv q R).symm i).1,
            ((longCodePaperGaussianEquiv q R).symm i).2))) ∘
      Prod.snd))
  exact
    (measurable_pi_apply
      ((longCodePaperGaussianEquiv q (R + 1))
        (k.succAbove ((longCodePaperGaussianEquiv q R).symm i).1,
          ((longCodePaperGaussianEquiv q R).symm i).2))).comp measurable_snd

lemma measurable_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC_prod
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Measurable
      (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
        longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
          (q := q) (R := R) η d k c p.1
          (longCodePaperGaussianTail (q := q) (R := R) k p.2)) := by
  have htail_meas := measurable_longCodePaperGaussianTail_prod (q := q) (R := R) k
  unfold longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
  refine Finset.measurable_sum _ ?_
  intro S hS
  have hmono_meas :
      Measurable
        (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
          longCodePaperCoordinateHeadSupportGaussianMonomial (q := q) (R := R) S
            (longCodePaperGaussianTail (q := q) (R := R) k p.2)) := by
    exact
      (measurable_longCodePaperCoordinateHeadSupportGaussianMonomial
        (q := q) (R := R) S).comp htail_meas
  have hblock_meas :
      Measurable
        (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
          longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S p.1) := by
    exact
      (Measurable.of_discrete
        (f := fun x : LongCodePoint q (R + 1) =>
          longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockSumC
            (q := q) (R := R) η d k c S x)).comp measurable_fst
  have hconst_meas :
      Measurable
        (fun _ :
          LongCodePoint q (R + 1) ×
            (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
          ((η : ℂ) ^ S.card)) := measurable_const
  convert (hconst_meas.mul hmono_meas).mul hblock_meas using 1
  funext p
  simp [mul_assoc]

lemma measurable_longCodePaperCoordinateTailBasisSumC_noisyCoeff_prod
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Measurable
      (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
        longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
          p.1 p.2) := by
  let G :
      LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) → ℂ :=
    fun p =>
      longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
        (q := q) (R := R) η d k c p.1
        (longCodePaperGaussianTail (q := q) (R := R) k p.2)
  have hG : Measurable G :=
    measurable_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC_prod
      (q := q) (R := R) η d k c
  convert hG using 1
  ext p
  exact
    longCodePaperCoordinateTailBasisSumC_noisyCoeff_eq_headGaussianTailNoisySumC_comp_tail
      (q := q) (R := R) η d k c p.1 p.2

lemma integrable_absCube_longCodePaperCoordinateTailBasisSumC_noisyCoeff_section
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Integrable
      (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
        ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            x z‖ ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))) := by
  let Ftail : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ :=
    fun y =>
      ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
          (q := q) (R := R) η d k c x y‖ : ℂ) ^ (3 : ℕ))
  have htail_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
          ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
              (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    simpa using
      integrable_absCube_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
        (q := q) (R := R) η d k c x
  have hFtail_int :
      Integrable Ftail (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) :=
    by
      change
        Integrable
          (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
            ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x y‖ : ℂ) ^ (3 : ℕ)))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R))
      simpa [Complex.ofReal_pow] using (Integrable.ofReal (𝕜 := ℂ) htail_int)
  have htail_lift :=
    integrable_longCodePaperGaussianTail_of_integrable
      (q := q) (R := R) k Ftail hFtail_int
  have htail_lift_real :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
          ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
              (q := q) (R := R) η d k c x
              (longCodePaperGaussianTail (q := q) (R := R) k z)‖ ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))) := by
    have htail_lift_re :
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
            ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x
                (longCodePaperGaussianTail (q := q) (R := R) k z)‖ ^ (3 : ℕ) : ℝ) : ℂ).re)
          (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))) := by
      simpa [Ftail, Complex.ofReal_pow] using htail_lift.re
    simpa [complex_ofReal_pow_re] using htail_lift_re
  refine htail_lift_real.congr ?_
  filter_upwards with z
  rw [longCodePaperCoordinateTailBasisSumC_noisyCoeff_eq_headGaussianTailNoisySumC_comp_tail]

lemma gaussianMean_norm_longCodePaperCoordinateTailBasisSumC_noisyCoeff_section_le
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2)
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            x z‖ ^ (3 : ℕ))
      ≤
    (Real.sqrt q + 2) *
      (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
        (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
  let Ftail : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ :=
    fun y =>
      ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
          (q := q) (R := R) η d k c x y‖ : ℂ) ^ (3 : ℕ))
  have htail_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
          ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
              (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    simpa using
      integrable_absCube_longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
        (q := q) (R := R) η d k c x
  have hFtail_int :
      Integrable Ftail (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) :=
    by
      change
        Integrable
          (fun y : Fin (longCodePaperGaussianDim q R) → ℝ =>
            ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x y‖ : ℂ) ^ (3 : ℕ)))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R))
      simpa [Complex.ofReal_pow] using (Integrable.ofReal (𝕜 := ℂ) htail_int)
  have htailC :=
    gaussianMeanC_longCodePaperGaussianTail_eq_of_integrable
      (q := q) (R := R) (k := k) (F := Ftail) hFtail_int
  have hpoint :
      (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
        ((‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => (((η : ℂ) ^ longCodeDegree (q := q) β) * c β))
            x z‖ : ℂ) ^ (3 : ℕ)))
        =
      fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
        ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x
            (longCodePaperGaussianTail (q := q) (R := R) k z)‖ : ℂ) ^ (3 : ℕ)) := by
    funext z
    have hbase :
        longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
          x z
          =
        longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
          (q := q) (R := R) η d k c x
          (longCodePaperGaussianTail (q := q) (R := R) k z) :=
      longCodePaperCoordinateTailBasisSumC_noisyCoeff_eq_headGaussianTailNoisySumC_comp_tail
        (q := q) (R := R) η d k c x z
    simpa [Complex.ofReal_pow] using
      congrArg (fun w : ℂ => ((‖w‖ : ℂ) ^ (3 : ℕ))) hbase
  have hcube_eq :
      Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              x z‖ ^ (3 : ℕ))
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun y =>
          ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ)) := by
    apply Complex.ofReal_injective
    rw [← gaussianMeanC_ofReal, ← gaussianMeanC_ofReal]
    simp_rw [Complex.ofReal_pow]
    calc
      gaussianMeanC (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            ((‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
                (fun β => (((η : ℂ) ^ longCodeDegree (q := q) β) * c β))
                x z‖ : ℂ) ^ (3 : ℕ)))
          =
        gaussianMeanC (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x
                (longCodePaperGaussianTail (q := q) (R := R) k z)‖ : ℂ) ^ (3 : ℕ))) := by
            apply gaussianMeanC_eq_of_pointwise
            intro z
            exact congrFun hpoint z
      _ = gaussianMeanC (longCodePaperGaussianDim q R) Ftail := htailC
      _ =
        gaussianMeanC (longCodePaperGaussianDim q R)
          (fun y =>
            ((‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
                (q := q) (R := R) η d k c x y‖ : ℂ) ^ (3 : ℕ))) := by
            rfl
  calc
    Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
            x z‖ ^ (3 : ℕ))
      =
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun y =>
        ‖longCodePaperCoordinateTailBasisHeadGaussianTailNoisySumC
            (q := q) (R := R) η d k c x y‖ ^ (3 : ℕ)) := hcube_eq
    _ ≤
      (Real.sqrt q + 2) *
        (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
          (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ) := by
      exact
        gaussianMean_norm_headGaussianTailNoisySum_le_sqrt_q_add_two_mul_blockMass
          (q := q) (R := R) hη0 hηle d k c x

theorem mooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt_of_nonneg_le_inv_sqrt_two
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2) :
    MooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt q η := by
  intro R d k
  dsimp
  intro c
  let μx : Measure (LongCodePoint q (R + 1)) :=
    Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
  let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
  let μ : Measure (LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ)) :=
    μx.prod μz
  let F :
      LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) → ℂ :=
    fun p =>
      longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
        p.1 p.2
  let grouped : LongCodePoint q (R + 1) → ℝ := fun x =>
    (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
      (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ)
  have : IsProbabilityMeasure μx := by
    dsimp [μx]
    infer_instance
  have : IsProbabilityMeasure μz := by
    dsimp [μz]
    infer_instance
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hF_meas : Measurable F := by
    simpa [F] using
      measurable_longCodePaperCoordinateTailBasisSumC_noisyCoeff_prod
        (q := q) (R := R) η d k c
  have hcube_sec :
      ∀ x : LongCodePoint q (R + 1),
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
            ‖F (x, z)‖ ^ (3 : ℕ))
          μz := by
    intro x
    simpa [μz, F] using
      integrable_absCube_longCodePaperCoordinateTailBasisSumC_noisyCoeff_section
        (q := q) (R := R) η d k c x
  have hcube_prod :
      Integrable
        (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
          ‖F p‖ ^ (3 : ℕ))
        μ := by
    have hcube_aesm :
        AEStronglyMeasurable
          (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            ‖F p‖ ^ (3 : ℕ))
          μ :=
      (hF_meas.norm.pow_const 3).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff hcube_aesm]
    constructor
    · exact Filter.Eventually.of_forall hcube_sec
    · exact Integrable.of_finite
  have hcube_prod_r :
      Integrable
        (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
          ‖F p‖ ^ (3 : ℝ))
        μ := by
    simpa using hcube_prod
  have hmem :
      MemLp
        (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
          F p)
        3
        μ := by
    simpa using
      memLp_three_of_integrable_norm_three_headGaussian
        μ F hF_meas.aestronglyMeasurable hcube_prod_r
  have hpoint :
      ∀ x : LongCodePoint q (R + 1),
        Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            ‖F (x, z)‖ ^ (3 : ℕ))
        ≤
        (Real.sqrt q + 2) * grouped x := by
    intro x
    simpa [F, grouped] using
      gaussianMean_norm_longCodePaperCoordinateTailBasisSumC_noisyCoeff_section_le
        (q := q) (R := R) hη0 hηle d k c x
  have havg_point :
      Probability.avg
        (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
            (fun z => ‖F (x, z)‖ ^ (3 : ℕ)))
      ≤
      Probability.avg (fun x : LongCodePoint q (R + 1) => (Real.sqrt q + 2) * grouped x) := by
    exact Slice.avg_le_avg_of_mono (fun x _ => hpoint x)
  have hprod_eq_avg :
      ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
          ‖F p‖ ^ (3 : ℝ)
        ∂μ
        =
      Probability.avg
        (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
            (fun z => ‖F (x, z)‖ ^ (3 : ℕ))) := by
    calc
      ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
          ‖F p‖ ^ (3 : ℝ)
        ∂μ
          =
      ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
          ‖F p‖ ^ (3 : ℕ)
        ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with p
          simp
      _ =
      ∫ x, ∫ z, ‖F (x, z)‖ ^ (3 : ℕ) ∂μz ∂μx := by
          simpa [μ, μx, μz, F] using
            (MeasureTheory.integral_prod
              (μ := μx)
              (ν := μz)
              (f := fun p : LongCodePoint q (R + 1) ×
                  (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
                ‖F p‖ ^ (3 : ℕ))
              hcube_prod)
      _ =
      ∫ x, Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
          (fun z => ‖F (x, z)‖ ^ (3 : ℕ)) ∂μx := by
          refine integral_congr_ae ?_
          filter_upwards with x
          simp [μz, Gaussian.gaussianMean, _root_.gaussianMean]
      _ =
      Probability.avg
        (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
            (fun z => ‖F (x, z)‖ ^ (3 : ℕ))) := by
          simpa [μx] using
            integral_uniformOfFintype_eq_avg
              (f := fun x : LongCodePoint q (R + 1) =>
                Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
                  (fun z => ‖F (x, z)‖ ^ (3 : ℕ)))
  refine ⟨?_, ?_⟩
  · simpa [μ, F] using hmem
  · calc
      ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
          ‖F p‖ ^ (3 : ℝ)
        ∂μ
          =
      Probability.avg
        (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
            (fun z => ‖F (x, z)‖ ^ (3 : ℕ))) := hprod_eq_avg
      _ ≤
      Probability.avg (fun x : LongCodePoint q (R + 1) => (Real.sqrt q + 2) * grouped x) := havg_point
      _ = (Real.sqrt q + 2) * Probability.avg grouped := by
          simpa using
            (Probability.avg_const_mul
              (f := grouped) (c := Real.sqrt q + 2))
      _ =
      (Real.sqrt q + 2) *
        Probability.avg
          (fun x : LongCodePoint q (R + 1) =>
            (longCodePaperCoordinateTailBasisHeadSupportTailNoisyBlockMass
              (q := q) (R := R) η d k c x) ^ (3 / 2 : ℝ)) := by
          rfl

theorem mooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonWolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt q (mooPaperWolffEta q) := by
  exact
    mooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonAt_of_nonneg_le_inv_sqrt_two
      (q := q)
      (η := mooPaperWolffEta q)
      (le_of_lt (mooPaperWolffEta_pos q))
      (mooPaperWolffEta_le_inv_sqrt_two q)

end

end UniqueGames.ConstantRegime
