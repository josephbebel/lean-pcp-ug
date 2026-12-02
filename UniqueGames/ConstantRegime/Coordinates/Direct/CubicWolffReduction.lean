import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffWolffReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.CubicWolffReduction

Fixed-`γ` cubic reduction at the Wolff-aligned smoothing parameter

`γ = mooPaperWolffGamma q = 1 - mooPaperWolffEta q`.

The recursive Wolff route closes the averaged label-coefficient cube theorem exactly at this
parameter. This file packages that result into the corresponding fixed-`γ` active-moment and
direct concrete cubic statements.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Fixed-`γ` active-moment theorem at the Wolff-aligned smoothing parameter. -/
def MooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ,
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        (Real.sqrt q + 2) *
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  (longCodePaperCoordinateActiveLabelNormSqMass
                    (q := q) (R := R) (mooPaperWolffGamma q) d i h x z) ^ (3 / 2 : ℝ)))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- Fixed-`γ` direct concrete cubic theorem at the Wolff-aligned smoothing parameter. -/
def MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ,
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x z)) +
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianCubicMajorant
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x)
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma_of_averagedLabelCoeffCubeBound
    {q : ℕ} [NeZero q]
    (hcoeff : MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma q) :
    MooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let γ : ℝ := mooPaperWolffGamma q
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  rcases hcoeff d τ hτ0 hτ1 h hh0 hh1 hmean hinf i with
    ⟨C, m2, hC, hm2, hc_mem, hcube, hbound⟩
  let μx : Measure (LongCodePoint q R) :=
    Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q R))
  let μz : Measure (Fin (longCodePaperGaussianDim q R) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperGaussianDim q R)
  let μ : Measure (LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ)) :=
    μx.prod μz
  have : IsProbabilityMeasure μx := by
    dsimp [μx]
    infer_instance
  have : IsProbabilityMeasure μz := by
    dsimp [μz]
    infer_instance
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let c :
      LongCodePaperGaussianLabel q →
        LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ :=
    fun a p =>
      longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d i h a p.1 p.2
  have hmoment_prod :
      ∫ p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ),
          (∑ a : LongCodePaperGaussianLabel q, Complex.normSq (c a p)) ^ (3 / 2 : ℝ)
        ∂μ
        ≤
      C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
    exact
      integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds
        (μ := μ) c hc_mem C m2 hC hm2 hcube
  have hmem_sq :
      ∀ a : LongCodePaperGaussianLabel q,
        MemLp (fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
          Complex.normSq (c a p)) (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    intro a
    exact memLp_normSq_of_memLp_three (c a) (hc_mem a)
  have hsum_mem :
      MemLp
        (fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
          ∑ a : LongCodePaperGaussianLabel q, Complex.normSq (c a p))
        (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    simpa using
      (MeasureTheory.memLp_finsetSum
        (s := Finset.univ)
        (f := fun a : LongCodePaperGaussianLabel q =>
          fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
            Complex.normSq (c a p))
        (hf := fun a _ => hmem_sq a))
  have hmass_int :
      Integrable
        (fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h p.1 p.2) ^ (3 / 2 : ℝ))
        μ := by
    have hsum_int :
        Integrable
          (fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
            ‖∑ a : LongCodePaperGaussianLabel q, Complex.normSq (c a p)‖ ^
              ((ENNReal.ofReal (3 / 2 : ℝ)).toReal))
          μ := by
      simpa using
        (MeasureTheory.MemLp.integrable_norm_rpow' (μ := μ) (hf := hsum_mem))
    refine hsum_int.congr ?_
    filter_upwards with p
    have hnonneg : 0 ≤ ∑ a : LongCodePaperGaussianLabel q, Complex.normSq (c a p) := by
      exact Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
    rcases p with ⟨x, z⟩
    rw [show ((ENNReal.ofReal (3 / 2 : ℝ)).toReal) = (3 / 2 : ℝ) by norm_num]
    simp [c, γ, longCodePaperCoordinateActiveLabelNormSqMass, Real.norm_of_nonneg hnonneg]
  have hmoment :
      ∫ p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ),
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h p.1 p.2) ^ (3 / 2 : ℝ)
        ∂μ
        ≤
      C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
    simpa [c, γ, longCodePaperCoordinateActiveLabelNormSqMass] using hmoment_prod
  have havg_eq :
      ∫ p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ),
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h p.1 p.2) ^ (3 / 2 : ℝ)
        ∂μ
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))) := by
    let F :
        LongCodePoint q R →
          (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ := fun x z =>
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)
    have hF_int : Integrable (Function.uncurry F) (μx.prod μz) := by
      change
        Integrable
          (fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h p.1 p.2) ^ (3 / 2 : ℝ))
          (μx.prod μz)
      simpa [μ] using hmass_int
    calc
      ∫ p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ),
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h p.1 p.2) ^ (3 / 2 : ℝ)
        ∂μ
          =
      ∫ p, Function.uncurry F p ∂(μx.prod μz) := by
            simp [μ, μx, μz, F, Function.uncurry]
      _ =
      ∫ x, ∫ z, F x z ∂μz ∂μx := by
            simpa [MeasureTheory.integral_prod, Function.uncurry] using
              (MeasureTheory.integral_prod
                (μ := μx) (ν := μz) (f := Function.uncurry F) hF_int)
      _ =
      ∫ x, Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)) ∂μx := by
            refine integral_congr_ae ?_
            filter_upwards with x
            simp [F, μz, Gaussian.gaussianMean, _root_.gaussianMean]
      _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))) := by
            simpa [μx] using
              integral_uniformOfFintype_eq_avg
                (f := fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                    (fun z =>
                      (longCodePaperCoordinateActiveLabelNormSqMass
                        (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
  have hfac_nonneg : 0 ≤ Real.sqrt q + 2 := by
    positivity
  calc
    (Real.sqrt q + 2) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              (longCodePaperCoordinateActiveLabelNormSqMass
                (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
      =
    (Real.sqrt q + 2) *
        ∫ p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ),
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h p.1 p.2) ^ (3 / 2 : ℝ)
        ∂μ := by
          rw [havg_eq]
    _ ≤
    (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hmoment hfac_nonneg
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := hbound

theorem mooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma_recursive
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma q := by
  exact
    mooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma_of_averagedLabelCoeffCubeBound
      (q := q)
      (mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma_recursive
        (q := q))

theorem
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_blockIntegrable_and_averagedLabelCoeffCubeBoundAtWolffGamma
    {q : ℕ} [NeZero q]
    (hblock_int : MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q)
    (hV_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hcoeff : MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q := by
  let γ : ℝ := mooPaperWolffGamma q
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  have hmoment :
      MooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma q :=
    mooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma_of_averagedLabelCoeffCubeBound
      (q := q) hcoeff
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x z)) +
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant
        (q := q) (R := R) γ d i h x)
      ≤
    (Real.sqrt q + 2) *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ))) := by
        exact
          avg_combinedPaperCoordinateCubicMajorants_le_sqrt_q_add_two_mul
            (q := q) (R := R) γ d i h
            (hblock_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i)
            (hV_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i)
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
        exact hmoment d τ hτ0 hτ1 h hh0 hh1 hmean hinf i

end

end UniqueGames.ConstantRegime
