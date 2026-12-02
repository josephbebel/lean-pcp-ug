import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.Active.TailCoeffSymmetry

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.TailPairCubicReduction

Cubic reduction on the paired-label coefficient class.

The tail-basis hypothesis here is restricted to coefficient families coming from
the fixed labels `a` and `-a`, as used by the paper-coordinate construction.

The reduction has three steps:

* assume a product-space `L^3` bound for the tail-basis sum built from
  `longCodePaperCoordinateTailCoeffC ... a.1`;
* derive the bound on the corrected complex label coefficients;
* obtain the direct cubic Route B theorem under the stated integrability hypotheses.

The required product-space `L^3` bound concerns this paired-label class, rather
than arbitrary complex tail coefficients.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Exact averaged cube theorem on the paired-label tail coefficient class actually used by the
paper-coordinate route. -/
def MooUniformQaryPaperCoordinateTailPairAveragedCubeBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ S : ℕ,
    ∀ (h : LongCodeRealFunc q (S + 1)),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin (S + 1),
        longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i ≤ τ) →
      ∀ i : Fin (S + 1),
        ∃ C : ℝ,
          0 ≤ C ∧
          (Real.sqrt q + 2) * C ≤ (8 * Real.sqrt q) ^ d ∧
          let μx : Measure (LongCodePoint q (S + 1)) :=
            Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
          let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
            Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
          let μ := μx.prod μz
          ∀ a : LongCodePaperGaussianLabel q,
            MemLp
              (fun p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) =>
                longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i
                  (fun β =>
                    longCodePaperCoordinateTailCoeffC (q := q) (R := S) γ i h a.1 β)
                  p.1 p.2)
              3
              μ
            ∧
            ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
                ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i
                    (fun β =>
                      longCodePaperCoordinateTailCoeffC
                        (q := q) (R := S) γ i h a.1 β)
                    p.1 p.2‖ ^ (3 : ℝ)
              ∂μ
              ≤
            C *
              (longCodePaperCoordinateTailCoeffMass
                (q := q) (R := S) γ d i h a) ^ (3 / 2 : ℝ)

theorem
    mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound_of_tailPairAveragedCubeBound
    {q : ℕ} [NeZero q]
    (htail : MooUniformQaryPaperCoordinateTailPairAveragedCubeBound q) :
    MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hR0 : R ≠ 0 := NeZero.ne R
  cases' Nat.exists_eq_succ_of_ne_zero hR0 with S hR
  subst hR
  rcases htail γ d τ hγ0 hγ1 hτ0 hτ1 S h hh0 hh1 hmean hinf i with
    ⟨C, hC, htailC, htail_cube⟩
  let m2 : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateTailCoeffMass (q := q) (R := S) γ d i h a
  refine ⟨C, m2, hC, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold m2 longCodePaperCoordinateTailCoeffMass
    exact Finset.sum_nonneg fun β _ => by
      split_ifs <;> simp [Complex.normSq_nonneg]
  ·
    let μx : Measure (LongCodePoint q (S + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
    let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
      Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
    let μ : Measure (LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ)) :=
      μx.prod μz
    intro a
    let c : LongCodePoint q S → ℂ := fun β =>
      longCodePaperCoordinateTailCoeffC (q := q) (R := S) γ i h a.1 β
    have hcoeff_eq :
        ∀ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := S + 1) γ d i h a p.1 p.2
            =
          longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2 := by
      intro p
      rcases p with ⟨x, z⟩
      simpa [longCodePaperCoordinateTailBasisSumC, c] using
        longCodePaperCoordinateGaussianLabelCoeffC_eq_sum_tailCoeff_mul_tailBasis
          (q := q) (R := S) γ d i h a x z
    rw [show
        (fun p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) =>
          longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := S + 1) γ d i h a p.1 p.2)
          =
        (fun p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) =>
          longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2) by
          funext p
          exact hcoeff_eq p]
    simpa [μx, μz, μ] using (htail_cube a).1
  ·
    let μx : Measure (LongCodePoint q (S + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
    let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
      Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
    let μ : Measure (LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ)) :=
      μx.prod μz
    intro a
    let c : LongCodePoint q S → ℂ := fun β =>
      longCodePaperCoordinateTailCoeffC (q := q) (R := S) γ i h a.1 β
    have hcoeff_eq :
        ∀ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := S + 1) γ d i h a p.1 p.2
            =
          longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2 := by
      intro p
      rcases p with ⟨x, z⟩
      simpa [longCodePaperCoordinateTailBasisSumC, c] using
        longCodePaperCoordinateGaussianLabelCoeffC_eq_sum_tailCoeff_mul_tailBasis
          (q := q) (R := S) γ d i h a x z
    have hint_eq :
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖longCodePaperCoordinateGaussianLabelCoeffC
                (q := q) (R := S + 1) γ d i h a p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          =
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2‖ ^ (3 : ℝ)
          ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards with p
      rw [hcoeff_eq p]
    rw [hint_eq]
    simpa [μx, μz, μ, m2, c, longCodePaperCoordinateTailCoeffMass] using (htail_cube a).2
  · have hsum_m2 :
        ∑ a : LongCodePaperGaussianLabel q, m2 a
          ≤
        longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i := by
      simpa [m2] using
        sum_longCodePaperCoordinateTailCoeffMass_le_lowDegreeInfluence
          (q := q) (R := S) γ d i h hγ0 hγ1
    have hm2_nonneg :
        0 ≤ ∑ a : LongCodePaperGaussianLabel q, m2 a := by
      exact Finset.sum_nonneg fun a _ => by
        exact show 0 ≤ m2 a by
          unfold m2 longCodePaperCoordinateTailCoeffMass
          exact Finset.sum_nonneg fun β _ => by
            split_ifs <;> simp [Complex.normSq_nonneg]
    have hrpow :
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)
          ≤
        (longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i) ^ (3 / 2 : ℝ) := by
      have hinf_nonneg :
          0 ≤ longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i := by
        unfold longCodeLowDegreeInfluence
        exact Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _
      exact Real.rpow_le_rpow hm2_nonneg hsum_m2 (by norm_num)
    calc
      (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ))
        =
      ((Real.sqrt q + 2) * C) *
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by ring
      _ ≤
      ((8 * Real.sqrt q) ^ d) *
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right htailC (by positivity)
      _ ≤
      ((8 * Real.sqrt q) ^ d) *
        (longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i ^ (3 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hrpow (by positivity)

theorem
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_tailPairAveragedCubeBound
    {q : ℕ} [NeZero q]
    (hblock_int : MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q)
    (hV_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (htail : MooUniformQaryPaperCoordinateTailPairAveragedCubeBound q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q := by
  refine
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_averagedLabelCoeffCubeBound
      (q := q) hblock_int hV_int ?_
  exact
    mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound_of_tailPairAveragedCubeBound
      (q := q) htail

end

end UniqueGames.ConstantRegime
