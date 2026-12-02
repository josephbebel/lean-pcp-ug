import UniqueGames.ConstantRegime.Coordinates.Active.MomentCoeffLp
import UniqueGames.ConstantRegime.Coordinates.Direct.CubicReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.CoeffCubicReduction

Conditional direct cubic bound from coefficientwise label `L^3` bounds.

The reduction uses:

* `UniqueGames.ConstantRegime.Coordinates.Active.MomentAveraged` reduces the concrete cubic majorants to
  `V^(3/2)`, where `V = ∑ₐ |cₐ|²`;
* `UniqueGames.ConstantRegime.Coordinates.Active.MomentCoeffLp` proves the `L^3 -> L^(3/2)` step
  for the coefficient family `cₐ`.

If each active label coefficient has a uniform `L^3` bound with a shared second-mass budget,
the active-moment bound follows. Together with the stated integrability hypotheses, it implies
the direct concrete cubic bound.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

def MooUniformQaryPaperCoordinateGaussianLabelCoeffCubeBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        ∃ C : ℝ, ∃ m2 : LongCodePaperGaussianLabel q → ℝ,
          0 ≤ C ∧
          (∀ a, 0 ≤ m2 a) ∧
          (∀ x : LongCodePoint q R,
            ∀ a : LongCodePaperGaussianLabel q,
              MemLp
                (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                  longCodePaperCoordinateGaussianLabelCoeffC
                    (q := q) (R := R) γ d i h a x z)
                3
                (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) ∧
          (∀ x : LongCodePoint q R,
            ∀ a : LongCodePaperGaussianLabel q,
              ∫ z, ‖longCodePaperCoordinateGaussianLabelCoeffC
                  (q := q) (R := R) γ d i h a x z‖ ^ (3 : ℝ)
                ∂(Gaussian.gaussianPi (longCodePaperGaussianDim q R))
                ≤
              C * (m2 a) ^ (3 / 2 : ℝ)) ∧
          (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ))
            ≤
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateCombinedActiveMomentBound_of_labelCoeffCubeBound
    {q : ℕ} [NeZero q]
    (hcoeff : MooUniformQaryPaperCoordinateGaussianLabelCoeffCubeBound q) :
    MooUniformQaryPaperCoordinateCombinedActiveMomentBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  rcases hcoeff γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i with
    ⟨C, m2, hC, hm2, hc_mem, hcube, hbound⟩
  have havg :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
        ≤
      C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              (longCodePaperCoordinateActiveLabelNormSqMass
                (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
        ≤
      Probability.avg (fun _ : LongCodePoint q R =>
        C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)) := by
          exact
            Slice.avg_le_avg_of_mono (α := LongCodePoint q R) (fun x _ => by
              exact
                gaussianMean_activeLabelNormSqMass_rpow_threeHalves_le_of_labelCubeBounds
                  (q := q) (R := R) γ d i h x (hc_mem x) C m2 hC hm2 (hcube x))
      _ = C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
          simpa using
            (UniqueGames.avg_const (α := LongCodePoint q R)
              (c := C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)))
  have hfac_nonneg : 0 ≤ Real.sqrt q + 2 := by
    positivity
  calc
    (Real.sqrt q + 2) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              (longCodePaperCoordinateActiveLabelNormSqMass
                (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
      ≤
    (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left havg hfac_nonneg
    _ ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := hbound

theorem mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_labelCoeffCubeBound
    {q : ℕ} [NeZero q]
    (hblock_int : MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q)
    (hV_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hcoeff : MooUniformQaryPaperCoordinateGaussianLabelCoeffCubeBound q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q := by
  refine
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_activeMomentPackage
      (q := q) ?_
  exact
    ⟨hblock_int, hV_int,
      mooUniformQaryPaperCoordinateCombinedActiveMomentBound_of_labelCoeffCubeBound
        (q := q) hcoeff⟩

end

end UniqueGames.ConstantRegime
