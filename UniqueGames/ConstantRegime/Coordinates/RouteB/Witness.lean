import UniqueGames.LongCodeMOO.Soundness.Honest
import UniqueGames.ConstantRegime.Coordinates.Direct.Witness

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.Witness

Route B witness packaging for the direct paper-coordinate chain.

This file keeps the direct concrete chain and the combined cubic package from
`LongCodeMOOPaperCoordinateConcreteDirectWitness`, but replaces the false universal-`Ψ`
quadratic-gap assumption with the only surface actually needed downstream: the explicit-`ζ`
quadratic-gap bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Route B quadratic-gap input for the direct concrete chain: only the explicit-`ζ` family,
not arbitrary `C³` tests. -/
def MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect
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
      ∀ lam : ℝ, 0 < lam →
      ∀ M : ℝ,
        MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
            ≤
          M * ((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- Direct Route B package: the concrete chain, the explicit-`ζ` quadratic-gap surface,
the combined cubic bound, and the routine structural common-approximation hypotheses. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q

theorem abs_avg_longCodePaperCoordinateConcreteIncrement_explicitZeta_le_of_quadraticGap_combinedCubic
    {q : ℕ} [NeZero q]
    (hquad : MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q) :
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
        ∀ lam : ℝ, ∀ M : ℝ,
          0 < lam →
          MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
          ∀ i : Fin R,
            |Probability.avg (fun x : LongCodePoint q R =>
              longCodePaperCoordinateDiscreteGaussianAveragedEval
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
              longCodePaperCoordinateGaussianEval
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)|
              ≤
            mooUniformQaryPaperCoordinateError q d
              ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam M hlam hC3 i
  let discCubicAvg : ℝ :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x z))
  let gaussCubicAvg : ℝ :=
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant
        (q := q) (R := R) γ d i h x)
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (abs_nonneg (iteratedDeriv 3 (mooExplicitZetaWitness lam) 0)) (hC3.2 0)
  have hscale_avg :
      ∀ f : LongCodePoint q R → ℝ,
        Probability.avg (fun x : LongCodePoint q R => M * ((1 : ℝ) / 6) * f x) =
          M * ((1 : ℝ) / 6) * Probability.avg f := by
    intro f
    calc
      Probability.avg (fun x : LongCodePoint q R => M * ((1 : ℝ) / 6) * f x)
        =
      Probability.avg (fun x : LongCodePoint q R => f x * (M * ((1 : ℝ) / 6))) := by
          refine avg_congr ?_
          intro x
          ring
      _ =
      Probability.avg f * (M * ((1 : ℝ) / 6)) := by
          simpa using (Probability.avg_mul_const
            (f := f) (c := M * ((1 : ℝ) / 6))).symm
      _ =
      M * ((1 : ℝ) / 6) * Probability.avg f := by
          ring
  have hdisc_avg :
      Probability.avg (fun x : LongCodePoint q R =>
        |longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
        ≤
      M * ((1 : ℝ) / 6) * discCubicAvg := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          |longCodePaperCoordinateDiscreteGaussianAveragedEval
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
            longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
          M * ((1 : ℝ) / 6) *
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x z)) := by
            refine Probability.avg_le_avg ?_
            intro x
            rcases hstruct γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
                (mooExplicitZetaWitness lam) M hC3 i x with
              ⟨hdisc_eval_int, hdisc_quad_int, hdisc_cube_int, _, _, _, _⟩
            exact abs_longCodePaperCoordinateDiscreteGaussianEval_sub_quadraticApprox_le
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) M hC3 x
              hdisc_eval_int hdisc_quad_int hdisc_cube_int
      _ = M * ((1 : ℝ) / 6) * discCubicAvg := by
            simpa [discCubicAvg] using
              hscale_avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                  (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                    (q := q) (R := R) γ d i h x z))
  have hgauss_avg :
      Probability.avg (fun x : LongCodePoint q R =>
        |longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
        ≤
      M * ((1 : ℝ) / 6) * gaussCubicAvg := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          |longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
            longCodePaperCoordinateGaussianEval
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
          M * ((1 : ℝ) / 6) *
            longCodePaperCoordinateGaussianCubicMajorant
              (q := q) (R := R) γ d i h x) := by
            refine Probability.avg_le_avg ?_
            intro x
            rcases hstruct γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
                (mooExplicitZetaWitness lam) M hC3 i x with
              ⟨_, _, _, hgauss_eval_int, hgauss_quad_int, hquad_exact, hgauss_cube_int⟩
            have hpt :=
              abs_longCodePaperCoordinateGaussianEval_sub_quadraticApprox_le
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) M hC3 x
                hgauss_eval_int hgauss_quad_int hquad_exact hgauss_cube_int
            simpa [abs_sub_comm] using hpt
      _ = M * ((1 : ℝ) / 6) * gaussCubicAvg := by
            simpa [gaussCubicAvg] using
              hscale_avg (fun x : LongCodePoint q R =>
                longCodePaperCoordinateGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x)
  have hquad_i :=
    hquad γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam M hC3 i
  have hcubic_i :=
    hcubic γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)|
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
        longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|) +
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|) +
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|) := by
          exact
            abs_avg_coordinateDiscreteGaussianAveragedEval_sub_gaussianEval_le_three_avgs
              γ d i h (mooExplicitZetaWitness lam)
    _ ≤
      M * ((1 : ℝ) / 6) * discCubicAvg +
      M * ((1 : ℝ) / 6) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) +
      M * ((1 : ℝ) / 6) * gaussCubicAvg := by
          gcongr
          simpa [mul_assoc, mul_left_comm, mul_comm] using hquad_i
    _ ≤
      mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          unfold discCubicAvg gaussCubicAvg mooUniformQaryPaperCoordinateError at *
          nlinarith

theorem isMooUniformQaryPrimitiveWitnessForExplicitZeta_longCodeCanonicalGaussianWitness_of_concreteIncrementExistence_of_explicitZetaQuadraticGap_combinedCubic
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (τ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R,
      longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad : MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q) :
    IsMooUniformQaryPrimitiveWitnessForExplicitZeta q γ d τ h
      (longCodeCanonicalGaussianWitness (q := q) (R := R) d h) := by
  intro lam hlam M hC3
  rcases hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf (mooExplicitZetaWitness lam) with
    ⟨G, Δ, hG0, hGR, hinc, hΔ⟩
  have hsum :
      ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
        ≤ τ ^ (1 / 2 : ℝ) * d := by
    exact sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf
      (q := q) (R := R) d h τ (le_of_lt hτ0) hh0 hh1 hinf
  have hM0 : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
  have hfac : 0 ≤ M * ((1 : ℝ) / 3) := by
    nlinarith
  have hstep' :
      ∀ i : Fin R, |G (i.1 + 1) - G i.1|
        ≤
      M * ((1 : ℝ) / 3) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) := by
    intro i
    have hΔi := hΔ i
    rw [hinc i.1 i.2, hΔi]
    have hnegavg :
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)
          =
        -Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x) := by
            calc
              Probability.avg (fun x : LongCodePoint q R =>
                  longCodePaperCoordinateGaussianEval
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
                  longCodePaperCoordinateDiscreteGaussianAveragedEval
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)
                =
              Probability.avg (fun x : LongCodePoint q R =>
                  -(longCodePaperCoordinateDiscreteGaussianAveragedEval
                      (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
                    longCodePaperCoordinateGaussianEval
                      (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)) := by
                        refine avg_congr ?_
                        intro x
                        ring
              _ =
              -Probability.avg (fun x : LongCodePoint q R =>
                  longCodePaperCoordinateDiscreteGaussianAveragedEval
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
                  longCodePaperCoordinateGaussianEval
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x) := by
                      unfold Probability.avg
                      rw [Finset.sum_neg_distrib]
                      ring
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)|
        =
      |Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x)| := by
            rw [hnegavg, abs_neg]
      _ ≤
        mooUniformQaryPaperCoordinateError q d
          ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M :=
        abs_avg_longCodePaperCoordinateConcreteIncrement_explicitZeta_le_of_quadraticGap_combinedCubic
          (q := q) hquad hcubic hstruct
          γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam M hlam hC3 i
      _ = M * ((1 : ℝ) / 3) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
            unfold mooUniformQaryPaperCoordinateError
            ring
  have hsum_eq :
      Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) =
        ∑ i : Fin R, |G (i.1 + 1) - G i.1| := by
    simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ => |G (k + 1) - G k|) R).symm
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        mooExplicitZetaWitness lam
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean
          (longCodeCanonicalGaussianWitness (q := q) (R := R) d h).n
          (fun z =>
            mooExplicitZetaWitness lam
              ((longCodeCanonicalGaussianWitness (q := q) (R := R) d h).s z))|
      = |G R - G 0| := by
          rw [hG0, hGR]
          simp [longCodeCanonicalGaussianWitness, longCodeCanonicalGaussianPoly, abs_sub_comm]
    _ ≤ Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) := abs_sub_le_sum_range_succ G R
    _ = ∑ i : Fin R, |G (i.1 + 1) - G i.1| := hsum_eq
    _ ≤ ∑ i : Fin R,
          M * ((1 : ℝ) / 3) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hstep' i
    _ = M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
        ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
          rw [← Finset.mul_sum]
          ring
    _ ≤ M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d * (τ ^ (1 / 2 : ℝ) * d) := by
          gcongr
    _ = mooUniformQaryPaperTestError q d τ M := by
          unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
          ring

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamily_of_concreteIncrementExistence_of_explicitZetaQuadraticGap_combinedCubic
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad : MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  refine ⟨longCodeCanonicalGaussianWitness (q := q) (R := R) d h, ?_, ?_⟩
  · exact
      isMooUniformQaryPrimitiveWitnessForExplicitZeta_longCodeCanonicalGaussianWitness_of_concreteIncrementExistence_of_explicitZetaQuadraticGap_combinedCubic
        (q := q) (R := R) γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
        hrealize hquad hcubic hstruct
  · exact isMooUniformQaryCanonicalWitnessAt_longCodeCanonicalGaussianWitness
      (q := q) (R := R) ρ hρ γ d h

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamily_of_concreteDirectExplicitZetaPackage
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaPackage q) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ := by
  rcases hpack with ⟨hrealize, hquad, hcubic, hstruct⟩
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamily_of_concreteIncrementExistence_of_explicitZetaQuadraticGap_combinedCubic
      (q := q) ρ hρ hrealize hquad hcubic hstruct

end

end UniqueGames.ConstantRegime
