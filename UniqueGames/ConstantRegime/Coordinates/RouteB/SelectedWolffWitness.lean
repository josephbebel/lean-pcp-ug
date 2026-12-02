import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.HonestSelectedWolff
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffWitness

Direct Route B witness packaging at the selected-`lam` Wolff-`γ` quadratic surface.

This fixed-`γ` endpoint requires the quadratic input only at the single parameter

`lam = min (sqrt (η' / 16)) (sqrt 3 / (2 q))`

chosen by the soundness argument.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Direct Route B package at fixed `γ = mooPaperWolffGamma q`, with the quadratic input reduced
to the selected-`lam` surface actually consumed downstream. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q

theorem
    abs_avg_longCodePaperCoordinateConcreteIncrement_explicitZetaConcreteQLinkedLamSelectedLamWolffGamma_le_of_quadraticGapSelected_combinedCubicAtWolffGamma
    {q : ℕ} [NeZero q]
    (hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    ∀ η : ℝ, 0 < η →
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
            |Probability.avg (fun x : LongCodePoint q R =>
              longCodePaperCoordinateDiscreteGaussianAveragedEval
                (q := q) (R := R) (mooPaperWolffGamma q) d i h
                (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η)) x -
              longCodePaperCoordinateGaussianEval
                (q := q) (R := R) (mooPaperWolffGamma q) d i h
                (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η)) x)|
              ≤
            mooUniformQaryPaperCoordinateError q d
              ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ))
              (mooExplicitZetaWitnessThirdDerivConst /
                mooExplicitZetaConcreteQLinkedLamSelected q η) := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let γ : ℝ := mooPaperWolffGamma q
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  let M : ℝ := mooExplicitZetaWitnessThirdDerivConst / lam
  have hC3 : MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M := by
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := hsqrt3.ne'
    have hc3 :=
      hζc3 (lam / Real.sqrt 3) (div_pos hlam hsqrt3)
    have hscale :
        40 / (lam / Real.sqrt 3) =
          mooExplicitZetaWitnessThirdDerivConst / lam := by
      field_simp [hsqrt3_ne, hlam.ne']
      simp [mooExplicitZetaWitnessThirdDerivConst]
    simpa [M, mooExplicitZetaWitness, hscale] using hc3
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
    exact mooUniformThirdDerivBound_nonneg hC3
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
    hquad η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hcubic_i :=
    hcubic d τ hτ0 hτ1 h hh0 hh1 hmean hinf i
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
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ))
        M := by
          unfold discCubicAvg gaussCubicAvg mooUniformQaryPaperCoordinateError at *
          nlinarith

theorem
    isMooUniformQaryPrimitiveWitnessForExplicitZetaConcreteQLinkedLamSelectedAt_longCodeCanonicalGaussianWitness_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcreteSelected_combinedCubicAtWolffGamma
    {q R : ℕ} [NeZero q] [NeZero R]
    (η : ℝ) (hη : 0 < η)
    (d : ℕ) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R,
      longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    IsMooUniformQaryPrimitiveWitnessForExplicitZetaConcreteQLinkedLamAt
        q (mooPaperWolffGamma q) d τ h
        (mooExplicitZetaConcreteQLinkedLamSelected q η)
        (longCodeCanonicalGaussianWitness (q := q) (R := R) d h) := by
  let γ : ℝ := mooPaperWolffGamma q
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  rcases hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf (mooExplicitZetaWitness lam) with
    ⟨G, Δ, hG0, hGR, hinc, hΔ⟩
  have hsum :
      ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
        ≤ τ ^ (1 / 2 : ℝ) * d := by
    exact sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf
      (q := q) (R := R) d h τ (le_of_lt hτ0) hh0 hh1 hinf
  have hstep' :
      ∀ i : Fin R, |G (i.1 + 1) - G i.1|
        ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 3) *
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
          ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ))
          (mooExplicitZetaWitnessThirdDerivConst / lam) :=
        abs_avg_longCodePaperCoordinateConcreteIncrement_explicitZetaConcreteQLinkedLamSelectedLamWolffGamma_le_of_quadraticGapSelected_combinedCubicAtWolffGamma
          (q := q) hquad hcubic hstruct hζc3
          η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i
      _ = (mooExplicitZetaWitnessThirdDerivConst / lam) * ((1 : ℝ) / 3) *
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
          (mooExplicitZetaWitnessThirdDerivConst / lam) * ((1 : ℝ) / 3) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hstep' i
    _ = (mooExplicitZetaWitnessThirdDerivConst / lam) * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
        ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
          rw [← Finset.mul_sum]
          ring
    _ ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
        (τ ^ (1 / 2 : ℝ) * d) := by
          have hconst_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
            dsimp [mooExplicitZetaWitnessThirdDerivConst]
            positivity
          have hlam_nonneg : 0 ≤ lam := le_of_lt hlam
          have hfac_nonneg' :
              0 ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) := by
            exact div_nonneg hconst_nonneg hlam_nonneg
          have hfac_nonneg :
              0 ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) * ((1 : ℝ) / 3) *
                (8 * Real.sqrt q) ^ d := by
            have hthird_nonneg : 0 ≤ ((1 : ℝ) / 3) := by positivity
            have hpow_nonneg : 0 ≤ (8 * Real.sqrt q) ^ d := by positivity
            exact mul_nonneg (mul_nonneg hfac_nonneg' hthird_nonneg) hpow_nonneg
          exact mul_le_mul_of_nonneg_left hsum hfac_nonneg
    _ = mooUniformQaryPaperTestError q d τ (mooExplicitZetaWitnessThirdDerivConst / lam) := by
          unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
          ring

theorem
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcreteSelected_combinedCubicAtWolffGamma
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ := by
  intro η hη
  let η0 : ℝ := min η 1
  have hη00 : 0 < η0 := by
    dsimp [η0]
    apply lt_min hη
    norm_num
  have hη01 : η0 ≤ 1 := by
    dsimp [η0]
    exact min_le_right _ _
  let η' : ℝ := min η0 (η0 ^ 2)
  have hη'0 : 0 < η' := by
    dsimp [η']
    apply lt_min hη00
    positivity
  have hη'half0 : 0 < η' / 2 := by positivity
  let γ : ℝ := mooPaperWolffGamma q
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  rcases exists_degree_for_pow_bound (hρ := le_of_lt hρ.1) (hρlt := hρ.2) (hη := hη'0) with
    ⟨dρ, hdρ⟩
  have hexp_lt : Real.exp (-γ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rcases exists_degree_for_pow_bound
      (hρ := by positivity) (hρlt := hexp_lt) (hη := hη'half0) with
    ⟨de, hde⟩
  let d : ℕ := dρ + de
  have hd_tail :
      ρ ^ (d + 1) ≤ η' := by
    have hρle1 : ρ ≤ 1 := le_of_lt hρ.2
    have hdρ_nonneg : 0 ≤ ρ ^ dρ := by
      exact pow_nonneg (le_of_lt hρ.1) _
    calc
      ρ ^ (d + 1)
        = ρ ^ dρ * ρ ^ (de + 1) := by
            dsimp [d]
            rw [pow_add]
            ring_nf
      _ ≤ ρ ^ dρ * 1 := by
            exact mul_le_mul_of_nonneg_left
              (by simpa only using (pow_le_one₀ (n := de + 1) (le_of_lt hρ.1) hρle1))
              hdρ_nonneg
      _ = ρ ^ dρ := by ring
      _ ≤ η' := hdρ
  have hd_exp :
      Real.exp (-(mooPaperWolffGamma q) * d) ≤ η' / 2 := by
    calc
      Real.exp (-γ * d)
        = Real.exp ((d : ℝ) * (-γ)) := by
            congr 1
            ring
      _ = (Real.exp (-γ)) ^ d := by
            rw [Real.exp_nat_mul]
      _ = (Real.exp (-γ)) ^ dρ * (Real.exp (-γ)) ^ de := by
            dsimp [d]
            rw [pow_add]
      _ ≤ 1 * (Real.exp (-γ)) ^ de := by
            have hde_nonneg : 0 ≤ (Real.exp (-γ)) ^ de := by positivity
            exact mul_le_mul_of_nonneg_right
              (by simpa only using (pow_le_one₀ (n := dρ) (by positivity) (le_of_lt hexp_lt)))
              hde_nonneg
      _ = (Real.exp (-γ)) ^ de := by ring
      _ ≤ η' / 2 := hde
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  let Craw : ℝ :=
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d)
  let Cτ : ℝ := max 1 Craw
  have hCτ0 : 0 < Cτ := by
    dsimp [Cτ]
    positivity
  rcases exists_small_tau_of_rpow (a := (1 / 2 : ℝ)) (C := Cτ) (η := η' / 4)
      (by norm_num) hCτ0 (by positivity) with
    ⟨τ, hτ0, hτ1, hτbound⟩
  have hτbound' :
      Craw * τ ^ (1 / 2 : ℝ) ≤ η' / 4 := by
    calc
      Craw * τ ^ (1 / 2 : ℝ) ≤ Cτ * τ ^ (1 / 2 : ℝ) := by
            have hCraw : Craw ≤ Cτ := le_max_right _ _
            gcongr
      _ ≤ η' / 4 := hτbound
  refine ⟨τ, d, hτ0, hτ1, hd_tail, ?_, ?_, ?_⟩
  · simpa [γ] using hd_exp
  · have hτbound'' := hτbound'
    dsimp only [Craw, lam] at hτbound''
    dsimp [mooUniformQaryPaperTestError, mooUniformQaryPaperScalarError, η0, η',
      mooExplicitZetaConcreteQLinkedLamSelected] at hτbound'' ⊢
    ring_nf at hτbound'' ⊢
    exact hτbound''
  intro R _ h hh0 hh1 hmean hinf
  refine ⟨longCodeCanonicalGaussianWitness (q := q) (R := R) d h, ?_, ?_⟩
  · exact
      isMooUniformQaryPrimitiveWitnessForExplicitZetaConcreteQLinkedLamSelectedAt_longCodeCanonicalGaussianWitness_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcreteSelected_combinedCubicAtWolffGamma
        (q := q) (R := R) η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf
        hrealize hquad hcubic hstruct hζc3
  · exact isMooUniformQaryCanonicalWitnessAt_longCodeCanonicalGaussianWitness
      (q := q) (R := R) ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ (mooPaperWolffGamma q) d h

theorem
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ := by
  rcases hpack with ⟨hrealize, hquad, hcubic, hstruct⟩
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcreteSelected_combinedCubicAtWolffGamma
      (q := q) ρ hρ hrealize hquad hcubic hstruct hζc3

end

end UniqueGames.ConstantRegime
