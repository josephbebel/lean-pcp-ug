import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.HonestQLinkedWolff
import UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedWitness
import UniqueGames.ConstantRegime.Coordinates.Direct.CubicWolffReduction
import UniqueGames.ConstantRegime.Coordinates.Quadratic.Wolff

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedWolffWitness

Direct Route B witness packaging at the concrete explicit-`zeta` derivative scale
`40 * sqrt 3 / λ`, restricted to the `q`-linked small-`lam` regime
`0 < lam ≤ 1 / 4` and `lam / sqrt 3 < 1 / q`, with the smoothing parameter fixed to

`γ = mooPaperWolffGamma q = 1 - mooPaperWolffEta q`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Direct Route B hypotheses at the concrete explicit-`zeta` derivative scale in the
`q`-linked small-`lam` regime, with the smoothing parameter fixed to `mooPaperWolffGamma q`. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q

theorem
    abs_avg_longCodePaperCoordinateConcreteIncrement_explicitZetaConcreteQLinkedLamWolffGamma_le_of_quadraticGap_combinedCubicAtWolffGamma
    {q : ℕ} [NeZero q]
    (hquad : MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    ∀ d : ℕ, ∀ τ : ℝ,
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
        ∀ i : Fin R,
          |Probability.avg (fun x : LongCodePoint q R =>
            longCodePaperCoordinateDiscreteGaussianAveragedEval
              (q := q) (R := R) (mooPaperWolffGamma q) d i h (mooExplicitZetaWitness lam) x -
            longCodePaperCoordinateGaussianEval
              (q := q) (R := R) (mooPaperWolffGamma q) d i h (mooExplicitZetaWitness lam) x)|
            ≤
          mooUniformQaryPaperCoordinateError q d
            ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ))
            (mooExplicitZetaWitnessThirdDerivConst / lam) := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  let γ : ℝ := mooPaperWolffGamma q
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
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
    hquad d τ hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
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
    isMooUniformQaryPrimitiveWitnessForExplicitZetaConcreteQLinkedLam_longCodeCanonicalGaussianWitness_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubicAtWolffGamma
    {q R : ℕ} [NeZero q] [NeZero R]
    (d : ℕ) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R,
      longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad : MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    IsMooUniformQaryPrimitiveWitnessForExplicitZetaConcreteQLinkedLam
        q (mooPaperWolffGamma q) d τ h
        (longCodeCanonicalGaussianWitness (q := q) (R := R) d h) := by
  let γ : ℝ := mooPaperWolffGamma q
  have hγ0 : 0 < γ := mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := mooPaperWolffGamma_lt_one q
  intro lam hlam hlam_quarter hlam_gap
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
        abs_avg_longCodePaperCoordinateConcreteIncrement_explicitZetaConcreteQLinkedLamWolffGamma_le_of_quadraticGap_combinedCubicAtWolffGamma
          (q := q) hquad hcubic hstruct hζc3
          d τ hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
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
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubicAtWolffGamma
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad : MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma q ρ := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  refine ⟨longCodeCanonicalGaussianWitness (q := q) (R := R) d h, ?_, ?_⟩
  · exact
      isMooUniformQaryPrimitiveWitnessForExplicitZetaConcreteQLinkedLam_longCodeCanonicalGaussianWitness_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubicAtWolffGamma
        (q := q) (R := R) d τ hτ0 hτ1 h hh0 hh1 hmean hinf
        hrealize hquad hcubic hstruct hζc3
  · exact isMooUniformQaryCanonicalWitnessAt_longCodeCanonicalGaussianWitness
      (q := q) (R := R) ρ hρ (mooPaperWolffGamma q) d h

theorem
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamWolffGammaPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma q ρ := by
  rcases hpack with ⟨hrealize, hquad, hcubic, hstruct⟩
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubicAtWolffGamma
      (q := q) ρ hρ hrealize hquad hcubic hstruct hζc3

end

end UniqueGames.ConstantRegime
