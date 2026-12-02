import UniqueGames.ConstantRegime.Coordinates.Quadratic.Wolff

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Reduction

Selected-`lam` fixed-`γ = mooPaperWolffGamma q` quadratic surfaces.

The current fixed-`γ` endgame only consumes the explicit-`zeta` quadratic bounds at the single
parameter

`lam = min (sqrt (η' / 16)) (sqrt 3 / (2 q))`

chosen from the target accuracy parameter `η`.  This file formalizes that weaker selected-`lam`
surface and shows the older all-`lam` fixed-`γ` theorems imply it.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The single `lam` used by the selected-`lam` fixed-`γ` soundness route. -/
def mooExplicitZetaConcreteQLinkedLamSelected
    (q : ℕ) [NeZero q] (η : ℝ) : ℝ :=
  let η0 : ℝ := min η 1
  let η' : ℝ := min η0 (η0 ^ 2)
  let lam0 : ℝ := Real.sqrt (η' / 16)
  let lam1 : ℝ := Real.sqrt 3 / (2 * (q : ℝ))
  min lam0 lam1

theorem mooExplicitZetaConcreteQLinkedLamSelected_pos
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : 0 < η) :
    0 < mooExplicitZetaConcreteQLinkedLamSelected q η := by
  unfold mooExplicitZetaConcreteQLinkedLamSelected
  have hη0 : 0 < min η 1 := by
    exact lt_min hη (by norm_num)
  have hη' : 0 < min (min η 1) ((min η 1) ^ 2) := by
    exact lt_min hη0 (by positivity)
  apply lt_min
  · exact Real.sqrt_pos.2 (by positivity : 0 < min (min η 1) ((min η 1) ^ 2) / 16)
  · have hq_pos : 0 < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_neZero q
    exact div_pos (by positivity) (by positivity)

theorem mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter
    {q : ℕ} [NeZero q] {η : ℝ}
    (_hη : 0 < η) :
    mooExplicitZetaConcreteQLinkedLamSelected q η ≤ (1 : ℝ) / 4 := by
  unfold mooExplicitZetaConcreteQLinkedLamSelected
  have hη0_le : min η 1 ≤ 1 := by
    exact min_le_right _ _
  have hη'_le : min (min η 1) ((min η 1) ^ 2) ≤ 1 := by
    exact le_trans (min_le_left _ _) hη0_le
  have hdiv :
      min (min η 1) ((min η 1) ^ 2) / 16 ≤ (1 : ℝ) / 16 := by
    exact div_le_div_of_nonneg_right hη'_le (by positivity)
  have hsqrt :
      Real.sqrt (min (min η 1) ((min η 1) ^ 2) / 16) ≤ Real.sqrt ((1 : ℝ) / 16) := by
    exact Real.sqrt_le_sqrt hdiv
  calc
    min (Real.sqrt (min (min η 1) ((min η 1) ^ 2) / 16))
        (Real.sqrt 3 / (2 * (q : ℝ)))
      ≤ Real.sqrt (min (min η 1) ((min η 1) ^ 2) / 16) := by
          exact min_le_left _ _
    _ ≤ Real.sqrt ((1 : ℝ) / 16) := hsqrt
    _ = (1 : ℝ) / 4 := by
          norm_num

theorem mooExplicitZetaConcreteQLinkedLamSelected_gap
    {q : ℕ} [NeZero q] {η : ℝ}
    (_hη : 0 < η) :
    mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3 < 1 / (q : ℝ) := by
  unfold mooExplicitZetaConcreteQLinkedLamSelected
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hqlam1 :
      min (Real.sqrt (min (min η 1) ((min η 1) ^ 2) / 16))
          (Real.sqrt 3 / (2 * (q : ℝ)))
        ≤
      Real.sqrt 3 / (2 * (q : ℝ)) := by
    exact min_le_right _ _
  have hhalf :
      min (Real.sqrt (min (min η 1) ((min η 1) ^ 2) / 16))
          (Real.sqrt 3 / (2 * (q : ℝ))) / Real.sqrt 3
        ≤
      1 / (2 * (q : ℝ)) := by
    calc
      min (Real.sqrt (min (min η 1) ((min η 1) ^ 2) / 16))
            (Real.sqrt 3 / (2 * (q : ℝ))) / Real.sqrt 3
        ≤
      (Real.sqrt 3 / (2 * (q : ℝ))) / Real.sqrt 3 := by
            exact div_le_div_of_nonneg_right hqlam1 (le_of_lt hsqrt3_pos)
      _ = 1 / (2 * (q : ℝ)) := by
            field_simp [show (Real.sqrt 3) ≠ 0 by positivity]
  have hq_pos : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero q
  have hhalf_lt :
      (1 : ℝ) / (2 * (q : ℝ)) < 1 / (q : ℝ) := by
    have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
    calc
      (1 : ℝ) / (2 * (q : ℝ)) = ((1 : ℝ) / 2) * (1 / (q : ℝ)) := by
          field_simp [hq_pos.ne']
      _ < 1 * (1 / (q : ℝ)) := by
          nlinarith
      _ = 1 / (q : ℝ) := by ring
  exact lt_of_le_of_lt hhalf hhalf_lt

/-- Selected-`lam` fixed-`γ` full local cube theorem. -/
def MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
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
          (∀ x : LongCodePoint q R,
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x z)
              (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) ∧
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x z))
            ≤
          (((1 : ℝ) / 6) ^ (3 : ℕ)) *
            (Real.sqrt q + 2) ^ (2 : ℕ) *
            (1 / (q : ℝ) -
                mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3) ^ (3 : ℕ) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

/-- Selected-`lam` fixed-`γ` scalar inactive absolute-deviation cube theorem. -/
def MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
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
          (∀ x : LongCodePoint q R,
            Integrable
              (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
                longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr)
              (Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) ∧
          Probability.avg (fun x : LongCodePoint q R =>
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (((1 : ℝ) / 6) ^ (3 : ℕ)) *
            (Real.sqrt q + 2) ^ (2 : ℕ) *
            (1 / (q : ℝ) -
                mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3) ^ (3 : ℕ) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

/-- Selected-`lam` fixed-`γ` quadratic-gap theorem. -/
def MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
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
          Probability.avg (fun x : LongCodePoint q R =>
            |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
                (q := q) (R := R) (mooPaperWolffGamma q) d i h
                (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η)) x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) (mooPaperWolffGamma q) d i h
                (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η)) x|)
            ≤
          (mooExplicitZetaWitnessThirdDerivConst /
              mooExplicitZetaConcreteQLinkedLamSelected q η) *
            ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem
    mooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma_of_allLamAtWolffGamma
    {q : ℕ} [NeZero q]
    (hlocal :
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamAtWolffGamma q) :
    MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  simpa [lam] using
    hlocal d τ hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

theorem
    mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_allLamAtWolffGamma
    {q : ℕ} [NeZero q]
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma q) :
    MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  simpa [lam] using
    hdev d τ hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_allLamAtWolffGamma
    {q : ℕ} [NeZero q]
    (hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  simpa [lam] using
    hquad d τ hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

end

end UniqueGames.ConstantRegime
