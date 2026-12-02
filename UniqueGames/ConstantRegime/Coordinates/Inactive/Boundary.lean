import UniqueGames.LongCodeMOO.Zeta.Gluing
import UniqueGames.ConstantRegime.Coordinates.Inactive.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.Boundary

Conditional inactive-slice boundary-mass reduction for small-`lam` explicit `ζ`.

The corrected inactive-slice integrand has the form

`|ζ''(B_i(x, y_r))| * V_i(x, y_r)`.

For the explicit witness family `ζ_λ`, the second derivative vanishes on the inner strip
`(λ / sqrt 3, 1 - λ / sqrt 3)` and is uniformly bounded outside it in the small-`lam`
regime.  This file therefore reduces the weighted corrected-mass theorem to the exact
boundary-mass estimate for the inactive base term. The separate route through an unweighted
boundary-probability estimate is obstructed for `q ≥ 8`; that obstruction does not invalidate
the derivative-support calculation or the conditional weighted-mass comparison here.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

lemma iteratedDeriv_two_mooOneSidedZetaPatch_eq
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 2 (mooOneSidedZetaPatch lam) x = mooOneSidedPatchDeriv2 lam x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ]
  simp [deriv_mooOneSidedZetaPatch hlam, deriv_mooOneSidedPatchDeriv1 hlam]

lemma mooSmoothPatchPolyDeriv2_abs_lt_nine {t : ℝ} (ht : |t| ≤ 1) :
    |mooSmoothPatchPolyDeriv2 t| < 9 := by
  let a : ℝ := -((21 : ℝ) / 16) * t ^ 5
  let b : ℝ := (25 / 8 : ℝ) * t ^ 3
  let c : ℝ := -((45 : ℝ) / 16) * t
  have h5 : |t ^ 5| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 5
  have h3 : |t ^ 3| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 3
  have h1 : |t| ≤ 1 := ht
  have h5' : |a| ≤ 21 / 16 := by
    calc
      |a| = |-(21 / 16 : ℝ)| * |t ^ 5| := by
        dsimp [a]
        rw [abs_mul]
      _ = (21 / 16 : ℝ) * |t ^ 5| := by norm_num
      _ ≤ (21 / 16 : ℝ) * 1 := by
        nlinarith
      _ = 21 / 16 := by ring
  have h3' : |b| ≤ 25 / 8 := by
    calc
      |b| = |(25 / 8 : ℝ)| * |t ^ 3| := by
        dsimp [b]
        rw [abs_mul]
      _ = (25 / 8 : ℝ) * |t ^ 3| := by norm_num
      _ ≤ (25 / 8 : ℝ) * 1 := by
        nlinarith
      _ = 25 / 8 := by ring
  have h1' : |c| ≤ 45 / 16 := by
    calc
      |c| = |-(45 / 16 : ℝ)| * |t| := by
        dsimp [c]
        rw [abs_mul]
      _ = (45 / 16 : ℝ) * |t| := by norm_num
      _ ≤ (45 / 16 : ℝ) * 1 := by
        nlinarith
      _ = 45 / 16 := by ring
  unfold mooSmoothPatchPolyDeriv2
  have hsum :
      |a + b + c + 1| ≤ 21 / 16 + 25 / 8 + 45 / 16 + 1 := by
    have hab12 : |a + b| ≤ |a| + |b| := by simpa using abs_add_le a b
    have hab34 : |c + 1| ≤ |c| + |1| := by simpa using abs_add_le c 1
    have hconst : |(1 : ℝ)| = 1 := by simp
    calc
      |a + b + c + 1| = |(a + b) + (c + 1)| := by ring_nf
      _ ≤ |a + b| + |c + 1| := by simpa using abs_add_le (a + b) (c + 1)
      _ ≤ (|a| + |b|) + (|c| + |1|) := by gcongr
      _ = |a| + |b| + |c| + 1 := by rw [hconst]; ring
      _ ≤ 21 / 16 + 25 / 8 + 45 / 16 + 1 := by
        nlinarith [h5', h3', h1']
  have hsum' :
      |-(21 / 16 : ℝ) * t ^ 5 + (25 / 8 : ℝ) * t ^ 3 - (45 / 16 : ℝ) * t + 1|
        ≤ 21 / 16 + 25 / 8 + 45 / 16 + 1 := by
    simpa [a, b, c, sub_eq_add_neg, add_assoc] using hsum
  refine lt_of_le_of_lt hsum' ?_
  norm_num

lemma abs_iteratedDeriv_two_mooOneSidedZetaPatch_le_nine
    {lam x : ℝ} (hlam : 0 < lam) :
    |iteratedDeriv 2 (mooOneSidedZetaPatch lam) x| ≤ 9 := by
  rw [iteratedDeriv_two_mooOneSidedZetaPatch_eq hlam]
  by_cases hleft : x ≤ -lam
  · have htwo : |(2 : ℝ)| ≤ 9 := by norm_num
    simpa [mooOneSidedPatchDeriv2, hleft] using htwo
  · by_cases hmid : x ≤ lam
    · have habs : |x / lam| ≤ 1 := by
        rw [abs_div]
        refine (div_le_iff₀ (abs_pos.mpr hlam.ne')).2 ?_
        have hxabs : |x| ≤ lam := by
          rw [abs_le]
          constructor <;> linarith
        simpa [abs_of_pos hlam] using hxabs
      have hpatch := le_of_lt (mooSmoothPatchPolyDeriv2_abs_lt_nine habs)
      simpa [mooOneSidedPatchDeriv2, hleft, mooOneSidedMidRightDeriv2, hmid] using hpatch
    · have hzero : |(0 : ℝ)| ≤ 9 := by norm_num
      simp [mooOneSidedPatchDeriv2, hleft, mooOneSidedMidRightDeriv2, hmid]

lemma iteratedDeriv_two_mooOneSidedZetaPatch_reflect
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 2 (fun y : ℝ => mooOneSidedZetaPatch lam (1 - y)) x =
      iteratedDeriv 2 (mooOneSidedZetaPatch lam) (1 - x) := by
  have hcomp :=
    Boolean.Lindeberg.iteratedDeriv_affine_comp
      (ψ := mooOneSidedZetaPatch lam)
      (contDiff_mooOneSidedZetaPatch hlam)
      2
      (by decide)
      1
      (-1)
      x
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
    mul_comm, mul_left_comm, mul_assoc] using hcomp

lemma iteratedDeriv_two_mooExplicitZetaWitness_eq
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 2 (mooExplicitZetaWitness lam) x =
      iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) x +
        iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) (1 - x) := by
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hlam' : 0 < lam / Real.sqrt 3 := by exact div_pos hlam hsqrt3
  let f : ℝ → ℝ := mooOneSidedZetaPatch (lam / Real.sqrt 3)
  let g : ℝ → ℝ := fun y : ℝ => mooOneSidedZetaPatch (lam / Real.sqrt 3) (1 - y)
  have hf2 : ContDiffAt ℝ 2 f x := by
    dsimp [f]
    exact ContDiffAt.of_le
      ((contDiff_mooOneSidedZetaPatch hlam').contDiffAt)
      (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hg2 : ContDiffAt ℝ 2 g x := by
    dsimp [g]
    exact ContDiffAt.of_le
      (((contDiff_mooOneSidedZetaPatch hlam').comp (contDiff_const.sub contDiff_id)).contDiffAt)
      (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hadd :
      iteratedDeriv 2 (f + g) x = iteratedDeriv 2 f x + iteratedDeriv 2 g x :=
    iteratedDeriv_add (n := 2) (f := f) (g := g) (x := x) hf2 hg2
  have hreflect :
      iteratedDeriv 2 g x = iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) (1 - x) := by
    dsimp [g]
    exact iteratedDeriv_two_mooOneSidedZetaPatch_reflect (lam := lam / Real.sqrt 3) hlam'
  change
    iteratedDeriv 2
        (mooOneSidedZetaPatch (lam / Real.sqrt 3) +
          fun y : ℝ => mooOneSidedZetaPatch (lam / Real.sqrt 3) (1 - y)) x =
      iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) x +
        iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) (1 - x)
  exact hadd.trans (by rw [hreflect])

lemma iteratedDeriv_two_mooExplicitZetaWitness_eq_zero_on_innerStrip
    {lam x : ℝ} (hlam : 0 < lam)
    (hx0 : lam / Real.sqrt 3 < x)
    (hx1 : x < 1 - lam / Real.sqrt 3) :
    iteratedDeriv 2 (mooExplicitZetaWitness lam) x = 0 := by
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hlam' : 0 < lam / Real.sqrt 3 := by exact div_pos hlam hsqrt3
  have hx_left :
      iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) x = 0 := by
    exact iteratedDeriv_two_mooOneSidedZetaPatch_of_lt hlam' hx0
  have hx_right :
      iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) (1 - x) = 0 := by
    have hright : lam / Real.sqrt 3 < 1 - x := by linarith
    exact iteratedDeriv_two_mooOneSidedZetaPatch_of_lt hlam' hright
  rw [iteratedDeriv_two_mooExplicitZetaWitness_eq hlam, hx_left, hx_right]
  ring

lemma abs_iteratedDeriv_two_mooExplicitZetaWitness_le_eighteen
    {lam x : ℝ} (hlam : 0 < lam) :
    |iteratedDeriv 2 (mooExplicitZetaWitness lam) x| ≤ 18 := by
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hlam' : 0 < lam / Real.sqrt 3 := by exact div_pos hlam hsqrt3
  calc
    |iteratedDeriv 2 (mooExplicitZetaWitness lam) x|
      = |iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) x +
          iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) (1 - x)| := by
            rw [iteratedDeriv_two_mooExplicitZetaWitness_eq hlam]
    _ ≤
      |iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) x| +
        |iteratedDeriv 2 (mooOneSidedZetaPatch (lam / Real.sqrt 3)) (1 - x)| := by
          exact abs_add_le _ _
    _ ≤ 9 + 9 := by
          gcongr
          · exact abs_iteratedDeriv_two_mooOneSidedZetaPatch_le_nine hlam'
          · exact abs_iteratedDeriv_two_mooOneSidedZetaPatch_le_nine hlam'
    _ = 18 := by ring

lemma abs_iteratedDeriv_two_mooExplicitZetaWitness_le_thirdDerivConst_div
    {lam x : ℝ} (hlam : 0 < lam) (hlam_quarter : lam ≤ (1 : ℝ) / 4) :
    |iteratedDeriv 2 (mooExplicitZetaWitness lam) x|
      ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
  have h18 := abs_iteratedDeriv_two_mooExplicitZetaWitness_le_eighteen (lam := lam) (x := x) hlam
  have hconst :
      (18 : ℝ) ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
    have hmul : (18 : ℝ) * lam ≤ mooExplicitZetaWitnessThirdDerivConst := by
      dsimp [mooExplicitZetaWitnessThirdDerivConst]
      have hlam18 : (18 : ℝ) * lam ≤ 18 * ((1 : ℝ) / 4) := by
        gcongr
      have hsqrt3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
          nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by positivity)]
        have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := by positivity
        nlinarith
      have hconst : 18 * ((1 : ℝ) / 4) ≤ 40 * Real.sqrt 3 := by
        nlinarith
      exact le_trans hlam18 hconst
    exact (le_div_iff₀ hlam).2 hmul
  exact le_trans h18 hconst

/-- Inactive corrected mass restricted to the explicit witness boundary region outside the inner
strip `(lam / sqrt 3, 1 - lam / sqrt 3)`. -/
def longCodePaperCoordinateInactiveBoundaryMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let B :=
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
  let V :=
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
  (if B ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3) then 0 else 1) * V

lemma longCodePaperCoordinateInactiveBoundaryMassIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBoundaryMassIntegrand
      (q := q) (R := R) γ d k h lam x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let V := longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d k h x z0
  by_cases hB : B ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
  · simp [longCodePaperCoordinateInactiveBoundaryMassIntegrand, z0, B, hB]
  · simp [longCodePaperCoordinateInactiveBoundaryMassIntegrand, z0, B, hB]
    exact hV_nonneg

lemma longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_boundaryMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (lam : ℝ) (hlam : 0 < lam) (hlam_quarter : lam ≤ (1 : ℝ) / 4)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h (mooExplicitZetaWitness lam) x yr
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      longCodePaperCoordinateInactiveBoundaryMassIntegrand
        (q := q) (R := R) γ d k h lam x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let V := longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d k h x z0
  by_cases hB : B ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
  · have hzero :
        iteratedDeriv 2 (mooExplicitZetaWitness lam) B = 0 := by
      exact iteratedDeriv_two_mooExplicitZetaWitness_eq_zero_on_innerStrip
        (lam := lam) (x := B) hlam hB.1 hB.2
    simp [longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand,
      longCodePaperCoordinateCorrectedQuadraticMassIntegrand,
      longCodePaperCoordinateInactiveBoundaryMassIntegrand, z0, B, hB, hzero]
  · unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
    unfold longCodePaperCoordinateInactiveBoundaryMassIntegrand
    have hderiv :
        |iteratedDeriv 2 (mooExplicitZetaWitness lam) B|
          ≤
        mooExplicitZetaWitnessThirdDerivConst / lam := by
      exact abs_iteratedDeriv_two_mooExplicitZetaWitness_le_thirdDerivConst_div
        (lam := lam) (x := B) hlam hlam_quarter
    have hconst_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
      have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
        dsimp [mooExplicitZetaWitnessThirdDerivConst]
        positivity
      exact div_nonneg hthird_nonneg (le_of_lt hlam)
    simp [z0, B, hB]
    exact mul_le_mul_of_nonneg_right hderiv hV_nonneg

/-- Boundary-region integrability package for the inactive-slice small-`lam` Route B theorem. -/
def MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveIntegrableConcreteSmallLam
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
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 →
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          Integrable
            (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
              longCodePaperCoordinateInactiveBoundaryMassIntegrand
                (q := q) (R := R) γ d i h lam x yr)
            (Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))

/-- Boundary-mass and integrability hypotheses for the conditional small-`lam` reduction. -/
def MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
    MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveIntegrableConcreteSmallLam q ∧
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
          ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 →
          ∀ i : Fin R,
            Probability.avg (fun x : LongCodePoint q R =>
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveBoundaryMassIntegrand
                  (q := q) (R := R) γ d i h lam x yr
                ∂(Measure.pi
                  (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
              ≤
            ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteSmallLam_of_boundaryMass
    {q : ℕ} [NeZero q]
    (hboundary :
      MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteSmallLam q := by
  rcases hboundary with ⟨hintcorr, hboundary_int, hboundary⟩
  refine ⟨hintcorr, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  have hboundary_i :=
    hboundary γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
        ∂μr)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBoundaryMassIntegrand
            (q := q) (R := R) γ d i h lam x yr
          ∂μr) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          have hmono :
              ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
                  ≤
                (mooExplicitZetaWitnessThirdDerivConst / lam) *
                  longCodePaperCoordinateInactiveBoundaryMassIntegrand
                    (q := q) (R := R) γ d i h lam x yr := by
            intro yr
            exact
              longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_boundaryMass
                (q := q) (R := R) γ d i h x lam hlam hlam_quarter yr
          have hleft_nonneg :
              ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                0 ≤
                  longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr := by
            intro yr
            unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            unfold longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            exact mul_nonneg (abs_nonneg _)
              (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
                (q := q) (R := R) γ d i h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr))
          have hright_int :=
            hboundary_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i x
          have hright_scaled_int :
              Integrable
                (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
                  (mooExplicitZetaWitnessThirdDerivConst / lam) *
                    longCodePaperCoordinateInactiveBoundaryMassIntegrand
                      (q := q) (R := R) γ d i h lam x yr)
                μr := by
            simpa [μr] using hright_int.const_mul (mooExplicitZetaWitnessThirdDerivConst / lam)
          have hmono_int :
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
                ∂μr
                ≤
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                (mooExplicitZetaWitnessThirdDerivConst / lam) *
                  longCodePaperCoordinateInactiveBoundaryMassIntegrand
                    (q := q) (R := R) γ d i h lam x yr
                ∂μr := by
            exact
              MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall hleft_nonneg)
                hright_scaled_int
                (Filter.Eventually.of_forall hmono)
          simpa [MeasureTheory.integral_const_mul, μr] using hmono_int
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        Probability.avg (fun x : LongCodePoint q R =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            longCodePaperCoordinateInactiveBoundaryMassIntegrand
              (q := q) (R := R) γ d i h lam x yr
            ∂μr) := by
              have hscale_avg :
                  ∀ f : LongCodePoint q R → ℝ,
                    Probability.avg (fun x : LongCodePoint q R => (mooExplicitZetaWitnessThirdDerivConst / lam) * f x) =
                      (mooExplicitZetaWitnessThirdDerivConst / lam) * Probability.avg f := by
                intro f
                calc
                  Probability.avg (fun x : LongCodePoint q R => (mooExplicitZetaWitnessThirdDerivConst / lam) * f x)
                    =
                  Probability.avg (fun x : LongCodePoint q R => f x * (mooExplicitZetaWitnessThirdDerivConst / lam)) := by
                    refine avg_congr ?_
                    intro x
                    ring
                  _ =
                  Probability.avg f * (mooExplicitZetaWitnessThirdDerivConst / lam) := by
                    simpa using
                      (Probability.avg_mul_const
                        (f := f) (c := mooExplicitZetaWitnessThirdDerivConst / lam)).symm
                  _ =
                  (mooExplicitZetaWitnessThirdDerivConst / lam) * Probability.avg f := by
                    ring
              simpa using hscale_avg
                (fun x : LongCodePoint q R =>
                  ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                    longCodePaperCoordinateInactiveBoundaryMassIntegrand
                      (q := q) (R := R) γ d i h lam x yr
                    ∂μr)
    _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
              have hconst_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
                have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
                  dsimp [mooExplicitZetaWitnessThirdDerivConst]
                  positivity
                exact div_nonneg hthird_nonneg (le_of_lt hlam)
              exact mul_le_mul_of_nonneg_left hboundary_i hconst_nonneg
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
              ring

end

end UniqueGames.ConstantRegime
