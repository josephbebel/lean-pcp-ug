import UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryCore
import UniqueGames.ConstantRegime.Coordinates.Inactive.Boundary

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryDeviation

Geometric reduction of the inactive-slice explicit-`zeta` boundary mass to a weighted base
deviation term.

The refuted pure boundary-probability bound discards the active corrected mass `V`.  This file
retains that factor in the pointwise comparison:

* if the inactive base term lies in the explicit-`zeta` boundary strip,
* then its distance from the baseline `1 / q` is at least the boundary gap,
* hence `1_boundary(B) * V` is controlled by `((B - 1 / q)^2) * V`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Weighted inactive-slice deviation mass from the baseline `1 / q`. -/
def longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let V := longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0
  (B - 1 / (q : ℝ)) ^ (2 : ℕ) * V

lemma longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
      (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let V := longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d k h x z0
  have hsq_nonneg : 0 ≤ (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by positivity
  exact mul_nonneg hsq_nonneg hV_nonneg

lemma longCodePaperCoordinateInactiveBoundaryMassIntegrand_le_boundaryGapInvSq_mul_baseDeviationMass
    {q R : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ))
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBoundaryMassIntegrand
        (q := q) (R := R) γ d k h lam x yr
      ≤
    (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) ^ (2 : ℕ) *
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  let V := longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z0
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hq_pos : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero q
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hV_nonneg : 0 ≤ V := by
    dsimp [V]
    exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d k h x z0
  have hindicator :
      longCodePaperCoordinateInactiveBoundaryIndicator
          (q := q) (R := R) γ d k h lam x yr
        ≤
      (1 / gap) ^ (2 : ℕ) * (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by
    by_cases hB : B ∈ Set.Ioo (lam / Real.sqrt 3) (1 - lam / Real.sqrt 3)
    · have hI0 :
          longCodePaperCoordinateInactiveBoundaryIndicator
              (q := q) (R := R) γ d k h lam x yr
            = 0 := by
        unfold longCodePaperCoordinateInactiveBoundaryIndicator
        dsimp [B, z0]
        exact ite_eq_left hB
      rw [hI0]
      positivity
    · have hq_two_over :
          (2 : ℝ) / (q : ℝ) ≤ 1 := by
        have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        exact (div_le_iff₀ hq_pos).2 (by simpa using hq_real)
      have hq_half :
          1 / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        have hsum :
            1 / (q : ℝ) + 1 / (q : ℝ) ≤ 1 := by
          have hsum_eq : 1 / (q : ℝ) + 1 / (q : ℝ) = (2 : ℝ) / (q : ℝ) := by
            field_simp [hq_pos.ne']
            ring
          rw [hsum_eq]
          exact hq_two_over
        linarith
      have hdist :
          gap ≤ |B - 1 / (q : ℝ)| := by
        by_cases hlow : B ≤ lam / Real.sqrt 3
        · have hsub :
              gap ≤ 1 / (q : ℝ) - B := by
            dsimp [gap]
            linarith
          have hnonpos : B - 1 / (q : ℝ) ≤ 0 := by
            linarith
          rw [abs_of_nonpos hnonpos]
          linarith
        · have hlow_lt : lam / Real.sqrt 3 < B := lt_of_not_ge hlow
          have hupper : 1 - lam / Real.sqrt 3 ≤ B := by
            by_contra hcontra
            exact hB ⟨hlow_lt, lt_of_not_ge hcontra⟩
          have hupper_gap :
              gap ≤ B - 1 / (q : ℝ) := by
            dsimp [gap]
            linarith
          have hnonneg : 0 ≤ B - 1 / (q : ℝ) := by
            linarith
          rw [abs_of_nonneg hnonneg]
          exact hupper_gap
      have hgap_nonneg : 0 ≤ gap := le_of_lt hgap_pos
      have hsq :
          gap ^ (2 : ℕ) ≤ (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by
        have hpow := pow_le_pow_left₀ hgap_nonneg hdist 2
        simpa [pow_two, sq_abs] using hpow
      have hone :
          1 ≤ (1 / gap) ^ (2 : ℕ) * (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by
        calc
          1 = (1 / gap) ^ (2 : ℕ) * gap ^ (2 : ℕ) := by
                field_simp [pow_two, hgap_pos.ne']
          _ ≤ (1 / gap) ^ (2 : ℕ) * (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by
                gcongr
      have hI1 :
          longCodePaperCoordinateInactiveBoundaryIndicator
              (q := q) (R := R) γ d k h lam x yr
            = 1 := by
        unfold longCodePaperCoordinateInactiveBoundaryIndicator
        dsimp [B, z0]
        exact ite_eq_right hB
      rw [hI1]
      exact hone
  calc
    longCodePaperCoordinateInactiveBoundaryMassIntegrand
        (q := q) (R := R) γ d k h lam x yr
      =
    longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d k h lam x yr * V := by
          simpa [V] using
            longCodePaperCoordinateInactiveBoundaryMassIntegrand_eq_indicator_mul
              (q := q) (R := R) γ d k h lam x yr
    _ ≤ ((1 / gap) ^ (2 : ℕ) * (B - 1 / (q : ℝ)) ^ (2 : ℕ)) * V := by
          gcongr
    _ = (1 / gap) ^ (2 : ℕ) *
          longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
            (q := q) (R := R) γ d k h x yr := by
          simp [longCodePaperCoordinateInactiveBaseDeviationMassIntegrand, z0, B, V]
          ring

theorem avg_integral_longCodePaperCoordinateInactiveBoundaryMassIntegrand_le_boundaryGapInvSq_mul_baseDeviation
    {q R : ℕ} [NeZero q] [NeZero R]
    (hq : 2 ≤ q)
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ)
    (hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ))
    (hdev_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
              (q := q) (R := R) γ d k h x yr)
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) :
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBoundaryMassIntegrand
          (q := q) (R := R) γ d k h lam x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
      ≤
    (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) ^ (2 : ℕ) *
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
          longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
            (q := q) (R := R) γ d k h x yr
          ∂(Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)
  let c : ℝ := (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) ^ (2 : ℕ)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBoundaryMassIntegrand
          (q := q) (R := R) γ d k h lam x yr
        ∂μr)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        c * longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
              (q := q) (R := R) γ d k h x yr
        ∂μr) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          have hmono :
              ∀ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                longCodePaperCoordinateInactiveBoundaryMassIntegrand
                    (q := q) (R := R) γ d k h lam x yr
                  ≤
                c * longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d k h x yr := by
            intro yr
            simpa [c] using
              longCodePaperCoordinateInactiveBoundaryMassIntegrand_le_boundaryGapInvSq_mul_baseDeviationMass
                (q := q) (R := R) hq γ d k h lam hlam_gap x yr
          exact MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall (fun yr =>
              longCodePaperCoordinateInactiveBoundaryMassIntegrand_nonneg
                (q := q) (R := R) γ d k h lam x yr))
            ((hdev_int x).const_mul c)
            (Filter.Eventually.of_forall hmono)
    _ = Probability.avg (fun x : LongCodePoint q R =>
      c * ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂μr) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          rw [MeasureTheory.integral_const_mul]
    _ = c *
        Probability.avg (fun x : LongCodePoint q R =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
            longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
              (q := q) (R := R) γ d k h x yr
            ∂μr) := by
          simpa using
            (Probability.avg_const_mul
              (f := fun x : LongCodePoint q R =>
                ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                  longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d k h x yr
                  ∂μr) c)

end

end UniqueGames.ConstantRegime
