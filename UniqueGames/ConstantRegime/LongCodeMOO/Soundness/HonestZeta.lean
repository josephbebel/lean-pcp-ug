import UniqueGames.LongCodeMOO.Soundness.Honest

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Soundness.HonestZeta

Specialized Route B soundness bridge using the explicit `zeta` family at its concrete
third-derivative scale `40 * sqrt 3 / λ`.

This keeps the stronger arbitrary-`M` explicit-`zeta` witness surface in
`LongCodeMOOHonestSoundness.lean`, but adds the mainline statement shape actually supplied by the
paper and the current explicit-`zeta` development.
-/

namespace UniqueGames.ConstantRegime

open Filter
open scoped BigOperators

noncomputable section

/-- The concrete third-derivative scale for the rescaled explicit witness family
`mooExplicitZetaWitness`. -/
def mooExplicitZetaWitnessThirdDerivConst : ℝ :=
  40 * Real.sqrt 3

/-- Primitive witness property restricted to the explicit `zeta` family at its concrete
derivative scale. -/
def IsMooUniformQaryPrimitiveWitnessForExplicitZetaConcrete
    (q : ℕ) [NeZero q]
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (τ : ℝ)
    (h : LongCodeRealFunc q R)
    (W : MooGaussianWitness) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    |Probability.avg (fun x : LongCodePoint q R =>
        mooExplicitZetaWitness lam
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean W.n (fun z => mooExplicitZetaWitness lam (W.s z))|
      ≤
    mooUniformQaryPaperTestError q d τ
      (mooExplicitZetaWitnessThirdDerivConst / lam)

/-- Fixed-`ρ` canonical witness family restricted to the concrete explicit-`zeta` scale. -/
def MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcrete
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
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
      ∃ W : MooGaussianWitness,
        IsMooUniformQaryPrimitiveWitnessForExplicitZetaConcrete q γ d τ h W ∧
        IsMooUniformQaryCanonicalWitnessAt q ρ γ d h W

theorem smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamilyConcrete_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (_hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hcanon : MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcrete q ρ)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  rcases
      mooZetaSmoothApproximationC3Family_of_explicitZeta
        (mooExplicitZetaSmoothApproximation_of_c3Bound hζc3) with
    ⟨_, _, hζmeas, hζapprox, _⟩
  intro η hη
  let η' : ℝ := mooSoundnessEtaPrime η
  have hη'0 : 0 < η' := mooSoundnessEtaPrime_pos hη
  let γ : ℝ := (1 : ℝ) / 2
  have hγ0 : 0 < γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  rcases exists_mooSoundnessDegreeBounds (ρ := ρ) (γ := γ) (η := η') hρ hγ0 hη'0 with
    ⟨d, hd_tail, hd_exp⟩
  let lam : ℝ := mooSoundnessBaseLam η'
  have hlam0 : 0 < lam := mooSoundnessBaseLam_pos hη'0
  have hlam_sq :
      2 * lam ^ 2 + 2 * lam ^ 2 = η' / 4 :=
    mooSoundnessBaseLam_sq (le_of_lt hη'0)
  rcases exists_mooSoundnessTauBounds
      (q := q) d (η := η') (M := mooExplicitZetaWitnessThirdDerivConst) (lam := lam) hη'0 with
    ⟨τ, hτ0, hτ1, _, hτpaper⟩
  refine ⟨τ, d, hτ0, ?_⟩
  intro R _ h hh0 hh1 hmean hinf
  rcases hcanon γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨W, hζW, hcan⟩
  let F : (Fin W.n → ℝ) → ℝ := fun z => (Gaussian.distToUnitInterval (W.s z)) ^ 2
  let G : (Fin W.n → ℝ) → ℝ := fun z => mooExplicitZetaWitness lam (W.s z)
  let H : LongCodePoint q R → ℝ := fun x =>
    (Gaussian.distToUnitInterval
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2
  let D : LongCodePoint q R → ℝ := fun x =>
    mooExplicitZetaWitness lam
      (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hdecomp :
      longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h)
        =
      longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h +
        longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
    exact
      longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass_of_nonneg
        (q := q) (R := R) ρ d h
  have hhigh_nonneg :
      0 ≤ longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
    exact longCodeHighDegreeWeightedFourierMass_nonneg (q := q) (R := R) ρ d h (le_of_lt hρ.1)
  have hhigh_le :
      longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h ≤ η' := by
    have htail :=
      longCodeHighDegreeWeightedFourierMass_le_pow_mul_variance
        (q := q) (R := R) ρ d h (le_of_lt hρ.1) (le_of_lt hρ.2)
    have hvar : longCodeVariance h ≤ 1 :=
      longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
    have hpow_nonneg : 0 ≤ ρ ^ (d + 1) := by
      exact pow_nonneg (le_of_lt hρ.1) _
    calc
      longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h
        ≤ ρ ^ (d + 1) * longCodeVariance h := htail
      _ ≤ ρ ^ (d + 1) * 1 := by
            gcongr
      _ ≤ η' := by
            simpa using hd_tail
  have hzeta_inv :
      |Probability.avg D - gaussianMean W.n G| ≤ η' / 4 := by
    have hbase := hζW lam hlam0
    calc
      |Probability.avg D - gaussianMean W.n G|
        ≤ mooUniformQaryPaperTestError q d τ (mooExplicitZetaWitnessThirdDerivConst / lam) := hbase
      _ ≤ η' / 4 := hτpaper
  have hdisc_approx :
      |Probability.avg H - Probability.avg D| ≤ 2 * lam ^ 2 := by
    refine abs_avg_sub_le_of_pointwise_abs_sub_le H D ?_
    intro x
    simpa [H, D, abs_sub_comm] using
      hζapprox lam hlam0
        (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)
  have hgauss_approx :
      |gaussianMean W.n F - gaussianMean W.n G| ≤ 2 * lam ^ 2 := by
    simpa [F, G] using
      gaussianMean_zetaApprox_abs_sub_le W (by positivity) (hζmeas lam)
        (fun t => hζapprox lam hlam0 t)
  have hdisc_tail :
      Probability.avg H ≤ η' / 2 := by
    calc
      Probability.avg H
        ≤ Real.exp (-γ * d) := by
            simpa [H] using
              avg_distToUnitInterval_sq_smoothedLowDegreePart_le_noteExp
                (q := q) (R := R) γ d (le_of_lt hγ0) (le_of_lt hγ1) hh0 hh1
      _ ≤ η' / 2 := hd_exp
  have hsq_le :
      gaussianMean W.n F ≤ η' := by
    refine le_of_abs_sub_chain_two_errors
      (F := gaussianMean W.n F) (G := gaussianMean W.n G)
      (D := Probability.avg D) (H := Probability.avg H) (η := η') (e := 2 * lam ^ 2)
      hdisc_approx hzeta_inv ?_ hdisc_tail ?_
    · simpa [abs_sub_comm] using hgauss_approx
    · exact le_of_eq hlam_sq
  have hsqrt_le :
      Real.sqrt (gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2)) ≤ η := by
    have hsq_le' :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η ^ 2 := by
      have hsq_leF :
          gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
        simpa [F] using hsq_le
      exact le_trans hsq_leF mooSoundnessEtaPrime_le_sq
    exact (Real.sqrt_le_iff).2 ⟨le_of_lt hη, by simpa [pow_two] using hsq_le'⟩
  refine ⟨W.n, W.s, W.measurable, W.integrableClampDiff, W.integrableClampDiffSq, ?_, ?_, ?_, ?_⟩
  · calc
      |longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h) -
          Gaussian.gaussianNoiseStability W.n ρ W.s|
        = |longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h| := by
            rw [hdecomp, hcan.2]
            ring_nf
      _ = longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
            simp [abs_of_nonneg hhigh_nonneg]
      _ ≤ η' := hhigh_le
      _ ≤ η := mooSoundnessEtaPrime_le
  · exact le_trans (gaussianMean_distToUnitInterval_le_sqrt_sq W) hsqrt_le
  · have hsq_leF :
        gaussianMean W.n (fun x => (Gaussian.distToUnitInterval (W.s x)) ^ 2) ≤ η' := by
      simpa [F] using hsq_le
    exact le_trans hsq_leF mooSoundnessEtaPrime_le
  · have hmean_eq : gaussianMean W.n W.s = 1 / q := by
      rw [hcan.1, longCodeMean_smoothedLowDegreePart_eq_mean (q := q) (R := R) γ d h, hmean]
    rw [hmean_eq]
    have : (0 : ℝ) ≤ η := le_of_lt hη
    simpa using this

end

end UniqueGames.ConstantRegime
