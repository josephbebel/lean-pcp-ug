import UniqueGames.ConstantRegime.Coordinates.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.CommonApprox

Common-approximant reduction for the corrected paper-style coordinate frontier.

This is the direct analogue of the standard MOO Taylor step:

1. for each coordinate increment `Δ i`, build a common quadratic approximation;
2. bound the discrete and Gaussian remainders separately by `(M / 6)` times block moments;
3. sum the two remainder bounds to recover the paper `(M / 3)` coordinate error.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

def MooUniformQaryPaperCoordinateCommonApproxBound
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
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∀ G : ℕ → ℝ, ∀ Δ : Fin R → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) →
          G R =
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) →
          (∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩) →
          ∃ BG BD : Fin R → ℝ,
            (∀ i : Fin R,
              |Δ i| ≤ M * ((1 : ℝ) / 6) * BG i + M * ((1 : ℝ) / 6) * BD i) ∧
            (∀ i : Fin R,
              BG i + BD i ≤
                (2 : ℝ) * (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

theorem mooUniformQaryPaperCoordinateLocalBound_of_commonApprox
    {q : ℕ} [NeZero q]
    (hcommon : MooUniformQaryPaperCoordinateCommonApproxBound q) :
    MooUniformQaryPaperCoordinateLocalBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3 G Δ hG0 hGR hinc
  rcases hcommon γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 G Δ hG0 hGR hinc with
    ⟨BG, BD, hΔ, hblock⟩
  intro i
  have hstep := hΔ i
  have hmass := hblock i
  calc
    |Δ i|
      ≤ M * ((1 : ℝ) / 6) * BG i + M * ((1 : ℝ) / 6) * BD i := hstep
    _ = M * ((1 : ℝ) / 3) * ((BG i + BD i) / 2) := by ring
    _ ≤ M * ((1 : ℝ) / 3) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
          have hcoef : 0 ≤ M * ((1 : ℝ) / 3) := by
            have hM : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
            positivity
          have hhalf :
              (BG i + BD i) / 2 ≤
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
            nlinarith [hmass]
          exact mul_le_mul_of_nonneg_left hhalf hcoef
    _ = mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          unfold mooUniformQaryPaperCoordinateError
          ring

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_paperCommonApprox
    {q : ℕ} [NeZero q]
    (hchain : MooUniformQaryPaperCoordinateChain q)
    (hcommon : MooUniformQaryPaperCoordinateCommonApproxBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  apply mooUniformQaryThirdDerivInvariancePrimitive_of_paperCoordinateData
    (q := q) hchain
  exact mooUniformQaryPaperCoordinateLocalBound_of_commonApprox (q := q) hcommon

end

end UniqueGames.ConstantRegime
