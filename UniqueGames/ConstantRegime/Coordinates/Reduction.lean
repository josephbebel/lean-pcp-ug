import UniqueGames.LongCodeMOO.Core.ExplicitSingleSwap

/-!
# UniqueGames.ConstantRegime.Coordinates.Reduction

Conditional single-swap reduction through a coordinate replacement chain.

The reduction takes two premises:

1. a chain between the smoothed discrete expectation and the explicit canonical Gaussian
   expectation, with an increment family `Δ`;
2. a coordinate-error bound on every increment family satisfying those endpoint and difference
   identities.

These premises imply the explicit-witness single-swap and primitive invariance conclusions.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Existence of a chain `G` between the smoothed discrete expectation and the explicit canonical
Gaussian expectation, together with its successive differences `Δ i`. -/
def MooUniformQaryPaperCoordinateChain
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
      ∀ Ψ : ℝ → ℝ,
        ∃ G : ℕ → ℝ, ∃ Δ : Fin R → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ∧
          G R =
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) ∧
          ∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩

/-- Coordinate-error bound required for every chain and increment family satisfying the specified
endpoint and successive-difference identities. -/
def MooUniformQaryPaperCoordinateLocalBound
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
          (∀ i : Fin R,
            |Δ i| ≤
              mooUniformQaryPaperCoordinateError q d
                ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M)

theorem mooUniformQarySingleSwapAtExplicitWitness_of_paperCoordinateData
    {q : ℕ} [NeZero q]
    (hchain : MooUniformQaryPaperCoordinateChain q)
    (hstep : MooUniformQaryPaperCoordinateLocalBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hchain γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ with
    ⟨G, Δ, hG0, hGR, hinc⟩
  have hΔ :=
    hstep γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 G Δ hG0 hGR hinc
  let B : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))
    else 0
  refine ⟨G, B, ?_, ?_, ?_, ?_⟩
  · exact hG0
  · exact hGR
  · intro k hk
    have hinc' := hinc k hk
    have hΔ' := hΔ ⟨k, hk⟩
    calc
      |G (k + 1) - G k| = |Δ ⟨k, hk⟩| := by rw [hinc']
      |Δ ⟨k, hk⟩|
        ≤ mooUniformQaryPaperCoordinateError q d
          ((longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩) ^ (3 / 2 : ℝ)) M := hΔ'
      _ = M * ((1 : ℝ) / 3) * B k := by
        simp [mooUniformQaryPaperCoordinateError, B, hk]
        ring
  · intro k hk
    simp [B, hk]

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_paperCoordinateData
    {q : ℕ} [NeZero q]
    (hchain : MooUniformQaryPaperCoordinateChain q)
    (hstep : MooUniformQaryPaperCoordinateLocalBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapAtExplicitWitness
      (q := q)
      (mooUniformQarySingleSwapAtExplicitWitness_of_paperCoordinateData
        (q := q) hchain hstep)

/-!
The stronger paper-bound implication

* `mooUniformQaryThirdDerivInvariancePaperBound_of_paperCoordinateData`

does not follow from these premises.  Paper coordinate data gives the primitive
single-swap theorem at the explicit witness, but it does not by itself identify the stronger
paper-strength `(1 - γ)` stability target.
-/

end

end UniqueGames.ConstantRegime
