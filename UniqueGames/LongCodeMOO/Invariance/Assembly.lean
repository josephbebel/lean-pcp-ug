import UniqueGames.LongCodeMOO.Invariance.PrimitiveBasic
import UniqueGames.LongCodeMOO.Invariance.Paper

/-!
# Invariance bound from the primitive comparison

The uniform-`q` invariance bound `MooUniformQaryThirdDerivInvariancePaperBound` (in the form of
the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance principle) follows from the primitive
test-function comparison `MooUniformQaryThirdDerivInvariancePrimitive` together with two
hypotheses on every primitive witness:

* `MooUniformQaryPrimitiveMeanLaw`: its Gaussian mean is close to `1 / q`;
* `MooUniformQaryPrimitiveStabilityLaw`: its Gaussian noise stability is close to the low-degree
  weighted Fourier mass.

The stability hypothesis quantifies over every primitive witness, which is a stronger requirement
than the local-soundness comparison needs. `UniqueGames.LongCodeMOO.Soundness.Honest` obtains
that comparison from the invariance bound at `γ = 1 - ρ`, bounding the high-degree tail
separately.
-/

namespace UniqueGames
section

noncomputable section

/-- The proposition that every primitive witness has Gaussian mean within
`mooUniformQaryPaperScalarError q d τ` of `1 / q`, under the hypotheses of the invariance
theorem (`γ ∈ (0, 1)`, `τ ∈ (0, 1/2)`, `h` `[0, 1]`-valued with mean `1 / q` and all degree-`d`
influences at most `τ`). `mooUniformQaryPrimitiveMeanLaw_of_primitive` proves it. -/
def MooUniformQaryPrimitiveMeanLaw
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
      ∀ {W : MooGaussianWitness},
        IsMooUniformQaryPrimitiveWitness q γ d τ h W →
        |gaussianMean W.n W.s - 1 / q|
          ≤ mooUniformQaryPaperScalarError q d τ

/-- The proposition that every primitive witness `W` for `h` has Gaussian noise stability at `ρ`
within `mooUniformQaryPaperScalarError q d τ` of the low-degree weighted Fourier mass of `h` at
`1 - γ`, under the hypotheses of the invariance theorem.

This is a strong universal claim used as a hypothesis: it asks for the stability comparison for
every primitive witness, while the primitive `C^3` test comparison constrains only the
distribution of `W.s` and does not determine its Gaussian noise stability. Fixing the witness to
be the canonical one (`MooUniformQaryExactCanonicalUpgrade`) is the alternative; the comparison
in `UniqueGames.LongCodeMOO.Soundness.Honest` uses the invariance bound and a separate
high-degree-tail estimate. -/
def MooUniformQaryPrimitiveStabilityLaw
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
      ∀ {W : MooGaussianWitness},
        IsMooUniformQaryPrimitiveWitness q γ d τ h W →
        |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h -
            Gaussian.gaussianNoiseStability W.n ρ W.s|
          ≤ mooUniformQaryPaperScalarError q d τ

/-- The primitive comparison, the mean law and the stability law at `ρ` together give the
invariance bound `MooUniformQaryThirdDerivInvariancePaperBound q ρ`. -/
theorem mooUniformQaryThirdDerivInvariancePaperBound_of_primitive
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hprim : MooUniformQaryThirdDerivInvariancePrimitive q)
    (hmeanLaw : MooUniformQaryPrimitiveMeanLaw q)
    (hstabLaw : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hprim γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W.n, W.s, W.measurable, W.integrableClampDiff, W.integrableClampDiffSq, ?_, ?_, ?_⟩
  · exact hmeanLaw γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf hW
  · exact hstabLaw γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf hW
  · intro Ψ M hC3
    convert hW Ψ M hC3 using 1
    unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
    ring

end

end
end UniqueGames
