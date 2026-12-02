import UniqueGames.LongCodeMOO.Coordinates.Concrete.Defs
import UniqueGames.ConstantRegime.Coordinates.Concrete.ChainWitness

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.AveragedCore

Core averaged concrete frontier for the paper-style coordinate replacement argument.

This file keeps only the assumption packages and the abstract local-bound consequences needed by
the active explicit-witness route.  It deliberately avoids the older pointwise common-approximation
theorem layer.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

def MooUniformQaryPaperCoordinateConcreteIncrementRealization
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
        ∀ G : ℕ → ℝ, ∀ Δ : Fin R → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) →
          G R =
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) →
          (∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩) →
          ∀ i : Fin R,
            Δ i =
              Probability.avg (fun x : LongCodePoint q R =>
                longCodePaperCoordinateDiscreteGaussianAveragedEval
                  (q := q) (R := R) γ d i h Ψ x -
                longCodePaperCoordinateGaussianEval
                  (q := q) (R := R) γ d i h Ψ x)

def MooUniformQaryPaperCoordinateConcreteQuadraticGapBound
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
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
                (q := q) (R := R) γ d i h Ψ x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) γ d i h Ψ x|)
            ≤
          M * ((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateConcreteDiscreteCubicBound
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
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x z))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateConcreteGaussianCubicBound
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
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianCubicMajorant
            (q := q) (R := R) γ d i h x)
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateConcreteCombinedCubicBound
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
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x z)) +
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianCubicMajorant
            (q := q) (R := R) γ d i h x)
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateConcreteLocalAveragedBound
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
        ∀ i : Fin R,
          |Probability.avg (fun x : LongCodePoint q R =>
            longCodePaperCoordinateDiscreteGaussianAveragedEval
              (q := q) (R := R) γ d i h Ψ x -
            longCodePaperCoordinateGaussianEval
              (q := q) (R := R) γ d i h Ψ x)|
            ≤
          M * ((1 : ℝ) / 3) * (
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x z)) +
            Probability.avg (fun x : LongCodePoint q R =>
              longCodePaperCoordinateGaussianCubicMajorant
                (q := q) (R := R) γ d i h x))

def MooUniformQaryPaperCoordinateConcreteIncrementExistence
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
          (∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩) ∧
          ∀ i : Fin R,
            Δ i =
              Probability.avg (fun x : LongCodePoint q R =>
                longCodePaperCoordinateGaussianEval
                  (q := q) (R := R) γ d i h Ψ x -
                longCodePaperCoordinateDiscreteGaussianAveragedEval
                  (q := q) (R := R) γ d i h Ψ x)

def MooUniformQaryPaperCoordinateConcreteAveragedPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistence q ∧
    MooUniformQaryPaperCoordinateConcreteQuadraticGapBound q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBound q ∧
    MooUniformQaryPaperCoordinateConcreteLocalAveragedBound q

theorem mooUniformQaryPaperCoordinateLocalBound_of_concreteAveraged
    {q : ℕ} [NeZero q]
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementRealization q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBound q)
    (hlocal : MooUniformQaryPaperCoordinateConcreteLocalAveragedBound q) :
    MooUniformQaryPaperCoordinateLocalBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3 G Δ hG0 hGR hinc i
  have hΔreal :=
    hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ G Δ hG0 hGR hinc i
  rw [hΔreal]
  have hstep :=
    hlocal γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 i
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h Ψ x)|
      ≤
    M * ((1 : ℝ) / 3) * (
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x z)) +
      Probability.avg (fun x : LongCodePoint q R =>
        longCodePaperCoordinateGaussianCubicMajorant
          (q := q) (R := R) γ d i h x)) := hstep
    _ ≤ M * ((1 : ℝ) / 3) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
          have hcubic_i :=
            hcubic γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
          have hM_nonneg : 0 ≤ M := by
            exact le_trans (abs_nonneg (iteratedDeriv 3 Ψ 0)) (hC3.2 0)
          nlinarith
    _ = mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          unfold mooUniformQaryPaperCoordinateError
          ring

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_concreteAveraged
    {q : ℕ} [NeZero q]
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementRealization q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBound q)
    (hlocal : MooUniformQaryPaperCoordinateConcreteLocalAveragedBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  apply mooUniformQaryThirdDerivInvariancePrimitive_of_paperCoordinateData
    (q := q)
  · exact mooUniformQaryPaperCoordinateChain_concrete (q := q)
  · exact mooUniformQaryPaperCoordinateLocalBound_of_concreteAveraged
      (q := q)
      hrealize hcubic hlocal

end

end UniqueGames.ConstantRegime
