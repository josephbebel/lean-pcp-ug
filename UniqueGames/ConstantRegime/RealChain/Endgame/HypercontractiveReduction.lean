import UniqueGames.ConstantRegime.RealChain.DiscreteCubicReduction
import UniqueGames.ConstantRegime.RealChain.Gaussian.CubicReduction

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.HypercontractiveReduction

Hypercontractive reduction for the corrected real-basis replacement chain.

The real-chain local comparison theorems reduce the non-Gaussian side to two cubic bounds.
The paper's proof does not bound those cubic terms by a pointwise `L²` mass and then average;
instead it applies hypercontractivity directly to the full chain random variable and then uses
the exact identity `E[R_t^2] = E[S_t^2] = Inf_i(Q)`.

This file derives the cubic bounds for the corrected real-basis chain from three hypotheses:

* a global second-moment law for the active block;
* a direct discrete hypercontractive theorem;
* a direct Gaussian hypercontractive theorem.

These inputs imply the discrete and Gaussian cubic targets used
by the real-chain endgame.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Exact paper-style second-moment law for the corrected real-basis chain. -/
def MooUniformQaryPaperRealChainSecondMomentLaw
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
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Probability.avg (fun a : LongCodeValue q =>
                (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                  (Function.update x i a) y) ^ (2 : ℕ))))
          =
        longCodeLowDegreeInfluence (q := q) (R := R) d h i

/-- Exact paper-style discrete hypercontractive theorem for the corrected real-basis chain. -/
def MooUniformQaryPaperRealChainDiscreteHypercontractive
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
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x y))
          ≤
        (8 * Real.sqrt q) ^ d *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                Probability.avg (fun a : LongCodeValue q =>
                  (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                    (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ)

/-- Exact paper-style Gaussian hypercontractive theorem for the corrected real-basis chain. -/
def MooUniformQaryPaperRealChainGaussianHypercontractive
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
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d i h x y))
          ≤
        (8 * Real.sqrt q) ^ d *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                Probability.avg (fun a : LongCodeValue q =>
                  (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                    (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ)

theorem mooUniformQaryPaperRealChainDiscreteCubicBound_of_hypercontractive_and_secondMoment
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryPaperRealChainSecondMomentLaw q)
    (hHC : MooUniformQaryPaperRealChainDiscreteHypercontractive q) :
    MooUniformQaryPaperRealChainDiscreteCubicBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hhc :=
    hHC γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hL2eq :=
    hL2 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y))
      ≤
    (8 * Real.sqrt q) ^ d *
      (Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ) := hhc
    _ =
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
        rw [hL2eq]

theorem mooUniformQaryPaperRealChainGaussianCubicBound_of_hypercontractive_and_secondMoment
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryPaperRealChainSecondMomentLaw q)
    (hHC : MooUniformQaryPaperRealChainGaussianHypercontractive q) :
    MooUniformQaryPaperRealChainGaussianCubicBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hhc :=
    hHC γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hL2eq :=
    hL2 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))
      ≤
    (8 * Real.sqrt q) ^ d *
      (Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h
                (Function.update x i a) y) ^ (2 : ℕ))))) ^ (3 / 2 : ℝ) := hhc
    _ =
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
        rw [hL2eq]

end

end UniqueGames.ConstantRegime
