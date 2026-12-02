import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.GaussianBridgeInterface

Historical interface for the paper-coordinate active Gaussian bridge.

This proposition compares the paper-label and corrected real active Gaussian averages after
splitting at coordinate `k`. The variance identification is obstructed by omitted imaginary
label mass: `ActiveImagMass` records the exact correction on neg-invariant slices. The raw
comparison is retained as a historical assumption, not established here as a valid bridge.
The interface is separate from downstream increment reductions to limit its dependencies.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Historical active Gaussian bridge assumption for the paper-coordinate resampling reduction.

After the outer Gaussian coordinates are split into the active label block at `k` and the
inactive remainder, this proposition asserts equality between:

* the old paper active Gaussian average over one coordinate `ya : LongCodePaperGaussianLabel q → ℝ`;
* the corrected real active Gaussian average over the real basis coordinates.

The assertion quantifies over measurable test functions `Ψ`. It does not account for the
imaginary-mass correction described in `ActiveImagMass`. -/
def MooUniformQaryPaperCoordinateActiveGaussianBridge
    (q : ℕ) [NeZero q] : Prop :=
  ∀ {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (_ : Measurable Ψ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ),
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          ∑ a : LongCodePaperGaussianLabel q,
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
              ya a)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          Ψ (
            longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y))

end

end UniqueGames.ConstantRegime
