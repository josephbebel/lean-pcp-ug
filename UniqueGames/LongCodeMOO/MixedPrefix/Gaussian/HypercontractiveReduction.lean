import UniqueGames.LongCodeMOO.MixedPrefix.BlockHypercontractiveReduction
import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.HypercontractiveLemmas

/-!
# Hypercontractive cubic bound for the Gaussian last-coordinate block

This file reduces the third-moment bound for the Gaussian last-coordinate block, used in the
Mossel–O'Donnell–Oleszkiewicz (MOO) invariance argument for `q`-ary long-code functions, to an
`L³/L²` hypercontractive inequality for finite Hermite sums.

The canonical Gaussian last-coordinate block is an explicit finite Hermite sum of degree at most
`d`. Its cubic bound `E|Q|³ ≤ (8√q)^d (∑ ĥ(α)²)^{3/2}` therefore follows from the corresponding
inequality for the finite family of Hermite monomials.

## Main results

* `mooUniformQaryGaussianBlockHypercontractive_of_finiteHermiteHypercontractive`: the hypothesis
  `MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q` implies
  `MooUniformQaryGaussianBlockHypercontractive q`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory Gaussian

noncomputable section

/-- The cubic bound for the Gaussian last-coordinate block of `h` at coordinate `i`: the Gaussian
mean of `|Q_i|³` is at most `(8√q)^d` times the `3/2`-power of the Fourier mass
`∑ |ĥ(α)|²` over the characters `α` with `α i ≠ 0`, degree at most `d`, and `α j = 0` for
`j > i`. -/
def LastCoordGaussianPaperBound
    {q R : ℕ} [NeZero q] [NeZero R] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) : Prop :=
  Gaussian.gaussianMean
    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (fun z =>
      |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z| ^ 3)
    ≤
  (8 * Real.sqrt q) ^ d *
    (Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) ^ (3 / 2 : ℝ)

/-- The finite-Hermite form of the cubic bound, asserted uniformly over all `R`, `d`, coordinates
`i` and functions `h`: the Gaussian mean of `|longCodeCanonicalGaussianLastCoordFiniteHermiteSum|³`
is at most `(8√q)^d` times the `3/2`-power of `longCodeCanonicalGaussianLastCoordBlockMass`.
This is a hypothesis of the reductions below. -/
def MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive
    (q : ℕ) [NeZero q] : Prop :=
  ∀ {R : ℕ} [NeZero R], ∀ d : ℕ, ∀ i : Fin R, ∀ h : LongCodeRealFunc q R,
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ 3)
      ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ)

/-- The finite-Hermite hypercontractive bound gives the cubic bound
`LastCoordGaussianPaperBound` for every last-coordinate block. -/
theorem gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three_le_paperBound_of_finiteHermiteHypercontractive
    {q R : ℕ} [NeZero q] [NeZero R]
    (hHC : MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    LastCoordGaussianPaperBound (q := q) (R := R) d i h := by
  change
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z| ^ 3)
      ≤
    (8 * Real.sqrt q) ^ d *
      (Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) ^ (3 / 2 : ℝ)
  have hrepr :
      longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
        =
      longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h := by
    exact longCodeCanonicalGaussianLastCoordBlock_eq_namedFiniteHermiteSum
      (q := q) (R := R) d i h
  have hmain :
      Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
        ≤
      (8 * Real.sqrt q) ^ d *
        (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := by
    exact hHC d i h
  calc
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z| ^ (3 : ℕ))
      =
        Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ)) := by
          simp [hrepr]
    _ ≤
      (8 * Real.sqrt q) ^ d *
        (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := hmain
    _ =
      (8 * Real.sqrt q) ^ d *
        (Finset.sum
          (Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) ^ (3 / 2 : ℝ) := by
        have hmass :
            longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h
              =
            Finset.sum
              (Finset.univ.filter
                (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
              (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          unfold longCodeCanonicalGaussianLastCoordBlockMass
          rfl
        rw [hmass]

/-- The finite-Hermite hypercontractive bound implies the Gaussian `L³/L²` block bound
`MooUniformQaryGaussianBlockHypercontractive q`. -/
theorem mooUniformQaryGaussianBlockHypercontractive_of_finiteHermiteHypercontractive
    {q : ℕ} [NeZero q]
    (hHC : MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q) :
    MooUniformQaryGaussianBlockHypercontractive q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk
  simpa [LastCoordGaussianPaperBound] using
    gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three_le_paperBound_of_finiteHermiteHypercontractive
      (q := q) (R := R) hHC d ⟨k, hk⟩ h

end

end
end UniqueGames
