import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Simplifications
import UniqueGames.LongCodeMOO.MixedPrefix.WeightedMassReduction

/-!
# The active fiber second-moment law under one-coordinate support

Under one-coordinate Fourier support (`MooUniformQaryLowDegreeOneCoordSupport`), the fiber
second moment of the smoothed last-coordinate block over the active coordinate equals the
global `L²` mass of the block. This file shows that, if moreover that `L²` mass equals the Fourier
mass of the last-coordinate block (`MooUniformQarySmoothedActiveL2Saturation`), the pointwise law
`MooUniformQaryActiveFiberSecondMomentLaw` follows.

Both hypotheses are strong universal statements; see their docstrings and
`UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Obstruction`.
-/

namespace UniqueGames
section

noncomputable section

/-- The assertion that for all `0 < γ < 1`, `0 < τ < 1/2`, all `h : [q]^R → [0,1]` of mean
`1/q` with degree-`d` influences at most `τ`, and every coordinate `i`, the `L²` mass of the
smoothed last-coordinate block `T_{1-γ} h_{=i}` equals the unsmoothed Fourier mass
`∑ |ĥ(α)|²` of the last-coordinate block at `i`.

Since `T_{1-γ}` multiplies each coefficient by `(1-γ)^{|α|}`, the left side is
`∑ (1-γ)^{2|α|} |ĥ(α)|²`, so the equality holds for a given `h` and `i` only when that block mass
is zero; the assertion fails as soon as some admissible `h` has a nonzero block. -/
def MooUniformQarySmoothedActiveL2Saturation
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
          (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
          =
        Finset.sum
          (Finset.univ.filter
            (fun α : LongCodePoint q R =>
              longCodeLastCoordBlockPred (q := q) d i α))
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- One-coordinate support and `L²` saturation imply the active fiber second-moment law. -/
theorem mooUniformQaryActiveFiberSecondMomentLaw_of_oneCoordSupport_and_l2Saturation
    {q : ℕ} [NeZero q]
    (hsupp : MooUniformQaryLowDegreeOneCoordSupport q)
    (hsat : MooUniformQarySmoothedActiveL2Saturation q) :
    MooUniformQaryActiveFiberSecondMomentLaw q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk x
  calc
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ h
        (Function.update x ⟨k, hk⟩ a)) ^ 2)
      =
    Probability.avg (fun y : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ h y) ^ 2) := by
        exact activeFiberSecondMoment_eq_avgSq_of_lowDegreeOneCoordSupport
          (q := q) (R := R) γ d ⟨k, hk⟩ h
          (hsupp d h) x
    _ =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        exact hsat γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩

end

end
end UniqueGames
