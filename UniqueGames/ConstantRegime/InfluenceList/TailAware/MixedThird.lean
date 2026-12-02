import UniqueGames.ConstantRegime.InfluenceList.Doob.MixedThirdPipeline
import UniqueGames.ConstantRegime.InfluenceList.Doob.ExactTailSplit

/-!
# Tail-aware control of the mixed-third Doob error

This file connects the new mixed-third Doob/Lindeberg pipeline to the exact
last-support Fourier tail split.  The remaining analytic input is deliberately
the local statement that the actual Doob mixed third moment is bounded by the
low/high scalar split for each coordinate.  Once that local input is available,
the tensorized error has the paper's dimension-free scale
`sqrt τ + sqrt Rtail`.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

/-- The exact last-support tail-aware scalar profile sum for two endpoints. -/
def longCodeLastCoordTailAwareMixedScaleSum
    {q R : ℕ} [NeZero q] (ρ K : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) : ℝ :=
  (Finset.range R).sum
    (fun k =>
      tailAwareDoobMixedScale K
        (longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d f k)
        (longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d g k)
        (longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d f k)
        (longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d g k))

/--
If every Doob fiber mixed third moment is bounded by the corresponding
tail-aware scalar profile, then the tensorized mixed-third Doob error is
bounded by the scalar profile sum.
-/
theorem longCodeDoobMixedThirdFiberErrorSum_le_lastCoordTailAwareScaleSum
    {q R : ℕ} [NeZero q]
    {kernelRho C profileRho K : ℝ}
    (hkernel : 0 ≤ kernelRho ∧ kernelRho ≤ 1)
    (hC : 0 ≤ C)
    (d : ℕ)
    (F G profileF profileG : LongCodeRealFunc q R)
    (hmixed :
      ∀ k : ℕ, ∀ hk : k < R,
        (longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel).avg
            (fun xy : LongCodePoint q R × LongCodePoint q R =>
              longCodeDoobFiberMixedThirdMoment
                (q := q) (R := R) kernelRho hkernel k hk F G xy)
          ≤
        tailAwareDoobMixedScale K
          (longCodeLowDegreeLastCoordProfileNat
            (q := q) (R := R) profileRho d profileF k)
          (longCodeLowDegreeLastCoordProfileNat
            (q := q) (R := R) profileRho d profileG k)
          (longCodeHighDegreeLastCoordTailProfileNat
            (q := q) (R := R) profileRho d profileF k)
          (longCodeHighDegreeLastCoordTailProfileNat
            (q := q) (R := R) profileRho d profileG k)) :
    longCodeDoobMixedThirdFiberErrorSum
        (q := q) (R := R) kernelRho hkernel C F G
      ≤
    C * longCodeLastCoordTailAwareMixedScaleSum
        (q := q) (R := R) profileRho K d profileF profileG := by
  unfold longCodeDoobMixedThirdFiberErrorSum
  unfold longCodeDoobCustomFiberErrorSum
  unfold longCodeLastCoordTailAwareMixedScaleSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k hk_mem
  have hk : k < R := by
    simpa using hk_mem
  simp [longCodeDoobFiberAveragedCustomErrorOfNat, hk,
    longCodeDoobFiberAveragedCustomError]
  change
    (longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          C * longCodeDoobFiberMixedThirdMoment
            (q := q) (R := R) kernelRho hkernel k hk F G xy)
      ≤
    C * tailAwareDoobMixedScale K
      (longCodeLowDegreeLastCoordProfileNat
        (q := q) (R := R) profileRho d profileF k)
      (longCodeLowDegreeLastCoordProfileNat
        (q := q) (R := R) profileRho d profileG k)
      (longCodeHighDegreeLastCoordTailProfileNat
        (q := q) (R := R) profileRho d profileF k)
      (longCodeHighDegreeLastCoordTailProfileNat
        (q := q) (R := R) profileRho d profileG k)
  rw [FiniteProbabilityMass.avg_const_mul_left]
  exact mul_le_mul_of_nonneg_left (hmixed k hk) hC

/--
Exact last-support tail-aware budget for the tensorized mixed-third Doob error.
The high-degree term is `2 * profileRho^(d+1)`, with no dimension or degree
loss.
-/
theorem longCodeDoobMixedThirdFiberErrorSum_le_exactTailAwareBudget
    {q R : ℕ} [NeZero q]
    {kernelRho C profileRho K τ Rtail : ℝ}
    (hkernel : 0 ≤ kernelRho ∧ kernelRho ≤ 1)
    (hprofile0 : 0 ≤ profileRho) (hprofile1 : profileRho ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (d : ℕ)
    (F G profileF profileG : LongCodeRealFunc q R)
    (hprofileF0 : ∀ x : LongCodePoint q R, 0 ≤ profileF x)
    (hprofileF1 : ∀ x : LongCodePoint q R, profileF x ≤ 1)
    (hprofileG0 : ∀ x : LongCodePoint q R, 0 ≤ profileG x)
    (hprofileG1 : ∀ x : LongCodePoint q R, profileG x ≤ 1)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d profileF i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d profileG i)
            ≤ τ)
    (htail : 2 * profileRho ^ (d + 1) ≤ Rtail)
    (hRtail_le_one : Rtail ≤ 1)
    (hmixed :
      ∀ k : ℕ, ∀ hk : k < R,
        (longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel).avg
            (fun xy : LongCodePoint q R × LongCodePoint q R =>
              longCodeDoobFiberMixedThirdMoment
                (q := q) (R := R) kernelRho hkernel k hk F G xy)
          ≤
        tailAwareDoobMixedScale K
          (longCodeLowDegreeLastCoordProfileNat
            (q := q) (R := R) profileRho d profileF k)
          (longCodeLowDegreeLastCoordProfileNat
            (q := q) (R := R) profileRho d profileG k)
          (longCodeHighDegreeLastCoordTailProfileNat
            (q := q) (R := R) profileRho d profileF k)
          (longCodeHighDegreeLastCoordTailProfileNat
            (q := q) (R := R) profileRho d profileG k)) :
    longCodeDoobMixedThirdFiberErrorSum
        (q := q) (R := R) kernelRho hkernel C F G
      ≤
    C * tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) := by
  have hsum :
      longCodeLastCoordTailAwareMixedScaleSum
          (q := q) (R := R) profileRho K d profileF profileG
        ≤ tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) := by
    simpa [longCodeLastCoordTailAwareMixedScaleSum] using
      sum_tailAwareDoobMixedScale_le_longCodeLastCoordProfiles
        (q := q) (R := R) (ρ := profileRho) (K := K)
        (τ := τ) (Rtail := Rtail)
        hprofile0 hprofile1 hK d profileF profileG
        hprofileF0 hprofileF1 hprofileG0 hprofileG1
        hno htail hRtail_le_one
  have hmixed_sum :
      longCodeDoobMixedThirdFiberErrorSum
          (q := q) (R := R) kernelRho hkernel C F G
        ≤
      C * longCodeLastCoordTailAwareMixedScaleSum
          (q := q) (R := R) profileRho K d profileF profileG :=
    longCodeDoobMixedThirdFiberErrorSum_le_lastCoordTailAwareScaleSum
      (q := q) (R := R) (kernelRho := kernelRho)
      (C := C) (profileRho := profileRho) (K := K)
      hkernel hC d F G profileF profileG hmixed
  calc
    longCodeDoobMixedThirdFiberErrorSum
        (q := q) (R := R) kernelRho hkernel C F G
        ≤
      C * longCodeLastCoordTailAwareMixedScaleSum
          (q := q) (R := R) profileRho K d profileF profileG := hmixed_sum
    _ ≤ C * (tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail)) :=
        mul_le_mul_of_nonneg_left hsum hC
    _ = C * tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) := by
        ring

end

end UniqueGames.ConstantRegime
