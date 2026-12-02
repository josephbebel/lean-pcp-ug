import Grassmann.Pseudorandom.Fourier.FixedStaticRestriction
import Grassmann.HGraph.FourierCoeff
import Grassmann.Pseudorandom.Fourier.Level

/-!
# Finite `hCharacter`/`hCharacterCombination` product-collapse lemmas

Salvaged from the retired `TR18-006` Lemma 7.2 identity-(J) chain
(`Lemma72/{TermOnePointMaps, JointShearedPartialFourierSquares,
FoliationFrontier, SemanticPairShift, Step3StaticKernelBridge,
FrequencyDisintegration}.lean`, deleted as broken/orphaned archaeology — see
`COMPLETION.md`'s "Retired / refuted" section).  That chain's own bespoke
`data : Basis26.NormalForm A`-parametrized machinery is NOT salvaged (it is
transport-only plumbing specific to the abandoned two-row refoliation route),
but these particular declarations are fully generic Fourier-character
identities — expanding an `hCharacterCombination` product into character
probes, merging additive frequencies, and splitting a static/live-pair
character into complete `Sum`-indexed characters — with no dependence on any
Lemma 7.2 carrier. They compiled cleanly in their original home and have
independent reuse value, so they are moved here verbatim (via `sed`) rather
than deleted along with the broken chain.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The four-factor Fourier expansion on one ambient tuple carrier.  This is
the algebraic passage from a common quartic row weight to four independent
character probes; the frequencies are ambient row-output probes, not source
frequencies of the original function. -/
theorem hCharacterCombination_four_product
    {I : Type*} {W : Type*}
    [Fintype I] [DecidableEq I] [Fintype W]
    [AddCommGroup W] [Module F2 W]
    (B : Pairing W) (coeff : (I → W) → ℝ)
    (y1 y2 y3 y4 : HVertex I W) :
    hCharacterCombination B coeff (fun theta => theta) y1 *
          hCharacterCombination B coeff (fun theta => theta) y2 *
        hCharacterCombination B coeff (fun theta => theta) y3 *
      hCharacterCombination B coeff (fun theta => theta) y4 =
    ∑ theta1 : I → W, ∑ theta4 : I → W,
      ∑ theta3 : I → W, ∑ theta2 : I → W,
        coeff theta1 * coeff theta2 * coeff theta3 * coeff theta4 *
          (hCharacter B theta1 y1 * hCharacter B theta2 y2 *
            hCharacter B theta3 y3 * hCharacter B theta4 y4) := by
  unfold hCharacterCombination
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun theta1 _ => ?_)
  refine Finset.sum_congr rfl (fun theta4 _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun theta3 _ => ?_)
  rw [Finset.sum_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun theta2 _ => ?_)
  ring

/-- Move one finite carrier sum through the four row-output probe sums. -/
theorem sum_sum_four_comm
    {R S1 S2 S3 S4 : Type*}
    [Fintype R] [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    (f : R → S1 → S2 → S3 → S4 → ℝ) :
    (∑ r, ∑ s1, ∑ s2, ∑ s3, ∑ s4, f r s1 s2 s3 s4) =
      ∑ s1, ∑ s2, ∑ s3, ∑ s4, ∑ r, f r s1 s2 s3 s4 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s2 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s3 _
  rw [Finset.sum_comm]

/-- Merge four probe characters with four complete phase characters, keeping
each frequency attached to its original assignment point. -/
theorem hCharacter_four_product_mul_four_product
    {I : Type*} {W : Type*}
    [Fintype I] [AddCommGroup W] [Module F2 W]
    (B : Pairing W)
    (p1 p2 p3 p4 q1 q2 q3 q4 : I → W)
    (x1 x2 x3 x4 : I → W) (c : ℝ) :
    c * (hCharacter B p1 x1 * hCharacter B p2 x2 *
          hCharacter B p3 x3 * hCharacter B p4 x4) *
        (hCharacter B q1 x1 * hCharacter B q2 x2 *
          (hCharacter B q3 x3 * hCharacter B q4 x4)) =
      c * (hCharacter B (p1 + q1) x1 * hCharacter B (p2 + q2) x2 *
        (hCharacter B (p3 + q3) x3 * hCharacter B (p4 + q4) x4)) := by
  change _ =
    c * (hCharacter B (fun i => p1 i + q1 i) x1 *
      hCharacter B (fun i => p2 i + q2 i) x2 *
        (hCharacter B (fun i => p3 i + q3 i) x3 *
          hCharacter B (fun i => p4 i + q4 i) x4))
  rw [hCharacter_add, hCharacter_add, hCharacter_add, hCharacter_add]
  ring

/-- Split one static character and one live pair character into two complete
static/live characters.  The first copy has zero static frequency and the
second copy carries the shared static frequency, matching the orientation of
the semantic difference pair. -/
theorem hCharacter_static_mul_livePair_eq_completePair
    {S L W : Type*}
    [Fintype S] [Fintype L] [AddCommGroup W] [Module F2 W]
    (B : Pairing W)
    (staticFrequency : S → W) (liveFrequency : L → W)
    (static : S → W) (first second : L → W) :
    hCharacter B staticFrequency static *
        hCharacter B liveFrequency (first + second) =
      hCharacter B (Sum.elim 0 liveFrequency) (Sum.elim static first) *
        hCharacter B (Sum.elim staticFrequency liveFrequency)
          (Sum.elim static second) := by
  rw [hCharacter_sumElim, hCharacter_sumElim]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hCharacter_zero]
  change hCharacter B staticFrequency static *
      hCharacter B liveFrequency (fun i => first i + second i) = _
  rw [hCharacter_add_right B liveFrequency first second]
  ring

/-- Normalize the two raw rows simultaneously into four complete split
characters, preserving which copy carries each shared static prefix. -/
theorem hCharacter_two_static_mul_two_livePairs_eq_four_complete
    {S L W : Type*}
    [Fintype S] [Fintype L] [AddCommGroup W] [Module F2 W]
    (B : Pairing W)
    (staticFrequency1 staticFrequency2 : S → W)
    (liveFrequency1 liveFrequency2 : L → W)
    (static1 static2 : S → W)
    (first1 second1 first2 second2 : L → W) :
    hCharacter B staticFrequency1 static1 *
          hCharacter B staticFrequency2 static2 *
        hCharacter B liveFrequency1 (first1 + second1) *
      hCharacter B liveFrequency2 (first2 + second2) =
      (hCharacter B (Sum.elim 0 liveFrequency1) (Sum.elim static1 first1) *
        hCharacter B (Sum.elim staticFrequency1 liveFrequency1)
          (Sum.elim static1 second1)) *
      (hCharacter B (Sum.elim 0 liveFrequency2) (Sum.elim static2 first2) *
        hCharacter B (Sum.elim staticFrequency2 liveFrequency2)
          (Sum.elim static2 second2)) := by
  calc
    _ = (hCharacter B staticFrequency1 static1 *
          hCharacter B liveFrequency1 (first1 + second1)) *
        (hCharacter B staticFrequency2 static2 *
          hCharacter B liveFrequency2 (first2 + second2)) := by ring
    _ = _ := by
      rw [hCharacter_static_mul_livePair_eq_completePair,
        hCharacter_static_mul_livePair_eq_completePair]

end Grassmann.Pseudorandom
