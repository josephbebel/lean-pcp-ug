import PCP.BGHSV05.MainConstruct.SymbolRelabel
import PCP.BGHSV04.Binary.RobustBaseline

/-!
# Robust soundness through the binary lift and the amplification

The verifier for univariate algebraic CSPs used in the proof of Theorem 2.5 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*, is obtained
in three steps:

  mixed verifier  →  binary lift with the Spielman code  →  sampler amplification,

which is what `PCP.BGHSV05.exists_uniAlgCSP_binaryPCPPVerifier_constantSoundness` does:
`binaryPCPPVerifier_of_mixed` followed by `PCP.BGHSV04.exists_amplified_pcppVerifier_const`.
Neither step is stated with robust soundness. This file proves that, under the inhabitedness
hypothesis described below, the composite verifier has constant robust soundness.

## The baseline at the mixed verifier

The `1/queryCount` baseline is applied at the mixed verifier, where the query count is a
constant. `PCP.BGHSV04.MixedPCPPVerifier.weakRobustSoundness_of_langInhabited` gives robust
soundness `(1-s)/queryCount`, and along the three steps the query count grows as
`153 → 153·(a + eccBlockLength a) → 153·k·(…)`. Applied to the final verifier, the baseline would
be inverse-polylogarithmic; applied to the mixed verifier, it is applied at
`FieldCSP.fieldCSPQueryCount 65 66 18 = 153`, an absolute constant.

The two later steps lose only constants:

* `binaryPCPPVerifier_of_mixed_robustSoundness` (in `PCP.BGHSV05.MainConstruct.SymbolRelabel`)
  costs a factor `spielmanRobustFactor a`, which `PCP.BGHSV04.spielmanRobustFactorLowerBound_le`
  bounds below by an absolute constant independent of `a`;
* `PCP.BGHSV04.PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound` costs the
  sampler's deviation `γ`, and applies to `PCPPVerifier.hitterRepeat`, which is the construction
  of `exists_amplified_pcppVerifier_const`.

## The inhabitedness hypothesis

The results assume either that the language is inhabited at every explicit input
(`∀ x, ∃ y, L x y`) or that the sets of accepted, query-consistent local views are nonempty. At
explicit inputs inside the language the accepting sets are nonempty by completeness
(`PCP.BGHSV04.MixedPCPPVerifier.acceptingViews_nonempty_of_completeness`). At inputs outside it,
nonemptiness is a property of the particular verifier and does not follow from the
`MixedPCPPVerifier` interface.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- Robust soundness of the binary lift of a mixed verifier whose sets of accepted,
query-consistent local views are nonempty: the baseline `(1-s)/queryCount` at the mixed verifier,
times the absolute constant `spielmanRobustFactorLowerBound`.

The hypothesis `s ≤ 1` is needed: for `s > 1` the baseline `(1-s)/queryCount` is negative, and
multiplying it by the larger factor `spielmanRobustFactor a ≥ spielmanRobustFactorLowerBound`
reverses the inequality. A soundness error above `1` makes `PCP.BGHSV04.MixedPCPPVerifier.soundness`
vacuous but is not excluded by it. -/
theorem binaryPCPPVerifier_of_mixed_robustSoundness_of_nonempty_acceptingViews
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand] [Nonempty Rand]
    {L : PCP.BGHSV04.BinaryPairLanguage X K} {δ s : ℝ}
    (V : PCP.BGHSV04.MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) (hQ : 0 < queryCount) (hs1 : s ≤ 1)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → PCP.BGHSV04.MixedQueryAnswer a |
        V.toQueryVerifier.acceptLocal x R w ∧ V.toQueryVerifier.queryCompatible x R w}) :
    (binaryPCPPVerifier_of_mixed V hA).RobustSoundness
      (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - s) / (queryCount : ℝ))) := by
  have hmixed : V.RobustSoundness ((1 - s) / (queryCount : ℝ)) :=
    PCP.BGHSV04.MixedPCPPVerifier.weakRobustSoundness_of_soundness_of_nonempty_acceptingViews
      V hQ haccept
  have hbin := binaryPCPPVerifier_of_mixed_robustSoundness V hA hQ hmixed
  have hqR : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hQ
  have hnn : (0 : ℝ) ≤ (1 - s) / (queryCount : ℝ) := by
    have h1 : (0 : ℝ) ≤ 1 - s := by linarith
    positivity
  have hle : PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - s) / (queryCount : ℝ)) ≤
      PCP.BGHSV04.spielmanRobustFactor a * ((1 - s) / (queryCount : ℝ)) :=
    mul_le_mul_of_nonneg_right (PCP.BGHSV04.spielmanRobustFactorLowerBound_le hA) hnn
  intro x y hfar π
  exact le_trans hle (hbin x y hfar π)

/-- The same robust soundness when the language is inhabited at every explicit input; by
completeness, a member of the language gives an accepted, query-consistent view. -/
theorem binaryPCPPVerifier_of_mixed_robustSoundness_of_langInhabited
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand] [Nonempty Rand]
    {L : PCP.BGHSV04.BinaryPairLanguage X K} {δ s : ℝ}
    (V : PCP.BGHSV04.MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) (hQ : 0 < queryCount) (hs1 : s ≤ 1)
    (hinh : ∀ x : X, ∃ y : Fin K → Bool, L x y) :
    (binaryPCPPVerifier_of_mixed V hA).RobustSoundness
      (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - s) / (queryCount : ℝ))) :=
  binaryPCPPVerifier_of_mixed_robustSoundness_of_nonempty_acceptingViews V hA hQ hs1
    (fun x R => by
      obtain ⟨y, hy⟩ := hinh x
      exact PCP.BGHSV04.MixedPCPPVerifier.acceptingViews_nonempty_of_completeness V hy R)

/-- **Constant robust soundness after the amplification.**

Amplifying the binary lift of `V` with a sampler `H` (`PCPPVerifier.hitterRepeat`, the
construction of `PCP.BGHSV04.exists_amplified_pcppVerifier_const`) whose averages deviate by at
least `γ` with probability at most `ε` gives robust soundness `κ·(1-s)/queryCount - γ` with
probability parameter `ε`, where `κ = spielmanRobustFactorLowerBound`. The bound involves the
query count of the mixed verifier and the absolute constant `κ` only, so at `queryCount = 153` it
is a constant, independent of the field width `a`, of the proof length and of the number `t` of
samples. -/
theorem hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews
    {X Rand Sample : Type*} {K proofLen a queryCount t : ℕ}
    [Fintype Rand] [Nonempty Rand] [Fintype Sample]
    {L : PCP.BGHSV04.BinaryPairLanguage X K} {δ s ε γ : ℝ}
    (V : PCP.BGHSV04.MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) (hQ : 0 < queryCount) (hs1 : s ≤ 1)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → PCP.BGHSV04.MixedQueryAnswer a |
        V.toQueryVerifier.acceptLocal x R w ∧ V.toQueryVerifier.queryCompatible x R w})
    (ht : 0 < t)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hγ : 0 ≤ γ)
    (havg : ∀ f : Rand → ℝ, (∀ R, 0 ≤ f R ∧ f R ≤ 1) →
      Probability.eventProb (fun ω : Sample =>
        γ ≤ |Probability.avg (fun j : Fin t => f (H.queries ω j)) - Probability.avg f|) ≤ ε) :
    (PCP.BGHSV04.PCPPVerifier.hitterRepeat (binaryPCPPVerifier_of_mixed V hA) H).RobustSoundnessProb
      (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - s) / (queryCount : ℝ)) - γ) ε := by
  have hbinQ : 0 < PCP.BGHSV04.binaryQueryCount a queryCount := by
    have : 0 < a + PCP.BGHSV04.eccBlockLength a := by omega
    simpa [PCP.BGHSV04.binaryQueryCount] using Nat.mul_pos hQ this
  have hlocal : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin (PCP.BGHSV04.binaryQueryCount a queryCount) → Fin (2 ^ 1) |
        (binaryPCPPVerifier_of_mixed V hA).toQueryVerifier.acceptLocal x R w} := by
    intro x R
    exact PCP.BGHSV04.binaryAcceptLocal_nonempty_of_mixed_nonempty V.toQueryVerifier hA x R
      (haccept x R)
  exact PCP.BGHSV04.PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound
    ht hbinQ (binaryPCPPVerifier_of_mixed V hA) H hlocal
    (binaryPCPPVerifier_of_mixed_robustSoundness_of_nonempty_acceptingViews V hA hQ hs1 haccept)
    hγ havg

/-- The same amplified robust soundness when the language is inhabited at every explicit input. -/
theorem hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_langInhabited
    {X Rand Sample : Type*} {K proofLen a queryCount t : ℕ}
    [Fintype Rand] [Nonempty Rand] [Fintype Sample]
    {L : PCP.BGHSV04.BinaryPairLanguage X K} {δ s ε γ : ℝ}
    (V : PCP.BGHSV04.MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hA : 0 < a) (hQ : 0 < queryCount) (hs1 : s ≤ 1)
    (hinh : ∀ x : X, ∃ y : Fin K → Bool, L x y)
    (ht : 0 < t)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hγ : 0 ≤ γ)
    (havg : ∀ f : Rand → ℝ, (∀ R, 0 ≤ f R ∧ f R ≤ 1) →
      Probability.eventProb (fun ω : Sample =>
        γ ≤ |Probability.avg (fun j : Fin t => f (H.queries ω j)) - Probability.avg f|) ≤ ε) :
    (PCP.BGHSV04.PCPPVerifier.hitterRepeat (binaryPCPPVerifier_of_mixed V hA) H).RobustSoundnessProb
      (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - s) / (queryCount : ℝ)) - γ) ε :=
  hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews
    V hA hQ hs1
    (fun x R => by
      obtain ⟨y, hy⟩ := hinh x
      exact PCP.BGHSV04.MixedPCPPVerifier.acceptingViews_nonempty_of_completeness V hy R)
    ht H hγ havg

end

end
end PCP.BGHSV05
