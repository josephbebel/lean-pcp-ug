import UniqueGames.ConstantRegime.DHKBridge.Selection

/-!
# Supported-subspace folded-Hadamard/QF bad-event theorem

This file implements the assembly and `3δ` compression of
`UniqueGames/ConstantRegime/docs/notes/supported_subspace_bad_event_theorem_proof.md` (§8-§10): the paper supported-subspace
sampler `S = span(Q ∪ {x₁,x₂,x₃})` discharges the query-support obligation *by construction*, so the
DHK paper-bad event is bounded with **no `hQuerySupport` hypothesis**.

The note's §8 union bound has exactly the shape of the existing generic budget bound
`Codes.ExternalIngredients.ListDecoderCertificate.listDecoderError_bound_of_budget` with

* `listError = 2δ`        (Had-lintest outside-list error),
* `δBad     = 3/q`        (bad-candidate branch, §5),
* `μ        = 2/q`        (good-candidate collision, §6),
* `δLocal   = 1/q`        (good-candidate local consistency, §7 — proved from the conditioned-span
                           uniformity `Probability.SamplerGeometry.condSpan_count`),
* `L        = 2/δ³`       (candidate-list size bound).

So this file proves the §9 compression arithmetic and composes it with that generic bound to obtain
`Pr[Bad] ≤ 3δ`, then hands the result to the additive explained bound of
`UniqueGames/ConstantRegime/DHKBridge/Selection.lean`.

The local-consistency / algebraic component values (the `1/q`, `2/q`, `3/q`, `2δ` inputs) are the
interface to the geometric layer, exactly as §10 lists them as assumptions; their derivation for the
concrete supported sampler is the remaining geometric work for this track.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedBadEvent


open Codes.ExternalIngredients Probability Codes

/-- `q·δ⁸ ≥ 16` is the cleared form of the field-size budget `1/q ≤ δ⁸/16`. -/
theorem qpow_ge_of_field_budget {δ q : ℝ} (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 8 / 16) :
    16 ≤ q * δ ^ 8 := by
  rw [div_le_iff₀ hq0] at hfield
  nlinarith [hfield]

/-- Numerator nonnegativity for the §9 compression: `δ⁷·q - 8δ³ - 8 ≥ 0`. -/
theorem compression_numerator_nonneg {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hkey : 16 ≤ q * δ ^ 8) :
    0 ≤ δ ^ 7 * q - 8 * δ ^ 3 - 8 := by
  have hδ7q : 0 ≤ δ ^ 7 * q := by positivity
  have hδ3le1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hprod : δ ^ 7 * q * δ = q * δ ^ 8 := by ring
  nlinarith [hkey, hδ7q, hδ3le1, hprod, hδ0, hδ1]

/--
**§9 compression to `3δ`.**  Under `0 < δ ≤ 1` and the field budget `1/q ≤ δ⁸/16`, the §8 bound
`2δ + (2/δ³)(3/q) + (2/δ³)²(2/q) + (2/δ³)(1/q)` collapses to `3δ`. -/
theorem badEvent_budget_le_three_delta {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 8 / 16) :
    2 * δ + (2 / δ ^ 3) * (3 / q) + (2 / δ ^ 3) ^ 2 * (2 / q)
        + (2 / δ ^ 3) * (1 / q) ≤ 3 * δ := by
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hkey := qpow_ge_of_field_budget hq0 hfield
  have hnum := compression_numerator_nonneg hδ0 hδ1 hq0 hkey
  rw [← sub_nonneg]
  have hexpand : 3 * δ - (2 * δ + (2 / δ ^ 3) * (3 / q) + (2 / δ ^ 3) ^ 2 * (2 / q)
        + (2 / δ ^ 3) * (1 / q))
      = (δ ^ 7 * q - 8 * δ ^ 3 - 8) / (q * δ ^ 6) := by
    field_simp
    ring
  rw [hexpand]
  apply div_nonneg hnum
  positivity

/-! ## Assembly: supported-subspace paper-bad event ≤ 3δ -/

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]
variable (C : ListDecoderCertificate Rand Candidate Symbol)

/--
**Supported-subspace folded-Hadamard/QF bad event ≤ 3δ (note §8-§10).**

Given the supported-sampler component bounds — Had-lintest outside-list `listError ≤ 2δ`,
bad-candidate `3/q` (§5), good-candidate collision `2/q` (§6), good-candidate local consistency
`1/q` (§7), candidate-list budget `2/δ³`, and field budget `1/q ≤ δ⁸/16` — the DHK paper-bad event
`Bottom ∨ GoodLocalBad` has probability at most `3δ`.

There is **no `hQuerySupport` hypothesis**: in the supported sampler the QF query points lie in the
sampled subspace by construction (note §3), which is what makes the `1/q` local-consistency input
`hLocal` available (note §4/§7, via `Probability.SamplerGeometry.condSpan_count`). -/
theorem badEvent_le_three_delta
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 8 / 16)
    (hlistError : C.listError ≤ 2 * δ)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ 3 / q)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ 2 / q)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ 1 / q)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ 2 / δ ^ 3)
    (hGoodCard : (Good.card : ℝ) ≤ 2 / δ ^ 3)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ (2 / δ ^ 3) ^ 2) :
    eventProb (fun R : Rand =>
        C.bottomCandidateEvent Good R ∨ ListSoundness.goodIndexedEvent Good LocalBad R) ≤ 3 * δ := by
  have hb := C.listDecoderError_bound_of_budget Good LocalBad hBad hAgree hLocal
    hBadCard hGoodCard hPairCard
    (div_nonneg (by norm_num) hq0.le) (div_nonneg (by norm_num) hq0.le)
    (div_nonneg (by norm_num) hq0.le)
  have hcomp := badEvent_budget_le_three_delta hδ0 hδ1 hq0 hfield
  linarith [hb, hcomp, hlistError]

/--
**Additive explained bound for the supported sampler.**  Combining `badEvent_le_three_delta` with
the additive union bound `UniqueGames.ConstantRegime.accept_le_rawExplained_add_badProb`, the real acceptance mass is
at most the explained mass plus `3δ` — the DHK-faithful additive output, now with no
`hQuerySupport` hypothesis. -/
theorem accept_le_explained_add_three_delta
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 8 / 16)
    (hlistError : C.listError ≤ 2 * δ)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ 3 / q)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ 2 / q)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ 1 / q)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ 2 / δ ^ 3)
    (hGoodCard : (Good.card : ℝ) ≤ 2 / δ ^ 3)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ (2 / δ ^ 3) ^ 2) :
    eventProb C.accepts ≤
      eventProb (rawExplained C.observed C.candidateValue Good LocalBad) + 3 * δ := by
  have hbad := badEvent_le_three_delta C Good LocalBad hδ0 hδ1 hq0 hfield hlistError
    hBad hAgree hLocal hBadCard hGoodCard hPairCard
  have heq : (fun R : Rand =>
        C.bottomCandidateEvent Good R ∨ ListSoundness.goodIndexedEvent Good LocalBad R)
      = rawBadEvent C.accepts C.observed C.candidateValue Good LocalBad := by
    funext R
    simp only [ListDecoderCertificate.bottomCandidateEvent, rawBadEvent, or_assoc]
  rw [heq] at hbad
  exact accept_le_rawExplained_add_badProb C.accepts C.observed C.candidateValue Good LocalBad hbad

end SupportedBadEvent
end UniqueGames.ConstantRegime
