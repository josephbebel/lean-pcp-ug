import UniqueGames.ConstantRegime.DHKBridge.Sampler.BadEvent2div6

/-!
# Supported-subspace bad-event `4δ` compression for the `2/δ⁶` candidate list

This file is the `4δ` arithmetic sibling of `SupportedBadEvent2div6.lean`.  It serves the new
two-plane BLR transfer route (`UniqueGames/ConstantRegime/docs/notes/two_plane_blr_to_supported_sampler_transfer.md`
§5–§6), which yields the supported sampler an outside-list error `listError ≤ 3δ` instead of `2δ`.

Feeding the DHK bad-event union bound with `listError ≤ 3δ` and the SAME three finite-list terms
(each summing to ≤ δ in total under the unchanged field budget `1/q ≤ δ¹³/16`) gives

* `3δ`                       (Had-lintest outside-list error, the new route's value),
* `(2/δ⁶)(3/q) = 6/(δ⁶q)`    (bad-candidate branch, §5),
* `(2/δ⁶)²(2/q) = 8/(δ¹²q)`  (good-candidate collision, §6 — the **binding** term),
* `(2/δ⁶)(1/q) = 2/(δ⁶q)`    (good-candidate local consistency, §7),

collapsing to `4δ` (and `Accept ≤ Explained + 4δ`).

The three finite losses are *identical* to those in `badEvent_budget_le_three_delta_2div6`; only the
leading constant (`2δ → 3δ`) and the target (`3δ → 4δ`) shift, so the field budget `1/q ≤ δ¹³/16`
is unchanged and the residual `4δ - (3δ + losses) = (δ¹³q - 8δ⁶ - 8)/(q·δ¹²) ≥ 0` is the SAME
nonnegativity already proven (`compression_numerator_nonneg_2div6`).

The `2δ` outside-list error in `SupportedBadEvent.lean` and `SupportedBadEvent2div6.lean`
gives a `3δ` bad-event bound; the `3δ` outside-list error here gives `4δ`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedBadEvent


open Codes.ExternalIngredients Probability Codes

/--
**Re-tuned §9 compression to `4δ` for the `2/δ⁶` list (3δ listError variant).**  Under `0 < δ ≤ 1`
and the unchanged field budget `1/q ≤ δ¹³/16`, the §8 bound
`3δ + (2/δ⁶)(3/q) + (2/δ⁶)²(2/q) + (2/δ⁶)(1/q)` collapses to `4δ`.

This is `badEvent_budget_le_three_delta_2div6` with the leading `2δ → 3δ` and target `3δ → 4δ`; the
three finite-list terms and the field budget are identical, so the residual is the same nonnegative
quotient `(δ¹³q - 8δ⁶ - 8)/(q·δ¹²)`. -/
theorem badEvent_budget_le_four_delta_2div6 {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16) :
    3 * δ + (2 / δ ^ 6) * (3 / q) + (2 / δ ^ 6) ^ 2 * (2 / q)
        + (2 / δ ^ 6) * (1 / q) ≤ 4 * δ := by
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hkey := qpow13_ge_of_field_budget hq0 hfield
  have hnum := compression_numerator_nonneg_2div6 hδ0 hδ1 hq0 hkey
  rw [← sub_nonneg]
  have hexpand : 4 * δ - (3 * δ + (2 / δ ^ 6) * (3 / q) + (2 / δ ^ 6) ^ 2 * (2 / q)
        + (2 / δ ^ 6) * (1 / q))
      = (δ ^ 13 * q - 8 * δ ^ 6 - 8) / (q * δ ^ 12) := by
    field_simp
    ring
  rw [hexpand]
  apply div_nonneg hnum
  positivity

/-! ## Assembly: supported-subspace paper-bad event ≤ 4δ (re-tuned for `2/δ⁶`, 3δ listError) -/

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]
variable (C : ListDecoderCertificate Rand Candidate Symbol)

/--
**Supported-subspace folded-Hadamard/QF bad event ≤ 4δ (note §8-§10), re-tuned for the `2/δ⁶`
candidate list with the two-plane BLR `listError ≤ 3δ`.**

Sibling of `badEvent_le_three_delta_2div6`, with the Had-lintest outside-list error bumped from
`2δ` to `3δ` (the two-plane BLR transfer value) and the conclusion correspondingly `3δ → 4δ`.  The
field budget `1/q ≤ δ¹³/16` and all finite-list terms are unchanged. -/
theorem badEvent_le_four_delta_2div6
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16)
    (hlistError : C.listError ≤ 3 * δ)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ 3 / q)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ 2 / q)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ 1 / q)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ 2 / δ ^ 6)
    (hGoodCard : (Good.card : ℝ) ≤ 2 / δ ^ 6)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ (2 / δ ^ 6) ^ 2) :
    eventProb (fun R : Rand =>
        C.bottomCandidateEvent Good R ∨ ListSoundness.goodIndexedEvent Good LocalBad R) ≤ 4 * δ := by
  have hb := C.listDecoderError_bound_of_budget Good LocalBad hBad hAgree hLocal
    hBadCard hGoodCard hPairCard
    (div_nonneg (by norm_num) hq0.le) (div_nonneg (by norm_num) hq0.le)
    (div_nonneg (by norm_num) hq0.le)
  have hcomp := badEvent_budget_le_four_delta_2div6 hδ0 hδ1 hq0 hfield
  linarith [hb, hcomp, hlistError]

/--
**Additive explained bound for the supported sampler, re-tuned for the `2/δ⁶` candidate list with
the two-plane BLR `listError ≤ 3δ`.**
Sibling of `accept_le_explained_add_three_delta_2div6`, with `listError ≤ 3δ` and conclusion
`Accept ≤ Explained + 4δ`. -/
theorem accept_le_explained_add_four_delta_2div6
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16)
    (hlistError : C.listError ≤ 3 * δ)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ 3 / q)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ 2 / q)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ 1 / q)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ 2 / δ ^ 6)
    (hGoodCard : (Good.card : ℝ) ≤ 2 / δ ^ 6)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ (2 / δ ^ 6) ^ 2) :
    eventProb C.accepts ≤
      eventProb (rawExplained C.observed C.candidateValue Good LocalBad) + 4 * δ := by
  have hbad := badEvent_le_four_delta_2div6 C Good LocalBad hδ0 hδ1 hq0 hfield hlistError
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
