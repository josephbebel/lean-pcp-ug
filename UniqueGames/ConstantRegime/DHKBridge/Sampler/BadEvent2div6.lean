import UniqueGames.ConstantRegime.DHKBridge.Sampler.BadEvent

/-!
# Supported-subspace bad-event `3δ` compression for the `2/δ⁶` candidate list

This file re-tunes the §9 compression arithmetic of
`UniqueGames/ConstantRegime/DHKBridge/Sampler/BadEvent.lean` from the `L = 2/δ³` candidate-list size to the
`L = 2/δ⁶` size produced by the repo's available second-moment Plotkin bound
(`heavyLinearCandidates_card_le_two_div_tau_sq...`).

The four §8 union-bound terms become

* `2δ`                       (Had-lintest outside-list error),
* `(2/δ⁶)(3/q) = 6/(δ⁶q)`    (bad-candidate branch, §5),
* `(2/δ⁶)²(2/q) = 8/(δ¹²q)`  (good-candidate collision, §6 — the **binding** term),
* `(2/δ⁶)(1/q) = 2/(δ⁶q)`    (good-candidate local consistency, §7).

The binding collision term forces the field budget: `8/(δ¹²q) ≤ (1/2)δ ⟺ 1/q ≤ δ¹³/16`.  The other
two losses each need only `1/q ≤ δ⁷/16`, which is implied by `1/q ≤ δ¹³/16` (since `δ ≤ 1`).  So the
re-tuned field budget is `1/q ≤ δ¹³/16` and the three losses sum to at most `(3/8 + 1/2 + 1/8)δ = δ`,
collapsing the bound to `3δ`.

Both this `2/δ⁶` list-size bound and the `2/δ³` bound in `SupportedBadEvent.lean` yield `3δ`
bad-event mass under their respective field budgets.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedBadEvent


open Codes.ExternalIngredients Probability Codes

/-- `q·δ¹³ ≥ 16` is the cleared form of the re-tuned field-size budget `1/q ≤ δ¹³/16`. -/
theorem qpow13_ge_of_field_budget {δ q : ℝ} (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16) :
    16 ≤ q * δ ^ 13 := by
  rw [div_le_iff₀ hq0] at hfield
  nlinarith [hfield]

/-- Numerator nonnegativity for the re-tuned §9 compression: `δ¹³·q - 8δ⁶ - 8 ≥ 0`. -/
theorem compression_numerator_nonneg_2div6 {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hkey : 16 ≤ q * δ ^ 13) :
    0 ≤ δ ^ 13 * q - 8 * δ ^ 6 - 8 := by
  have hδ13q : 0 ≤ δ ^ 13 * q := by positivity
  have hδ6le1 : δ ^ 6 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hcomm : δ ^ 13 * q = q * δ ^ 13 := by ring
  nlinarith [hkey, hδ13q, hδ6le1, hcomm, hδ0, hδ1]

/--
**Re-tuned §9 compression to `3δ` for the `2/δ⁶` list.**  Under `0 < δ ≤ 1` and the field budget
`1/q ≤ δ¹³/16`, the §8 bound `2δ + (2/δ⁶)(3/q) + (2/δ⁶)²(2/q) + (2/δ⁶)(1/q)` collapses to `3δ`. -/
theorem badEvent_budget_le_three_delta_2div6 {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16) :
    2 * δ + (2 / δ ^ 6) * (3 / q) + (2 / δ ^ 6) ^ 2 * (2 / q)
        + (2 / δ ^ 6) * (1 / q) ≤ 3 * δ := by
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hkey := qpow13_ge_of_field_budget hq0 hfield
  have hnum := compression_numerator_nonneg_2div6 hδ0 hδ1 hq0 hkey
  rw [← sub_nonneg]
  have hexpand : 3 * δ - (2 * δ + (2 / δ ^ 6) * (3 / q) + (2 / δ ^ 6) ^ 2 * (2 / q)
        + (2 / δ ^ 6) * (1 / q))
      = (δ ^ 13 * q - 8 * δ ^ 6 - 8) / (q * δ ^ 12) := by
    field_simp
    ring
  rw [hexpand]
  apply div_nonneg hnum
  positivity

/-! ## Assembly: supported-subspace paper-bad event ≤ 3δ (re-tuned for `2/δ⁶`) -/

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]
variable (C : ListDecoderCertificate Rand Candidate Symbol)

/--
**Supported-subspace folded-Hadamard/QF bad event ≤ 3δ (note §8-§10), re-tuned for the `2/δ⁶`
candidate list.**

Sibling of `badEvent_le_three_delta`, with the candidate-list budget bumped from `2/δ³` to `2/δ⁶`
and the field budget tightened from `1/q ≤ δ⁸/16` to `1/q ≤ δ¹³/16`. -/
theorem badEvent_le_three_delta_2div6
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16)
    (hlistError : C.listError ≤ 2 * δ)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ 3 / q)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ 2 / q)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ 1 / q)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ 2 / δ ^ 6)
    (hGoodCard : (Good.card : ℝ) ≤ 2 / δ ^ 6)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ (2 / δ ^ 6) ^ 2) :
    eventProb (fun R : Rand =>
        C.bottomCandidateEvent Good R ∨ ListSoundness.goodIndexedEvent Good LocalBad R) ≤ 3 * δ := by
  have hb := C.listDecoderError_bound_of_budget Good LocalBad hBad hAgree hLocal
    hBadCard hGoodCard hPairCard
    (div_nonneg (by norm_num) hq0.le) (div_nonneg (by norm_num) hq0.le)
    (div_nonneg (by norm_num) hq0.le)
  have hcomp := badEvent_budget_le_three_delta_2div6 hδ0 hδ1 hq0 hfield
  linarith [hb, hcomp, hlistError]

/--
**Additive explained bound for the supported sampler, re-tuned for the `2/δ⁶` candidate list.**
Sibling of `accept_le_explained_add_three_delta`. -/
theorem accept_le_explained_add_three_delta_2div6
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δ q : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 < q) (hfield : 1 / q ≤ δ ^ 13 / 16)
    (hlistError : C.listError ≤ 2 * δ)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ 3 / q)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ 2 / q)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ 1 / q)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ 2 / δ ^ 6)
    (hGoodCard : (Good.card : ℝ) ≤ 2 / δ ^ 6)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ (2 / δ ^ 6) ^ 2) :
    eventProb C.accepts ≤
      eventProb (rawExplained C.observed C.candidateValue Good LocalBad) + 3 * δ := by
  have hbad := badEvent_le_three_delta_2div6 C Good LocalBad hδ0 hδ1 hq0 hfield hlistError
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
