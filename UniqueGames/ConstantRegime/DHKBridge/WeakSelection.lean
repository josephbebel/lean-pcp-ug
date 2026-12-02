import Codes.ListDecoding.DecoderCertificate

/-!
# Weak-selection list-decoder bound (note `q2b.md` §1–§2)

The final additive common-index route consumes only `explained ⟹ listProjectionCompatible`, which uses
nothing but membership in `Good` and candidate validity — **never** uniqueness, `multipleGoodMatch`, or
`LocalBad`.  So the decoder may be weakened from the strong `rawExplained` event to the **weak explained**
event

  `weakRawExplained observed candidateValue Good R := ∃ i ∈ Good, observed R = candidateValue i R`,

i.e. *some good candidate matches the observed anchor value*.  Failing this event is exactly
`ListSoundness.missesGood`, so the generic certificate bookkeeping `missesGood_bound` already proves the
weak bound

  `eventProb accepts ≤ eventProb weakRawExplained + listError + |bad| · δBad`.

This is a pure finite-probability fact (no `axiom`, no `sorry`); it removes the good-good-collision and
local-bad error terms that force the harsh `δ¹³` field budget in the strong route.
-/

namespace UniqueGames.ConstantRegime
namespace ExternalIngredients
open Codes Probability Codes.ExternalIngredients

open scoped BigOperators

noncomputable section

variable {Rand Candidate Symbol : Type*}

/-- The **weak explained** event: some *good* candidate matches the observed anchor value. -/
def weakRawExplained (observed : Rand → Symbol)
    (candidateValue : Candidate → Rand → Symbol) (Good : Finset Candidate) :
    Rand → Prop :=
  fun R => ∃ i ∈ Good, observed R = candidateValue i R

/-- Failing `weakRawExplained` is exactly `ListSoundness.missesGood`. -/
theorem not_weakRawExplained_iff_missesGood
    (observed : Rand → Symbol) (candidateValue : Candidate → Rand → Symbol)
    (Good : Finset Candidate) (R : Rand) :
    ¬ weakRawExplained observed candidateValue Good R ↔
      ListSoundness.missesGood Good observed candidateValue R := by
  unfold weakRawExplained ListSoundness.missesGood
  push Not
  rfl

/-- Two-event split: `eventProb A ≤ eventProb W + eventProb (A ∧ ¬W)`. -/
theorem eventProb_le_weak_add_compl [Fintype Rand] (A W : Rand → Prop) :
    eventProb A ≤ eventProb W + eventProb (fun R => A R ∧ ¬ W R) := by
  have h := eventProb_union3_le (Ω := Rand)
    (Bad := A) (A := W) (B := fun R => A R ∧ ¬ W R) (C := fun _ => False)
    (by
      intro R hA
      by_cases hW : W R
      · exact Or.inl hW
      · exact Or.inr (Or.inl ⟨hA, hW⟩))
  simpa using h

variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

/-- **Weak-selection bound.** The accept probability is at most the weak-explained probability plus the
outside-list error plus the union-bound over bad candidates.  Pure finite probability, wrapping
`ListDecoderCertificate.missesGood_bound`. -/
theorem _root_.Codes.ExternalIngredients.ListDecoderCertificate.accept_le_weakRawExplained_add_bad
    (C : ListDecoderCertificate Rand Candidate Symbol)
    (Good : Finset Candidate) {δBad : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad) :
    eventProb C.accepts ≤
      eventProb (weakRawExplained C.observed C.candidateValue Good)
        + C.listError + (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad := by
  have hsplit := eventProb_le_weak_add_compl (A := C.accepts)
    (W := weakRawExplained C.observed C.candidateValue Good)
  have hcongr :
      eventProb (fun R => C.accepts R ∧ ¬ weakRawExplained C.observed C.candidateValue Good R)
        = eventProb (fun R =>
            C.accepts R ∧ ListSoundness.missesGood Good C.observed C.candidateValue R) := by
    apply eventProb_equiv (Equiv.refl Rand)
    intro R
    constructor
    · rintro ⟨hA, hW⟩
      exact ⟨hA, (not_weakRawExplained_iff_missesGood _ _ _ _).1 hW⟩
    · rintro ⟨hA, hM⟩
      exact ⟨hA, (not_weakRawExplained_iff_missesGood _ _ _ _).2 hM⟩
  have hmg := C.missesGood_bound Good hBad
  rw [hcongr] at hsplit
  linarith

end

end ExternalIngredients
end UniqueGames.ConstantRegime
