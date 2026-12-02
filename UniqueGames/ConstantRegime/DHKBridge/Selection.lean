import Codes.ListDecoding.DistributionalSoundness

/-!
# DHK finite selection lemmas

This file formalizes the deterministic selection content of the DHK distributional/list bridge,
following `UniqueGames/ConstantRegime/docs/notes/dhk_to_common_explanation_input_proof.md` Part I (§2) and Part II
(§4-§5), reused again in Part VII (§22).

The probability bound uses
`Codes.ExternalIngredients.ListDecoderCertificate.listDecoderError_bound`, built on
`DHK.ListSoundness`. The selection results are:

* `unique_good_match` (§2): an accepting non-`⊥` sample selects a **unique** good candidate.
* `accept_not_explained_subset` (§4): an accepting sample that is not explained by any good
  candidate lies in the DHK bad event `Bottom ∨ GoodLocalBad`.
* `accept_not_explained_prob_le` (§5/§22): hence accepted-but-unexplained mass is at most the
  DHK error `ε_DHK`.

This is the precise sense in which "accepted local views are explained by one common candidate
except with the DHK error bound".
-/

namespace UniqueGames.ConstantRegime


open Codes.ExternalIngredients Codes Probability

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

variable (C : ListDecoderCertificate Rand Candidate Symbol)

/--
**Unique good match (doc2 §2).**  If the sample accepts and is not in the bottom event, then there
is a *unique* good candidate whose value matches the observed anchor value.

This is the deterministic selector underlying the DHK common-index distribution. -/
theorem unique_good_match
    (Good : Finset Candidate) {R : Rand}
    (hacc : C.accepts R) (hbot : ¬ C.bottomCandidateEvent Good R) :
    ∃! i : Candidate, i ∈ Good ∧ C.observed R = C.candidateValue i R := by
  -- Not bottom ⟹ neither disjunct of `bottomCandidateEvent` holds.
  have hmg : ¬ ListSoundness.missesGood Good C.observed C.candidateValue R := by
    intro hmiss
    exact hbot (Or.inl ⟨hacc, hmiss⟩)
  have hno : ¬ ListSoundness.multipleGoodMatch Good C.observed C.candidateValue R := by
    intro h
    exact hbot (Or.inr h)
  -- ¬ missesGood gives an existing good match.
  simp only [ListSoundness.missesGood] at hmg
  push Not at hmg
  obtain ⟨i, hi, hmatch⟩ := hmg
  refine ⟨i, ⟨hi, hmatch⟩, ?_⟩
  -- Uniqueness from ¬ multipleGoodMatch.
  rintro j ⟨hj, hjmatch⟩
  by_contra hne
  exact hno ⟨i, j, hi, hj, fun h => hne h.symm, hmatch, hjmatch⟩

/--
The explanation event: some good candidate matches the anchor value *and* explains the full local
view (no local-bad event for it).  (doc2 §3.) -/
def Explained (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop) (R : Rand) : Prop :=
  ∃ i : Candidate, i ∈ Good ∧ C.observed R = C.candidateValue i R ∧ ¬ LocalBad i R

/--
**Accepting unexplained samples are bad (doc2 §4).**  An accepting sample that is not explained by
any good candidate lies in the DHK bad event `Bottom ∨ GoodLocalBad`. -/
theorem accept_not_explained_subset
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop) {R : Rand}
    (hacc : C.accepts R) (hnex : ¬ Explained C Good LocalBad R) :
    C.bottomCandidateEvent Good R ∨
      ListSoundness.goodIndexedEvent Good LocalBad R := by
  by_cases hbot : C.bottomCandidateEvent Good R
  · exact Or.inl hbot
  · obtain ⟨i, ⟨hi, hmatch⟩, _⟩ := unique_good_match C Good hacc hbot
    by_cases hlb : LocalBad i R
    · exact Or.inr ⟨i, hi, hlb⟩
    · exact absurd ⟨i, hi, hmatch, hlb⟩ hnex

/--
**Accepted-but-unexplained mass is at most the DHK error (doc2 §5/§22).**  Pushing the subset
inclusion of `accept_not_explained_subset` through `eventProb`, the accepted-unexplained event is
bounded by the existing list-decoder error bound. -/
theorem accept_not_explained_prob_le
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad μ δLocal : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb (fun R : Rand => C.accepts R ∧ ¬ Explained C Good LocalBad R) ≤
      C.listError +
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
          (Good.offDiag.card : ℝ) * μ +
            (Good.card : ℝ) * δLocal := by
  have hsub : ∀ R : Rand,
      (C.accepts R ∧ ¬ Explained C Good LocalBad R) →
        (C.bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R) :=
    fun R hR => accept_not_explained_subset C Good LocalBad hR.1 hR.2
  exact le_trans (eventProb_mono hsub)
    (C.listDecoderError_bound Good LocalBad hBad hAgree hLocal)

/--
**Generic additive union bound (the additive explained form).**  Pure finite probability: if the
bad event has mass at most `ε` and every accepting non-bad sample is compatible, then the
acceptance mass is at most the compatible mass plus `ε`:

`eventProb Accept ≤ eventProb Compatible + ε`.

This is the form DHK distributional soundness *naturally* yields.  It is **not** the normalized
raw-mass form `Val ≤ τ + (1-τ)·Mass`, which is strictly stronger and requires a good-event
*conditioned* bound rather than the raw 0/1 explained structure (see the discussion in
`UniqueGames/ConstantRegime/DHKBridge/Normalization.lean`). -/
theorem accept_le_compatible_add_bad
    {Accept Bad Compatible : Rand → Prop} {ε : ℝ}
    (hbad : eventProb Bad ≤ ε)
    (hexplain : ∀ R : Rand, Accept R → ¬ Bad R → Compatible R) :
    eventProb Accept ≤ eventProb Compatible + ε := by
  have hsub : ∀ R : Rand, Accept R → (fun R : Rand => Compatible R ∨ Bad R) R := by
    intro R hA
    by_cases hB : Bad R
    · exact Or.inr hB
    · exact Or.inl (hexplain R hA hB)
  have h1 := eventProb_mono hsub
  have h2 := eventProb_or_le Compatible Bad
  linarith

/--
**Additive explained bound for a DHK certificate (doc2 §22, additive form).**  Acceptance mass is
at most the explained mass plus the DHK list-decoder error.  This specializes
`accept_le_compatible_add_bad` with the bad event `Bottom ∨ GoodLocalBad`, whose mass is the
existing `listDecoderError_bound`, and `Compatible := Explained`. -/
theorem accept_le_explained_add_dhkError
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad μ δLocal : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb C.accepts ≤
      eventProb (fun R : Rand => Explained C Good LocalBad R) +
        (C.listError +
          (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
            (Good.offDiag.card : ℝ) * μ +
              (Good.card : ℝ) * δLocal) := by
  refine accept_le_compatible_add_bad
    (Bad := fun R : Rand =>
      C.bottomCandidateEvent Good R ∨ ListSoundness.goodIndexedEvent Good LocalBad R)
    (C.listDecoderError_bound Good LocalBad hBad hAgree hLocal) ?_
  intro R hacc hnotbad
  by_contra hnex
  exact hnotbad (accept_not_explained_subset C Good LocalBad hacc hnex)

/-! ## Raw-data variants

The concrete DHK verifiers (e.g. `DHK.foldedConcreteFullVerifierPaperBadEvent`) phrase their
paper bad event directly as a disjunction over raw `(accepts, observed, candidateValue)` data,
without packaging a `ListDecoderCertificate`.  These variants expose the same selection logic on
raw data so that the concrete additive bound composes with the existing DHK `3δ`/`ε_DHK` theorems.
-/

/-- Raw paper bad event, matching the shape of `DHK.foldedConcreteFullVerifierPaperBadEvent`:
`(accept ∧ missesGood) ∨ multipleGoodMatch ∨ goodIndexedEvent`. -/
def rawBadEvent
    (accepts : Rand → Prop) (observed : Rand → Symbol)
    (candidateValue : Candidate → Rand → Symbol)
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop) (R : Rand) : Prop :=
  (accepts R ∧ ListSoundness.missesGood Good observed candidateValue R) ∨
    ListSoundness.multipleGoodMatch Good observed candidateValue R ∨
    ListSoundness.goodIndexedEvent Good LocalBad R

/-- Raw explained event: some good candidate matches the anchor value and is not locally bad. -/
def rawExplained
    (observed : Rand → Symbol) (candidateValue : Candidate → Rand → Symbol)
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop) (R : Rand) : Prop :=
  ∃ i : Candidate, i ∈ Good ∧ observed R = candidateValue i R ∧ ¬ LocalBad i R

omit [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate] in
/-- Raw-data version of `accept_not_explained_subset`: an accepting unexplained sample lies in the
raw paper bad event.  (No uniqueness needed for this direction.) -/
theorem accept_not_rawExplained_imp_rawBadEvent
    (accepts : Rand → Prop) (observed : Rand → Symbol)
    (candidateValue : Candidate → Rand → Symbol)
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop) {R : Rand}
    (hacc : accepts R)
    (hnex : ¬ rawExplained observed candidateValue Good LocalBad R) :
    rawBadEvent accepts observed candidateValue Good LocalBad R := by
  by_cases hmul : ListSoundness.multipleGoodMatch Good observed candidateValue R
  · exact Or.inr (Or.inl hmul)
  · by_cases hmiss : ListSoundness.missesGood Good observed candidateValue R
    · exact Or.inl ⟨hacc, hmiss⟩
    · simp only [ListSoundness.missesGood] at hmiss
      push Not at hmiss
      obtain ⟨i, hi, hmatch⟩ := hmiss
      by_cases hlb : LocalBad i R
      · exact Or.inr (Or.inr ⟨i, hi, hlb⟩)
      · exact absurd ⟨i, hi, hmatch, hlb⟩ hnex

omit [Fintype Candidate] [DecidableEq Candidate] in
/-- **Raw additive explained bound.**  From a bound `eventProb rawBadEvent ≤ ε`, acceptance mass is
at most the explained mass plus `ε`.  This is the form that composes with the concrete DHK
paper-bad-event theorems (`ε = ε_DHK`, e.g. `3δ`). -/
theorem accept_le_rawExplained_add_badProb
    (accepts : Rand → Prop) (observed : Rand → Symbol)
    (candidateValue : Candidate → Rand → Symbol)
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop) {ε : ℝ}
    (hbad :
      eventProb (rawBadEvent accepts observed candidateValue Good LocalBad) ≤ ε) :
    eventProb accepts ≤
      eventProb (rawExplained observed candidateValue Good LocalBad) + ε := by
  refine accept_le_compatible_add_bad
    (Bad := rawBadEvent accepts observed candidateValue Good LocalBad) hbad ?_
  intro R hacc hnotbad
  by_contra hnex
  exact hnotbad (accept_not_rawExplained_imp_rawBadEvent accepts observed candidateValue
    Good LocalBad hacc hnex)

end UniqueGames.ConstantRegime
