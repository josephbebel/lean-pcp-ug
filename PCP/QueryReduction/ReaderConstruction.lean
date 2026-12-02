import PCP.QueryReduction.Basic
import Codes.ListDecoding.DecoderCertificate

/-!
# LDRC reader construction from a list decoder

`PCP.QueryReduction.Basic` proves the query-reduction inequality of Moshkovitz–Raz
(*Two Query PCP with Sub-Constant Error*, Theorem 15) from an abstract `BipartiteLDRC`
(locally decode/reject code) satisfying `SoundnessAgainst` and `CompletenessOneAgainst`. This file
constructs a `BipartiteLDRC` from a list decoder, the data recorded in
`Codes.ExternalIngredients.ListDecoderCertificate`.

The construction is logical and arithmetic:

* the LDRC reader-error event is the decoder's decode-miss event `accepts ∧ missesAll`, whose
  probability is bounded by the certificate's `outsideListBound`;
* the LDRC list-decoding implication (accept ⇒ reader error or some decoded candidate is
  accepted by the base verifier) is the tautology
  `accepts → (accepts ∧ missesAll) ∨ ¬ missesAll`, where `¬ missesAll` unfolds
  to "some candidate value equals the observed value".

The base verifier whose soundness is being reduced is the symbol-reader verifier
`symbolReaderVerifier`: on candidate `i` it accepts exactly when the decoded candidate value
matches the observed value. The query-reduction theorem then bounds the reduced soundness by
`listError + |Candidate| * εBase`.
-/

namespace PCP
section
namespace QueryReduction

noncomputable section

open scoped BigOperators

variable {Stmt Symbol : Type*}
variable {BaseRand CheckRand Candidate : Type*}
variable [Fintype BaseRand] [Fintype CheckRand] [Fintype Candidate]

namespace ReaderConstruction
open Probability

/--
The canonical *symbol-reader* base verifier built from a list decoder's
observed / candidate symbols.

A "proof" here is a `Candidate`: the verifier accepts the candidate `i` on base
randomness `R` exactly when the candidate's decoded value matches the observed
value.  `validProof` says that the candidate
matches the observed value on *every* base random string.
-/
def symbolReaderVerifier
    (observed : Stmt → BaseRand → Symbol)
    (candidateValue : Stmt → Candidate → BaseRand → Symbol) :
    PCPVerifier Stmt Candidate BaseRand where
  accepts := fun φ i R => observed φ R = candidateValue φ i R
  validProof := fun φ i => ∀ R : BaseRand, observed φ R = candidateValue φ i R

/--
The LDRC built from a per-statement list decoder.

* `accepts` is the decoder's local accept predicate.
* `readerError` is the decode-miss event `accepts ∧ missesAll`.
* `candidateProof` is the identity on candidates: the symbol-reader base
  verifier already takes candidates as proofs.
-/
def symbolReaderLDRC
    (accepts : Stmt → BaseRand × CheckRand → Prop)
    (observed : Stmt → BaseRand → Symbol)
    (candidateValue : Stmt → Candidate → BaseRand → Symbol) :
    BipartiteLDRC Stmt Candidate Candidate BaseRand CheckRand Candidate where
  accepts := fun φ _encoded ω => accepts φ ω
  readerError := fun φ _encoded ω =>
    accepts φ ω ∧
      Codes.ListSoundness.missesAll (observed φ) (fun i R => candidateValue φ i R) ω.1
  candidateProof := fun _φ _encoded i => i

set_option linter.unusedSectionVars false in
/--
The list-decoding implication for the symbol reader is a pure tautology.

If the decoder accepts on `ω`, then either it misses every candidate (the reader
error event) or some candidate value matches the observed value on `ω.1`, which
is exactly acceptance of that candidate by the symbol-reader base verifier.
-/
theorem symbolReaderLDRC_listDecode
    (accepts : Stmt → BaseRand × CheckRand → Prop)
    (observed : Stmt → BaseRand → Symbol)
    (candidateValue : Stmt → Candidate → BaseRand → Symbol)
    (φ : Stmt) (encoded : Candidate) (ω : BaseRand × CheckRand)
    (hacc :
      (symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue).accepts φ encoded ω) :
    (symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue).readerError φ encoded ω ∨
      ∃ i : Candidate,
        (symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
            (BaseRand := BaseRand) (Candidate := Candidate)
            observed candidateValue).accepts φ
          ((symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
              (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
              accepts observed candidateValue).candidateProof φ encoded i) ω.1 := by
  classical
  -- Case on whether the decode misses all candidates.
  have hacc' : accepts φ ω := hacc
  by_cases hmiss :
      Codes.ListSoundness.missesAll (observed φ) (fun i R => candidateValue φ i R) ω.1
  · exact Or.inl ⟨hacc', hmiss⟩
  · -- `¬ missesAll` gives a candidate whose value matches the observed value.
    refine Or.inr ?_
    simp only [Codes.ListSoundness.missesAll, not_forall, not_not] at hmiss
    rcases hmiss with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    show observed φ ω.1 = candidateValue φ i ω.1
    exact hi

/--
LDRC soundness (`SoundnessAgainst`) from a list decoder's decode-miss bound.

Given:

* a decoder accept predicate `accepts`,
* the decoder's observed / candidate symbols,
* the certificate's `outsideListBound` proof that the decode-miss probability is
  at most `listError`,

the symbol-reader LDRC satisfies `BipartiteLDRC.SoundnessAgainst` against the
symbol-reader base verifier `symbolReaderVerifier`, with LDRC error `listError`.

Combined with `BipartiteLDRC.soundness_of_LDRC` (in `PCP.QueryReduction.Basic`), this yields
the query-reduction soundness `Pr[reduced accepts] ≤ listError + |Candidate| * εBase` for any
base soundness `εBase` of the symbol-reader verifier.
-/
theorem symbolReaderLDRC_soundnessAgainst
    (accepts : Stmt → BaseRand × CheckRand → Prop)
    (observed : Stmt → BaseRand → Symbol)
    (candidateValue : Stmt → Candidate → BaseRand → Symbol)
    {listError : ℝ}
    (houtside :
      ∀ φ : Stmt,
        eventProb (fun ω : BaseRand × CheckRand =>
          accepts φ ω ∧
            Codes.ListSoundness.missesAll (observed φ)
              (fun i R => candidateValue φ i R) ω.1) ≤ listError) :
    (symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue).SoundnessAgainst
      (symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (Candidate := Candidate)
        observed candidateValue)
      listError := by
  classical
  refine ⟨?_, ?_⟩
  · -- list-decoding implication: the pure tautology proved above.
    intro φ encoded ω hacc
    exact symbolReaderLDRC_listDecode (Stmt := Stmt) (Symbol := Symbol)
      (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
      accepts observed candidateValue φ encoded ω hacc
  · -- reader-error probability bound: exactly the certificate's outside-list bound.
    intro φ _encoded
    exact houtside φ

set_option linter.unusedSectionVars false in
/--
Completeness of the symbol-reader LDRC against the symbol-reader verifier.

If the base verifier has an always-accepting proof for `φ` (a candidate that
matches the observed value on every base string), then the LDRC has an encoded
proof accepted on every `ω`, provided the decoder accepts whenever such a matching candidate
exists (the hypothesis `hcompleteAccept`).
-/
theorem symbolReaderLDRC_completenessAgainst
    (accepts : Stmt → BaseRand × CheckRand → Prop)
    (observed : Stmt → BaseRand → Symbol)
    (candidateValue : Stmt → Candidate → BaseRand → Symbol)
    (hcompleteAccept :
      ∀ φ : Stmt,
        (∃ i : Candidate, ∀ R : BaseRand, observed φ R = candidateValue φ i R) →
          ∀ ω : BaseRand × CheckRand, accepts φ ω) :
    (symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue).CompletenessOneAgainst
      (symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (Candidate := Candidate)
        observed candidateValue) := by
  intro φ hvalid
  rcases hvalid with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  intro ω
  exact hcompleteAccept φ ⟨i, fun R => hi R⟩ ω

/--
Query-reduction soundness for the symbol-reader LDRC.  Suppose, for every statement, the
decode-miss probability is at most `listError` (`houtside`, the certificate's
`outsideListBound`), the symbol-reader base verifier is `εBase`-sound (`hVsound`), and
`listError + |Candidate| * εBase ≤ εFinal` (`hbudget`).  Then the reduced verifier (the LDRC
applied to the symbol-reader base verifier) is `εFinal`-sound.

The proof combines `symbolReaderLDRC_soundnessAgainst` with the general inequality
`BipartiteLDRC.soundness_of_LDRC` from `PCP.QueryReduction.Basic`.
-/
theorem soundness_of_symbolReaderLDRC
    [Nonempty CheckRand] [Nonempty Candidate]
    (accepts : Stmt → BaseRand × CheckRand → Prop)
    (observed : Stmt → BaseRand → Symbol)
    (candidateValue : Stmt → Candidate → BaseRand → Symbol)
    {listError εBase εFinal : ℝ}
    (houtside :
      ∀ φ : Stmt,
        eventProb (fun ω : BaseRand × CheckRand =>
          accepts φ ω ∧
            Codes.ListSoundness.missesAll (observed φ)
              (fun i R => candidateValue φ i R) ω.1) ≤ listError)
    (hVsound :
      (symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (Candidate := Candidate)
        observed candidateValue).Soundness εBase)
    (hbudget : listError + (Fintype.card Candidate : ℝ) * εBase ≤ εFinal) :
    ((symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue).toPCP
      (symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (Candidate := Candidate)
        observed candidateValue)).Soundness εFinal := by
  have hCsound :
      (symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue).SoundnessAgainst
        (symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
          (BaseRand := BaseRand) (Candidate := Candidate)
          observed candidateValue)
        listError :=
    symbolReaderLDRC_soundnessAgainst (Stmt := Stmt) (Symbol := Symbol)
      (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
      accepts observed candidateValue houtside
  exact
    BipartiteLDRC.soundness_of_LDRC
      (V := symbolReaderVerifier (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (Candidate := Candidate)
        observed candidateValue)
      (C := symbolReaderLDRC (Stmt := Stmt) (Symbol := Symbol)
        (BaseRand := BaseRand) (CheckRand := CheckRand) (Candidate := Candidate)
        accepts observed candidateValue)
      hVsound hCsound hbudget

end ReaderConstruction

end

end QueryReduction
end
end PCP
