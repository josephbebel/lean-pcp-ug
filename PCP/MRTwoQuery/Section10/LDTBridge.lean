import PCP.MRTwoQuery.LDRC
import PCP.MRTwoQuery.LowDegreeTest.Theorem18
import PCP.MRTwoQuery.LowDegreeTest.Theorem21Extraction
import PCP.Composition.PaperSoundness

/-!
# From the Theorem 18 candidate list to the Section 10 list-decoding clause

This file derives the list-decoding soundness clause of the Section 10 constructions behind
Lemma 8.1 (construction of the Reed-Muller left+point-reader LDRC, RM-LPR) and Lemma 8.2
(construction of the Reed-Muller left-reader LDRC, RM-LR) of Moshkovitz–Raz, *Two-query PCP
with subconstant error*; LDRC stands for locally decode/reject code. Those constructions
reduce a Reed-Muller domain `D ↦ D̃` and certify `(δ_min, l_max)`-list-decoding soundness in
the `FunctionDomain` vocabulary of `LeftPointReaderLDRC` / `LeftTargetReaderLDRC`, with

* `δ_min = rmLeftPointReaderDeltaMin source k` (the Lemma 8.1 / 8.2 threshold
  `max { √(d'(k+1)/(|F|-k)), m(⁸√(1/|F|) + ⁴√(md'/|F|)) }`), and
* `l_max(δ) = twoOverDeltaListMax δ = 2 / δ` (the Plotkin list bound).

The mathematical content of that soundness clause is the manifold-vs-point low-degree-test
(LDT) list-decoding theorem `theorem18_exists_candidates_for_all_oracles` (Theorem 18): for
every word `B` it yields a finite candidate list `Qs` of degree-`≤ d0` Reed-Muller polynomials
of size `≤ 2 / δ` containing every `δ`-heavy candidate, and every admissible Figure-8 oracle
accepts outside that list with probability `≤ mrTheorem21ErrorConstant · δ = O(δ)`.

`LDTListDecodingClause` records, over a `FunctionDomain` `D`, the shape of the
`listDecoding` field of `LeftPointReaderLDRC` and `LeftTargetReaderLDRC`: a list of
`D.Decoded` messages of length `≤ l_max δ` whose "satisfies the edge but no listed message is
read" bad event has probability `≤ soundnessConstant · δ`.

`ldtCandidateList_to_clause_of_two_event_cover` shows that the Theorem 18 candidate list
supplies this clause for the RM-LPR / RM-LR `δ_min` and `l_max`, given the two edge events of
the Section 10 proof: the LDT outside-list event (Proposition 10.0.1 / 10.1.1) and the
restriction-mismatch event (Proposition 10.0.2 / 10.1.2).  As in the paper, Theorem 18
controls the first event, Schwartz-Zippel controls the second, and the read-identity cover
turns the union bound into the `listDecoding` field.  The proof uses the Theorem 18 estimate
`pkg.outside_accept_le` and finite probability bounds; the propositions about the concrete
graph and oracle are hypotheses of the theorem.
-/

namespace PCP.MRTwoQuery
open PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller Codes.ReedMuller PCP.MRLowDegree.ReedMuller Codes.ReedMuller PCP.MRLowDegree.ReedMuller Codes.ReedMuller

noncomputable section

/-! ## Concrete Reed-Muller function domains -/

/--
The one-point field-value domain `⟨{*}, F, univ, univ⟩` used as the B-side
alphabet of Section 10 RM-LR/RM-LPR readers (Definitions 7.1 and 7.2).

The reduced Reed-Muller domain `D̃` is the A-side alphabet `Σ_A`; the B-side
alphabet is just a field value.  Keeping this domain explicit keeps the right alphabet
distinct from `D̃`.
-/
def fieldValueFunctionDomain
    (F : Type) [Fintype F] [DecidableEq F] : FunctionDomain where
  Point := Unit
  Value := F
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := Set.univ
  decoded := Set.univ
  encoded_subset_decoded := Set.Subset.refl _

/-- The B-side decoded label corresponding to a field element in the one-point domain. -/
def fieldValueDecoded
    {F : Type} [Fintype F] [DecidableEq F] (x : F) :
    (fieldValueFunctionDomain F).Decoded :=
  ⟨fun _ : Unit => x, trivial⟩

/-- Extract the field element represented by a B-side decoded label. -/
def fieldValueOfDecoded
    {F : Type} [Fintype F] [DecidableEq F]
    (σ : (fieldValueFunctionDomain F).Decoded) : F :=
  σ.1 ()

@[simp]
theorem fieldValueOfDecoded_fieldValueDecoded
    {F : Type} [Fintype F] [DecidableEq F] (x : F) :
    fieldValueOfDecoded (fieldValueDecoded x) = x :=
  rfl

/-- For the field-value domain (`Point = Unit`), a decoded message is determined by its
single field value at the unique point: equality of decoded messages is equality of values.
This lets the §14 swap's depth-1 tree satisfaction (`swapSatPred`, which compares full
`Target.Decoded` messages) be witnessed by a `Value`-typed `leafEvalOf`. -/
theorem fieldValue_decoded_eq_iff_value {F : Type} [Fintype F] [DecidableEq F]
    (r r' : (fieldValueFunctionDomain F).Decoded) :
    r = r' ↔ r.1 () = r'.1 () := by
  constructor
  · intro h; rw [h]
  · intro h; apply Subtype.ext; funext u; cases u; exact h

/-- The decoded alphabet of the one-point field-value domain has cardinality `|F|`. -/
theorem fieldValueFunctionDomain_decoded_card
    (F : Type) [Fintype F] [DecidableEq F] :
    Fintype.card (fieldValueFunctionDomain F).Decoded = Fintype.card F := by
  classical
  refine Fintype.card_congr ?_
  refine
    { toFun := fun σ => σ.1 ()
      invFun := fun x => fieldValueDecoded x
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    funext u
    cases u
    rfl
  · intro x
    rfl

/--
The concrete Reed-Muller `FunctionDomain`
`⟨F^m, F, RM_{≤ d}, RM_{≤ d'}⟩` used by the Section-10 RM-LPR/RM-LR
construction.

The source side of Lemmas 8.1 and 8.2 must be this domain, not an arbitrary
opaque `FunctionDomain`: Theorem 18 returns actual degree-`≤ d'` polynomials,
and Section 10 turns those polynomials into decoded source messages by taking
their evaluation tables on `F^m`.
-/
def reedMullerFunctionDomain
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m d d' : ℕ) (hdd' : d ≤ d') : FunctionDomain where
  Point := ManifoldAmbient F m
  Value := F
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded :=
    {f | ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d ∧ f = fun x : ManifoldAmbient F m => MvPolynomial.eval x P}
  decoded :=
    {f | ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d' ∧ f = fun x : ManifoldAmbient F m => MvPolynomial.eval x P}
  encoded_subset_decoded := by
    intro f hf
    rcases hf with ⟨P, hP, rfl⟩
    exact ⟨P, hP.trans hdd', rfl⟩

/-- A degree-`≤ d'` polynomial as a decoded Reed-Muller evaluation table. -/
def reedMullerDecodedEval
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d d' : ℕ} (hdd' : d ≤ d')
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d') :
    (reedMullerFunctionDomain F m d d' hdd').Decoded :=
  ⟨fun x : ManifoldAmbient F m => MvPolynomial.eval x P, ⟨P, hP, rfl⟩⟩

/--
The Section-10 message list associated with a finite Theorem-18 candidate set:
each candidate polynomial is sent to its decoded Reed-Muller evaluation table.
-/
def reedMullerCandidateMessages
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d d' : ℕ} (hdd' : d ≤ d')
    (S : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ S → P.totalDegree ≤ d') :
    List (reedMullerFunctionDomain F m d d' hdd').Decoded :=
  S.attach.toList.map fun P => reedMullerDecodedEval hdd' P.1 (hdeg P.1 P.2)

/--
The candidate-to-message map is length preserving, so Theorem 18's Plotkin
bound `|Qs| ≤ 2 / δ` transfers verbatim to the LDRC message-list length.
-/
theorem reedMullerCandidateMessages_length
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d d' : ℕ} (hdd' : d ≤ d')
    (S : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ S → P.totalDegree ≤ d') :
    (reedMullerCandidateMessages hdd' S hdeg).length = S.card := by
  simp [reedMullerCandidateMessages]

/--
The abstract list-decoding clause underlying the `listDecoding` field of
`LeftPointReaderLDRC` and `LeftTargetReaderLDRC`.

For a target prover assignment `CB : edgeRight → Target.Decoded`, a list of
`D.Decoded` messages must exist of length `≤ lMax δ` such that, against *every*
source assignment `CA`, the "edge is satisfied yet none of the listed messages
is read along it" event has probability at most `soundnessConstant · δ`.

The fields here are abstracted away from any particular reader so the clause can
serve both the RM-LPR (`LeftPointReaderLDRC`) and RM-LR (`LeftTargetReaderLDRC`)
shapes: `edgeBad CB messages CA` is the bad-event predicate on edges (`Edge`),
which the concrete readers instantiate by

```
fun e => evalGraph.graph.SatisfiesEdgeUnder CA CB e ∧
           ∀ f, f ∈ messages → ¬ evalGraph.EdgeReadsUnder CA CB e f
```

(for `LeftTargetReaderLDRC`, with `evalGraph.base.graph` for `LeftPointReaderLDRC`).
-/
def LDTListDecodingClause
    (D : FunctionDomain)
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad :
      (TargetDec) → List D.Decoded → (SigmaADec) → Edge → Prop)
    (deltaMin soundnessConstant : ℝ) (lMax : ℝ → ℝ)
    (CB : TargetDec) (δ : ℝ) : Prop :=
  deltaMin ≤ δ → δ < 1 →
    ∃ messages : List D.Decoded,
      (messages.length : ℝ) ≤ lMax δ ∧
        ∀ CA : SigmaADec,
          @Probability.eventProb Edge _ (fun e : Edge => edgeBad CB messages CA e) ≤
            soundnessConstant * δ

/--
The Theorem 18 candidate-list data for a fixed manifold word `B`: a finite degree-`≤ d0`
list `Qs` of Reed-Muller candidates of size `≤ 2 / δ` containing every `δ`-heavy candidate,
together with the `O(δ)` outside-list acceptance estimate against the oracle `A`.

These are the conclusions of `theorem18_exists_candidates_for_all_oracles`, specialized to
one oracle (`ldtCandidateListPackage_of_theorem18`).
-/
structure LDTCandidateListPackage
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ)
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (δ : ℝ) where
  /-- The finite degree-`≤ d0` candidate list. -/
  candidates : Finset (MvPolynomial (Fin m) F)
  /-- Every listed candidate has degree `≤ d0`. -/
  degree_mem :
    ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d0
  /-- Completeness: every `δ`-heavy degree-`≤ d0` polynomial is listed. -/
  complete :
    ∀ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ candidates
  /-- Plotkin list bound `|Qs| ≤ 2 / δ`. -/
  card_le : (candidates.card : ℝ) ≤ 2 / δ
  /-- `O(δ)` outside-list acceptance against the fixed oracle `A`. -/
  outside_accept_le :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A candidates ≤
      mrTheorem21ErrorConstant * δ

/--
The Theorem 18 manifold-vs-point theorem produces an `LDTCandidateListPackage`.

This restates `theorem18_exists_candidates_for_all_oracles` for one fixed admissible
oracle `A`; all four fields transfer directly.
-/
theorem ldtCandidateListPackage_of_theorem18
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    {m d0 : ℕ}
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d0)
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    Nonempty (LDTCandidateListPackage K F m d0 B A δ) := by
  classical
  obtain ⟨Qs, hdeg, hcomplete, hcard, houtside⟩ :=
    theorem18_exists_candidates_for_all_oracles
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hFreg hPatchedStable B hδ_pos hδ_lt_one hδ_bound hfield
  exact
    ⟨{ candidates := Qs
       degree_mem := hdeg
       complete := hcomplete
       card_le := hcard
       outside_accept_le := houtside A }⟩

/--
**Theorem 18 gives the Lemma 8.1 / 8.2 list-decoding clause.**

Given the Theorem 18 manifold-vs-point candidate-list package for a word `B`
together with a translation from the manifold / Reed-Muller setting to the
`FunctionDomain` `D` of the RM-LPR / RM-LR reader, one obtains the `LDTListDecodingClause`
matching the `LeftPointReaderLDRC` / `LeftTargetReaderLDRC` soundness shape with

* `deltaMin = rmLeftPointReaderDeltaMin source k`, and
* `lMax = twoOverDeltaListMax` (i.e. `l_max(δ) = 2 / δ`).

The translation consists of:

1. `toMessages`, turning the polynomial candidate `Finset` into a `List D.Decoded`
   of the same length (so the `2 / δ` bound transfers), and
2. `transfersToManifold`, saying the edge bad event `edgeBad CB messages CA`
   has probability bounded by the manifold outside-list acceptance probability.

The `O(δ)` soundness then comes from the Theorem 18 estimate `pkg.outside_accept_le`:
the proof composes `transfersToManifold` with that estimate.  The translation itself depends
on the concrete reader (see `RMDomainRepresentationBridge`).
-/
theorem ldtCandidateList_to_clause
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    {m d0 : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (pkg : LDTCandidateListPackage K F m d0 B A δ)
    (D : FunctionDomain)
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad :
      TargetDec → List D.Decoded → SigmaADec → Edge → Prop)
    (source : ReedMullerDomainProfile) (k : ℕ)
    (soundnessConstant : ℝ)
    (CB : TargetDec)
    -- The translation data:
    (toMessages : Finset (MvPolynomial (Fin m) F) → List D.Decoded)
    (toMessages_length :
      (toMessages pkg.candidates).length = pkg.candidates.card)
    -- The edge bad event has probability bounded by the manifold outside-list acceptance
    -- probability; the `O(δ)` bound then comes from the Theorem 18 estimate
    -- `pkg.outside_accept_le`.
    (transfersToManifold :
      ∀ CA : SigmaADec,
        @Probability.eventProb Edge _
            (fun e : Edge => edgeBad CB (toMessages pkg.candidates) CA e) ≤
          manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A pkg.candidates)
    (hsound : mrTheorem21ErrorConstant ≤ soundnessConstant) :
    LDTListDecodingClause D Edge SigmaADec TargetDec edgeBad
      (rmLeftPointReaderDeltaMin source k) soundnessConstant
      twoOverDeltaListMax CB δ := by
  intro _hδ_min _hδ_lt
  refine ⟨toMessages pkg.candidates, ?_, ?_⟩
  · -- The `2 / δ` list bound transfers through the length-preserving
    -- representation map and the Plotkin bound `|Qs| ≤ 2 / δ`.
    rw [toMessages_length, twoOverDeltaListMax]
    exact_mod_cast pkg.card_le
  · -- Compose the translation with the Theorem 18
    -- outside-list acceptance estimate, then weaken the constant.
    intro CA
    have hδ_le : (0 : ℝ) ≤ δ := le_of_lt hδ_pos
    calc
      @Probability.eventProb Edge _
            (fun e : Edge => edgeBad CB (toMessages pkg.candidates) CA e)
          ≤ manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A pkg.candidates :=
            transfersToManifold CA
      _ ≤ mrTheorem21ErrorConstant * δ := pkg.outside_accept_le
      _ ≤ soundnessConstant * δ := mul_le_mul_of_nonneg_right hsound hδ_le

/--
Two-event form of the Section 10 list-decoding argument.

This is the step that follows Theorem 18 in the proofs of Lemma 8.1 and Lemma 8.2.  The
concrete reader proof supplies two events on its edge space:

* `outsideEvent`: the edge is satisfied while the B-side point value is outside
  the global candidate list.  Proposition 10.0.1 / 10.1.1 identifies this with
  the Figure-8 outside-list LDT event, so Theorem 18 gives the
  `mrTheorem21ErrorConstant * δ` bound.
* `mismatchEvent`: the B-side point value is in the global list, but the A-side
  manifold assignment is not one of the corresponding restricted candidate
  polynomials.  Proposition 10.0.2 / 10.1.2 bounds this by the
  Schwartz-Zippel term, absorbed here as `mismatchConstant * δ`.

The deterministic read cover is `coverBad`: if an edge is satisfied and reads
none of the listed source messages, then one of those two events occurred.
This lemma performs only the finite union bound and the list-length transfer; the
propositions about the concrete graph and oracle are its hypotheses.
-/
theorem ldtCandidateList_to_clause_of_two_event_cover
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    {m d0 : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (pkg : LDTCandidateListPackage K F m d0 B A δ)
    (D : FunctionDomain)
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad outsideEvent mismatchEvent :
      TargetDec → List D.Decoded → SigmaADec → Edge → Prop)
    (source : ReedMullerDomainProfile) (k : ℕ)
    (soundnessConstant mismatchConstant : ℝ)
    (CB : TargetDec)
    (toMessages : Finset (MvPolynomial (Fin m) F) → List D.Decoded)
    (toMessages_length :
      (toMessages pkg.candidates).length = pkg.candidates.card)
    (outsideTransfer :
      ∀ CA : SigmaADec,
        @Probability.eventProb Edge _
            (fun e : Edge => outsideEvent CB (toMessages pkg.candidates) CA e) ≤
          manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A pkg.candidates)
    (mismatchBound :
      ∀ CA : SigmaADec,
        @Probability.eventProb Edge _
            (fun e : Edge => mismatchEvent CB (toMessages pkg.candidates) CA e) ≤
          mismatchConstant * δ)
    (coverBad :
      ∀ (CA : SigmaADec) (e : Edge),
        edgeBad CB (toMessages pkg.candidates) CA e →
          outsideEvent CB (toMessages pkg.candidates) CA e ∨
            mismatchEvent CB (toMessages pkg.candidates) CA e)
    (hsound : mrTheorem21ErrorConstant + mismatchConstant ≤ soundnessConstant) :
    LDTListDecodingClause D Edge SigmaADec TargetDec edgeBad
      (rmLeftPointReaderDeltaMin source k) soundnessConstant
      twoOverDeltaListMax CB δ := by
  intro _hδ_min _hδ_lt
  refine ⟨toMessages pkg.candidates, ?_, ?_⟩
  · rw [toMessages_length, twoOverDeltaListMax]
    exact_mod_cast pkg.card_le
  · intro CA
    have hδ_nonneg : (0 : ℝ) ≤ δ := le_of_lt hδ_pos
    have hcoverProb :
        @Probability.eventProb Edge _
            (fun e : Edge => edgeBad CB (toMessages pkg.candidates) CA e) ≤
          @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB (toMessages pkg.candidates) CA e ∨
                mismatchEvent CB (toMessages pkg.candidates) CA e) := by
      exact Probability.eventProb_mono (coverBad CA)
    have hor :
        @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB (toMessages pkg.candidates) CA e ∨
                mismatchEvent CB (toMessages pkg.candidates) CA e) ≤
          @Probability.eventProb Edge _
              (fun e : Edge => outsideEvent CB (toMessages pkg.candidates) CA e) +
            @Probability.eventProb Edge _
              (fun e : Edge => mismatchEvent CB (toMessages pkg.candidates) CA e) :=
      Probability.eventProb_or_le
        (fun e : Edge => outsideEvent CB (toMessages pkg.candidates) CA e)
        (fun e : Edge => mismatchEvent CB (toMessages pkg.candidates) CA e)
    have houtside :
        @Probability.eventProb Edge _
            (fun e : Edge => outsideEvent CB (toMessages pkg.candidates) CA e) ≤
          mrTheorem21ErrorConstant * δ :=
      (outsideTransfer CA).trans pkg.outside_accept_le
    have hmismatch :
        @Probability.eventProb Edge _
            (fun e : Edge => mismatchEvent CB (toMessages pkg.candidates) CA e) ≤
          mismatchConstant * δ :=
      mismatchBound CA
    calc
      @Probability.eventProb Edge _
          (fun e : Edge => edgeBad CB (toMessages pkg.candidates) CA e)
          ≤ @Probability.eventProb Edge _
              (fun e : Edge =>
                outsideEvent CB (toMessages pkg.candidates) CA e ∨
                  mismatchEvent CB (toMessages pkg.candidates) CA e) := hcoverProb
      _ ≤ @Probability.eventProb Edge _
              (fun e : Edge => outsideEvent CB (toMessages pkg.candidates) CA e) +
            @Probability.eventProb Edge _
              (fun e : Edge => mismatchEvent CB (toMessages pkg.candidates) CA e) := hor
      _ ≤ mrTheorem21ErrorConstant * δ + mismatchConstant * δ :=
            add_le_add houtside hmismatch
      _ = (mrTheorem21ErrorConstant + mismatchConstant) * δ := by ring
      _ ≤ soundnessConstant * δ := mul_le_mul_of_nonneg_right hsound hδ_nonneg

/--
Strong one-event Reed-Muller specialization of `ldtCandidateList_to_clause`.

This applies to readers whose entire no-read bad event transfers directly to
the Figure-8 outside-list LDT event.  The Section 10 proofs of Lemmas 8.1
and 8.2 do **not** have that one-event shape: they use the two-event version
`ldtCandidateList_to_reedMullerClause_of_two_event_cover` below, combining
Proposition 10.0.1 / 10.1.1 with Proposition 10.0.2 / 10.1.2.
-/
theorem ldtCandidateList_to_reedMullerClause
    {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    {m d d' : ℕ} (hdd' : d ≤ d')
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d')
    {δ : ℝ} (hδ_pos : 0 < δ)
    (pkg : LDTCandidateListPackage K F m d' B A δ)
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad :
      TargetDec →
        List (reedMullerFunctionDomain F m d d' hdd').Decoded →
          SigmaADec → Edge → Prop)
    (source : ReedMullerDomainProfile) (k : ℕ)
    (soundnessConstant : ℝ)
    (CB : TargetDec)
    (transfersToManifold :
      ∀ CA : SigmaADec,
        @Probability.eventProb Edge _
            (fun e : Edge =>
              edgeBad CB
                (reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem) CA e) ≤
          manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
            B A pkg.candidates)
    (hsound : mrTheorem21ErrorConstant ≤ soundnessConstant) :
    LDTListDecodingClause (reedMullerFunctionDomain F m d d' hdd')
      Edge SigmaADec TargetDec edgeBad
      (rmLeftPointReaderDeltaMin source k) soundnessConstant
      twoOverDeltaListMax CB δ := by
  exact
    ldtCandidateList_to_clause
      (K := K) (F := F) (m := m) (d0 := d') B A hδ_pos pkg
      (D := reedMullerFunctionDomain F m d d' hdd')
      (Edge := Edge) (SigmaADec := SigmaADec) (TargetDec := TargetDec)
      (edgeBad := edgeBad) source k soundnessConstant CB
      (toMessages := fun _ =>
        reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem)
      (by
        exact reedMullerCandidateMessages_length hdd' pkg.candidates pkg.degree_mem)
      transfersToManifold hsound

/--
Concrete Reed-Muller specialization of `ldtCandidateList_to_clause_of_two_event_cover`, the
form used for Lemma 8.1 and Lemma 8.2.  The candidate-message list is fixed to the
degree-`≤ d'` Reed-Muller evaluation tables supplied by `reedMullerCandidateMessages`; the
remaining hypotheses are the reader-specific pieces:

* Proposition 10.0.1 / 10.1.1: `outsideTransfer`;
* Proposition 10.0.2 / 10.1.2: `mismatchBound`; and
* the deterministic read-identity cover `coverBad`.
-/
theorem ldtCandidateList_to_reedMullerClause_of_two_event_cover
    {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    {m d d' : ℕ} (hdd' : d ≤ d')
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d')
    {δ : ℝ} (hδ_pos : 0 < δ)
    (pkg : LDTCandidateListPackage K F m d' B A δ)
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad outsideEvent mismatchEvent :
      TargetDec →
        List (reedMullerFunctionDomain F m d d' hdd').Decoded →
          SigmaADec → Edge → Prop)
    (source : ReedMullerDomainProfile) (k : ℕ)
    (soundnessConstant mismatchConstant : ℝ)
    (CB : TargetDec)
    (outsideTransfer :
      ∀ CA : SigmaADec,
        @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB
                (reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem) CA e) ≤
          manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
            B A pkg.candidates)
    (mismatchBound :
      ∀ CA : SigmaADec,
        @Probability.eventProb Edge _
            (fun e : Edge =>
              mismatchEvent CB
                (reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem) CA e) ≤
          mismatchConstant * δ)
    (coverBad :
      ∀ (CA : SigmaADec) (e : Edge),
        edgeBad CB (reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem) CA e →
          outsideEvent CB
              (reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem) CA e ∨
            mismatchEvent CB
              (reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem) CA e)
    (hsound : mrTheorem21ErrorConstant + mismatchConstant ≤ soundnessConstant) :
    LDTListDecodingClause (reedMullerFunctionDomain F m d d' hdd')
      Edge SigmaADec TargetDec edgeBad
      (rmLeftPointReaderDeltaMin source k) soundnessConstant
      twoOverDeltaListMax CB δ := by
  exact
    ldtCandidateList_to_clause_of_two_event_cover
      (K := K) (F := F) (m := m) (d0 := d') B A hδ_pos pkg
      (D := reedMullerFunctionDomain F m d d' hdd')
      (Edge := Edge) (SigmaADec := SigmaADec) (TargetDec := TargetDec)
      (edgeBad := edgeBad) (outsideEvent := outsideEvent)
      (mismatchEvent := mismatchEvent)
      source k soundnessConstant mismatchConstant CB
      (toMessages := fun _ =>
        reedMullerCandidateMessages hdd' pkg.candidates pkg.degree_mem)
      (by
        exact reedMullerCandidateMessages_length hdd' pkg.candidates pkg.degree_mem)
      outsideTransfer mismatchBound coverBad hsound

/-!
## The reader-specific representation data

The abstract theorem `ldtCandidateList_to_clause` has the one-event transfer shape, which
suits readers whose whole no-read bad event transfers to the LDT outside-list event.  The
Section 10 proofs use `ldtCandidateList_to_clause_of_two_event_cover`, and its concrete
Reed-Muller version `ldtCandidateList_to_reedMullerClause_of_two_event_cover`.

For the concrete Reed-Muller domain `reedMullerFunctionDomain`, the candidate-message
embedding is `reedMullerCandidateMessages`, the degree-`≤ d'` polynomial evaluation tables,
with its length lemma.

What is reader-specific is the Section 10 edge/oracle probability comparison and read
identity: the concrete RM-LPR / RM-LR graph must provide the outside-list event bound, the
restriction-mismatch bound, and the cover of the no-read event by those two events.  These are
Proposition 10.0.1/10.0.2 for RM-LPR and Proposition 10.1.1/10.1.2 plus balancing curves for
RM-LR.

For the one-event clause, `RMDomainRepresentationBridge` bundles the data of:

* a `FunctionDomain` `D` whose points are `Fin m → F` and whose values are `F`
  (a concrete Reed-Muller domain `⟨F^m, F, D_enc, D_dec⟩`, Definition 6.2), with
  `D.decoded` containing exactly the degree-`≤ d0` polynomial evaluation tables;
* a length-preserving embedding of degree-`≤ d0` `MvPolynomial (Fin m) F`
  candidate sets into `List D.Decoded` (each candidate `P` ↦ its evaluation table
  `fun x => MvPolynomial.eval x P`, which lies in `D.decoded`); and
* the soundness transfer identifying the bipartite-edge bad event of
  the reader with the manifold outside-list acceptance event of the oracle.
-/

/--
The representation data linking the manifold-vs-point low-degree-test theorem to an
RM-LPR / RM-LR `FunctionDomain` reader: the length-preserving message map and the soundness
transfer taken by `ldtCandidateList_to_clause`.  It is supplied by a concrete Reed-Muller
`FunctionDomain` together with the edge/oracle correspondence of the construction.
-/
structure RMDomainRepresentationBridge
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ)
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (δ : ℝ)
    (pkg : LDTCandidateListPackage K F m d0 B A δ)
    (D : FunctionDomain)
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad : TargetDec → List D.Decoded → SigmaADec → Edge → Prop)
    (CB : TargetDec) where
  /-- The length-preserving candidate-to-message embedding. -/
  toMessages : Finset (MvPolynomial (Fin m) F) → List D.Decoded
  /-- The embedding preserves the list length, so `|Qs| ≤ 2 / δ` transfers. -/
  toMessages_length :
    (toMessages pkg.candidates).length = pkg.candidates.card
  /-- The edge bad event is bounded by the manifold outside-list acceptance probability.
  The `O(δ)` bound is then `pkg.outside_accept_le`, so this field carries no probability
  estimate itself. -/
  transfersToManifold :
    ∀ CA : SigmaADec,
      @Probability.eventProb Edge _
          (fun e : Edge => edgeBad CB (toMessages pkg.candidates) CA e) ≤
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A pkg.candidates

/-!
An `RMDomainRepresentationBridge` does not exist for arbitrary `(D, Edge, edgeBad, CB)`: for
`edgeBad ≡ fun _ _ _ _ => True` the transfer would force
`1 ≤ mrTheorem21ErrorConstant · δ`.  It is data of a specific RM-LPR / RM-LR construction
(Section 10), whose edge structure and oracle correspondence make the transfer hold, and
`ldtCandidateList_to_clause` takes its components as hypotheses for that reason.
-/

end

end
end PCP.MRTwoQuery
