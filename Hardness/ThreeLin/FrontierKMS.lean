import Hardness.ThreeLin.KMSWire
import UniqueGames.KMS.SourceGap
import Hardness.ThreeLin.Regular.FrontierReduction
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! Frontier promise reductions to regular 3-Lin in the KMS input encoding. -/

namespace Hardness.ThreeLin

open UniqueGames.DKKMS

open UniqueGames.KMS.Reduction renaming Gap3LinYes → kmsYes, Gap3LinNo → kmsNo in
/-- KMS's regular 3-Lin promise at disjoint completeness and soundness thresholds. -/
def regularKMSGap (ε s : ℝ) (hgap : s < 1 - ε) :
    Cslib.Complexity.PromiseProblem BundledThreeLin where
  yes := {I | kmsYes ε I}
  no := {I | kmsNo s I}
  disjoint := by
    rw [Set.disjoint_left]
    rintro I ⟨_, x, hx⟩ ⟨_, hn⟩
    exact (not_le_of_gt hgap) (hx.trans (hn x))

/-- The wire-level promise induced by a disjoint pair of predicates on encoded instances. -/
def encodedPromise {S : Type*} (E : InstanceEncoding S) (yes no : S → Prop)
    (h : Disjoint {s | yes s} {s | no s}) : Cslib.Complexity.PromiseProblem (List Bool) where
  yes := E.encode '' {s | yes s}
  no := E.encode '' {s | no s}
  disjoint := by
    rw [Set.disjoint_left] at h ⊢
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    exact h hs (E.encode_injective he ▸ ht)

open Turing.MultiTapeTM in
theorem kmsInput_reencode_computableInPolyTime :
    ComputableInPolyTime (id : BundledThreeLin → BundledThreeLin)
      bundledThreeLinEncoding.embedding
      UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding.embedding := by
  have hbits : ComputableInPolyTime bundledThreeLinEncoding.encode
      bundledThreeLinEncoding.embedding encBits :=
    (ComputableInPolyTime.id' (encIn := bundledThreeLinEncoding.embedding)).of_enc_eq
      (by intro I; rfl)
  exact (KMSWire.conv_computableInPolyTime.comp hbits).of_enc_eq
    (fun I => (KMSWire.conv_encode I).symm)

open Turing.MultiTapeTM in
theorem kmsWire_polyTimeReducible {yes no : BundledThreeLin → Prop}
    (h : Disjoint {s | yes s} {s | no s}) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible encBits encBits
      (encodedPromise bundledThreeLinEncoding yes no h)
      (encodedPromise UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding yes no h) := by
  refine ⟨KMSWire.conv, KMSWire.conv_computableInPolyTime, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, (KMSWire.conv_encode s).symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, (KMSWire.conv_encode s).symm⟩

open Turing.MultiTapeTM Cslib.Complexity in
/-- Compose a reduction to the ThreeLin wire promise with the KMS wire conversion. -/
theorem polyTimeReducible_reencode_kmsWire {S : Type*} {enc : S ↪ List Bool}
    {X : PromiseProblem S} {yes no : BundledThreeLin → Prop}
    (hd : Disjoint {s | yes s} {s | no s})
    (h : PromiseProblem.PolyTimeReducible enc encBits X
      (encodedPromise bundledThreeLinEncoding yes no hd)) :
    PromiseProblem.PolyTimeReducible enc encBits X
      (encodedPromise UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding yes no hd) :=
  h.trans (kmsWire_polyTimeReducible hd)

open Turing.MultiTapeTM in
open Cslib.Complexity in
/-- Extend a Frontier 3SAT gap reduction to every Frontier NP language and the KMS input wire. -/
theorem kmsWire_npHard_of_threeSAT {yes no : BundledThreeLin → Prop}
    (hd : Disjoint {I | yes I} {I | no I})
    (h : PromiseProblem.PolyTimeReducible encCNF encBits (PromiseProblem.ofSet ThreeSAT)
      (encodedPromise bundledThreeLinEncoding yes no hd)) :
    PromiseProblem.NPHard encBits
      (encodedPromise UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding yes no hd) := by
  intro S enc L hL
  have h₁ := ThreeSAT_npComplete.2 enc L hL
  exact polyTimeReducible_reencode_kmsWire hd ((PromiseProblem.polyTimeReducible_ofSet_iff.mpr h₁).trans h)

open Turing.MultiTapeTM Cslib.Complexity in
/-- A certified regularizer gives a Frontier reduction from exact parity systems directly to
regular 3-Lin instances in the KMS input encoding. -/
theorem parityToRegularKMSWire_reduces (E : Regular.ExpanderFamily) {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness E < 1 - ε)
    (hwriter : ComputableInPolyTime (Regular.regOut E)
      rawEncoding.embedding bundledThreeLinEncoding.embedding)
    (source : PromiseProblem (Cslib.Logic.PL.CSP Bool ℕ))
    (hyes : ∀ F ∈ source.yes, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - ε ≤ 1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem)
    (hno : ∀ F ∈ source.no, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem ≤ 3 / 4) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat)
      UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding.embedding
      source (regularKMSGap ε (regularizationSoundness E) hgap) := by
  exact (parityToRegularThreeLinGap_reduces E hε hgap hwriter source hyes hno).trans
    ⟨id, kmsInput_reencode_computableInPolyTime, fun I h => ⟨⟨I.regular, h.1⟩, h.2⟩,
      fun I h => ⟨⟨I.regular, h.1⟩, h.2⟩⟩

open Turing.MultiTapeTM Cslib.Complexity in
/-- An NP-hard exact parity promise transfers to the regular 3-Lin promise in the KMS
input encoding whenever the regularizer has a certified polynomial-time writer. -/
theorem regularKMSWire_npHard_of_parity (E : Regular.ExpanderFamily) {ε : ℝ} (hε : 0 < ε)
    (hgap : regularizationSoundness E < 1 - ε)
    (hwriter : ComputableInPolyTime (Regular.regOut E)
      rawEncoding.embedding bundledThreeLinEncoding.embedding)
    (source : PromiseProblem (Cslib.Logic.PL.CSP Bool ℕ))
    (hhard : PromiseProblem.NPHard (encCSP encBool encNat) source)
    (hyes : ∀ F ∈ source.yes, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - ε ≤ 1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem)
    (hno : ∀ F ∈ source.no, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - F.unsatVal Cslib.Logic.PL.CSP.paritySem ≤ 3 / 4) :
    PromiseProblem.NPHard UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding.embedding
      (regularKMSGap ε (regularizationSoundness E) hgap) :=
  hhard.trans (parityToRegularKMSWire_reduces E hε hgap hwriter source hyes hno)

open Turing.MultiTapeTM Cslib.Complexity in
open UniqueGames.KMS.Reduction renaming Gap3LinYes → kmsYes, Gap3LinNo → kmsNo in
/-- Transport the regular 3-Lin source hardness to the KMS wire at every disjoint gap. -/
theorem regularGap3Lin_polyTimeReducible_kmsWire {S : Type*} {enc : S ↪ List Bool}
    {X : PromiseProblem S} {s : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ hd : Disjoint {I | kmsYes ε I} {I | kmsNo s I},
      PromiseProblem.PolyTimeReducible enc encBits X
        (encodedPromise bundledThreeLinEncoding (kmsYes ε) (kmsNo s) hd))
    (ε : ℝ) (hε : 0 < ε) (hgap : s < 1 - ε) :
    ∃ hd : Disjoint {I | kmsYes ε I} {I | kmsNo s I},
      PromiseProblem.PolyTimeReducible enc encBits X
        (encodedPromise UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding
          (kmsYes ε) (kmsNo s) hd) := by
  have hd : Disjoint {I | kmsYes ε I} {I | kmsNo s I} :=
    (regularKMSGap ε s hgap).disjoint
  exact ⟨hd, polyTimeReducible_reencode_kmsWire hd (h ε hε hd)⟩

end Hardness.ThreeLin
