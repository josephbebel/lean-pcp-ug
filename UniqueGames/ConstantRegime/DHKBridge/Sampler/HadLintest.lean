import UniqueGames.ConstantRegime.DHKBridge.Sampler.Concrete
import PCP.DHK.HadLintest.Statement
import PCP.DHK.ExternalIngredients

/-!
# Supported-sampler `lem:Had-lintest` certificate via the MR-extraction interface

This module assembles the adapted `lem:Had-lintest` outside-list certificate for the **concrete
supported-subspace DHK sampler** built in `ConcreteSupportedSampler.lean`.

The deep Moshkovitz--Raz subspace-vs-point list-extraction theorem is **not** proved here.  It is
captured as the abstract interface `SupportedMRExtraction` (`forced_core_mr_sampler_theorem_proof.md`
§3 Theorem 3.1 / `adapted_had_lintest_supported_sampler_proof.md` §3).  This interface is exactly the
conclusion that a later PlowDim discharge module will provide; here we only *define* it and *consume*
it:

* `supported_outsideList_le_two_delta` (note 2 Thm 2.1 / note 4 §4 Corollary): the consistency event
  has outside-heavy-list probability `≤ 2δ`;
* `supportedFullAccept_outsideList_le_two_delta`: the same bound transfers to full acceptance, since
  `FullAccept ⇒ Cons` (`eventProb_mono`);
* `supportedListDecoderCertificate`: the `ListDecoderCertificate` for the supported sampler with
  `listError := 2δ`, `listSizeBudget := 2/δ⁶`, assembled from the interface plus a Plotkin card
  bound.

The reconciliation of `Codes.ListSoundness.missesAll` with `HadLintest.outsideLinearList` is exactly the one
used in `PCP.DHK.HadLintest.HadLintestCertificate.toParametricListCertificate`: for the subtype candidate
set `{g // g ∈ heavyLinearCandidates B (δ³)}`, missing all candidate values at `x₁` is the same as the
point value `B x₁` lying outside `{g x₁ : g ∈ heavyList}`.

No `axiom`, no `sorry`.  The deep MR ingredient is the `SupportedMRExtraction` hypothesis, not a sorry.
-/

namespace UniqueGames.ConstantRegime
open UniqueGames.ConstantRegime.ConcreteSupportedSampler Probability
namespace ConcreteSupportedSampler

open scoped Classical BigOperators
open PCP.DHK
open PCP.DHK.HadLintest (heavyLinearCandidates linearAgreementProb outsideLinearList
  mem_heavyLinearCandidates)

noncomputable section

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}

variable (coord : (Codes.Hadamard.QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
variable (V : ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → HadLintest.HadAmbient F m)

/-! ## The supported consistency event -/

/-- The supported consistency event `Cons R := A_{S_R}(x₁) = B(x₁)`.  This is the consistency
projection of the supported full-acceptance predicate; `FullAccept ⇒ Cons` (`fullAccept_imp_cons`).
The first prover `A` sees only the subspace `localSubspace R`, never the hidden point `x₁` — this is
the essential interface condition (note §5). -/
def supportedCons (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) (R : SupportedQFSample ι F Constraint m) : Prop :=
  A (localSubspace coord V inst outPoint R)
      ⟨R.x1, x1_mem_localSubspace coord V inst outPoint R⟩ = B R.x1

omit [DecidableEq ι] [DecidableEq F] [Fintype Out] in
/-- Full acceptance implies the consistency event (note §6/§I.1: the first conjunct of
`supportedFullAccept` is exactly `Cons`). -/
theorem fullAccept_imp_cons (A : SupportedSubspaceOracle F m)
    (B : HadLintest.HadAmbient F m → F) (R : SupportedQFSample ι F Constraint m) :
    supportedFullAccept coord V inst outPoint A B R → supportedCons coord V inst outPoint A B R :=
  fun h => h.1

/-! ## The abstract supported-MR-extraction interface (note 4 Thm 3.1) -/

/--
**Abstract supported forced-span MR extraction interface** (`forced_core_mr_sampler_theorem_proof.md`
§3 Theorem 3.1 / `adapted_had_lintest_supported_sampler_proof.md` §3, §I.4).

This is the conclusion the PlowDim/MR discharge supplies for the *supported* sampler: for the
consistency event `Cons` (which sees the first prover only through the queried subspace) and **any**
finite candidate set `C ⊆ (H →ₗ F)`, if the accepting-outside-`C` mass exceeds `2δ`, then the point
prover `B` has a fresh heavy global linear candidate `g ∉ C` with agreement `≥ δ³`.

Parameters `δ`, `A`, `B`, and the sampler data (`coord, V, inst, outPoint`) are fixed; the quantifier
ranges over the candidate set `C`.  This is exactly the hypothesis the later discharge module will
prove from the MR/Raz-Safra low-degree test specialized to `S_R = T_R + span{x₁,x₂,x₃}`. -/
structure SupportedMRExtraction
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) (δ : ℝ) : Prop where
  extracts : ∀ C : Finset (HadLintest.HadAmbient F m →ₗ[F] F),
    2 * δ < eventProb (fun R : SupportedQFSample ι F Constraint m =>
      supportedCons coord V inst outPoint A B R ∧
        outsideLinearList (fun R => R.x1) B C R) →
    ∃ g : HadLintest.HadAmbient F m →ₗ[F] F,
      g ∉ C ∧ (δ : ℝ) ^ 3 ≤ linearAgreementProb B g

/-! ## The `2δ` outside-list bound for the consistency event (note 2 Thm 2.1) -/

variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]

omit [DecidableEq F] [Fintype Out] in
/--
**Supported Had-lintest outside-list bound for the consistency event**
(`adapted_had_lintest_supported_sampler_proof.md` Theorem 2.1, note 4 §4 Corollary).

Given the supported-MR-extraction interface, the consistency event accepts outside the heavy list
`L_{δ³}(B) = heavyLinearCandidates B (δ³)` with probability at most `2δ`.

Proof by contradiction: if the mass exceeded `2δ`, the interface applied to `C := heavyList` yields
`g ∉ heavyList` with agreement `≥ δ³`; but `mem_heavyLinearCandidates` says agreement `≥ δ³ ⟹ g ∈
heavyList`, a contradiction. -/
theorem supported_outsideList_le_two_delta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (E : SupportedMRExtraction coord V inst outPoint A B δ) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
      supportedCons coord V inst outPoint A B R ∧
        outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R)
      ≤ 2 * δ := by
  classical
  by_contra hle
  have hgt :
      2 * δ < eventProb (fun R : SupportedQFSample ι F Constraint m =>
        supportedCons coord V inst outPoint A B R ∧
          outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R) :=
    not_le.mp hle
  obtain ⟨g, hgnot, hgheavy⟩ := E.extracts (heavyLinearCandidates B ((δ : ℝ) ^ 3)) hgt
  exact hgnot ((mem_heavyLinearCandidates B ((δ : ℝ) ^ 3) g).2 hgheavy)

omit [DecidableEq F] [Fintype Out] in
/--
**Supported Had-lintest outside-list bound for full acceptance**
(note 4 §5, note §I.4: `FullAccept ⇒ Cons`, then `eventProb_mono`).

Since full acceptance implies the consistency event, the same `2δ` outside-heavy-list bound holds with
`accepts := supportedFullAccept`. -/
theorem supportedFullAccept_outsideList_le_two_delta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (E : SupportedMRExtraction coord V inst outPoint A B δ) :
    eventProb (fun R : SupportedQFSample ι F Constraint m =>
      supportedFullAccept coord V inst outPoint A B R ∧
        outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B ((δ : ℝ) ^ 3)) R)
      ≤ 2 * δ := by
  refine le_trans (eventProb_mono ?_)
    (supported_outsideList_le_two_delta coord V inst outPoint A B E)
  intro R hR
  exact ⟨fullAccept_imp_cons coord V inst outPoint A B R hR.1, hR.2⟩

/-! ## The `missesAll ↔ outsideLinearList` bridge -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] [Fintype Constraint] in
/--
**Bridge `missesAll ⇒ outsideLinearList`** (note §8, `toParametricListCertificate` reconciliation).

For the subtype candidate set `{g // g ∈ heavyList}` with observed value `B x₁` and candidate value
`g ↦ g x₁`, missing all candidate values at the hidden point is exactly the outside-list event of the
underlying `Finset` of linear maps: `B x₁ ∉ {g x₁ : g ∈ heavyList}`. -/
theorem missesAll_imp_outsideLinearList
    (B : HadLintest.HadAmbient F m → F) (τ : ℝ)
    (R : SupportedQFSample ι F Constraint m)
    (h : Codes.ListSoundness.missesAll (fun R => supportedObserved B R)
          (fun g : {g : HadLintest.HadAmbient F m →ₗ[F] F // g ∈ heavyLinearCandidates B τ} =>
            fun R => supportedCandidateValue g.1 R) R) :
    outsideLinearList (fun R => R.x1) B (heavyLinearCandidates B τ) R := by
  intro g hg
  have := h ⟨g, hg⟩
  simpa [supportedObserved, supportedCandidateValue] using this

/-! ## The supported list-decoder certificate (note §8, §I.4–I.5) -/

/--
**Concrete supported-sampler `ListDecoderCertificate`** (note §8 implementation target,
`completed_dhk_supported_sampler_semantics_additive_route.md` §I.4–I.5).

Given the supported-MR-extraction interface and a Plotkin-style card bound on the heavy list (passed
as `hcard`, supplied downstream by `SupportedSamplerComponents.supportedHeavyList_card_le` / the repo
Plotkin lemma with `τ = δ³ ⟹ 2/δ⁶`), this packages the `lem:Had-lintest` output the supported
bad-event theorem consumes:

* `accepts := supportedFullAccept`,
* `observed := supportedObserved B` (`= B x₁`),
* `candidateValue g := supportedCandidateValue g.1` (`= g x₁`),
* `listError := 2δ`,
* `listSizeBudget := 2/δ⁶`,
* `outsideListBound` from `supportedFullAccept_outsideList_le_two_delta` via the `missesAll` bridge,
* `card_bound := hcard`. -/
def supportedListDecoderCertificate
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (E : SupportedMRExtraction coord V inst outPoint A B δ)
    (hcard : ((heavyLinearCandidates B ((δ : ℝ) ^ 3)).card : ℝ) ≤ 2 / (δ : ℝ) ^ 6) :
    @Codes.ExternalIngredients.ListDecoderCertificate
      (SupportedQFSample ι F Constraint m)
      {g : HadLintest.HadAmbient F m →ₗ[F] F // g ∈ heavyLinearCandidates B ((δ : ℝ) ^ 3)}
      F _ (Finset.Subtype.fintype _) where
  accepts := supportedFullAccept coord V inst outPoint A B
  observed := supportedObserved B
  candidateValue := fun g => supportedCandidateValue g.1
  listError := 2 * δ
  listSizeBudget := 2 / (δ : ℝ) ^ 6
  outsideListBound := by
    refine le_trans (eventProb_mono ?_)
      (supportedFullAccept_outsideList_le_two_delta coord V inst outPoint A B E)
    intro R hR
    exact ⟨hR.1,
      missesAll_imp_outsideLinearList B ((δ : ℝ) ^ 3) R hR.2⟩
  card_bound := by
    refine le_trans (le_of_eq ?_) hcard
    rw [Fintype.card_eq_nat_card, Nat.card_eq_finsetCard]

end

end ConcreteSupportedSampler
end UniqueGames.ConstantRegime
