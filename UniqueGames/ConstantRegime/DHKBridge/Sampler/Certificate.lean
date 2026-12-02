import UniqueGames.ConstantRegime.DHKBridge.Sampler.BadEvent2div6
import UniqueGames.ConstantRegime.DHKBridge.Sampler.HadLintest
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Components

/-!
# Half-A final assembly: the concrete supported-sampler additive explained certificate (note §I.11)

This module performs the **Half-A final assembly** of
`completed_dhk_supported_sampler_semantics_additive_route.md` §I.10–I.11: it feeds the re-tuned
`2/δ⁶` bad-event theorem
`UniqueGames.ConstantRegime.SupportedBadEvent.accept_le_explained_add_three_delta_2div6`
with the concrete supported-subspace sampler's four per-candidate component bounds
(`SupportedSamplerComponents`) and the MR-interface `ListDecoderCertificate`
(`SupportedHadLintest.supportedListDecoderCertificate`), producing the boxed §I.11 conclusion

  `eventProb FullAccept ≤ eventProb Explained + 3δ`.

The deep MR/DHK subspace-vs-point Hadamard list-extraction theorem enters **only** through the
abstract interface argument `E : SupportedMRExtraction …` (this is the intended DHK starting
package, note §I.4).  The auxiliary `hwit` hypothesis — that every heavy candidate's linear block is
realized by some proof vector — is a clean explicit hypothesis (it holds e.g. when
`V.proofVector = id`, as in the outer-instance instantiation, note §I.7).

No `axiom`, no `sorry`.

## Assembly contract (note §I.11)

* `Candidate := {g // g ∈ heavyLinearCandidates B (δ³)}` — the heavy global linear list as a
  `Fintype` subtype of a `Finset`.
* `Good : Finset Candidate := univ.filter (fun g => supportedGoodCandidates coord V inst g.1)`.
* `LocalBad g R := supportedLocalBad coord V inst outPoint A g.1 R`.
* The Plotkin card bound `heavyList.card ≤ 2/δ⁶` comes from
  `SupportedSamplerComponents.supportedHeavyList_card_le` at `τ = δ³`, whose field hypothesis
  `1/q ≤ (δ³)²/2 = δ⁶/2` follows from the main budget `1/q ≤ δ¹³/16` via the small inequality
  `δ¹³/16 ≤ δ⁶/2` (proved as `field_budget_imp_plotkin` for `0 < δ ≤ 1`).
-/

namespace UniqueGames.ConstantRegime
open Probability
namespace ConcreteSupportedSampler

open scoped Classical BigOperators
open PCP.DHK
open PCP.DHK.HadLintest (heavyLinearCandidates)

noncomputable section

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}
variable [Nonempty (HadLintest.HadAmbient F m)]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]

variable (coord : (Codes.Hadamard.QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
variable (V : ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → HadLintest.HadAmbient F m)

/-! ## Field-budget implication: the main `1/q ≤ δ¹³/16` budget implies the Plotkin budget -/

/-- For `0 < δ ≤ 1`, `δ¹³/16 ≤ δ⁶/2`.  This is the small inequality (note §I.11) showing the main
field budget `1/q ≤ δ¹³/16` implies the Plotkin budget `1/q ≤ δ⁶/2` that
`supportedHeavyList_card_le` consumes at `τ = δ³`. -/
theorem delta13_le_delta6_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ^ 13 / 16 ≤ δ ^ 6 / 2 := by
  have hδ7le1 : δ ^ 7 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hδ6pos : 0 < δ ^ 6 := by positivity
  have hsplit : δ ^ 13 = δ ^ 6 * δ ^ 7 := by ring
  rw [hsplit, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [hδ7le1, hδ6pos]

omit [Field F] [DecidableEq F] in
/-- The main field budget `1/q ≤ δ¹³/16` implies the Plotkin field budget `1/q ≤ (δ³)²/2`. -/
theorem field_budget_imp_plotkin {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ δ ^ 13 / 16) :
    1 / (Fintype.card F : ℝ) ≤ (δ ^ 3) ^ (2 : ℕ) / 2 := by
  have hpow : (δ ^ 3) ^ (2 : ℕ) = δ ^ 6 := by ring
  rw [hpow]
  exact le_trans hfield (delta13_le_delta6_half hδ0 hδ1)

/-! ## The Plotkin card bound for the heavy list -/

/-- The concrete supported-sampler heavy-list card bound `heavyList.card ≤ 2/δ⁶`, derived from the
repo Plotkin lemma `supportedHeavyList_card_le` at `τ = δ³` and the main field budget. -/
theorem supportedHeavyList_card_le_two_div_delta6
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ δ ^ 13 / 16) :
    ((heavyLinearCandidates B (δ ^ 3)).card : ℝ) ≤ 2 / δ ^ 6 := by
  have hτ : (0 : ℝ) < δ ^ 3 := by positivity
  have hcard := supportedHeavyList_card_le (F := F) (m := m) B hτ
    (field_budget_imp_plotkin (F := F) hδ0 hδ1 hfield)
  have hpow : (δ ^ 3) ^ (2 : ℕ) = δ ^ 6 := by ring
  rw [hpow] at hcard
  exact hcard

/-! ## The assembled `Candidate`/`Good`/`LocalBad` data -/

/-- The candidate type for the supported sampler: the heavy global linear list as a subtype. -/
abbrev SupportedCandidate (B : HadLintest.HadAmbient F m → F) (δ : ℝ) :=
  {g : HadLintest.HadAmbient F m →ₗ[F] F // g ∈ heavyLinearCandidates B (δ ^ 3)}

/-- The good sublist `Good ⊆ Candidate`: candidates whose underlying functional is a
`supportedGoodCandidates`. -/
def supportedGoodFinset (B : HadLintest.HadAmbient F m → F) (δ : ℝ) :
    Finset (SupportedCandidate (F := F) (m := m) B δ) :=
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  Finset.univ.filter
    (fun g : SupportedCandidate (F := F) (m := m) B δ =>
      supportedGoodCandidates (ι := ι) (Constraint := Constraint) coord V inst g.1)

/-! ## The four card bounds (`hBadCard`, `hGoodCard`, `hPairCard`) -/

/-- The complement-of-`Good` subtype card is bounded by the heavy-list card. -/
theorem badCard_le_two_div_delta6
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ δ ^ 13 / 16) :
    letI := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
    (Fintype.card
        {i : SupportedCandidate (F := F) (m := m) B δ //
          i ∉ supportedGoodFinset coord V inst B δ} : ℝ) ≤ 2 / δ ^ 6 := by
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  have hsub : (Fintype.card
        {i : SupportedCandidate (F := F) (m := m) B δ //
          i ∉ supportedGoodFinset coord V inst B δ} : ℝ)
      ≤ (Fintype.card (SupportedCandidate (F := F) (m := m) B δ) : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le _
  have hcoe : (Fintype.card (SupportedCandidate (F := F) (m := m) B δ) : ℝ)
      = ((heavyLinearCandidates B (δ ^ 3)).card : ℝ) := by
    rw [Fintype.card_coe]
  rw [hcoe] at hsub
  exact le_trans hsub
    (supportedHeavyList_card_le_two_div_delta6 (F := F) B hδ0 hδ1 hfield)

/-- The `Good` finset card is bounded by the heavy-list card. -/
theorem goodCard_le_two_div_delta6
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ δ ^ 13 / 16) :
    letI := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
    ((supportedGoodFinset coord V inst B δ).card : ℝ) ≤ 2 / δ ^ 6 := by
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  have hle : (supportedGoodFinset coord V inst B δ).card
      ≤ Fintype.card (SupportedCandidate (F := F) (m := m) B δ) :=
    Finset.card_le_univ _
  have hcoe : Fintype.card (SupportedCandidate (F := F) (m := m) B δ)
      = (heavyLinearCandidates B (δ ^ 3)).card := Fintype.card_coe _
  have hle' : ((supportedGoodFinset coord V inst B δ).card : ℝ)
      ≤ ((heavyLinearCandidates B (δ ^ 3)).card : ℝ) := by
    rw [← hcoe]; exact_mod_cast hle
  exact le_trans hle'
    (supportedHeavyList_card_le_two_div_delta6 (F := F) B hδ0 hδ1 hfield)

/-- The off-diagonal card of `Good` is bounded by `(2/δ⁶)²`. -/
theorem pairCard_le_two_div_delta6_sq
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ δ ^ 13 / 16) :
    letI := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
    ((supportedGoodFinset coord V inst B δ).offDiag.card : ℝ) ≤ (2 / δ ^ 6) ^ 2 := by
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  have hgood := goodCard_le_two_div_delta6 coord V inst B hδ0 hδ1 hfield
  have hoff : ((supportedGoodFinset coord V inst B δ).offDiag.card : ℝ)
      ≤ ((supportedGoodFinset coord V inst B δ).card : ℝ) ^ 2 := by
    rw [Finset.offDiag_card]
    have : ((supportedGoodFinset coord V inst B δ).card
            * (supportedGoodFinset coord V inst B δ).card
          - (supportedGoodFinset coord V inst B δ).card : ℕ)
        ≤ (supportedGoodFinset coord V inst B δ).card
            * (supportedGoodFinset coord V inst B δ).card :=
      Nat.sub_le _ _
    calc ((((supportedGoodFinset coord V inst B δ).card
              * (supportedGoodFinset coord V inst B δ).card
            - (supportedGoodFinset coord V inst B δ).card : ℕ) : ℝ))
        ≤ (((supportedGoodFinset coord V inst B δ).card
              * (supportedGoodFinset coord V inst B δ).card : ℕ) : ℝ) := by exact_mod_cast this
      _ = ((supportedGoodFinset coord V inst B δ).card : ℝ) ^ 2 := by push_cast; ring
  have hnonneg : (0 : ℝ) ≤ (supportedGoodFinset coord V inst B δ).card := by positivity
  have hb : (0 : ℝ) ≤ 2 / δ ^ 6 := by positivity
  have hsq : ((supportedGoodFinset coord V inst B δ).card : ℝ) ^ 2 ≤ (2 / δ ^ 6) ^ 2 := by
    exact pow_le_pow_left₀ hnonneg hgood 2
  exact le_trans hoff hsq

/-! ## Final theorem (note §I.11) -/

omit [Fintype Out] in
/--
**Half-A final assembly (note §I.11): the concrete supported-sampler additive explained
certificate.**

For the concrete supported-subspace DHK sampler, under `0 < δ ≤ 1` and the re-tuned field budget
`1/|F| ≤ δ¹³/16`, full acceptance is explained up to additive loss `3δ`:

  `eventProb FullAccept ≤ eventProb Explained + 3δ`.

The deep MR/DHK subspace-vs-point list-extraction is the abstract interface `E`.  The `hwit`
hypothesis (every heavy candidate's linear block is realized by a proof vector) is the clean
interface needed by the §I.7 bad-candidate QH branch. -/
theorem supportedAccept_le_explained_add_three_delta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (E : ConcreteSupportedSampler.SupportedMRExtraction
      coord V inst outPoint A B δ)
    (hwit : ∀ g : SupportedCandidate (F := F) (m := m) B δ,
      ∃ π : Proof, V.proofVector π = (fun k => gvec coord g.1 (Sum.inl k)))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : 1 / (Fintype.card F : ℝ) ≤ δ ^ 13 / 16) :
    letI := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
    eventProb (supportedFullAccept coord V inst outPoint A B) ≤
      eventProb (rawExplained (supportedObserved B)
          (fun g : SupportedCandidate (F := F) (m := m) B δ =>
            supportedCandidateValue g.1)
          (supportedGoodFinset coord V inst B δ)
          (fun g => supportedLocalBad coord V inst outPoint A g.1)) + 3 * δ := by
  classical
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  -- The Plotkin card bound feeding the list-decoder certificate.
  have hcard := supportedHeavyList_card_le_two_div_delta6 (F := F) B hδ0 hδ1 hfield
  -- The MR-interface list-decoder certificate.
  set C := supportedListDecoderCertificate coord V inst outPoint A B E hcard with hC
  -- Component hyps: `hBad`, `hAgree`, `hLocal`.
  have hBad : ∀ i : SupportedCandidate (F := F) (m := m) B δ,
      i ∉ supportedGoodFinset coord V inst B δ →
      eventProb (fun R => C.accepts R ∧ C.observed R = C.candidateValue i R)
        ≤ 3 / (Fintype.card F : ℝ) := by
    intro i hi
    have hng : ¬ supportedGoodCandidates (ι := ι) (Constraint := Constraint) coord V inst i.1 := by
      intro hgood
      apply hi
      simp only [supportedGoodFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hgood
    exact supportedBadCandidate_prob_le_three_div_card coord V inst outPoint A B i.1 hng (hwit i)
  have hAgree : ∀ i j : SupportedCandidate (F := F) (m := m) B δ,
      i ∈ supportedGoodFinset coord V inst B δ → j ∈ supportedGoodFinset coord V inst B δ →
      i ≠ j →
      eventProb (fun R => C.candidateValue i R = C.candidateValue j R)
        ≤ 2 / (Fintype.card F : ℝ) := by
    intro i j _ _ hij
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact supportedGoodCollision_prob_le_two_div_card (Constraint := Constraint) i.1 j.1 hne
  have hLocal : ∀ i : SupportedCandidate (F := F) (m := m) B δ,
      i ∈ supportedGoodFinset coord V inst B δ →
      eventProb (fun R => supportedLocalBad coord V inst outPoint A i.1 R)
        ≤ 1 / (Fintype.card F : ℝ) := by
    intro i _
    exact supportedLocalBad_prob_le_inv_card coord V inst outPoint A i.1
  -- The three card bounds.
  have hBadCard := badCard_le_two_div_delta6 coord V inst B hδ0 hδ1 hfield
  have hGoodCard := goodCard_le_two_div_delta6 coord V inst B hδ0 hδ1 hfield
  have hPairCard := pairCard_le_two_div_delta6_sq coord V inst B hδ0 hδ1 hfield
  -- Feed the re-tuned bad-event theorem.
  have hmain := SupportedBadEvent.accept_le_explained_add_three_delta_2div6
    C (supportedGoodFinset coord V inst B δ)
    (fun g => supportedLocalBad coord V inst outPoint A g.1)
    hδ0 hδ1 hq0 hfield (le_of_eq rfl)
    hBad hAgree hLocal hBadCard hGoodCard hPairCard
  exact hmain

end

end ConcreteSupportedSampler
end UniqueGames.ConstantRegime
