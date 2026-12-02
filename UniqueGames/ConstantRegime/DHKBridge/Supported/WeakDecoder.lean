import UniqueGames.ConstantRegime.DHKBridge.Supported.RouteUnconditional
import UniqueGames.ConstantRegime.DHKBridge.WeakSelection

/-!
# Large-field weak supported decoder (note `q2b.md` §3–§6)

The **weak** analogue of `supportedAccept_le_explained_add_four_delta`: route the unconditional
two-plane `3δ` certificate (`supportedFullAcceptCertificate_threeDelta`) through the weak-selection
bound `ListDecoderCertificate.accept_le_weakRawExplained_add_bad` (module `WeakSelection`) instead of
the strong `SupportedBadEvent.accept_le_explained_add_four_delta_2div6`.

Because the weak route charges only the **bad-candidate** error `(2/δ⁶)·(3/q)` — and *not* the
good-good collision `(2/δ⁶)²·(2/q)` or the local-bad `(2/δ⁶)·(1/q)` terms — the field budget relaxes
from `δ¹³` to `δ⁸`:

  `1/|F| ≤ δ⁸/16  ⟹  eventProb supportedFullAccept ≤ eventProb weakRawExplained + 4δ`.

The endpoint `weakRawExplained …` is *weaker* than `rawExplained …` but is exactly what the additive
common-index route consumes (it needs only `i ∈ Good` + validity, never uniqueness/local-bad).

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedRouteUnconditional

open scoped Classical BigOperators
open PCP.DHK
open PCP.DHK.HadLintest (heavyLinearCandidates)
open UniqueGames.ConstantRegime.ExternalIngredients (weakRawExplained)
open UniqueGames.ConstantRegime.ConcreteSupportedSampler Codes Probability

noncomputable section

/-! ## Arithmetic: the single bad-candidate tail `(2/δ⁶)·(3/q) ≤ δ` under `1/q ≤ δ⁸/16` -/

/-- The weak route's only finite-list error term: `cardBad · (3/q) ≤ δ` whenever `cardBad ≤ 2/δ⁶` and
`1/q ≤ δ⁸/16` (for `0 < δ ≤ 1`).  Chain: `cardBad·(3/q) ≤ (2/δ⁶)·(3δ⁸/16) = 3δ²/8 ≤ δ`. -/
theorem weakBad_tail_le_delta {δ cardBad cardF : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcardBad0 : 0 ≤ cardBad) (hcardBad : cardBad ≤ 2 / δ ^ 6)
    (hfield : 1 / cardF ≤ δ ^ 8 / 16) :
    cardBad * (3 / cardF) ≤ δ := by
  have hδ6 : (0 : ℝ) < δ ^ 6 := by positivity
  have h3 : 3 / cardF ≤ 3 * (δ ^ 8 / 16) := by
    have hrw : (3 : ℝ) / cardF = 3 * (1 / cardF) := by ring
    rw [hrw]; nlinarith [hfield]
  have h4 : cardBad * (3 / cardF) ≤ cardBad * (3 * (δ ^ 8 / 16)) :=
    mul_le_mul_of_nonneg_left h3 hcardBad0
  have h5 : cardBad * (3 * (δ ^ 8 / 16)) ≤ (2 / δ ^ 6) * (3 * (δ ^ 8 / 16)) :=
    mul_le_mul_of_nonneg_right hcardBad (by positivity)
  have h6 : (2 / δ ^ 6) * (3 * (δ ^ 8 / 16)) = 3 * δ ^ 2 / 8 := by
    field_simp
    ring
  have h7 : 3 * δ ^ 2 / 8 ≤ δ := by
    nlinarith [mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 8 - 3 * δ)]
  linarith [h4, h5, h6 ▸ h5]

/-! ## The weak large-field decoder -/

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}
variable [Nonempty (HadLintest.HadAmbient F m)]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]

variable (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
variable (V : ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → HadLintest.HadAmbient F m)

/-! ## `δ⁸`-budget card bounds (the weak route needs only the Plotkin condition `δ⁶/2`) -/

/-- Heavy-list card bound under the **weaker** `δ⁸` field budget.  The Plotkin condition
`1/|F| ≤ (δ³)²/2 = δ⁶/2` follows from `1/|F| ≤ δ⁸/16` because `δ⁸ ≤ δ⁶` for `δ ≤ 1`. -/
theorem supportedHeavyList_card_le_two_div_delta6_of_field8
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield8 : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    ((heavyLinearCandidates B (δ ^ 3)).card : ℝ) ≤ 2 / δ ^ 6 := by
  have hτ : (0 : ℝ) < δ ^ 3 := by positivity
  have hplotkin : 1 / (Fintype.card F : ℝ) ≤ (δ ^ 3) ^ (2 : ℕ) / 2 := by
    have hpow : (δ ^ 3) ^ (2 : ℕ) = δ ^ 6 := by ring
    rw [hpow]
    have h86 : δ ^ 8 ≤ δ ^ 6 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
    linarith [hfield8, h86, pow_nonneg hδ0.le 6]
  have hcard := supportedHeavyList_card_le (F := F) (m := m) B hτ hplotkin
  have hpow : (δ ^ 3) ^ (2 : ℕ) = δ ^ 6 := by ring
  rw [hpow] at hcard
  exact hcard

/-- Bad-candidate complement card bound under the `δ⁸` field budget. -/
theorem badCard_le_two_div_delta6_of_field8
    (B : HadLintest.HadAmbient F m → F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield8 : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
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
    (supportedHeavyList_card_le_two_div_delta6_of_field8 (F := F) B hδ0 hδ1 hfield8)

omit [Fintype Out] in
/--
**Large-field weak supported decoder (`+ 4δ`, field budget `δ⁸`).**

`eventProb supportedFullAccept ≤ eventProb weakRawExplained + 4δ`, with `weakRawExplained` the
*good-only* match event.  Built from the unconditional two-plane `3δ` certificate
(`supportedFullAcceptCertificate_threeDelta`) via the weak-selection bound; the single bad-candidate
error `(2/δ⁶)·(3/|F|) ≤ δ` (`weakBad_tail_le_delta`) closes `3δ + δ = 4δ`.  No collision/local-bad
terms, so the field condition is only `1/|F| ≤ δ⁸/16` (vs the strong route's `δ¹³`). -/
theorem supportedAccept_le_weakExplained_add_four_delta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (hf : HadLintest.HomogeneousWord B) (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hfield8 : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir : (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (hq : 2 ≤ (Fintype.card F : ℝ))
    (hwit : ∀ g : SupportedCandidate (F := F) (m := m) B δ,
      ∃ π : Proof, V.proofVector π = (fun k => gvec coord g.1 (Sum.inl k))) :
    letI := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
    eventProb (supportedFullAccept coord V inst outPoint A B) ≤
      eventProb (weakRawExplained (Rand := SupportedQFSample ι F Constraint m)
          (supportedObserved B)
          (fun g : SupportedCandidate (F := F) (m := m) B δ =>
            supportedCandidateValue g.1)
          (supportedGoodFinset coord V inst B δ)) + 4 * δ := by
  classical
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  -- the Plotkin card bound feeding the list-decoder certificate (δ⁸ form here, not δ¹³).
  have hcard := supportedHeavyList_card_le_two_div_delta6_of_field8 (F := F) B hδ_pos hδ_le_one hfield8
  -- the UNCONDITIONAL two-plane `3δ` certificate (accepts := supportedFullAccept).
  set C := supportedFullAcceptCertificate_threeDelta coord V inst outPoint A B
    hf hm hδ_pos hδ_le_one hfield8 hDir hq hcard with hC
  -- the only per-candidate bad-event bound needed by the weak route.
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
  -- weak-selection bound (pin `Rand` so the `Fintype` instance resolves).
  have hbound :=
    Codes.ExternalIngredients.ListDecoderCertificate.accept_le_weakRawExplained_add_bad
      (Rand := SupportedQFSample ι F Constraint m) C
      (supportedGoodFinset coord V inst B δ) hBad
  -- the bad-candidate card bound `|{i ∉ Good}| ≤ 2/δ⁶`.
  have hBadCard := badCard_le_two_div_delta6_of_field8 coord V inst B hδ_pos hδ_le_one hfield8
  refine le_trans hbound ?_
  have e1 : C.observed = supportedObserved B := rfl
  have e2 : C.candidateValue =
      (fun g : SupportedCandidate (F := F) (m := m) B δ => supportedCandidateValue g.1) := rfl
  have e3 : C.listError = 3 * δ := rfl
  rw [e1, e2, e3]
  have htail := weakBad_tail_le_delta hδ_pos hδ_le_one (Nat.cast_nonneg _) hBadCard hfield8
  linarith [htail]

end

end SupportedRouteUnconditional
end UniqueGames.ConstantRegime
