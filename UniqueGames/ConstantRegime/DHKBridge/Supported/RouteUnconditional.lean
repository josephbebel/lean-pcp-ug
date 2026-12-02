import UniqueGames.ConstantRegime.DHKBridge.Sampler.HadLintestTwoPlane
import UniqueGames.ConstantRegime.DHKBridge.Sampler.BadEvent4div2div6
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Components
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Certificate
import UniqueGames.ConstantRegime.DHKBridge.Supported.RouteFinal

/-!
# Unconditional supported route via the two-plane BLR transfer (`4δ`)

This module assembles the **unconditional** end-to-end supported additive-explained route, mirroring
the conditional modules

* `UniqueGames/ConstantRegime/DHKBridge/Sampler/Certificate.lean` (module 5,
  `supportedAccept_le_explained_add_three_delta`), and
* `UniqueGames/ConstantRegime/DHKBridge/Supported/RouteFinal.lean` (module 7,
  `supportedRoute_mixedValue_le_constantGap`),

but **discharging** the deep MR/DHK subspace-vs-point Hadamard list-extraction ingredient with the
*proven* two-plane folded BLR/Had-lintest transfer of
`UniqueGames/ConstantRegime/docs/notes/two_plane_blr_to_supported_sampler_transfer.md` §5–§7.  Concretely, the abstract
`SupportedMRExtraction` interface of module 5 is replaced by the unconditional `3δ` supported
outside-list bound `supported_outsideList_le_three_delta` (from
`SupportedHadLintestFromTwoPlane.lean`), and the `3δ` additive-explained arithmetic of module 5 is
replaced by the `4δ` arithmetic of `SupportedBadEvent4div_2div6.lean`.

The cost of the transfer is the conditioning factor `1/(1-|F|⁻²) ≤ 4/3` (note §4), turning the
proven two-plane `2δ` outside-list error into `8δ/3 ≤ 3δ`, which the DHK union bound then collapses
to the `4δ` additive-explained loss (note §6).

## `accepts` reconciliation (`supportedCons` vs `supportedFullAccept`)

The two-plane cert `SupportedHadLintestFromTwoPlane.supportedListDecoderCertificate_threeDelta` is
keyed on `accepts := supportedCons`.  The DHK bad-event union bound, however, needs the bad-candidate
component `supportedBadCandidate_prob_le_three_div_card`, which is stated for `supportedFullAccept`.
Since `supportedFullAccept ⇒ supportedCons` (`fullAccept_imp_cons`) — but **not** conversely — we
build a *fresh* certificate here with `accepts := supportedFullAccept` (exactly as module 5's
`supportedListDecoderCertificate` does), and prove its `outsideListBound` by `eventProb_mono` through
`fullAccept_imp_cons` into the unconditional `supported_outsideList_le_three_delta`.

No `axiom`, no `sorry`.  The remaining hypotheses are the carried explicit seams (the two-plane folded
BLR hypotheses, `hwit`, the §II.6 / sampler-correspondence seams `hAccept`/`hExplainedSubset`, outer
soundness, collision, and the constant budget), exactly as in module 7 — **not** the MR interface.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedRouteUnconditional

open scoped Classical BigOperators
open PCP.DHK
open PCP.DHK.HadLintest (heavyLinearCandidates)
open UniqueGames.ConstantRegime.ConcreteSupportedSampler
open UniqueGames.ConstantRegime.SupportedHadLintestFromTwoPlane Codes Probability

noncomputable section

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

/-! ## Step 0: the small power inequality `δ¹³/16 ≤ δ⁸/16` -/

/-- For `0 < δ ≤ 1`, `δ¹³/16 ≤ δ⁸/16`.  Carrying the single budget `1/|F| ≤ δ¹³/16` therefore
implies the (weaker) two-plane folded BLR budget `1/|F| ≤ δ⁸/16`. -/
theorem delta13_le_delta8 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ^ (13 : ℕ) / 16 ≤ δ ^ (8 : ℕ) / 16 := by
  have hpow : δ ^ (13 : ℕ) ≤ δ ^ (8 : ℕ) :=
    pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
  linarith

/-! ## Step 1: the unconditional `3δ`-`listError` certificate with `accepts := supportedFullAccept`

Mirror of module 5's `supportedListDecoderCertificate`, but with `listError := 3δ` and the
unconditional `supported_outsideList_le_three_delta` (two-plane transfer) in place of the abstract
`SupportedMRExtraction` interface.  Keyed on `accepts := supportedFullAccept` so the DHK bad-event
union bound (which consumes the `supportedFullAccept`-keyed components) applies directly. -/

omit [Fintype Out] in
/--
**Unconditional supported-sampler `ListDecoderCertificate` with `accepts := supportedFullAccept` and
`listError := 3δ`** (note §6).

Built from the proven two-plane folded BLR/Had-lintest transfer
(`supported_outsideList_le_three_delta`) — **no** MR-extraction interface.  The `outsideListBound`
reconciles `accepts := supportedFullAccept` with the `supportedCons`-keyed transfer bound via
`fullAccept_imp_cons`. -/
def supportedFullAcceptCertificate_threeDelta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (hf : HadLintest.HomogeneousWord B) (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir : (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (hq : 2 ≤ (Fintype.card F : ℝ))
    (hcard : ((heavyLinearCandidates B ((δ : ℝ) ^ 3)).card : ℝ) ≤ 2 / (δ : ℝ) ^ 6) :
    @ExternalIngredients.ListDecoderCertificate
      (SupportedQFSample ι F Constraint m)
      {g : HadLintest.HadAmbient F m →ₗ[F] F // g ∈ heavyLinearCandidates B ((δ : ℝ) ^ 3)}
      F _ (Finset.Subtype.fintype _) where
  accepts := supportedFullAccept coord V inst outPoint A B
  observed := supportedObserved B
  candidateValue := fun g => supportedCandidateValue g.1
  listError := 3 * δ
  listSizeBudget := 2 / (δ : ℝ) ^ 6
  outsideListBound := by
    refine le_trans (eventProb_mono ?_)
      (supported_outsideList_le_three_delta coord V inst outPoint A B hf hm hδ_pos hδ_le_one
        hfield_power hDir hq)
    intro R hR
    exact ⟨fullAccept_imp_cons coord V inst outPoint A B R hR.1,
      missesAll_imp_outsideLinearList B ((δ : ℝ) ^ 3) R hR.2⟩
  card_bound := by
    refine le_trans (le_of_eq ?_) hcard
    rw [Fintype.card_eq_nat_card, Nat.card_eq_finsetCard]

/-! ## Step 2: the unconditional additive explained bound `Accept ≤ Explained + 4δ` -/

omit [Fintype Out] in
/--
**Unconditional supported-sampler additive explained certificate (`+ 4δ`).**

The unconditional twin of module 5's `supportedAccept_le_explained_add_three_delta`: full acceptance
is explained up to additive loss `4δ`,

  `eventProb FullAccept ≤ eventProb Explained + 4δ`,

with the deep MR/DHK Hadamard list-extraction **discharged** by the proven two-plane folded BLR
transfer (`supported_outsideList_le_three_delta`).  There is **no** `SupportedMRExtraction` interface
hypothesis.

The hypotheses are exactly the two-plane folded BLR ones (`hf`, `hm`, `hδ_pos`, `hδ_le_one`,
`hfield13 : 1/|F| ≤ δ¹³/16`, `hDir`, `hq`) plus the clean `hwit` witness seam (every heavy
candidate's linear block is realized by a proof vector).  The single budget `1/|F| ≤ δ¹³/16` implies
both the two-plane budget `1/|F| ≤ δ⁸/16` (`delta13_le_delta8`) and the `2/δ⁶` finite-list budget. -/
theorem supportedAccept_le_explained_add_four_delta
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) {δ : ℝ}
    (hf : HadLintest.HomogeneousWord B) (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hfield13 : 1 / (Fintype.card F : ℝ) ≤ δ ^ (13 : ℕ) / 16)
    (hDir : (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (hq : 2 ≤ (Fintype.card F : ℝ))
    (hwit : ∀ g : SupportedCandidate (F := F) (m := m) B δ,
      ∃ π : Proof, V.proofVector π = (fun k => gvec coord g.1 (Sum.inl k))) :
    letI := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
    eventProb (supportedFullAccept coord V inst outPoint A B) ≤
      eventProb (rawExplained (supportedObserved B)
          (fun g : SupportedCandidate (F := F) (m := m) B δ =>
            supportedCandidateValue g.1)
          (supportedGoodFinset coord V inst B δ)
          (fun g => supportedLocalBad coord V inst outPoint A g.1)) + 4 * δ := by
  classical
  let := Finset.Subtype.fintype (heavyLinearCandidates B (δ ^ 3))
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  -- the single budget `1/|F| ≤ δ¹³/16` implies the two-plane budget `1/|F| ≤ δ⁸/16`.
  have hfield8 : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16 :=
    le_trans hfield13 (delta13_le_delta8 hδ_pos hδ_le_one)
  -- the Plotkin card bound feeding the list-decoder certificate.
  have hcard := supportedHeavyList_card_le_two_div_delta6 (F := F) B hδ_pos hδ_le_one hfield13
  -- the UNCONDITIONAL two-plane `3δ` certificate (accepts := supportedFullAccept).
  set C := supportedFullAcceptCertificate_threeDelta coord V inst outPoint A B
    hf hm hδ_pos hδ_le_one hfield8 hDir hq hcard with hC
  -- Component hyps: `hBad`, `hAgree`, `hLocal` — identical to module 5.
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
  -- The three card bounds — identical to module 5.
  have hBadCard := badCard_le_two_div_delta6 coord V inst B hδ_pos hδ_le_one hfield13
  have hGoodCard := goodCard_le_two_div_delta6 coord V inst B hδ_pos hδ_le_one hfield13
  have hPairCard := pairCard_le_two_div_delta6_sq coord V inst B hδ_pos hδ_le_one hfield13
  -- Feed the `4δ` bad-event theorem (`listError ≤ 3δ` ⟹ `Accept ≤ Explained + 4δ`).
  have hmain := SupportedBadEvent.accept_le_explained_add_four_delta_2div6
    C (supportedGoodFinset coord V inst B δ)
    (fun g => supportedLocalBad coord V inst outPoint A g.1)
    hδ_pos hδ_le_one hq0 hfield13 (le_of_eq rfl)
    hBad hAgree hLocal hBadCard hGoodCard hPairCard
  exact hmain

end

end SupportedRouteUnconditional
end UniqueGames.ConstantRegime

/-! ## Step 3: the unconditional NO-case constant gap (`4δ` twins of module 7) -/

namespace UniqueGames.ConstantRegime
namespace SupportedRouteUnconditional

open scoped BigOperators
open PCP.DHK
open ConstantRegime.SupportedSemantics
open UniqueGames.ConstantRegime.AffineProjectionQuotientEdge Probability

noncomputable section

local instance instFactNatPrimeTwo_supportedRouteUnconditional : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedRouteUnconditional : NeZero 2 :=
  ⟨by decide⟩

variable {D r : ℕ}
variable (G : AffineProjectionOuter 2 D)
variable [DecidableEq G.U] [DecidableEq G.V]
variable {Candidate : Type*} [DecidableEq Candidate]
variable (Dec : CandidateDecoder (Candidate := Candidate) G)

omit [DecidableEq Candidate] in
/-- **`4δ` twin of `additive_projectionValue_le_compatibleMass`.**  Compose the edge-space accept
bound `eventProb FullAccept ≤ eventProb Explained + 4δ` with the §II.6 explained ⊆ compatible
inclusion and the `eventProb ↔ weightedMass` bridge, yielding the additive projection-mass interface
with the `4δ` constant of the two-plane route. -/
theorem additive_projectionValue_le_compatibleMass_fourDelta
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {δ projectionValue : ℝ}
    (hProj : projectionValue = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + 4 * δ)
    (hExplainedSubset : ∀ e : AffineProjectionQuotientEdge G r, explained e →
      AffineProjectionQuotientEdge.listProjectionCompatible
        (leftValueList G Good (candLabU G Dec) lam0U)
        (rightValueList G Good (candLabV G Dec) lam0V) e) :
    projectionValue ≤
      CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) + 4 * δ := by
  classical
  have hmono :
      eventProb explained ≤
        eventProb (AffineProjectionQuotientEdge.listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) :=
    eventProb_mono hExplainedSubset
  have hbridge :
      eventProb (AffineProjectionQuotientEdge.listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) =
        CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)) :=
    eventProb_eq_weightedMass_uniform G _
  rw [hProj, ← hbridge]
  linarith

/-- **`4δ` twin of `supportedRoute_projectionValue_le`.**  From the additive projection-mass interface
(`projectionValue ≤ CompatibleMass + 4δ`) and the compatible-mass bound `CompatibleMass ≤ χ + sList`
(σ_L = σ_R = 0), conclude `projectionValue ≤ K(1-V_L) + K(1-V_R) + B`, `B = χ + sList + 4δ`. -/
theorem supportedRoute_projectionValue_le_fourDelta
    {K VL VR projectionValue compatibleMass δ χ sList B : ℝ}
    (hK0 : 0 ≤ K) (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1)
    (hB : B = χ + sList + 4 * δ)
    (hprojection : projectionValue ≤ compatibleMass + 4 * δ)
    (hcompatible : compatibleMass ≤ χ + sList) :
    projectionValue ≤ K * (1 - VL) + K * (1 - VR) + B := by
  have hcompatible' : compatibleMass ≤ 0 + 0 + χ + sList := by linarith
  have hKL : (0 : ℝ) ≤ K * (1 - VL) := mul_nonneg hK0 (by linarith)
  have hKR : (0 : ℝ) ≤ K * (1 - VR) := mul_nonneg hK0 (by linarith)
  refine UniqueGames.ConstantRegime.additive_projectionValue_le
    (K := K) (σL := 0) (σR := 0) (χ := χ) (s := sList) (ε := 4 * δ)
    (projectionValue := projectionValue) (compatibleMass := compatibleMass)
    (missL := 0) (missR := 0) (leftValue := VL) (rightValue := VR) (B := B)
    (by rw [hB]; ring) hprojection hcompatible' ?_ ?_
  · linarith
  · linarith

omit [DecidableEq Candidate] in
/--
**Unconditional NO-case constant gap (`4δ` twin of module 7's
`supportedRoute_mixedValue_le_constantGap`).**

For the direct good-candidate common-index route over `F₂`, the compressed verifier's NO-case mixed
value (under the chosen balanced weights `wP = 1/(4(1+K))`, `wL = wR = (1-wP)/2`) is at most
`1 - (3/4)·wP`, a fixed constant gap.

This is module 7's chain run with `ε = 4δ`: the deep MR ingredient is discharged upstream by the
two-plane transfer (`supportedAccept_le_explained_add_four_delta`), so the supported-side accept loss
is `4δ` rather than `3δ`.  The edge-space accept bound `hAccept` and the §II.6 inclusion
`hExplainedSubset` remain the carried cross-subsystem sampler-correspondence seams (exactly as in
module 7), now at the `4δ` constant; the budget is `χ + sList + 4δ ≤ 1/4`.  No `axiom`, no `sorry`. -/
theorem supportedRoute_mixedValue_le_constantGap_unconditional
    [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {NU NV : ℕ} {δ projectionValue leftConsistencyValue rightConsistencyValue χ sList K : ℝ}
    (hK0 : 0 ≤ K)
    (hVL1 : leftConsistencyValue ≤ 1)
    (hVR1 : rightConsistencyValue ≤ 1)
    (hProj : projectionValue = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + 4 * δ)
    (hExplainedSubset : ∀ e : AffineProjectionQuotientEdge G r, explained e →
      listProjectionCompatible
        (leftValueList G Good (candLabU G Dec) lam0U)
        (rightValueList G Good (candLabV G Dec) lam0V) e)
    (hcollision :
      CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listFalseCollision (G := G) (r := r)
            (LUlist G Good (candLabU G Dec) lam0U)
            (LVlist G Good (candLabV G Dec) lam0V)) ≤ χ)
    (houterSound : G.ListSound NU NV sList)
    (hLU : ∀ u, (LUlist G Good (candLabU G Dec) lam0U u).card ≤ NU)
    (hLV : ∀ v, (LVlist G Good (candLabV G Dec) lam0V v).card ≤ NV)
    (hbudget : χ + sList + 4 * δ ≤ 1 / 4) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * leftConsistencyValue + wR * rightConsistencyValue + wP * projectionValue
      ≤ 1 - 3 * wP / 4 := by
  -- Step 3: additive projection-mass interface ⟹ projectionValue ≤ CompatibleMass + 4δ.
  have hprojmass :=
    additive_projectionValue_le_compatibleMass_fourDelta G Dec Good lam0U lam0V
      fullAccept explained (δ := δ) (projectionValue := projectionValue)
      hProj hAccept hExplainedSubset
  -- Step 4 + 5: CompatibleMass ≤ χ + sList (σ_L = σ_R = 0).  Reuse module 7's generic lemma.
  have houter :
      G.listValue
          (LUlist G Good (candLabU G Dec) lam0U)
          (LVlist G Good (candLabV G Dec) lam0V) ≤ sList :=
    houterSound _ _ hLU hLV
  have hcompat :=
    ConstantRegime.SupportedRouteFinal.candidate_compatibleMass_le_chi_add_sList
      G Dec Good lam0U lam0V hcollision houter
  -- Step 6: projectionValue ≤ K(1-V_L) + K(1-V_R) + B,  B = χ + sList + 4δ.
  have hVP_bound :
      projectionValue ≤
        K * (1 - leftConsistencyValue) + K * (1 - rightConsistencyValue) + (χ + sList + 4 * δ) :=
    supportedRoute_projectionValue_le_fourDelta
      (K := K) (VL := leftConsistencyValue) (VR := rightConsistencyValue)
      (projectionValue := projectionValue)
      (compatibleMass :=
        CompatibleEdgeMass.weightedMass
          (uniformEdgeWeight (G := G) (r := r))
          (listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)))
      (δ := δ) (χ := χ) (sList := sList) (B := χ + sList + 4 * δ)
      hK0 hVL1 hVR1 rfl hprojmass hcompat
  -- Step 7: chosen-weight additive constant gap.  Reuse module 7's generic lemma.
  exact UniqueGames.ConstantRegime.mixedValue_le_constantGap_additive_chosenWeights
    (K := K) (B := χ + sList + 4 * δ)
    (VL := leftConsistencyValue) (VR := rightConsistencyValue) (VP := projectionValue)
    hK0 hbudget hVL1 hVR1 hVP_bound

end

end SupportedRouteUnconditional
end UniqueGames.ConstantRegime
