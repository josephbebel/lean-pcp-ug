import PCP.BGHSV04.General.Balanced.Carrier
import PCP.BGHSV04.General.FullCarrier.BlockedCompleteness

/-!
# Completeness transfers from the factorial-arity verifier to the balanced one

Call a verifier a *slot pullback* if its query map is `P ∘ σ` for a slot map `σ` and its local
predicate is `∃ lv, Acc lv ∧ ∀ q, view q = lv (σ q)`.  Such a verifier accepts a proof `π` at
randomness `r` exactly when some accepted local view `lv` of the slots satisfies `π (P s) = lv s`
for every slot `s` in the image of `σ`.  When `σ` is surjective this condition does not mention
`σ`, so acceptance transfers to any other slot map over the same slots
(`accepts_of_slotPullback_surjective`).

The factorial-arity slot map is surjective (each slot is read `t ≥ 1` times), so the perfect
completeness theorem `blockedCanonical_bundledPhysicalGeneral_canonical_completenessRep` for the
factorial-arity verifier yields perfect completeness of the balanced verifier of
`PCP.BGHSV04.General.Balanced.Carrier` without repeating the arithmetization.

Nothing here is quantitative; the `1 / L` loss of balanced repetition appears in
`PCP.BGHSV04.General.Balanced.Robustness`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-! ### 1. The abstract transfer -/

/-- **Acceptance of a slot-pullback verifier at a surjective slot map is slot-map independent.**

If `V₁` and `V₂` are slot pullbacks of the same slot positions `P` and predicate `Acc` along
`σ₁` and `σ₂`, and `σ₁` is surjective, then every proof `V₁` accepts at `r` is accepted by `V₂`
at `r`; `σ₂` is arbitrary. -/
theorem accepts_of_slotPullback_surjective {S Rand : Type*} [Fintype Rand]
    {proofSize a Q₁ Q₂ : ℕ}
    (V₁ : QueryPCPVerifier Unit proofSize a Q₁ Rand)
    (V₂ : QueryPCPVerifier Unit proofSize a Q₂ Rand)
    (P : S → Fin proofSize) (Acc : (S → Fin (2 ^ a)) → Prop)
    (σ₁ : Fin Q₁ → S) (σ₂ : Fin Q₂ → S) (r : Rand)
    (hq₁ : ∀ q, V₁.query () r q = P (σ₁ q))
    (hacc₁ : ∀ view, V₁.acceptLocal () r view ↔ ∃ lv, Acc lv ∧ ∀ q, view q = lv (σ₁ q))
    (hq₂ : ∀ q, V₂.query () r q = P (σ₂ q))
    (hacc₂ : ∀ view, V₂.acceptLocal () r view ↔ ∃ lv, Acc lv ∧ ∀ q, view q = lv (σ₂ q))
    (hσ : Function.Surjective σ₁)
    (π : Fin proofSize → Fin (2 ^ a)) (h : V₁.accepts () π r) :
    V₂.accepts () π r := by
  rw [QueryPCPVerifier.accepts, hacc₁] at h
  obtain ⟨lv, hlv, hview⟩ := h
  have hslot : ∀ s, π (P s) = lv s := by
    intro s
    obtain ⟨q, rfl⟩ := hσ s
    have hq := hview q
    rw [QueryPCPVerifier.localView, hq₁ q] at hq
    exact hq
  rw [QueryPCPVerifier.accepts, hacc₂]
  refine ⟨lv, hlv, fun q => ?_⟩
  rw [QueryPCPVerifier.localView, hq₂ q]
  exact hslot (σ₂ q)

/-! ### 2. The factorial-arity slot map is surjective -/

/-- Every slot is read at least once by the factorial-arity verifier: the repetition count
`t = M !/N` is positive. -/
theorem bundledPhysicalGeneralFullFactorialSlotRep_surjective (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint) :
    Function.Surjective
      (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj) := by
  classical
  have hspec :=
    bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj
  have ht : 0 < factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountRep rep F h)
      (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) := by
    rcases Nat.eq_zero_or_pos (factorialQueryRepeat
      (bundledPhysicalGeneralFullQueryCountRep rep F h)
      (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)))
      with hz | hp
    · rw [hz, Nat.mul_zero] at hspec
      have hfac : 0 < factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) :=
        Nat.factorial_pos _
      omega
    · exact hp
  intro s
  refine ⟨Fin.cast hspec (finProdFinEquiv
    ((bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj) s,
      ⟨0, ht⟩)), ?_⟩
  simp [bundledPhysicalGeneralFullFactorialSlotRep]

/-! ### 3. Completeness of the balanced general-`m` symbol verifier -/

set_option maxHeartbeats 1600000 in
/-- **Perfect completeness of the balanced general-`m` symbol verifier.**

The balanced analogue of `blockedCanonical_bundledPhysicalGeneral_canonical_completenessRep`,
obtained from it by `accepts_of_slotPullback_surjective`: both verifiers are slot pullbacks of the
same slots at the same accepting predicate, so the canonical proof accepted by one at every random
string is accepted by the other. -/
theorem blockedCanonical_bundledPhysicalGeneralBalanced_canonical_completenessRep (rep L : ℕ)
    {inputN f n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h = RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (σ : Fin inputN → Bool)
    (houtput : (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).eval σ
      (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).output = true)
    (hN : 5 ≤ RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
    (R : GeneralTestRandom F Y
      (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) n
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (commonTwoIndexLayerPos X)
      (blockedGeneralRawInputPoint basis hhf X hmh)
      (blockedGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits h
      (structuredHNodes basis hhf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j))
      (bundledPhysicalEdgeBasisNudge
        (l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked
            (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh hN)))
      (blockedCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
      (blockedCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)).accepts
      () σ
      (fun q => symbolBits (bundledPhysicalBinaryProof hcard h
        (blockedCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
        (blockedCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN) q)) R := by
  classical
  have hfac := blockedCanonical_bundledPhysicalGeneral_canonical_completenessRep rep basis hh4
    hhf hh X hmh σ houtput hN hGateCard hcard hbits direction pivot hassignment hconstraint
    hdegree R
  rw [bundledPhysicalGeneralSymbolQueryVerifierRep, symbolQueryLift_accepts_iff] at hfac
  rw [bundledPhysicalGeneralBalancedSymbolQueryVerifierRep, symbolQueryLift_accepts_iff]
  exact accepts_of_slotPullback_surjective _ _
    (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot
      (structuredHNodes basis hhf) (blockedGeneralRawInputPoint basis hhf X hmh) R)
    (bundledPhysicalGeneralFullAcceptsRep rep basis hh4 (commonTwoIndexLayerPos X)
      (blockedGeneralRawInputPoint basis hhf X hmh) hbits h assignmentDegree constraintDegree
      degreeBound (structuredHNodes basis hhf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j))
      (bundledPhysicalEdgeBasisNudge
        (l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked
            (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh hN))) R)
    (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot
      (blockedGeneralRawInputPoint basis hhf X hmh) R
      (blockedGeneralRawInputPoint_injective basis hhf X hmh))
    (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot
      (blockedGeneralRawInputPoint basis hhf X hmh) R
      (blockedGeneralRawInputPoint_injective basis hhf X hmh))
    R (fun _ => rfl) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    (bundledPhysicalGeneralFullFactorialSlotRep_surjective rep direction pivot
      (blockedGeneralRawInputPoint basis hhf X hmh) R
      (blockedGeneralRawInputPoint_injective basis hhf X hmh)) _ hfac

end

end
end PCP.BGHSV04
