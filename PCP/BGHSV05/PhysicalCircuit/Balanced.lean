import PCP.BGHSV05.PhysicalCircuit.Full
import PCP.BGHSV05.PhysicalCircuit.BalancedLocal
import PCP.BGHSV05.MainConstruct.SymbolRelabel
import PCP.BGHSV04.General.Balanced.CarrierTiled

/-!
# Balanced decision circuit for the full bundled local predicate

In the names of this directory, *physical* refers to the bundled verifier of §8.2 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding* (`PCP.BGHSV04`): its proof positions are ambient points and each answer is
a whole bundle symbol, read as its binary encoding. *Structured* symbols encode a bundle
coordinatewise through an `F₂`-basis of `F`; `structuredToLegacyBundleEquiv` relabels them as the
`Fintype.equivFin` indices of the bundle alphabet used by the verifier.

This file reindexes the Boolean circuit `structuredPhysicalFullLocalSharedCircuitTiled` (from
`PCP.BGHSV05.PhysicalCircuit.Full`) to queries indexed by the closed-form tiled query count, and
then adds the repetition check of `balancedLocalDecisionSharedCircuit` for `L` copies of every
query. The main result,
`structuredPhysicalFullBalancedLocalSharedCircuitTiled_eval_eq_true_iff_acceptLocal`, says the
resulting circuit decides the local language of the balanced Main-Construct verifier
`bundledPhysicalGeneralFullBalancedQueryVerifierTiled` after relabeling proof symbols.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04
open PCP.MRLowDegree
open PCP

/-- The `Fintype` cardinality of the tiled query slot type is the closed-form query count. -/
theorem bundledPhysicalGeneralFullQuerySlotTiled_fintype_card
    (w : ℕ) (F : Type) [Field F] [Fintype F] (h : ℕ) :
    Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) =
      bundledPhysicalGeneralFullQueryCountTiled w F h := by
  simpa only [Nat.card_eq_fintype_card] using
    bundledPhysicalGeneralFullQuerySlotTiled_card w F h

/-- Reindex a bit coordinate `(query, bit)` from `Fintype.card` of the query slot type to the
closed-form query count. -/
def structuredPhysicalFullQueryCountBitIndexTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    (h answerBits : ℕ) :
    Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) * answerBits) →
      Fin (bundledPhysicalGeneralFullQueryCountTiled w F h * answerBits) := fun p =>
  let q := finProdFinEquiv.symm p
  finProdFinEquiv
    (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q.1, q.2)

/-- The balanced decision circuit: the full bundled local circuit, read on queries indexed by the
closed-form count, together with the check that each of the `L` copies of every query symbol
agrees with copy zero. -/
noncomputable def structuredPhysicalFullBalancedLocalSharedCircuitTiled
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot) :
    SharedBinaryEncoderCircuit
      ((bundledPhysicalGeneralFullQueryCountTiled w F h * L) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  let answerBits := Fintype.card (proofOracleSlot l (n + 1)) * f
  let physicalOnQueryCount := compose
    (wireCircuit (structuredPhysicalFullQueryCountBitIndexTiled w F h answerBits))
    (structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK inputPoint hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
      nextLayer edgeFlag edgeNudge psi1 gatePolynomial R)
  balancedLocalDecisionSharedCircuit hL physicalOnQueryCount

/-- Gate bound for `structuredPhysicalFullBalancedLocalSharedCircuitTiled`: the cost of the
unbalanced circuit plus `3` gates per bit of the balanced word, plus `2`. -/
def structuredPhysicalFullBalancedLocalCircuitCost
    (w L : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (psi1 : MvPolynomial (Fin 4) F) : ℕ :=
  structuredPhysicalFullLocalCircuitCost w (l := l) (n := n) (h := h)
      basis hh4 psi1 +
    3 * ((bundledPhysicalGeneralFullQueryCountTiled w F h * L) *
      (Fintype.card (proofOracleSlot l (n + 1)) * f)) + 2

/-- The size of the balanced circuit is at most `structuredPhysicalFullBalancedLocalCircuitCost`;
the query-count reindexing costs no gates. -/
theorem structuredPhysicalFullBalancedLocalSharedCircuitTiled_size_le
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot) :
    (structuredPhysicalFullBalancedLocalSharedCircuitTiled (F := F) (Y := Y)
      (K := K) (n := n) (h := h) w L basis hh4 hl hK hL inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge psi1 gatePolynomial R).size ≤
      structuredPhysicalFullBalancedLocalCircuitCost w L (l := l) (n := n) (h := h)
        basis hh4 psi1 := by
  let answerBits := Fintype.card (proofOracleSlot l (n + 1)) * f
  let physicalOnQueryCount := compose
    (wireCircuit (structuredPhysicalFullQueryCountBitIndexTiled w F h answerBits))
    (structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK inputPoint hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
      nextLayer edgeFlag edgeNudge psi1 gatePolynomial R)
  have hPhysical := structuredPhysicalFullLocalSharedCircuitTiled_size_le
    w (F := F) (Y := Y) (K := K) (n := n) (h := h) basis hh4 hl hK inputPoint hbits
    shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
    edgeFlag edgeNudge psi1 gatePolynomial R
  have hReindex :
      physicalOnQueryCount.size =
        (structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK inputPoint hbits
          shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
          nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).size := by
    simp only [physicalOnQueryCount, compose_size, wireCircuit_size, zero_add]
  have hBalanced := balancedLocalDecisionSharedCircuit_size_le hL physicalOnQueryCount
  change (balancedLocalDecisionSharedCircuit hL physicalOnQueryCount).size ≤ _
  rw [hReindex] at hBalanced
  unfold structuredPhysicalFullBalancedLocalCircuitCost
  dsimp only [answerBits] at hBalanced
  omega

/-- Semantics of the balanced circuit on encoded words: it accepts `view` iff `view` consists of
`L` copies of some `localView` accepted by the tiled full predicate
`bundledPhysicalGeneralFullAcceptsTiled` (after relabeling structured symbols). The hypotheses are
`100 (d + 1) ≤ |F|` for the assignment, constraint and proximity degrees, `h ≤ |F|`, and a
low-degree line direction that is nonzero at its pivot coordinate. -/
theorem structuredPhysicalFullBalancedLocalSharedCircuitTiled_symbol_eval_iff
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (view :
      Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L) →
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis hh4 hl hK hL
        inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
        direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∃ localView :
          Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) →
            Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)),
        bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
          assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
          edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
          (structuredPhysicalFullLegacyViewTiled w basis
            (fun q => localView
              (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q))) ∧
        ∀ q, view q = localView
          (balancedQueryCountSlot (bundledPhysicalGeneralFullQueryCountTiled w F h) L
            (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) q) := by
  let answerBits := Fintype.card (proofOracleSlot l (n + 1)) * f
  let physical := structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK
    inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes direction
    pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
  let physicalOnQueryCount := compose
    (wireCircuit (structuredPhysicalFullQueryCountBitIndexTiled w F h answerBits)) physical
  let physicalAccepts := fun localView :
      Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) → Fin (2 ^ answerBits) =>
    bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
      (structuredPhysicalFullLegacyViewTiled w basis
        (fun q => localView
          (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q)))
  have hphysical (localView :
      Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) → Fin (2 ^ answerBits)) :
      physicalOnQueryCount.evalOutputs (symbolWordBits localView) 0 = true ↔
        physicalAccepts localView := by
    dsimp only [physicalOnQueryCount]
    rw [compose_evalOutputs, wireCircuit_evalOutputs]
    have hword :
        (fun p => symbolWordBits localView
          (structuredPhysicalFullQueryCountBitIndexTiled w F h answerBits p)) =
          symbolWordBits (fun q => localView
            (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q)) := by
      funext p
      simp [symbolWordBits, structuredPhysicalFullQueryCountBitIndexTiled]
    rw [hword]
    exact structuredPhysicalFullLocalSharedCircuitTiled_eval_eq_true_iff_fullAcceptsTiled
      w basis hh4 hl hK inputPoint hbits shiftHeight assignmentDegree constraintDegree
      degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
      hAssignmentMargin hConstraintMargin hProximityMargin hh hdir _
  change (balancedLocalDecisionSharedCircuit hL physicalOnQueryCount).evalOutputs
      (symbolWordBits view) 0 = true ↔ _
  exact balancedLocalDecisionSharedCircuit_symbol_eval_iff_balancedQueryCount
    (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) hL physicalOnQueryCount
    physicalAccepts hphysical view

/-- At a balanced query `q`, relabeling the query-indexed word by
`structuredPhysicalFullLegacyViewTiled` gives the symbol equivalence
`structuredPhysicalFullSymbolEquivTiled` applied to the symbol at the representative slot of
`q`. -/
theorem structuredPhysicalFullLegacyViewTiled_balancedSlot
    (w L : ℕ) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (word : Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) :
    structuredPhysicalFullLegacyViewTiled w basis
        (fun qcard => word
          (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) qcard))
        (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q) =
      structuredPhysicalFullSymbolEquivTiled w basis
        (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q)
        (word (balancedQueryCountSlot
          (bundledPhysicalGeneralFullQueryCountTiled w F h) L
          (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) q)) := by
  rw [structuredPhysicalFullLegacyViewTiled]
  congr 2
  apply Fin.ext
  simp [bundledPhysicalGeneralFullBalancedSlotTiled,
    bundledPhysicalGeneralFullQuerySlotTiled_equivFin]
  congr <;> simp only [bundledPhysicalGeneralFullQuerySlotTiled_card]
  exact proof_irrel_heq _ _

/-- The balanced circuit accepts the encoding of `view` iff the balanced Main-Construct verifier
`bundledPhysicalGeneralFullBalancedQueryVerifierTiled`, with proof symbols relabeled by
`structuredToLegacyBundleEquiv`, accepts `view` locally at randomness `R`. The hypotheses are
those of `structuredPhysicalFullBalancedLocalSharedCircuitTiled_symbol_eval_iff`. -/
theorem structuredPhysicalFullBalancedLocalSharedCircuitTiled_eval_eq_true_iff_acceptLocal
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (R : GeneralTestRandom F Y l n h pivot)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (view :
      Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L) →
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis hh4 hl hK hL
        inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
        direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).evalOutputs
        (symbolWordBits view) 0 = true ↔
      (relabelProofQueryVerifier
        (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl hK inputPoint
          (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits
          shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint)
        (structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis)).acceptLocal
        () R view := by
  let V := bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint
    (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits
    shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  let e := structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
  rw [structuredPhysicalFullBalancedLocalSharedCircuitTiled_symbol_eval_iff
    w L basis hh4 hl hK hL inputPoint hbits shiftHeight assignmentDegree constraintDegree
    degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
    hAssignmentMargin hConstraintMargin hProximityMargin hh hdir view]
  change (∃ localView :
      Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) →
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)),
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
        (structuredPhysicalFullLegacyViewTiled w basis
          (fun q => localView
            (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q))) ∧
      ∀ q, view q = localView
        (balancedQueryCountSlot (bundledPhysicalGeneralFullQueryCountTiled w F h) L
          (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) q)) ↔
    V.acceptLocal () R
      ((coordinatewiseWordEquiv (localProofSymbolEquiv V e () R)) view)
  change _ ↔
    ∃ legacyView : bundledPhysicalGeneralFullQuerySlotTiled w F h →
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)),
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
        legacyView ∧
      ∀ q,
        (coordinatewiseWordEquiv (localProofSymbolEquiv V e () R) view) q =
          bundledPhysicalGeneralFullBalancedViewTiled w L legacyView q
  have hlocalEquiv
      (q : Fin (balancedQueryCount
        (bundledPhysicalGeneralFullQueryCountTiled w F h) L))
      (z : Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
      localProofSymbolEquiv V e () R q z =
        structuredPhysicalFullSymbolEquivTiled w basis
          (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q) z := by
    generalize hslot :
      bundledPhysicalGeneralFullBalancedSlotTiled w L F h q = slot
    rcases slot with slot | slot
    · simp [V, e, localProofSymbolEquiv, combinedProofSymbolEquiv,
        bundledPhysicalGeneralFullBalancedQueryVerifierTiled,
        bundledPhysicalGeneralFullBalancedPositionTiled,
        bundledPhysicalGeneralFullQueryPositionTiled,
        structuredPhysicalFullSymbolEquivTiled, hslot]
    · rcases slot with t | i
      · simp [V, e, localProofSymbolEquiv, combinedProofSymbolEquiv,
          bundledPhysicalGeneralFullBalancedQueryVerifierTiled,
          bundledPhysicalGeneralFullBalancedPositionTiled,
          bundledPhysicalGeneralFullQueryPositionTiled,
          structuredPhysicalFullSymbolEquivTiled, hslot]
      · simp [V, e, localProofSymbolEquiv, combinedProofSymbolEquiv,
          bundledPhysicalGeneralFullBalancedQueryVerifierTiled,
          bundledPhysicalGeneralFullBalancedPositionTiled,
          bundledPhysicalGeneralFullQueryPositionTiled,
          structuredPhysicalFullSymbolEquivTiled, hslot]
  constructor
  · rintro ⟨localView, haccept, hrepeat⟩
    refine ⟨structuredPhysicalFullLegacyViewTiled w basis
      (fun q => localView
        (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q)),
      haccept, ?_⟩
    intro q
    change localProofSymbolEquiv V e () R q (view q) =
      structuredPhysicalFullLegacyViewTiled w basis
        (fun u => localView
          (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) u))
        (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q)
    rw [hlocalEquiv, hrepeat q]
    exact (structuredPhysicalFullLegacyViewTiled_balancedSlot
      w L basis localView q).symm
  · rintro ⟨legacyView, haccept, hrepeat⟩
    let slotOfCount :
        Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) →
          bundledPhysicalGeneralFullQuerySlotTiled w F h := fun u =>
      (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
        (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_card w F h).symm u)
    let localView : Fin (bundledPhysicalGeneralFullQueryCountTiled w F h) →
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun u =>
      (structuredPhysicalFullSymbolEquivTiled w basis (slotOfCount u)).symm
        (legacyView (slotOfCount u))
    have hslotOfBalanced
        (q : Fin (balancedQueryCount
          (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) :
        slotOfCount
            (balancedQueryCountSlot
              (bundledPhysicalGeneralFullQueryCountTiled w F h) L
              (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) q) =
          bundledPhysicalGeneralFullBalancedSlotTiled w L F h q := by
      dsimp only [slotOfCount]
      apply (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).injective
      simp [bundledPhysicalGeneralFullBalancedSlotTiled]
      apply Fin.ext
      simp
      congr <;> simp only [bundledPhysicalGeneralFullQuerySlotTiled_card]
      exact proof_irrel_heq _ _
    have hslotOfCard
        (q : bundledPhysicalGeneralFullQuerySlotTiled w F h) :
        slotOfCount
            (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h)
              (Fintype.equivFin _ q)) = q := by
      dsimp only [slotOfCount]
      apply (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).injective
      simp [bundledPhysicalGeneralFullQuerySlotTiled_equivFin]
    have hlegacy :
        structuredPhysicalFullLegacyViewTiled w basis
          (fun q => localView
            (Fin.cast (bundledPhysicalGeneralFullQuerySlotTiled_fintype_card w F h) q)) =
          legacyView := by
      funext q
      rw [structuredPhysicalFullLegacyViewTiled]
      dsimp only [localView]
      rw [hslotOfCard]
      exact Equiv.apply_symm_apply _ _
    refine ⟨localView, ?_, ?_⟩
    · rw [hlegacy]
      exact haccept
    · intro q
      have hq := hrepeat q
      change localProofSymbolEquiv V e () R q (view q) =
        legacyView (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q) at hq
      rw [hlocalEquiv] at hq
      change view q =
        (structuredPhysicalFullSymbolEquivTiled w basis
          (slotOfCount (balancedQueryCountSlot
            (bundledPhysicalGeneralFullQueryCountTiled w F h) L
            (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) q))).symm
          (legacyView (slotOfCount (balancedQueryCountSlot
            (bundledPhysicalGeneralFullQueryCountTiled w F h) L
            (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) q)))
      rw [hslotOfBalanced]
      exact (Equiv.eq_symm_apply _).mpr hq

end

end
end PCP.BGHSV05
