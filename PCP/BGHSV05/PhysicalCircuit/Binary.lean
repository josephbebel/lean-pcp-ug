import PCP.BGHSV05.PhysicalCircuit.Balanced
import PCP.BGHSV05.PhysicalCircuit.InputCheck

/-!
# Decision circuit for the binary (error-corrected) balanced verifier

The binary verifier of `PCP.BGHSV04` replaces each `a`-bit answer of the balanced Main-Construct
verifier by a block of `a + eccBlockLength a` bits: an input query reads the bit in slot `0` and
checks that the whole block repeats it, and a proof query reads the first `a` bits and checks that
the block is a codeword of the Spielman code `spielmanECCFamily`. This file builds the Boolean
circuit for that verifier's local predicate `binaryAcceptLocal`: it decodes the answer symbols
from the blocks by wiring (`binaryMixedSymbolSharedCircuit`, no gates), runs the balanced circuit
`structuredPhysicalFullBalancedLocalSharedCircuitTiled` on them, and conjoins all input-block and
codeword checks.

## Main results
* `structuredPhysicalFullBinaryLocalSharedCircuitTiled_eval_eq_true_iff`: the circuit decides
  `binaryAcceptLocal` for the balanced Main-Construct verifier.
* `structuredPhysicalFullBinaryLocalSharedCircuitTiled_size_le_cost`: its size is at most the
  closed-form bound `structuredPhysicalFullBinaryLocalCircuitCost`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04
open PCP.MRLowDegree
open PCP

/-- The gate-free circuit whose output `j` copies input `p` when `source j = some p` and is
constantly `false` when `source j = none`. -/
noncomputable def indexedWireOrFalseSharedCircuit {inputs : ℕ} :
    {outputs : ℕ} → (Fin outputs → Option (Fin inputs)) →
      SharedBinaryEncoderCircuit inputs outputs
  | 0, _ => wireCircuit (fun i : Fin 0 => Fin.elim0 i)
  | outputs + 1, source =>
      let last : SharedBinaryEncoderCircuit inputs 1 :=
        match source (Fin.last outputs) with
        | some p => wireCircuit (fun _ => p)
        | none => constFalseSharedCircuit inputs
      parallel
        (indexedWireOrFalseSharedCircuit (fun i : Fin outputs => source i.castSucc))
        last

theorem indexedWireOrFalseSharedCircuit_eval {inputs outputs : ℕ}
    (source : Fin outputs → Option (Fin inputs)) (x : Fin inputs → Bool) :
    (indexedWireOrFalseSharedCircuit source).evalOutputs x = fun j =>
      match source j with
      | some p => x p
      | none => false := by
  induction outputs with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ outputs ih =>
      funext j
      induction j using Fin.addCases with
      | left j =>
          change
            (parallel
              (indexedWireOrFalseSharedCircuit
                (fun i : Fin outputs => source i.castSucc))
              _).evalOutputs x (Fin.castAdd 1 j) = _
          rw [parallel_evalOutputs, Fin.append_left]
          have hj : Fin.castAdd 1 j = j.castSucc := by
            ext
            rfl
          rw [hj]
          exact congrFun (ih (fun i : Fin outputs => source i.castSucc)) j
      | right j =>
          have hj : j = 0 := Fin.eq_zero j
          subst j
          have hlast : Fin.natAdd outputs (0 : Fin 1) = Fin.last outputs := by
            ext
            rfl
          rw [hlast]
          change
            (parallel
              (indexedWireOrFalseSharedCircuit
                (fun i : Fin outputs => source i.castSucc))
              _).evalOutputs x (Fin.natAdd outputs 0) = _
          rw [parallel_evalOutputs, Fin.append_right]
          cases hs : source (Fin.last outputs) with
          | none =>
              rw [constFalseSharedCircuit_eval]
          | some p =>
              rw [wireCircuit_evalOutputs]

theorem indexedWireOrFalseSharedCircuit_size {inputs outputs : ℕ}
    (source : Fin outputs → Option (Fin inputs)) :
    (indexedWireOrFalseSharedCircuit source).size = 0 := by
  induction outputs with
  | zero =>
      simp [indexedWireOrFalseSharedCircuit, wireCircuit_size]
  | succ outputs ih =>
      rw [indexedWireOrFalseSharedCircuit, parallel_size,
        ih (fun i : Fin outputs => source i.castSucc)]
      cases source (Fin.last outputs) <;>
        simp [wireCircuit_size, constFalseSharedCircuit_size]

/-- The bits of an input symbol `boolSymbol hbits b`: bit zero is `b` and all higher bits are
false. -/
theorem symbolBits_boolSymbol
    {a : ℕ} (hA : 0 < a) (hbits : 2 ≤ 2 ^ a) (b : Bool) (i : Fin a) :
    symbolBits (boolSymbol hbits b) i = if i.val = 0 then b else false := by
  by_cases hi : i.val = 0
  · have hieq : i = ⟨0, hA⟩ := by
      apply Fin.ext
      exact hi
    subst i
    simp [symbolBits_boolSymbol_zero hA hbits]
  · simp only [hi, ↓reduceIte]
    cases b
    · simp [symbolBits, boolSymbol]
    · change Nat.testBit 1 i.val = false
      exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi)

/-- Where bit `(j, i)` of the decoded symbol word comes from in the binary answers: for an input
query `j`, bit `0` comes from slot `0` of block `j` and higher bits are `false`; for a proof query,
bit `i` comes from slot `i` of block `j`. -/
def binaryMixedSymbolBitSource
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand) :
    Fin (queryCount * a) → Option (Fin (binaryQueryCount a queryCount)) := fun p =>
  let q := finProdFinEquiv.symm p
  match V.query x R q.1 with
  | Sum.inl _ =>
      if q.2.val = 0 then
        some (finProdFinEquiv (q.1, binaryFirstSlot a hA))
      else none
  | Sum.inr _ =>
      some (finProdFinEquiv
        (q.1, Fin.castAdd (eccBlockLength a) q.2))

/-- The gate-free circuit that decodes the symbol word read by the verifier `V` from the binary
answer blocks, as described by `binaryMixedSymbolBitSource`. -/
noncomputable def binaryMixedSymbolSharedCircuit
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand) :
    SharedBinaryEncoderCircuit (binaryQueryCount a queryCount) (queryCount * a) :=
  indexedWireOrFalseSharedCircuit (binaryMixedSymbolBitSource V hA x R)

/-- `binaryMixedSymbolSharedCircuit` outputs the bits of the mixed answers `binaryMixedAnswer`
decoded from the binary blocks. -/
theorem binaryMixedSymbolSharedCircuit_eval
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hbits : 2 ≤ 2 ^ a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2) :
    (binaryMixedSymbolSharedCircuit V hA x R).evalOutputs
        (fun p => eccFinTwoToBool (answers p)) =
      symbolWordBits (fun j =>
        mixedSymbolAnswer hbits (binaryMixedAnswer V hA x R answers j)) := by
  funext p
  rw [binaryMixedSymbolSharedCircuit, indexedWireOrFalseSharedCircuit_eval]
  set q := finProdFinEquiv.symm p with hqdef
  rw [symbolWordBits]
  rw [← hqdef]
  simp only
  cases hq : V.query x R q.1 with
  | inl k =>
      rw [binaryMixedAnswer, hq]
      simp only [mixedSymbolAnswer]
      rw [symbolBits_boolSymbol hA hbits]
      by_cases hb : q.2.val = 0
      · simp [q] at hq hb
        simp [binaryMixedSymbolBitSource, q, hq, hb]
      · simp [q] at hq hb
        simp [binaryMixedSymbolBitSource, q, hq, hb]
  | inr i =>
      rw [binaryMixedAnswer, hq]
      simp only [mixedSymbolAnswer]
      rw [congrFun (symbolBits_ofBits _) q.2]
      simp [q] at hq
      simp [binaryMixedSymbolBitSource, q, hq]

theorem binaryMixedSymbolSharedCircuit_size
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand) :
    (binaryMixedSymbolSharedCircuit V hA x R).size = 0 := by
  exact indexedWireOrFalseSharedCircuit_size _

/-- The mixed answer decoded from a binary block has the query kind required by that block. -/
theorem binaryMixedAnswer_mixedAnswerCompatible
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2) :
    ∀ j, mixedAnswerCompatible (V.query x R j)
      (binaryMixedAnswer V hA x R answers j) := by
  intro j
  cases hq : V.query x R j <;>
    simp [binaryMixedAnswer, hq, mixedAnswerCompatible]

/-- The binary local decision circuit: the balanced circuit on the decoded symbols, conjoined
with the input-block repetition checks and the Spielman codeword checks of every block. -/
noncomputable def structuredPhysicalFullBinaryLocalSharedCircuitTiled
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (hA : 0 < Fintype.card (proofOracleSlot l (n + 1)) * f)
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
    (R : GeneralTestRandom F Y l n h pivot) :
    SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
  let symbolVerifier := relabelProofQueryVerifier
    (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint
      (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint)
    (structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis)
  let mixedVerifier := symbolQueryLift symbolVerifier hbits
  let balancedFromBinary := compose
    (binaryMixedSymbolSharedCircuit mixedVerifier hA () R)
    (structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis hh4 hl hK hL
      inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
      direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R)
  let inputChecks : SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    andDecisionFamilySharedCircuit
      (fun j => binaryInputCheckSharedCircuit mixedVerifier hA () R j)
  let codeChecks : SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    andDecisionFamilySharedCircuit
      (fun j => binaryCodeCheckSharedCircuit mixedVerifier () R j)
  compose
    (parallel balancedFromBinary
      (compose (parallel inputChecks codeChecks) andGateSharedCircuit))
    andGateSharedCircuit

/-- The binary local circuit accepts the binary answers iff they satisfy `binaryAcceptLocal` for
the Spielman-code binary lift of the relabeled balanced Main-Construct verifier, under the same
hypotheses on `|F|` as
`structuredPhysicalFullBalancedLocalSharedCircuitTiled_symbol_eval_iff`. -/
theorem structuredPhysicalFullBinaryLocalSharedCircuitTiled_eval_eq_true_iff
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (hA : 0 < Fintype.card (proofOracleSlot l (n + 1)) * f)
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
    (answers :
      Fin (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) → Fin 2) :
    (structuredPhysicalFullBinaryLocalSharedCircuitTiled w L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK hL
        inputPoint hbits hA shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
        psi1 gatePolynomial assignment constraint R).evalOutputs
        (fun p => eccFinTwoToBool (answers p)) 0 = true ↔
      let symbolVerifier := relabelProofQueryVerifier
        (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl hK inputPoint
          (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits
          shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint)
        (structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis)
      let mixedVerifier := symbolQueryLift symbolVerifier hbits
      binaryAcceptLocal mixedVerifier hA () R answers := by
  let symbolVerifier := relabelProofQueryVerifier
    (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint
      (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint)
    (structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis)
  let mixedVerifier := symbolQueryLift symbolVerifier hbits
  let balanced : SharedBinaryEncoderCircuit
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
    structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis
      hh4 hl hK hL inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound
      nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
  let inputChecks : SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    andDecisionFamilySharedCircuit
      (fun j => binaryInputCheckSharedCircuit mixedVerifier hA () R j)
  let codeChecks : SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    andDecisionFamilySharedCircuit
      (fun j => binaryCodeCheckSharedCircuit mixedVerifier () R j)
  have hcompatible : ∀ j, mixedAnswerCompatible
      (symbolQueryTarget (symbolVerifier.query () R j))
      (binaryMixedAnswer mixedVerifier hA () R answers j) := by
    simpa [mixedVerifier, symbolQueryLift] using
      (binaryMixedAnswer_mixedAnswerCompatible mixedVerifier hA () R answers)
  have hmixed :
      mixedVerifier.acceptLocal () R
          (fun j => binaryMixedAnswer mixedVerifier hA () R answers j) ↔
        symbolVerifier.acceptLocal () R (fun j =>
          mixedSymbolAnswer hbits
            (binaryMixedAnswer mixedVerifier hA () R answers j)) := by
    change ((∀ j, mixedAnswerCompatible
        (symbolQueryTarget (symbolVerifier.query () R j))
        (binaryMixedAnswer mixedVerifier hA () R answers j)) ∧ _) ↔ _
    exact and_iff_right hcompatible
  have hbalanced (view :
      Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L) →
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
      balanced.evalOutputs (symbolWordBits view) 0 = true ↔
        symbolVerifier.acceptLocal () R view := by
    change
      (structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis hh4 hl hK hL
          inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
          direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).evalOutputs
          (symbolWordBits view) 0 = true ↔ _
    exact
      structuredPhysicalFullBalancedLocalSharedCircuitTiled_eval_eq_true_iff_acceptLocal
        w L (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK hL inputPoint hbits shiftHeight
        nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment
        constraint R hAssignmentMargin hConstraintMargin hProximityMargin hh hdir view
  have hinputChecks :
      inputChecks.evalOutputs (fun p => eccFinTwoToBool (answers p)) 0 = true ↔
        ∀ j, (binaryInputCheckSharedCircuit mixedVerifier hA () R j).evalOutputs
          (fun p => eccFinTwoToBool (answers p)) 0 = true := by
    change
      (andDecisionFamilySharedCircuit
          (fun j => binaryInputCheckSharedCircuit mixedVerifier hA () R j)).evalOutputs
          (fun p => eccFinTwoToBool (answers p)) 0 = true ↔ _
    exact andDecisionFamilySharedCircuit_eval_eq_true_iff _ _
  have hcodeChecks :
      codeChecks.evalOutputs (fun p => eccFinTwoToBool (answers p)) 0 = true ↔
        ∀ j, (binaryCodeCheckSharedCircuit mixedVerifier () R j).evalOutputs
          (fun p => eccFinTwoToBool (answers p)) 0 = true := by
    change
      (andDecisionFamilySharedCircuit
          (fun j => binaryCodeCheckSharedCircuit mixedVerifier () R j)).evalOutputs
          (fun p => eccFinTwoToBool (answers p)) 0 = true ↔ _
    exact andDecisionFamilySharedCircuit_eval_eq_true_iff _ _
  change
    (compose
      (parallel
        (compose (binaryMixedSymbolSharedCircuit mixedVerifier hA () R) balanced)
        (compose (parallel inputChecks codeChecks) andGateSharedCircuit))
      andGateSharedCircuit).evalOutputs
      (fun p => eccFinTwoToBool (answers p)) 0 = true ↔
        binaryAcceptLocal mixedVerifier hA () R answers
  rw [parallelDecisionAnd_eval_eq_true_iff,
    compose_evalOutputs, binaryMixedSymbolSharedCircuit_eval mixedVerifier hA hbits,
    hbalanced,
    ← hmixed,
    parallelDecisionAnd_eval_eq_true_iff,
    hinputChecks, hcodeChecks]
  constructor
  · rintro ⟨haccept, hinput, hcode⟩
    exact ⟨haccept,
      fun j => (binaryInputCheckSharedCircuit_eval_eq_true_iff
        mixedVerifier hA () R answers j).mp (hinput j),
      fun j => (binaryCodeCheckSharedCircuit_eval_eq_true_iff
        mixedVerifier () R answers j).mp (hcode j)⟩
  · rintro ⟨haccept, hinput, hcode⟩
    exact ⟨haccept,
      fun j => (binaryInputCheckSharedCircuit_eval_eq_true_iff
        mixedVerifier hA () R answers j).mpr (hinput j),
      fun j => (binaryCodeCheckSharedCircuit_eval_eq_true_iff
        mixedVerifier () R answers j).mpr (hcode j)⟩

/-- The binary local circuit costs at most the balanced circuit, plus the input-check family,
plus the code-check family, plus two conjunction gates. -/
theorem structuredPhysicalFullBinaryLocalSharedCircuitTiled_size_le
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (hA : 0 < Fintype.card (proofOracleSlot l (n + 1)) * f)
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
    (R : GeneralTestRandom F Y l n h pivot) :
    (structuredPhysicalFullBinaryLocalSharedCircuitTiled w L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK hL inputPoint hbits hA shiftHeight
        nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment
        constraint R).size ≤
      (structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis hh4 hl hK hL
        inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
        direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).size +
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
          (3 * (Fintype.card (proofOracleSlot l (n + 1)) * f +
            eccBlockLength (Fintype.card (proofOracleSlot l (n + 1)) * f)) + 1) +
        balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L + 1) +
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
          (spielmanECCFamily.circuitExpansion *
              (Fintype.card (proofOracleSlot l (n + 1)) * f) +
            3 * eccBlockLength (Fintype.card (proofOracleSlot l (n + 1)) * f) + 1) +
        balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L + 1) + 2 := by
  let symbolVerifier := relabelProofQueryVerifier
    (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint
      (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint)
    (structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis)
  let mixedVerifier := symbolQueryLift symbolVerifier hbits
  let balanced : SharedBinaryEncoderCircuit
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
    structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis
      hh4 hl hK hL inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound
      nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
  let inputChecks : SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    andDecisionFamilySharedCircuit
      (fun j => binaryInputCheckSharedCircuit mixedVerifier hA () R j)
  let codeChecks : SharedBinaryEncoderCircuit
      (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    andDecisionFamilySharedCircuit
      (fun j => binaryCodeCheckSharedCircuit mixedVerifier () R j)
  have hinput : inputChecks.size ≤
      balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
          (3 * (Fintype.card (proofOracleSlot l (n + 1)) * f +
            eccBlockLength (Fintype.card (proofOracleSlot l (n + 1)) * f)) + 1) +
        balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro j
    exact binaryInputCheckSharedCircuit_size_le mixedVerifier hA () R j
  have hcode : codeChecks.size ≤
      balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
          (spielmanECCFamily.circuitExpansion *
              (Fintype.card (proofOracleSlot l (n + 1)) * f) +
            3 * eccBlockLength (Fintype.card (proofOracleSlot l (n + 1)) * f) + 1) +
        balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L + 1 := by
    apply andDecisionFamilySharedCircuit_size_le
    intro j
    exact binaryCodeCheckSharedCircuit_size_le mixedVerifier () R j
  have hbalancedSize : balanced.size =
      (structuredPhysicalFullBalancedLocalSharedCircuitTiled w L basis hh4 hl hK hL
        inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
        direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).size := rfl
  change
    (compose
      (parallel
        (compose (binaryMixedSymbolSharedCircuit mixedVerifier hA () R) balanced)
        (compose (parallel inputChecks codeChecks) andGateSharedCircuit))
      andGateSharedCircuit).size ≤ _
  rw [← hbalancedSize]
  simp only [compose_size, parallel_size, andGateSharedCircuit_size,
    binaryMixedSymbolSharedCircuit_size]
  omega

/-- Closed-form gate bound for the binary local circuit: the balanced bound
`structuredPhysicalFullBalancedLocalCircuitCost` plus the explicit costs of the input checks and
Spielman codeword checks over all `balancedQueryCount` blocks. -/
def structuredPhysicalFullBinaryLocalCircuitCost
    (w L : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (psi1 : MvPolynomial (Fin 4) F) : ℕ :=
  structuredPhysicalFullBalancedLocalCircuitCost w L (l := l) (n := n) (h := h)
      basis hh4 psi1 +
    (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
        (3 * (Fintype.card (proofOracleSlot l (n + 1)) * f +
          eccBlockLength (Fintype.card (proofOracleSlot l (n + 1)) * f)) + 1) +
      balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L + 1) +
    (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L *
        (spielmanECCFamily.circuitExpansion *
            (Fintype.card (proofOracleSlot l (n + 1)) * f) +
          3 * eccBlockLength (Fintype.card (proofOracleSlot l (n + 1)) * f) + 1) +
      balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L + 1) + 2

/-- The binary local circuit has at most `structuredPhysicalFullBinaryLocalCircuitCost` gates. -/
theorem structuredPhysicalFullBinaryLocalSharedCircuitTiled_size_le_cost
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (hA : 0 < Fintype.card (proofOracleSlot l (n + 1)) * f)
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
    (R : GeneralTestRandom F Y l n h pivot) :
    (structuredPhysicalFullBinaryLocalSharedCircuitTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK hL inputPoint hbits hA shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment
      constraint R).size ≤
      structuredPhysicalFullBinaryLocalCircuitCost w L (l := l) (n := n) (h := h)
        basis hh4 psi1 := by
  have hBinary := structuredPhysicalFullBinaryLocalSharedCircuitTiled_size_le
    w L (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK hL inputPoint hbits hA shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment constraint R
  have hBalanced := structuredPhysicalFullBalancedLocalSharedCircuitTiled_size_le
    w L (F := F) (Y := Y) (K := K) (n := n) (h := h) basis hh4 hl hK hL inputPoint
    hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
    nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
  unfold structuredPhysicalFullBinaryLocalCircuitCost
  omega

end

end
end PCP.BGHSV05
