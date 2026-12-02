import UniqueGames.KMS.Raw.Slot.Wire
import PCP.BGHSV05.Machine.Universal.Compiler
import PCP.BGHSV05.Spec.Operational

/-!
# KMS: decoding the slot wire and the constraint phase

This file decodes the slot wire of `UniqueGames.KMS.Raw.Slot.Wire` into its seven fields
(`rawRelationSlotWireDecode`, with `rawRelationSlotWireDecode_input` showing that decoding
inverts the wire encoding) and gives a finite-state control for the constraint phase of a slot.
That phase checks the source bits (three variables per equation, pairwise thinness, every
variable of degree five), the headers and local block spans of both candidates, and then selects
the constraint type: diagonal, 1-to-1 or 2-to-2. `rawRelationSlotConstraintRun_initial_eq_result`
shows that the control halts within 11 steps with `rawRelationSlotConstraintResult?`, the
constraint maps of `rawCandidateConstraintMapsFromScan?` on a valid source.

The states store only the decoded bits and a phase tag, and no proof about the source table or
the candidates. The last transition evaluates `rawRelationSlotConstraintResult?` in one step, so
this file does not account for the cost of computing the constraint maps.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- A decoded slot wire: the `m * (n + 1)` source bits, the header and local characteristic table
of the left and of the right candidate, and the two cube labels. -/
structure RawRelationSlotWireBuffer (n m ell k : ℕ) where
  sourceBits : Fin (m * (n + 1)) → Bool
  leftSourceBits : Fin m → Bool
  leftLocalBits : LocalSubspaceBitString k
  rightSourceBits : Fin m → Bool
  rightLocalBits : LocalSubspaceBitString k
  leftCube : Boolean.BooleanCube (2 ^ ell)
  rightCube : Boolean.BooleanCube (2 ^ ell)
  deriving DecidableEq

noncomputable instance rawRelationSlotWireBufferFintype
    {n m ell k : ℕ} : Fintype (RawRelationSlotWireBuffer n m ell k) :=
  Fintype.ofInjective
    (fun buffer =>
      (buffer.sourceBits, buffer.leftSourceBits, buffer.leftLocalBits,
        buffer.rightSourceBits, buffer.rightLocalBits, buffer.leftCube, buffer.rightCube))
    (by
      intro a b h
      cases a
      cases b
      simp_all [Prod.ext_iff])

/-- The candidate-pair slot recorded in a buffer: everything except the source bits. -/
def RawRelationSlotWireBuffer.slot
    {n m ell k : ℕ} (buffer : RawRelationSlotWireBuffer n m ell k) :
    RawCandidatePairScanSlot m ell k :=
  { leftCandidate := (buffer.leftSourceBits, buffer.leftLocalBits)
    rightCandidate := (buffer.rightSourceBits, buffer.rightLocalBits)
    leftCube := buffer.leftCube
    rightCube := buffer.rightCube }

/-- The source-bit field of a slot wire: cells `0` to `m * (n + 1) - 1`. -/
def rawRelationSlotWireSourceBits
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    Fin (m * (n + 1)) → Bool := fun i =>
  bits ⟨i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) ≤ rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact hi.trans_le hL⟩

/-- The left candidate's header field of a slot wire: the `m` cells after the source bits. -/
def rawRelationSlotWireLeftHeader
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    Fin m → Bool := fun i =>
  bits ⟨m * (n + 1) + i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) + m ≤ rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact (Nat.add_lt_add_left hi (m * (n + 1))).trans_le hL⟩

/-- The left candidate's local-table field of a slot wire: the `2 ^ (3 * k)` cells after the
left header. -/
def rawRelationSlotWireLeftLocal
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    LocalSubspaceBitString k := fun i =>
  bits ⟨m * (n + 1) + m + i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) + m + 2 ^ (3 * k) ≤
        rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact (Nat.add_lt_add_left hi (m * (n + 1) + m)).trans_le hL⟩

/-- The right candidate's header field of a slot wire: the `m` cells after the left local table. -/
def rawRelationSlotWireRightHeader
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    Fin m → Bool := fun i =>
  bits ⟨m * (n + 1) + m + 2 ^ (3 * k) + i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) + m + 2 ^ (3 * k) + m ≤
        rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact (Nat.add_lt_add_left hi (m * (n + 1) + m + 2 ^ (3 * k))).trans_le hL⟩

/-- The right candidate's local-table field of a slot wire: the `2 ^ (3 * k)` cells after the
right header. -/
def rawRelationSlotWireRightLocal
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    LocalSubspaceBitString k := fun i =>
  bits ⟨m * (n + 1) + m + 2 ^ (3 * k) + m + i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) ≤
        rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact (Nat.add_lt_add_left hi (m * (n + 1) + m + 2 ^ (3 * k) + m)).trans_le hL⟩

/-- The left cube field of a slot wire: the `2 ^ ell` cells after the right local table. -/
def rawRelationSlotWireLeftCube
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    Boolean.BooleanCube (2 ^ ell) := fun i =>
  bits ⟨m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) + i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) + 2 ^ ell ≤
        rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact (Nat.add_lt_add_left hi
      (m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k))).trans_le hL⟩

/-- The right cube field of a slot wire: its last `2 ^ ell` cells. -/
def rawRelationSlotWireRightCube
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
    Boolean.BooleanCube (2 ^ ell) := fun i =>
  bits ⟨m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) + 2 ^ ell + i.val, by
    have hi := i.isLt
    have hL : m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) + 2 ^ ell + 2 ^ ell ≤
        rawRelationSlotWireLength n m ell k := by
      simp [rawRelationSlotWireLength, Nat.add_assoc]
    exact (Nat.add_lt_add_left hi
      (m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) + 2 ^ ell)).trans_le hL⟩

/-- Splits a slot wire into its seven fields. -/
def rawRelationSlotWireDecode
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
  RawRelationSlotWireBuffer n m ell k :=
  { sourceBits := rawRelationSlotWireSourceBits bits
    leftSourceBits := rawRelationSlotWireLeftHeader bits
    leftLocalBits := rawRelationSlotWireLeftLocal bits
    rightSourceBits := rawRelationSlotWireRightHeader bits
    rightLocalBits := rawRelationSlotWireRightLocal bits
    leftCube := rawRelationSlotWireLeftCube bits
    rightCube := rawRelationSlotWireRightCube bits }

theorem rawRelationSlotWire_getD_ofFn
    {N : ℕ} (f : Fin N → Bool) (i : Fin N) :
    (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  exact List.getElem_ofFn (by simp)

theorem rawRelationSlotWire_getD_after_prefix
    {W : ℕ} (pre : List Bool) (f : Fin W → Bool) (suffix : List Bool)
    (offset : ℕ) (hoffset : pre.length = offset) (i : Fin W) :
    (pre ++ List.ofFn f ++ suffix).getD (offset + i.val) false = f i := by
  have hprefix : pre.length ≤ offset + i.val := by
    rw [hoffset]
    exact Nat.le_add_right _ _
  rw [show pre ++ List.ofFn f ++ suffix =
      pre ++ (List.ofFn f ++ suffix) by simp [List.append_assoc]]
  rw [List.getD_append_right pre (List.ofFn f ++ suffix) false
    (offset + i.val) hprefix]
  have hindex : offset + i.val - pre.length = i.val := by
    simp [hoffset]
  rw [hindex]
  rw [List.getD_append (List.ofFn f) suffix false i.val (by simp)]
  exact rawRelationSlotWire_getD_ofFn f i

/-- Decoding the slot wire of `source` and `slot` returns `source` and the fields of `slot`. -/
theorem rawRelationSlotWireDecode_input
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k) :
    rawRelationSlotWireDecode
        (fun i => (rawRelationSlotWireInput source slot).getD i.val false) =
      { sourceBits := source
        leftSourceBits := slot.leftCandidate.1
        leftLocalBits := slot.leftCandidate.2
        rightSourceBits := slot.rightCandidate.1
        rightLocalBits := slot.rightCandidate.2
        leftCube := slot.leftCube
        rightCube := slot.rightCube } := by
  cases slot with
  | mk leftCandidate rightCandidate leftCube rightCube =>
      simp only [rawRelationSlotWireDecode]
      congr
      · funext i
        simp only [rawRelationSlotWireSourceBits, rawRelationSlotWireInput, List.append_assoc]
        simpa using
          (rawRelationSlotWire_getD_after_prefix
            ([] : List Bool) source
              (List.ofFn leftCandidate.1 ++ List.ofFn leftCandidate.2 ++
                List.ofFn rightCandidate.1 ++ List.ofFn rightCandidate.2 ++
                List.ofFn leftCube ++ List.ofFn rightCube)
            0 (by simp) i)
      · funext i
        simpa [rawRelationSlotWireLeftHeader, rawRelationSlotWireInput, List.append_assoc,
          Nat.add_assoc] using
          (rawRelationSlotWire_getD_after_prefix
            (List.ofFn source) leftCandidate.1
            (List.ofFn leftCandidate.2 ++ List.ofFn rightCandidate.1 ++
              List.ofFn rightCandidate.2 ++ List.ofFn leftCube ++ List.ofFn rightCube)
            (m * (n + 1)) (by simp) i)
      · funext i
        simpa [rawRelationSlotWireLeftLocal, rawRelationSlotWireInput, List.append_assoc,
          Nat.add_assoc] using
          (rawRelationSlotWire_getD_after_prefix
            (List.ofFn source ++ List.ofFn leftCandidate.1) leftCandidate.2
            (List.ofFn rightCandidate.1 ++ List.ofFn rightCandidate.2 ++
              List.ofFn leftCube ++ List.ofFn rightCube)
            (m * (n + 1) + m) (by simp) i)
      · funext i
        simpa [rawRelationSlotWireRightHeader, rawRelationSlotWireInput, List.append_assoc,
          Nat.add_assoc] using
          (rawRelationSlotWire_getD_after_prefix
            (List.ofFn source ++ List.ofFn leftCandidate.1 ++ List.ofFn leftCandidate.2)
            rightCandidate.1
            (List.ofFn rightCandidate.2 ++ List.ofFn leftCube ++ List.ofFn rightCube)
            (m * (n + 1) + m + 2 ^ (3 * k)) (by simp [Nat.add_assoc]) i)
      · funext i
        simpa [rawRelationSlotWireRightLocal, rawRelationSlotWireInput, List.append_assoc,
          Nat.add_assoc] using
          (rawRelationSlotWire_getD_after_prefix
            (List.ofFn source ++ List.ofFn leftCandidate.1 ++ List.ofFn leftCandidate.2 ++
              List.ofFn rightCandidate.1) rightCandidate.2
            (List.ofFn leftCube ++ List.ofFn rightCube)
            (m * (n + 1) + m + 2 ^ (3 * k) + m) (by simp [Nat.add_assoc]) i)
      · funext i
        simpa [rawRelationSlotWireLeftCube, rawRelationSlotWireInput, List.append_assoc,
          Nat.add_assoc] using
          (rawRelationSlotWire_getD_after_prefix
            (List.ofFn source ++ List.ofFn leftCandidate.1 ++ List.ofFn leftCandidate.2 ++
              List.ofFn rightCandidate.1 ++ List.ofFn rightCandidate.2) leftCube
            (List.ofFn rightCube)
            (m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k))
            (by simp [Nat.add_assoc]) i)
      · funext i
        simp [rawRelationSlotWireRightCube, rawRelationSlotWireInput, List.append_assoc,
          Nat.add_assoc]

/-- The constraint phase of a slot as a function. If the source bits pass the card, thinness and
degree checks, it returns the constraint maps `rawCandidateConstraintMapsFromScan?` of the two
candidates over the decoded source table (`none` when a header, span, rank or color-table check
fails); otherwise it returns `none`. -/
noncomputable def rawRelationSlotConstraintResult?
    {n m ell k : ℕ}
    (buffer : RawRelationSlotWireBuffer n m ell k) :
    Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) := by
  classical
  let bits := buffer.sourceBits
  exact if hcardMachine : rawSourceRowsCardMachineValid? bits = true then
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? bits = true :=
      (rawSourceRowsCardMachineValid?_iff bits).1 hcardMachine
    if hthinPhysical : rawSourceThinPhysical? bits = true then
      have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true := by
        rw [← rawSourceThinIndexPairs_all_accept_physical_iff bits]
        exact hthinPhysical
      if hdegreePhysical : rawSourceDegreePhysical? bits = true then
        let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true :=
          (rawSourceDegreePhysical?_iff bits).1 hdegreePhysical
        let T := ExecutableSourceEncoding.Raw.sourceTableDecode bits
        let hcard' : ∀ e : Fin m,
            (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
          ExecutableSourceEncoding.Raw.sourceCardValid_condition bits hcardSemantic
        let hthin' : ∀ e e' : Fin m, e ≠ e' →
            (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
              ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
          ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition bits hthinSemantic
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈
                ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
          ExecutableSourceEncoding.Raw.sourceDegreeFive_condition bits hdegreeSemantic
        rawCandidateConstraintMapsFromScan? (ell := ell) T
          buffer.slot.leftCandidate buffer.slot.rightCandidate
      else none
    else none
  else none

/-- Control states of the constraint phase. Each non-halted state carries the buffer and names the
check performed next; `halted buffer result` holds the result, `none` for a rejected slot. -/
inductive RawRelationSlotConstraintState (n m ell k : ℕ) where
  | checkCard (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkThin (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkDegree (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkLeftHeader (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkLeftValid (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkRightHeader (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkRightValid (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkDiagonal (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkOneToOne (buffer : RawRelationSlotWireBuffer n m ell k)
  | checkTwoToTwo (buffer : RawRelationSlotWireBuffer n m ell k)
  | evaluateOneToOne (buffer : RawRelationSlotWireBuffer n m ell k)
  | evaluateTwoToTwo (buffer : RawRelationSlotWireBuffer n m ell k)
  | halted (buffer : RawRelationSlotWireBuffer n m ell k)
      (result : Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))))
  deriving DecidableEq, Fintype

/-- One step of the constraint phase. Each check advances to the next phase or halts with `none`.
A diagonal pair (equal candidate codes) halts with the identity map. Otherwise, if the 1-to-1 rank
test passes, or failing that the 2-to-2 rank test, the corresponding evaluation state halts with
`rawRelationSlotConstraintResult? buffer`. Halted states are fixed. -/
noncomputable def rawRelationSlotConstraintStep
    {n m ell k : ℕ} :
    RawRelationSlotConstraintState n m ell k →
      RawRelationSlotConstraintState n m ell k
  | .checkCard buffer =>
      if rawSourceRowsCardMachineValid? buffer.sourceBits = true then
        .checkThin buffer
      else
        .halted buffer none
  | .checkThin buffer =>
      if rawSourceThinPhysical? buffer.sourceBits = true then
        .checkDegree buffer
      else
        .halted buffer none
  | .checkDegree buffer =>
      if rawSourceDegreePhysical? buffer.sourceBits = true then
        .checkLeftHeader buffer
      else
        .halted buffer none
  | .checkLeftHeader buffer =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits
      if rawLegitimateHeader? T k buffer.slot.leftCandidate.1 = true then
        .checkLeftValid buffer
      else
        .halted buffer none
  | .checkLeftValid buffer =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits
      if rawLocalBlockSpanValid? (ell := ell) T buffer.slot.leftCandidate.1
          buffer.slot.leftCandidate.2 = true then
        .checkRightHeader buffer
      else
        .halted buffer none
  | .checkRightHeader buffer =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits
      if rawLegitimateHeader? T k buffer.slot.rightCandidate.1 = true then
        .checkRightValid buffer
      else
        .halted buffer none
  | .checkRightValid buffer =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits
      if rawLocalBlockSpanValid? (ell := ell) T buffer.slot.rightCandidate.1
          buffer.slot.rightCandidate.2 = true then
        .checkDiagonal buffer
      else
        .halted buffer none
  | .checkDiagonal buffer =>
      if rawCandidatePairCodeEq? buffer.slot.leftCandidate buffer.slot.rightCandidate = true then
        .halted buffer (some (.inl (fun i => i)))
      else
        .checkOneToOne buffer
  | .checkOneToOne buffer =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits
      if rawOneToOneRankTestOfCard T buffer.slot.leftCandidate.1 buffer.slot.leftCandidate.2
          buffer.slot.rightCandidate.1 buffer.slot.rightCandidate.2 = true then
        .evaluateOneToOne buffer
      else
        .checkTwoToTwo buffer
  | .checkTwoToTwo buffer =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits
      if rawTwoToTwoRankTestOfCard T buffer.slot.leftCandidate.1 buffer.slot.leftCandidate.2
          buffer.slot.rightCandidate.1 buffer.slot.rightCandidate.2 = true then
        .evaluateTwoToTwo buffer
      else
        .halted buffer none
  | .evaluateOneToOne buffer =>
      .halted buffer (rawRelationSlotConstraintResult? buffer)
  | .evaluateTwoToTwo buffer =>
      .halted buffer (rawRelationSlotConstraintResult? buffer)
  | .halted buffer result => .halted buffer result

/-- Initial state of the constraint phase: the source card check. -/
def rawRelationSlotConstraintInitial
    {n m ell k : ℕ} (buffer : RawRelationSlotWireBuffer n m ell k) :
    RawRelationSlotConstraintState n m ell k :=
  .checkCard buffer

/-- `steps` iterations of `rawRelationSlotConstraintStep`. The hypothesis `hell` does not affect
the result. -/
noncomputable def rawRelationSlotConstraintRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    ℕ → RawRelationSlotConstraintState n m ell k →
      RawRelationSlotConstraintState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawRelationSlotConstraintRun hell steps
        (rawRelationSlotConstraintStep state)

theorem rawRelationSlotConstraintRun_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (buffer : RawRelationSlotWireBuffer n m ell k)
    (result : Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))) :
    rawRelationSlotConstraintRun hell steps (.halted buffer result) =
      .halted buffer result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawRelationSlotConstraintRun, rawRelationSlotConstraintStep] using ih

/-- From the initial state, 11 steps of the constraint phase reach `halted` with the result
`rawRelationSlotConstraintResult? buffer`. -/
theorem rawRelationSlotConstraintRun_initial_eq_result
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (buffer : RawRelationSlotWireBuffer n m ell k) :
    rawRelationSlotConstraintRun hell 11 (rawRelationSlotConstraintInitial buffer) =
      .halted buffer (rawRelationSlotConstraintResult? buffer) := by
  classical
  change rawRelationSlotConstraintRun hell 11
      (RawRelationSlotConstraintState.checkCard buffer) = _
  by_cases hcard : rawSourceRowsCardMachineValid? buffer.sourceBits = true
  · rw [rawRelationSlotConstraintRun]
    simp [rawRelationSlotConstraintStep, hcard]
    by_cases hthin : rawSourceThinPhysical? buffer.sourceBits = true
    · rw [rawRelationSlotConstraintRun]
      simp [rawRelationSlotConstraintStep, hthin]
      by_cases hdegree : rawSourceDegreePhysical? buffer.sourceBits = true
      · rw [rawRelationSlotConstraintRun]
        simp [rawRelationSlotConstraintStep, hdegree]
        by_cases hleftHeader :
            rawLegitimateHeader? (ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits) k
              buffer.slot.leftCandidate.1 = true
        · rw [rawRelationSlotConstraintRun]
          simp [rawRelationSlotConstraintStep, hleftHeader]
          by_cases hleftValid :
              rawLocalBlockSpanValid? (ell := ell)
                (ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits)
                buffer.slot.leftCandidate.1 buffer.slot.leftCandidate.2 = true
          · rw [rawRelationSlotConstraintRun]
            simp [rawRelationSlotConstraintStep, hleftValid]
            by_cases hrightHeader :
                rawLegitimateHeader? (ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits) k
                  buffer.slot.rightCandidate.1 = true
            · rw [rawRelationSlotConstraintRun]
              simp [rawRelationSlotConstraintStep, hrightHeader]
              by_cases hrightValid :
                  rawLocalBlockSpanValid? (ell := ell)
                    (ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits)
                    buffer.slot.rightCandidate.1 buffer.slot.rightCandidate.2 = true
              · rw [rawRelationSlotConstraintRun]
                simp [rawRelationSlotConstraintStep, hrightValid]
                by_cases hdiagonal :
                    rawCandidatePairCodeEq? buffer.slot.leftCandidate
                      buffer.slot.rightCandidate = true
                · rw [rawRelationSlotConstraintRun]
                  simp [rawRelationSlotConstraintStep, hdiagonal]
                  rw [rawRelationSlotConstraintRun_halted]
                  simp [rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
                    hthin, hdegree, hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal]
                · rw [rawRelationSlotConstraintRun]
                  simp [rawRelationSlotConstraintStep, hdiagonal]
                  by_cases hOneRaw :
                      rawOneToOneRankTestOfCard
                        (ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits)
                        buffer.slot.leftCandidate.1 buffer.slot.leftCandidate.2
                        buffer.slot.rightCandidate.1 buffer.slot.rightCandidate.2 = true
                  · rw [rawRelationSlotConstraintRun]
                    simp [rawRelationSlotConstraintStep, hOneRaw]
                    rw [rawRelationSlotConstraintRun]
                    simp [rawRelationSlotConstraintStep, rawRelationSlotConstraintRun,
                      rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
                      hthin, hdegree, hleftHeader, hleftValid, hrightHeader, hrightValid,
                      hdiagonal, hOneRaw]
                  · rw [rawRelationSlotConstraintRun]
                    simp [rawRelationSlotConstraintStep, hOneRaw]
                    by_cases hTwoRaw :
                        rawTwoToTwoRankTestOfCard
                          (ExecutableSourceEncoding.Raw.sourceTableDecode buffer.sourceBits)
                          buffer.slot.leftCandidate.1 buffer.slot.leftCandidate.2
                          buffer.slot.rightCandidate.1 buffer.slot.rightCandidate.2 = true
                    · rw [rawRelationSlotConstraintRun]
                      simp [rawRelationSlotConstraintStep, hTwoRaw]
                      rw [rawRelationSlotConstraintRun]
                      simp [rawRelationSlotConstraintStep, rawRelationSlotConstraintRun,
                        rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
                        hthin, hdegree, hleftHeader, hleftValid, hrightHeader, hrightValid,
                        hdiagonal, hOneRaw, hTwoRaw]
                    · rw [rawRelationSlotConstraintRun]
                      simp [rawRelationSlotConstraintStep, rawRelationSlotConstraintRun, hTwoRaw,
                        rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
                        hthin, hdegree, hleftHeader,
                        hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw]
              · rw [rawRelationSlotConstraintRun]
                simp [rawRelationSlotConstraintStep, hrightValid]
                rw [rawRelationSlotConstraintRun_halted]
                simp [rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
                  hthin, hdegree, hleftHeader, hleftValid, hrightHeader, hrightValid]
            · rw [rawRelationSlotConstraintRun]
              simp [rawRelationSlotConstraintStep, hrightHeader]
              rw [rawRelationSlotConstraintRun_halted]
              simp [rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
                hthin, hdegree, hleftHeader, hrightHeader]
          · rw [rawRelationSlotConstraintRun]
            simp [rawRelationSlotConstraintStep, hleftValid]
            rw [rawRelationSlotConstraintRun_halted]
            simp [rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
              hthin, hdegree, hleftHeader, hleftValid]
        · rw [rawRelationSlotConstraintRun]
          simp [rawRelationSlotConstraintStep, hleftHeader]
          rw [rawRelationSlotConstraintRun_halted]
          simp [rawRelationSlotConstraintResult?, rawCandidateConstraintMapsFromScan?, hcard,
            hthin, hdegree, hleftHeader]
      · rw [rawRelationSlotConstraintRun]
        simp [rawRelationSlotConstraintStep, hdegree]
        rw [rawRelationSlotConstraintRun_halted]
        simp [rawRelationSlotConstraintResult?, hcard, hthin,
          hdegree]
    · rw [rawRelationSlotConstraintRun]
      simp [rawRelationSlotConstraintStep, hthin]
      rw [rawRelationSlotConstraintRun_halted]
      simp [rawRelationSlotConstraintResult?, hcard, hthin]
  · rw [rawRelationSlotConstraintRun]
    simp [rawRelationSlotConstraintStep, hcard]
    rw [rawRelationSlotConstraintRun_halted]
    simp [rawRelationSlotConstraintResult?, hcard]

end
end UniqueGames.KMS.ComputationalEncoding
