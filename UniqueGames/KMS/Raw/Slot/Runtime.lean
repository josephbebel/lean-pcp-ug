import UniqueGames.KMS.Raw.Slot.Evaluator
import UniqueGames.KMS.Raw.CloudRuntime

/-!
# KMS: the slot runtime

This file composes the constraint phase of `UniqueGames.KMS.Raw.Slot.Evaluator` with the
tape-free cloud scan of `UniqueGames.KMS.Raw.CloudRuntime` into one finite-state evaluation of a
candidate-pair slot. A state holds only decoded wire data, a bounded countdown for the constraint
phase, the raw constraint maps, the cloud-scan control and finally the output word; it holds no
proof about the source table, the validity of the candidates, or color equivalences.

`rawRelationSlotRuntimeRun_initial_eq_rawWord` shows that the runtime halts after
`rawRelationSlotRuntimeTransitionCount buffer` steps with output `rawRelationSlotRuntimeRawWord?
buffer`, and `rawRelationSlotRuntimeRawWord?_eq_rawScan_of_valid_source` identifies that output,
on a valid source, with `rawCandidatePairWordFromRawScan?`.

The output is the raw-coordinate word `rawCandidatePairCodeEncode`. The canonical fixed-width
word of `UniqueGames.KMS.Raw.Slot.Words` has the same width but different coordinates, and
passing from one to the other uses color equivalences that depend on the validity of the
candidates; this is done in `UniqueGames.KMS.Raw.Slot.Canonical`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- The raw-coordinate output word of a slot: header, local table and cube bits of the left and
then the right candidate, of total width `2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)`. -/
abbrev RawRelationSlotRuntimeWord (m ell k : ℕ) :=
  Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool

/-- States of the slot runtime: `constraint remaining state` runs the constraint phase with
`remaining` steps left on its countdown; `cloud buffer raw state` runs the cloud scan for the
constraint maps `raw`; `halted result` holds the output, `none` if the slot emits no word. -/
inductive RawRelationSlotRuntimeState (n m ell k : ℕ) where
  | constraint (remaining : Fin 12)
      (state : RawRelationSlotConstraintState n m ell k) :
      RawRelationSlotRuntimeState n m ell k
  | cloud (buffer : RawRelationSlotWireBuffer n m ell k)
      (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
      (state : RawCloudFoldState (2 ^ ell)) :
      RawRelationSlotRuntimeState n m ell k
  | halted (result : Option (RawRelationSlotRuntimeWord m ell k)) :
      RawRelationSlotRuntimeState n m ell k
  deriving DecidableEq, Fintype

/-- One step of the slot runtime. While the countdown is positive the constraint phase advances.
At countdown `0`, a constraint phase halted with maps `raw` starts the cloud scan at cursor `0`
with hit bit `false`, and any other state halts with `none`. A finished cloud scan halts with
`none` if it found an accepted pair in the two cubes, and with the raw pair word otherwise. -/
noncomputable def rawRelationSlotRuntimeStep
    {n m ell k : ℕ} :
    RawRelationSlotRuntimeState n m ell k →
      RawRelationSlotRuntimeState n m ell k
  | .constraint remaining state =>
      if h : remaining.val = 0 then
        match state with
        | .halted buffer none => .halted none
        | .halted buffer (some raw) =>
            .cloud buffer raw (.read ⟨0, by omega⟩ false)
        | _ => .halted none
      else
        .constraint ⟨remaining.val - 1, by omega⟩
          (rawRelationSlotConstraintStep state)
  | .cloud buffer raw (.halted found) =>
      .halted (if found then none else
        some (rawCandidatePairCodeEncode buffer.slot.leftCandidate buffer.slot.rightCandidate
          buffer.slot.leftCube buffer.slot.rightCube))
  | .cloud buffer raw state =>
      .cloud buffer raw
        (rawCloudFoldControlStep raw buffer.slot.leftCube buffer.slot.rightCube state)
  | .halted result => .halted result

/-- Initial state of the slot runtime: the constraint phase at its first check, with countdown
`11`. -/
noncomputable def rawRelationSlotRuntimeInitial
    {n m ell k : ℕ} (buffer : RawRelationSlotWireBuffer n m ell k) :
    RawRelationSlotRuntimeState n m ell k :=
  .constraint ⟨11, by omega⟩ (rawRelationSlotConstraintInitial buffer)

/-- `steps` iterations of `rawRelationSlotRuntimeStep`. The hypothesis `hell` does not affect the
result. -/
noncomputable def rawRelationSlotRuntimeRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    ℕ → RawRelationSlotRuntimeState n m ell k →
      RawRelationSlotRuntimeState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawRelationSlotRuntimeRun hell steps
        (rawRelationSlotRuntimeStep state)

theorem rawRelationSlotRuntimeRun_add
    {n m ell k : ℕ} (hell : 1 ≤ ell) (a b : ℕ)
    (state : RawRelationSlotRuntimeState n m ell k) :
    rawRelationSlotRuntimeRun hell (a + b) state =
      rawRelationSlotRuntimeRun hell b
        (rawRelationSlotRuntimeRun hell a state) := by
  induction a generalizing state with
  | zero => simp [rawRelationSlotRuntimeRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawRelationSlotRuntimeRun] using
        ih (state := rawRelationSlotRuntimeStep state)

theorem rawRelationSlotRuntimeRun_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (result : Option (RawRelationSlotRuntimeWord m ell k)) :
    rawRelationSlotRuntimeRun hell steps
        (.halted (n := n) (m := m) (ell := ell) (k := k) result) =
      .halted (n := n) (m := m) (ell := ell) (k := k) result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep] using ih

theorem rawRelationSlotRuntimeRun_constraint
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (remaining : Fin 12) (state : RawRelationSlotConstraintState n m ell k)
    (steps : ℕ) (hsteps : steps ≤ remaining.val) :
    rawRelationSlotRuntimeRun hell steps
        (.constraint remaining state) =
      .constraint ⟨remaining.val - steps, by omega⟩
        (rawRelationSlotConstraintRun hell steps state) := by
  induction steps generalizing remaining state with
  | zero =>
      simp only [rawRelationSlotRuntimeRun, rawRelationSlotConstraintRun, Nat.sub_zero]
  | succ steps ih =>
      have hpositive : remaining.val ≠ 0 := by omega
      simp only [rawRelationSlotRuntimeRun]
      simp only [rawRelationSlotRuntimeStep, dite_eq_right hpositive]
      rw [ih (remaining := ⟨remaining.val - 1, by omega⟩)
        (state := rawRelationSlotConstraintStep state) (by
          simp only
          omega)]
      simp [rawRelationSlotConstraintRun, Nat.sub_sub] ; omega

/-- During the cloud scan, `3 * pairs.length` steps process the next `pairs.length` ordered pairs
of the scan, ORing their hits into `found`. -/
theorem rawRelationSlotRuntimeRun_cloud_exact
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (buffer : RawRelationSlotWireBuffer n m ell k)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (pairs : List (RawCloudScanPair (2 ^ ell)))
    (index : Fin ((2 ^ ell) * (2 ^ ell) + 1))
    (hindex : index.val + pairs.length ≤ (2 ^ ell) * (2 ^ ell))
    (hpairs : ∀ (i : ℕ) (hi : i < pairs.length),
      rawCloudFoldPairAt ⟨index.val + i, by omega⟩ = pairs.get ⟨i, hi⟩)
    (found : Bool) :
    rawRelationSlotRuntimeRun hell (3 * pairs.length)
        (.cloud buffer raw (.read index found)) =
      .cloud buffer raw
        (.read ⟨index.val + pairs.length, by omega⟩
          (found || pairs.any (rawCloudScanHit? raw buffer.slot.leftCube buffer.slot.rightCube))) := by
  induction pairs generalizing index found with
  | nil =>
      have hindex' :
          (⟨index.val + 0, by omega⟩ : Fin ((2 ^ ell) * (2 ^ ell) + 1)) = index := by
        apply Fin.ext
        simp
      simp only [List.length_nil, Nat.mul_zero, List.any_nil, Bool.or_false,
        rawRelationSlotRuntimeRun]
      rw [hindex']
  | cons pair pairs ih =>
      have hindex0 : index.val < (2 ^ ell) * (2 ^ ell) := by
        have h := hindex
        simp only [List.length_cons] at h
        omega
      have hindex' :
          (⟨index.val + 1, by omega⟩ : Fin ((2 ^ ell) * (2 ^ ell) + 1)).val + pairs.length ≤
            (2 ^ ell) * (2 ^ ell) := by
        simp only
        have h := hindex
        simp only [List.length_cons] at h
        omega
      have hpairs' : ∀ (i : ℕ) (hi : i < pairs.length),
          rawCloudFoldPairAt
              ⟨(⟨index.val + 1, by omega⟩ : Fin ((2 ^ ell) * (2 ^ ell) + 1)).val + i, by omega⟩ =
            pairs.get ⟨i, hi⟩ := by
        intro i hi
        have h := hpairs (i + 1) (by simp only [List.length_cons]; omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      have hpair : rawCloudFoldPairAt ⟨index.val, hindex0⟩ = pair := by
        simpa using hpairs 0 (by simp)
      have hblock :
          rawRelationSlotRuntimeRun hell 3
              (.cloud buffer raw (.read index found)) =
            .cloud buffer raw
              (.read ⟨index.val + 1, by omega⟩
                (found ||
                  (buffer.slot.leftCube (rawCloudFoldPairAt ⟨index.val, hindex0⟩).left &&
                    buffer.slot.rightCube (rawCloudFoldPairAt ⟨index.val, hindex0⟩).right &&
                    rawConstraintMapsAccepts? raw
                      (rawCloudFoldPairAt ⟨index.val, hindex0⟩).left
                      (rawCloudFoldPairAt ⟨index.val, hindex0⟩).right))) := by
        simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep,
          rawCloudFoldControlStep, hindex0]
      rw [show 3 * (List.length (pair :: pairs)) = 3 + 3 * pairs.length by
        simp [Nat.mul_add, Nat.add_comm],
        rawRelationSlotRuntimeRun_add, hblock, hpair]
      have hrec := ih (index := ⟨index.val + 1, by omega⟩)
        (found := found || rawCloudScanHit? raw buffer.slot.leftCube buffer.slot.rightCube pair)
        hindex' hpairs'
      simpa [rawCloudScanHit?, Bool.or_assoc, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hrec

/-- The number of steps after which the slot runtime halts: `12` if the constraint phase returns
`none`, and `rawCloudMicroScanTransitionCount ell + 13` otherwise. -/
def rawRelationSlotRuntimeTransitionCount
    {n m ell k : ℕ}
    (buffer : RawRelationSlotWireBuffer n m ell k) : ℕ :=
  match rawRelationSlotConstraintResult? buffer with
  | none => 12
  | some _ => rawCloudMicroScanTransitionCount ell + 13

/-- The output of the slot runtime as a function: `none` if the constraint phase rejects or if the
cubes are compatible under the constraint maps (some accepted pair `(a, b)` has `a` in the left
cube and `b` in the right cube), and the raw pair word `rawCandidatePairCodeEncode` otherwise. -/
def rawRelationSlotRuntimeRawWord?
    {n m ell k : ℕ}
    (buffer : RawRelationSlotWireBuffer n m ell k) :
    Option (RawRelationSlotRuntimeWord m ell k) :=
  match rawRelationSlotConstraintResult? buffer with
  | none => none
  | some raw =>
      if rawCloudCompatible? raw buffer.slot.leftCube buffer.slot.rightCube = true then
        none
      else
        some (rawCandidatePairCodeEncode buffer.slot.leftCandidate buffer.slot.rightCandidate
          buffer.slot.leftCube buffer.slot.rightCube)

/-- The slot runtime halts after `rawRelationSlotRuntimeTransitionCount buffer` steps with output
`rawRelationSlotRuntimeRawWord? buffer`. -/
theorem rawRelationSlotRuntimeRun_initial_eq_rawWord
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (buffer : RawRelationSlotWireBuffer n m ell k) :
      rawRelationSlotRuntimeRun hell
        (rawRelationSlotRuntimeTransitionCount buffer)
        (rawRelationSlotRuntimeInitial buffer) =
      .halted (rawRelationSlotRuntimeRawWord? buffer) := by
  classical
  cases hresult : rawRelationSlotConstraintResult? buffer with
  | none =>
      have hcount : rawRelationSlotRuntimeTransitionCount buffer = 12 := by
        simp [rawRelationSlotRuntimeTransitionCount, hresult]
      rw [hcount]
      rw [show (12 : ℕ) = 11 + 1 by omega,
        rawRelationSlotRuntimeRun_add]
      have hconstraint :
          rawRelationSlotRuntimeRun hell 11
              (rawRelationSlotRuntimeInitial buffer) =
            .constraint ⟨0, by omega⟩
              (rawRelationSlotConstraintRun hell 11
                (rawRelationSlotConstraintInitial buffer)) := by
        simpa [rawRelationSlotRuntimeInitial] using
          (rawRelationSlotRuntimeRun_constraint hell
            ⟨11, by omega⟩ (rawRelationSlotConstraintInitial buffer) 11 (by simp))
      rw [hconstraint, rawRelationSlotConstraintRun_initial_eq_result]
      simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep,
        rawRelationSlotRuntimeRawWord?, hresult]
  | some raw =>
      have hcount : rawRelationSlotRuntimeTransitionCount buffer =
          rawCloudMicroScanTransitionCount ell + 13 := by
        simp [rawRelationSlotRuntimeTransitionCount, hresult]
      rw [hcount]
      have hcount : rawCloudMicroScanTransitionCount ell + 13 =
          12 + (rawCloudMicroScanTransitionCount ell + 1) := by omega
      rw [hcount, rawRelationSlotRuntimeRun_add]
      have hprefix :
          rawRelationSlotRuntimeRun hell 12
              (rawRelationSlotRuntimeInitial buffer) =
            .cloud buffer raw (.read ⟨0, by omega⟩ false) := by
        rw [show (12 : ℕ) = 11 + 1 by omega,
          rawRelationSlotRuntimeRun_add]
        have hconstraint :
            rawRelationSlotRuntimeRun hell 11
                (rawRelationSlotRuntimeInitial buffer) =
              .constraint ⟨0, by omega⟩
                (rawRelationSlotConstraintRun hell 11
                  (rawRelationSlotConstraintInitial buffer)) := by
          simpa [rawRelationSlotRuntimeInitial] using
            (rawRelationSlotRuntimeRun_constraint hell
              ⟨11, by omega⟩ (rawRelationSlotConstraintInitial buffer) 11 (by simp))
        rw [hconstraint, rawRelationSlotConstraintRun_initial_eq_result]
        simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep, hresult]
      rw [hprefix]
      have hcloud :
          rawRelationSlotRuntimeRun hell
              (rawCloudMicroScanTransitionCount ell + 1)
              (.cloud buffer raw (.read ⟨0, by omega⟩ false)) =
            .halted (if rawCloudCompatible? raw buffer.slot.leftCube buffer.slot.rightCube = true
              then none
              else some (rawCandidatePairCodeEncode buffer.slot.leftCandidate
                buffer.slot.rightCandidate buffer.slot.leftCube buffer.slot.rightCube)) := by
        have hlen :
            rawCloudMicroScanTransitionCount ell + 1 =
              3 * (rawCloudScanPairs (2 ^ ell)).length + 2 := by
          simp [rawCloudMicroScanTransitionCount]
        rw [hlen, rawRelationSlotRuntimeRun_add]
        have hindex :
            (0 : ℕ) + (rawCloudScanPairs (2 ^ ell)).length ≤
              (2 ^ ell) * (2 ^ ell) := by
          simp [rawCloudScanPairs_length]
        have hpairs : ∀ (i : ℕ) (hi : i < (rawCloudScanPairs (2 ^ ell)).length),
            rawCloudFoldPairAt ⟨0 + i, by omega⟩ =
              (rawCloudScanPairs (2 ^ ell)).get ⟨i, hi⟩ := by
          intro i hi
          simp [rawCloudFoldPairAt]
        have hrun := rawRelationSlotRuntimeRun_cloud_exact hell buffer raw
          (rawCloudScanPairs (2 ^ ell)) ⟨0, by omega⟩ (by simpa using hindex) hpairs false
        rw [hrun]
        have hterminal : ¬ ((2 ^ ell) * (2 ^ ell) < (2 ^ ell) * (2 ^ ell)) := by omega
        simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep,
          rawCloudFoldControlStep, rawCloudScanPairs_length,
          rawCloudScanPairs_any_hit_eq_rawCloudCompatible?]
      rw [hcloud]
      simp [rawRelationSlotRuntimeRawWord?, hresult]

/-- On a source that passes the card, thinness and degree checks, the runtime output for the
decoded slot wire equals `rawCandidatePairWordFromRawScan?` over the decoded source table. -/
theorem rawRelationSlotRuntimeRawWord?_eq_rawScan_of_valid_source
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    rawRelationSlotRuntimeRawWord? (n := n)
        (rawRelationSlotWireDecode
          (n := n)
          (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) =
      rawCandidatePairWordFromRawScan? (ell := ell) T
        slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube := by
  rw [rawRelationSlotWireDecode_input source slot]
  unfold rawRelationSlotRuntimeRawWord?
  unfold rawRelationSlotConstraintResult?
  unfold rawCandidatePairWordFromRawScan?
  simp [hcardMachine, hthinPhysical, hdegreePhysical,
    RawRelationSlotWireBuffer.slot]
  rfl

end
end ComputationalEncoding
end UniqueGames.KMS
