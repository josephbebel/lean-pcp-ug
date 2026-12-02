import UniqueGames.KMS.Raw.CloudMachine
import PCP.BGHSV05.Machine.Universal.Compiler

/-!
# KMS: one-tape scan of the cloud carrier

The cloud test `rawCloudCompatible? c A B` asks whether some ordered pair `(a, b)` has `A a`,
`B b` and `c` accepting `(a, b)`. This file computes it with a one-tape Boolean Turing machine.
The input word lists the ordered pairs in the order of `rawCloudScanPairs n` and contains
`[A a, B b, false]` for each pair; the finite control keeps a pair cursor and the hit bit found so
far, reads the two cube bits, evaluates `c` on the current pair, and moves on.

## Main results
* `rawCloudFoldMachine_run_three_at`: one pair is processed in three transitions.
* `rawCloudFoldMachine_run_initial_eq_rawCloudCompatible?`: after `3 · n² + 1` steps on the full
  input the machine has halted with hit bit `rawCloudCompatible? c A B`.
* `rawCloudFoldUniversalTableRun_initial_accept_iff`: the same statement for the machine compiled
  to a `UniversalMachineTable`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

/-- Control states of the cloud scan. `index` is the cursor into the `n * n` ordered pairs and
`found` the hit bit accumulated so far; `checkRight` and `checkAccept` remember the cube bits already
read for the current pair, and `halted found` is the final state. -/
inductive RawCloudFoldState (n : ℕ) where
  | read (index : Fin (n * n + 1)) (found : Bool)
  | checkRight (index : Fin (n * n + 1)) (found leftBit : Bool)
  | checkAccept (index : Fin (n * n + 1)) (found leftBit rightBit : Bool)
  | halted (found : Bool)
  deriving DecidableEq, Fintype

/-- The ordered pair at position `index` of `rawCloudScanPairs n`. -/
def rawCloudFoldPairAt {n : ℕ} (index : Fin (n * n)) : RawCloudScanPair n :=
  (rawCloudScanPairs n).get ⟨index.val, by rw [rawCloudScanPairs_length]; exact index.isLt⟩

/-- The one-tape scan machine for `c`. In `read` it records the left bit and moves right, in
`checkRight` the right bit, and in `checkAccept` it ORs `leftBit && rightBit && c accepts the pair`
into `found`, skips the separator cell, and advances the cursor. When the cursor reaches `n * n` it
halts with the current hit bit. The tape is never changed. -/
def rawCloudFoldMachine {n t : ℕ} (c : RawConstraintMaps n t) :
    TuringMachine Bool (RawCloudFoldState n) :=
  { δ := fun state cell =>
      match state with
      | .read index found =>
          if h : index.val < n * n then
            (.checkRight index found cell, cell, .right)
          else
            (.halted found, cell, .stay)
      | .checkRight index found leftBit =>
          (.checkAccept index found leftBit cell, cell, .right)
      | .checkAccept index found leftBit rightBit =>
          if h : index.val < n * n then
            let pair := rawCloudFoldPairAt ⟨index.val, h⟩
            let hit := leftBit && rightBit &&
              rawConstraintMapsAccepts? c pair.left pair.right
            (.read ⟨index.val + 1, by omega⟩ (found || hit), cell, .right)
          else
            (.halted found, cell, .stay)
      | .halted found => (.halted found, cell, .stay) }

/-- The input word of the scan: `[A a, B b, false]` for each ordered pair `(a, b)`, in the order of
`rawCloudScanPairs n`. -/
def rawCloudFoldInput {n : ℕ} (A B : Boolean.BooleanCube n) : List Bool :=
  (rawCloudScanPairs n).flatMap (fun pair => [A pair.left, B pair.right, false])

theorem rawCloudFoldInput_length {n : ℕ} (A B : Boolean.BooleanCube n) :
    (rawCloudFoldInput A B).length = 3 * (rawCloudScanPairs n).length := by
  have hflat : ∀ pairs : List (RawCloudScanPair n),
      (pairs.flatMap (fun pair => [A pair.left, B pair.right, false])).length =
        3 * pairs.length := by
    intro pairs
    induction pairs with
    | nil => simp
    | cons pair pairs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        rw [ih]
        omega
  exact hflat (rawCloudScanPairs n)

theorem rawCloudFoldMachine_run_three
    {n t : ℕ} (c : RawConstraintMaps n t) (A B : Boolean.BooleanCube n)
    (index : Fin (n * n + 1)) (hindex : index.val < n * n)
    (found : Bool) (tail : List Bool) :
    TapeConfig.run (rawCloudFoldMachine c) 3
        (TapeConfig.loadWord false (.read index found)
          ([A (rawCloudFoldPairAt ⟨index.val, hindex⟩).left,
            B (rawCloudFoldPairAt ⟨index.val, hindex⟩).right, false] ++ tail)) =
      { tape := (TapeConfig.loadWord false (RawCloudFoldState.read index found)
          ([A (rawCloudFoldPairAt ⟨index.val, hindex⟩).left,
            B (rawCloudFoldPairAt ⟨index.val, hindex⟩).right, false] ++ tail)).tape
        head := 3
        state := .read ⟨index.val + 1, by omega⟩
          (found || (A (rawCloudFoldPairAt ⟨index.val, hindex⟩).left &&
            B (rawCloudFoldPairAt ⟨index.val, hindex⟩).right &&
            rawConstraintMapsAccepts? c
              (rawCloudFoldPairAt ⟨index.val, hindex⟩).left
              (rawCloudFoldPairAt ⟨index.val, hindex⟩).right)) } := by
  simp [rawCloudFoldMachine, rawCloudFoldPairAt, TapeConfig.run, TapeConfig.step,
    TapeConfig.loadWord, TapeConfig.move, hindex]
  funext i
  by_cases hzero : i = 0
  · subst i
    simp
  by_cases hone : i = 1
  · subst i
    simp
  by_cases htwo : i = 2
  · subst i
    simp
  simp [Function.update, hzero, hone, htwo]

theorem rawCloudFoldMachine_run_three_at
    {n t : ℕ} (c : RawConstraintMaps n t) (A B : Boolean.BooleanCube n)
    (index : Fin (n * n + 1)) (hindex : index.val < n * n)
    (found : Bool) (head : ℕ) (tape : ℕ → Bool)
    (hleft : tape head = A (rawCloudFoldPairAt ⟨index.val, hindex⟩).left)
    (hright : tape (head + 1) = B (rawCloudFoldPairAt ⟨index.val, hindex⟩).right) :
    TapeConfig.run (rawCloudFoldMachine c) 3
        { tape := tape
          head := head
          state := RawCloudFoldState.read index found } =
      { tape := tape
        head := head + 3
        state := RawCloudFoldState.read ⟨index.val + 1, by omega⟩
          (found || (A (rawCloudFoldPairAt ⟨index.val, hindex⟩).left &&
            B (rawCloudFoldPairAt ⟨index.val, hindex⟩).right &&
            rawConstraintMapsAccepts? c
              (rawCloudFoldPairAt ⟨index.val, hindex⟩).left
              (rawCloudFoldPairAt ⟨index.val, hindex⟩).right)) } := by
  simp [rawCloudFoldMachine, rawCloudFoldPairAt, TapeConfig.run, TapeConfig.step,
    TapeConfig.move, hindex, hleft, hright]
  funext i
  by_cases hzero : i = head
  · subst i
    have hhead1 : head + 1 ≠ head := by omega
    have hhead1' : head ≠ head + 1 := by omega
    have hhead2 : head + 1 + 1 ≠ head := by omega
    have hhead2' : head ≠ head + 1 + 1 := by omega
    simpa [rawCloudFoldPairAt, Function.update, hhead1, hhead1', hhead2, hhead2'] using
      hleft.symm
  by_cases hone : i = head + 1
  · subst i
    simpa [rawCloudFoldPairAt] using hright.symm
  by_cases htwo : i = head + 2
  · subst i
    have hhead : head + 1 + 1 = head + 2 := by omega
    rw [hhead]
    simp [Function.update]
  simp [Function.update, hzero, hone, htwo]

theorem rawCloudFoldMachine_run_pairs
    {n t : ℕ} (c : RawConstraintMaps n t) (A B : Boolean.BooleanCube n)
    (pairs : List (RawCloudScanPair n)) (tail : List Bool)
    (index : Fin (n * n + 1))
    (hindex : index.val + pairs.length ≤ n * n)
    (hpairs : ∀ (i : ℕ) (hi : i < pairs.length),
      rawCloudFoldPairAt ⟨index.val + i, by omega⟩ = pairs.get ⟨i, hi⟩)
    (found : Bool) (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, tape (head + i) =
      (pairs.flatMap (fun pair => [A pair.left, B pair.right, false]) ++ tail).getD i false) :
    TapeConfig.run (rawCloudFoldMachine c) (3 * pairs.length)
        { tape := tape
          head := head
          state := RawCloudFoldState.read index found } =
      { tape := tape
        head := head + 3 * pairs.length
        state := RawCloudFoldState.read ⟨index.val + pairs.length, by omega⟩
          (found || pairs.any (rawCloudScanHit? c A B)) } := by
  induction pairs generalizing index found head tape with
  | nil => simp
  | cons pair pairs ih =>
      have hindex0 : index.val < n * n := by
        have := hindex
        simp only [List.length_cons] at this
        omega
      have hindex' : (⟨index.val + 1, by omega⟩ : Fin (n * n + 1)).val + pairs.length ≤
          n * n := by
        simp only
        have h := hindex
        simp only [List.length_cons] at h
        omega
      have hpair : rawCloudFoldPairAt ⟨index.val, hindex0⟩ = pair := by
        simpa using hpairs 0 (by simp)
      have hleft : tape head = A (rawCloudFoldPairAt ⟨index.val, hindex0⟩).left := by
        simpa [List.getD_eq_getElem?_getD, hpair] using htape 0
      have hright : tape (head + 1) = B (rawCloudFoldPairAt ⟨index.val, hindex0⟩).right := by
        simpa [List.getD_eq_getElem?_getD, hpair] using htape 1
      have hblock := rawCloudFoldMachine_run_three_at c A B index hindex0 found head tape
        hleft hright
      have htail : ∀ i, tape (head + 3 + i) =
          (pairs.flatMap (fun pair => [A pair.left, B pair.right, false]) ++ tail).getD i false := by
        intro i
        have hget := htape (3 + i)
        simp only [List.flatMap_cons] at hget
        have happend :
            ([A pair.left, B pair.right, false] ++
                pairs.flatMap (fun pair => [A pair.left, B pair.right, false]) ++ tail).getD
                (3 + i) false =
              (pairs.flatMap (fun pair => [A pair.left, B pair.right, false]) ++ tail).getD i false := by
          simpa using List.getD_append_right
            [A pair.left, B pair.right, false]
            (pairs.flatMap (fun pair => [A pair.left, B pair.right, false]) ++ tail)
            false (3 + i) (by simp)
        rw [show head + 3 + i = head + (3 + i) by omega, hget, happend]
      have hpairs' : ∀ (i : ℕ) (hi : i < pairs.length),
          rawCloudFoldPairAt
              ⟨(⟨index.val + 1, by omega⟩ : Fin (n * n + 1)).val + i, by omega⟩ =
            pairs.get ⟨i, hi⟩ := by
        intro i hi
        have hindex'val : index.val + 1 + pairs.length ≤ n * n := by
          simpa using hindex'
        have h := hpairs (i + 1) (by simp only [List.length_cons]; omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      rw [hpair] at hblock
      have hlen : 3 * (List.length (pair :: pairs)) = 3 + 3 * pairs.length := by
        simp [Nat.mul_add, Nat.add_comm]
      rw [hlen, TapeConfig.run_add, hblock]
      simpa [List.length_cons, List.flatMap_cons, Bool.or_assoc, rawCloudScanHit?,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (index := ⟨index.val + 1, by omega⟩) (found :=
          found || rawCloudScanHit? c A B pair) (head := head + 3) (tape := tape)
          hindex' hpairs' (htape := htail)

/-- Started at cursor `0` on `rawCloudFoldInput A B`, the scan machine halts after
`3 * (rawCloudScanPairs n).length + 1` steps in state `halted (rawCloudCompatible? c A B)`, with the
tape unchanged and the head just past the input. -/
theorem rawCloudFoldMachine_run_initial_eq_rawCloudCompatible?
    {n t : ℕ} (c : RawConstraintMaps n t) (A B : Boolean.BooleanCube n) :
    TapeConfig.run (rawCloudFoldMachine c)
        (3 * (rawCloudScanPairs n).length + 1)
        (TapeConfig.loadWord false
          (RawCloudFoldState.read (n := n) ⟨0, by omega⟩ false)
          (rawCloudFoldInput A B)) =
      { tape := (TapeConfig.loadWord false
          (RawCloudFoldState.read (n := n) ⟨0, by omega⟩ false)
          (rawCloudFoldInput A B)).tape
        head := 3 * (rawCloudScanPairs n).length
        state := RawCloudFoldState.halted (rawCloudCompatible? c A B) } := by
  have hindex : (0 : ℕ) + (rawCloudScanPairs n).length ≤ n * n := by
    simp [rawCloudScanPairs_length]
  have hpairs : ∀ (i : ℕ) (hi : i < (rawCloudScanPairs n).length),
      rawCloudFoldPairAt ⟨0 + i, by omega⟩ = (rawCloudScanPairs n).get ⟨i, hi⟩ := by
    intro i hi
    simp [rawCloudFoldPairAt]
  have htape : ∀ i, (TapeConfig.loadWord false
      (RawCloudFoldState.read (n := n) ⟨0, by omega⟩ false)
      (rawCloudFoldInput A B)).tape (0 + i) =
        ((rawCloudScanPairs n).flatMap
          (fun pair : RawCloudScanPair n => [A pair.left, B pair.right, false]) ++ []).getD i false := by
    intro i
    simp [rawCloudFoldInput, TapeConfig.loadWord, List.getD_eq_getElem?_getD]
  have hblocks := rawCloudFoldMachine_run_pairs c A B (rawCloudScanPairs n) []
    ⟨0, by omega⟩ hindex hpairs false 0
      (TapeConfig.loadWord false
        (RawCloudFoldState.read (n := n) ⟨0, by omega⟩ false)
        (rawCloudFoldInput A B)).tape htape
  rw [TapeConfig.run_add]
  simp only [TapeConfig.loadWord]
  simp only [TapeConfig.loadWord] at hblocks
  rw [hblocks]
  simp [rawCloudFoldMachine, TapeConfig.run, TapeConfig.step, TapeConfig.move,
    rawCloudScanPairs_length]
  rw [rawCloudScanPairs_any_hit_eq_rawCloudCompatible?]

/-- The scan machine compiled to a two-tape `UniversalMachineTable` (the right tape is never
written or moved), with accept state the image of `halted true`. -/
noncomputable def rawCloudFoldUniversalTable {n t : ℕ} (c : RawConstraintMaps n t) :
    UniversalMachineTable :=
  let qStart : RawCloudFoldState n := .read ⟨0, by omega⟩ false
  let base := universalTableOfTuringMachine (rawCloudFoldMachine c) qStart
  let e := Fintype.equivFin (RawCloudFoldState n)
  { base with acceptState := e (.halted true) }

/-- The universal-table configuration simulating a scan-machine configuration: the left tape and
head are those of the machine, the right tape is empty, and the state is transported along
`Fintype.equivFin`. -/
noncomputable def rawCloudFoldUniversalConfigOfTape
    {n t : ℕ} (c : RawConstraintMaps n t)
    (config : TapeConfig Bool (RawCloudFoldState n)) :
    UniversalTableConfig (rawCloudFoldUniversalTable c) :=
  let e := Fintype.equivFin (RawCloudFoldState n)
  { leftTape := config.tape
    rightTape := universalLoadTape []
    leftHead := config.head
    rightHead := 0
    state := e config.state }

theorem rawCloudFoldUniversalTableStep_of_tape
    {n t : ℕ} (c : RawConstraintMaps n t)
    (config : TapeConfig Bool (RawCloudFoldState n)) :
    universalTableStep (rawCloudFoldUniversalConfigOfTape c config) =
      rawCloudFoldUniversalConfigOfTape c (TapeConfig.step (rawCloudFoldMachine c) config) := by
  simp only [universalTableStep, rawCloudFoldUniversalConfigOfTape,
    rawCloudFoldUniversalTable, universalTableOfTuringMachine, TapeConfig.step,
    universalMove, TapeConfig.move]
  simp only [Equiv.symm_apply_apply, Function.update_eq_self]
  rfl

theorem rawCloudFoldUniversalTableRun_of_tape
    {n t : ℕ} (c : RawConstraintMaps n t) (steps : ℕ)
    (config : TapeConfig Bool (RawCloudFoldState n)) :
    universalTableRun (rawCloudFoldUniversalTable c) steps
        (rawCloudFoldUniversalConfigOfTape c config) =
      rawCloudFoldUniversalConfigOfTape c
        (TapeConfig.run (rawCloudFoldMachine c) steps config) := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      rw [universalTableRun, rawCloudFoldUniversalTableStep_of_tape, ih]
      rfl

theorem rawCloudFoldUniversalTableRun_loaded_of_tape
    {n t : ℕ} (c : RawConstraintMaps n t) (w : List Bool) (steps : ℕ) :
    universalTableRun (rawCloudFoldUniversalTable c) steps
        (UniversalTableConfig.load (rawCloudFoldUniversalTable c) w []) =
      rawCloudFoldUniversalConfigOfTape c
        (TapeConfig.run (rawCloudFoldMachine c) steps
          (TapeConfig.loadWord false
            (RawCloudFoldState.read (n := n) ⟨0, by omega⟩ false) w)) := by
  rw [show UniversalTableConfig.load (rawCloudFoldUniversalTable c) w [] =
      rawCloudFoldUniversalConfigOfTape c
        (TapeConfig.loadWord false
          (RawCloudFoldState.read (n := n) ⟨0, by omega⟩ false) w) by rfl]
  exact rawCloudFoldUniversalTableRun_of_tape c steps _

/-- The compiled cloud-scan table, loaded with `rawCloudFoldInput A B`, is in its accept state after
`3 * (rawCloudScanPairs n).length + 1` steps iff `rawCloudCompatible? c A B = true`. -/
theorem rawCloudFoldUniversalTableRun_initial_accept_iff
    {n t : ℕ} (c : RawConstraintMaps n t) (A B : Boolean.BooleanCube n) :
    (universalTableRun (rawCloudFoldUniversalTable c)
        (3 * (rawCloudScanPairs n).length + 1)
        (UniversalTableConfig.load (rawCloudFoldUniversalTable c)
          (rawCloudFoldInput A B) [])).state =
        (rawCloudFoldUniversalTable c).acceptState ↔
      rawCloudCompatible? c A B = true := by
  rw [rawCloudFoldUniversalTableRun_loaded_of_tape]
  rw [rawCloudFoldMachine_run_initial_eq_rawCloudCompatible?]
  simp only [rawCloudFoldUniversalConfigOfTape, rawCloudFoldUniversalTable]
  constructor
  · intro h
    have h' := (Fintype.equivFin (RawCloudFoldState n)).injective h
    injection h' with h'
  · intro h
    exact congrArg (fun b => (Fintype.equivFin (RawCloudFoldState n)) (.halted b)) h

end ComputationalEncoding
end UniqueGames.KMS
