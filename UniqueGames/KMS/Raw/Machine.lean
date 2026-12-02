import UniqueGames.KMS.Raw.Conflict
import UniqueGames.KMS.SourceCheck.Card.Machine
import UniqueGames.KMS.SourceCheck.Thinness.Stream
import PCP.BGHSV05.Spec.Operational

/-!
# KMS: step semantics of the relation-table evaluator

This file gives finite transition-system semantics for the evaluator that computes the relation
table of the Khot–Minzer–Safra (KMS) reduction (Section 4 of the paper) from a raw 3-Lin
source table. The relation table is the set of fixed-width words encoding ordered pairs of
output vertices `((x, A), (y, B))` whose candidates `x, y` carry a constraint and whose cube
labels `A, B` contain no pair of colours accepted by it.

Each machine consists of a state type, a one-step function, its iterate `...Run` for a given
number of steps, and an initial state. The theorems say that the run of an explicit length
halts with the value of the corresponding functional evaluator, and bound that length by the
work bounds of `UniqueGames.KMS.Raw.SourceRuntime`.

* The outer scan (`rawCandidatePairScanStep`) visits the slots (pairs of candidates and pairs
  of cube labels) in order; one transition evaluates one whole slot.
* `rawCloudMicroScanStep` and `rawAcceptedPairSlotStep` refine a single slot into
  constant-size steps: constraint selection, then the cloud-compatibility scan.
* `rawDirectRelationTableStep` puts the checks of the source promises (three variables per
  equation, pairwise intersections of size at most one, degree five) in front of the scan.

## Main results

* `rawValidatedRelationTableMachineRun_initial_eq_validated_relation_table`: the scan machine
  computes `encodedLocalCharacteristicBLCRelationTableFromRawScan`.
* `rawDirectRelationTableRun_initial_eq_direct` and
  `rawDirectRelationTableTransitionCount_le_workAt`: the machine started on raw source bits
  computes `encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect` within
  `rawDirectRelationTableMachineWorkAt ell k m` transitions.
* `rawAcceptedPairSlotRun_initial_eq_word_of_valid`: the refined single-slot machine computes
  the slot's word in `rawAcceptedPairSlotTransitionCount ell` steps.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open DKKMS.ThreeLin
open PCP.BGHSV05
open ExecutableCandidateEnumeration
open ExecutableColorEncoding
open ExecutableRowReduction
open ExecutableSourceEncoding
open SourceEncoding
open TransitiveColoring

/-- One slot of the outer scan: an ordered pair of raw candidates together with an ordered pair
of cube labels in `{0,1}^(2^ell)`. -/
structure RawCandidatePairScanSlot (m ell k : ℕ) where
  leftCandidate : RawCandidateCode m k
  rightCandidate : RawCandidateCode m k
  leftCube : Boolean.BooleanCube (2 ^ ell)
  rightCube : Boolean.BooleanCube (2 ^ ell)

/-- A fixed-width output word: a Boolean string of the bit width of an ordered pair of output
vertices of the instance bundled from the source table `T`. -/
abbrev RawCandidatePairScanWord
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :=
  Fin (localCharacteristicBLCOrderedPairBitWidth
    (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool

/-- The list of all slots in scan order: left candidate, right candidate, left cube label, right
cube label, each ranging over `rawCandidateCodes` resp. `rawCubeCodes`. -/
noncomputable def rawCandidatePairScanSlots
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    List (RawCandidatePairScanSlot m ell k) := by
  let candidates := rawCandidateCodes (ell := ell) (k := k) T
  let cubes := rawCubeCodes ell
  exact candidates.flatMap (fun leftCandidate =>
    candidates.flatMap (fun rightCandidate =>
      cubes.flatMap (fun leftCube =>
        cubes.map (fun rightCube =>
          { leftCandidate := leftCandidate
            rightCandidate := rightCandidate
            leftCube := leftCube
            rightCube := rightCube }))))

/-- The word emitted by one slot, or `none` if the slot emits nothing; this is
`rawCandidatePairWordFromRawScanCanonical?` applied to the slot's four components. -/
noncomputable def rawCandidatePairScanSlotWord
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (slot : RawCandidatePairScanSlot m ell k) :
    Option (RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree) :=
  rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
    slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube

/-- Filtering the slot list through `rawCandidatePairScanSlotWord` gives the canonical word list
`rawCandidatePairWordsFromRawScanCanonical?`. -/
theorem rawCandidatePairScanSlots_filterMap_eq_words
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    (rawCandidatePairScanSlots (ell := ell) (k := k) T).filterMap
        (rawCandidatePairScanSlotWord (ell := ell) T hcard hthin hdegree) =
      rawCandidatePairWordsFromRawScanCanonical? (ell := ell) T hcard hthin hdegree := by
  simp only [rawCandidatePairScanSlots, rawCandidatePairWordsFromRawScanCanonical?,
    rawCandidatePairScanSlotWord, List.filterMap_flatMap, List.filterMap_map]
  rfl

/-- States of the outer scan: `running slots emittedRev` holds the remaining slots and the words
emitted so far in reverse order; `halted words` holds the final word list. -/
inductive RawCandidatePairScanState
    {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell k : ℕ) where
  | running : List (RawCandidatePairScanSlot m ell k) →
      List (RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree) →
      RawCandidatePairScanState T hcard hthin hdegree ell k
  | halted : List (RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree) →
      RawCandidatePairScanState T hcard hthin hdegree ell k

/-- One transition of the outer scan: evaluate the next slot and prepend its word, if any, to
the reversed output; on an empty slot list, halt with the output in order. -/
noncomputable def rawCandidatePairScanStep
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    RawCandidatePairScanState T hcard hthin hdegree ell k →
      RawCandidatePairScanState T hcard hthin hdegree ell k
  | .running [] emittedRev => .halted emittedRev.reverse
  | .running (slot :: remaining) emittedRev =>
      .running remaining
        (match rawCandidatePairScanSlotWord (ell := ell) T hcard hthin hdegree slot with
        | none => emittedRev
        | some word => word :: emittedRev)
  | .halted emitted => .halted emitted

/-- The outer scan iterated for the given number of steps. -/
noncomputable def rawCandidatePairScanRun
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    ℕ → RawCandidatePairScanState T hcard hthin hdegree ell k →
      RawCandidatePairScanState T hcard hthin hdegree ell k
  | 0, state => state
  | steps + 1, state =>
      rawCandidatePairScanRun T hcard hthin hdegree hell steps
        (rawCandidatePairScanStep (ell := ell) T hcard hthin hdegree state)

/-- The initial state of the outer scan: all slots remaining, nothing emitted. -/
noncomputable def rawCandidatePairScanInitial
    {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell k : ℕ) :
    RawCandidatePairScanState T hcard hthin hdegree ell k :=
  .running (rawCandidatePairScanSlots (ell := ell) (k := k) T) []

theorem rawCandidatePairScanRun_length_succ_running
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (slots : List (RawCandidatePairScanSlot m ell k))
    (emittedRev : List (RawCandidatePairScanWord (ell := ell) (k := k)
      T hcard hthin hdegree)) :
    rawCandidatePairScanRun T hcard hthin hdegree hell (slots.length + 1)
        (.running slots emittedRev) =
      .halted (emittedRev.reverse ++
        slots.filterMap (rawCandidatePairScanSlotWord (ell := ell) T hcard hthin hdegree)) := by
  induction slots generalizing emittedRev with
  | nil => simp [rawCandidatePairScanRun, rawCandidatePairScanStep]
  | cons slot slots ih =>
      cases hword : rawCandidatePairScanSlotWord (ell := ell) T hcard hthin hdegree slot with
      | none =>
          simp [rawCandidatePairScanRun, rawCandidatePairScanStep, hword, ih]
      | some word =>
          simp [rawCandidatePairScanRun, rawCandidatePairScanStep, hword, ih]

/-- Run for one step more than the number of slots, the outer scan halts with
`rawCandidatePairWordsFromRawScanCanonical?`. -/
theorem rawCandidatePairScanRun_initial_eq_words
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    rawCandidatePairScanRun T hcard hthin hdegree hell
        ((rawCandidatePairScanSlots (ell := ell) (k := k) T).length + 1)
        (rawCandidatePairScanInitial T hcard hthin hdegree ell k) =
      .halted (rawCandidatePairWordsFromRawScanCanonical? (ell := ell) T hcard hthin hdegree) := by
  rw [rawCandidatePairScanInitial, rawCandidatePairScanRun_length_succ_running]
  simpa using rawCandidatePairScanSlots_filterMap_eq_words (ell := ell) T hcard hthin hdegree

theorem rawCandidatePairScanSlots_length_eq_work
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    (rawCandidatePairScanSlots (ell := ell) (k := k) T).length =
      rawCandidatePairScanWork (ell := ell) (k := k) T := by
  simp [rawCandidatePairScanSlots, rawCandidatePairScanWork]
  ring

/-- The number of transitions of the outer scan: one per slot, plus the halting step. -/
noncomputable def rawCandidatePairScanTransitionCount
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) : ℕ :=
  (rawCandidatePairScanSlots (ell := ell) (k := k) T).length + 1

theorem rawCandidatePairScanTransitionCount_eq_work_add_one
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairScanTransitionCount (ell := ell) (k := k) T =
      rawCandidatePairScanWork (ell := ell) (k := k) T + 1 := by
  simp [rawCandidatePairScanTransitionCount,
    rawCandidatePairScanSlots_length_eq_work T]

theorem rawCandidatePairScanTransitionCount_le_slotMachineWorkAt
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairScanTransitionCount (ell := ell) (k := k) T ≤
      rawCandidatePairSlotMachineWorkAt ell k m + 1 := by
  rw [rawCandidatePairScanTransitionCount_eq_work_add_one]
  calc
    rawCandidatePairScanWork (ell := ell) (k := k) T + 1 ≤
        rawCandidatePairSlotMachineWork (ell := ell) (k := k) T + 1 :=
      Nat.add_le_add_right
        (rawCandidatePairScanWork_le_slotMachineWork (ell := ell) (k := k) T) 1
    _ ≤ rawCandidatePairSlotMachineWorkAt ell k m + 1 :=
      Nat.add_le_add_right
        (rawCandidatePairSlotMachineWork_le_at (ell := ell) (k := k) T) 1

/-- An ordered pair of colours `(left, right)` in `Fin n`, as visited by the cloud scan. -/
structure RawCloudScanPair (n : ℕ) where
  left : Fin n
  right : Fin n

/-- All ordered pairs in `Fin n × Fin n`, with the left colour as the major index. -/
def rawCloudScanPairs (n : ℕ) : List (RawCloudScanPair n) :=
  ExecutableSourceEncoding.Raw.finList n |>.flatMap (fun left =>
    (ExecutableSourceEncoding.Raw.finList n).map (fun right =>
      { left := left, right := right }))

/-- Whether a pair witnesses compatibility of the clouds `A` and `B`: `left ∈ A`, `right ∈ B`,
and the constraint `c` accepts `(left, right)`. -/
def rawCloudScanHit?
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) : Bool :=
  A pair.left && B pair.right &&
    rawConstraintMapsAccepts? c pair.left pair.right

/-- States of the three-step machine evaluating `rawCloudScanHit?` on one pair: test the left
bit, test the right bit, test the constraint, or halted with the answer. -/
inductive RawCloudHitState
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) where
  | start : RawCloudHitState c A B pair
  | checkRight : RawCloudHitState c A B pair
  | checkAccept : RawCloudHitState c A B pair
  | halted : Bool → RawCloudHitState c A B pair

/-- One transition of the single-pair hit machine; it halts with `false` as soon as a test
fails. -/
def rawCloudHitStep
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) :
    RawCloudHitState c A B pair → RawCloudHitState c A B pair
  | .start =>
      if A pair.left then .checkRight else .halted false
  | .checkRight =>
      if B pair.right then .checkAccept else .halted false
  | .checkAccept =>
      .halted (rawConstraintMapsAccepts? c pair.left pair.right)
  | .halted result => .halted result

/-- The single-pair hit machine iterated for the given number of steps. -/
def rawCloudHitRun
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) :
    ℕ → RawCloudHitState c A B pair → RawCloudHitState c A B pair
  | 0, state => state
  | steps + 1, state => rawCloudHitRun c A B pair steps (rawCloudHitStep c A B pair state)

/-- The initial state of the single-pair hit machine. -/
def rawCloudHitInitial
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) :
    RawCloudHitState c A B pair :=
  .start

/-- The single-pair hit machine halts with `rawCloudScanHit?` within three steps. -/
theorem rawCloudHitRun_three_initial_eq_hit
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) :
      rawCloudHitRun c A B pair 3 (rawCloudHitInitial c A B pair) =
      .halted (rawCloudScanHit? c A B pair) := by
  by_cases hleft : A pair.left = true
  · by_cases hright : B pair.right = true
    · simp [rawCloudHitRun, rawCloudHitInitial, rawCloudHitStep, rawCloudScanHit?,
        hleft, hright]
    · simp [rawCloudHitRun, rawCloudHitInitial, rawCloudHitStep, rawCloudScanHit?,
        hleft, hright]
  · simp [rawCloudHitRun, rawCloudHitInitial, rawCloudHitStep, rawCloudScanHit?, hleft]

/-- Some pair is a hit iff the clouds are compatible in the sense of `rawCloudCompatible?`. -/
theorem rawCloudScanPairs_any_hit_eq_rawCloudCompatible?
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
      (rawCloudScanPairs n).any (rawCloudScanHit? c A B) =
      rawCloudCompatible? c A B := by
  apply Bool.eq_iff_iff.2
  simp [rawCloudScanPairs, rawCloudScanHit?, rawCloudCompatible?, Function.comp_def]
  constructor
  · rintro ⟨a, haList, b, hbList, ⟨ha, hb⟩, hab⟩
    exact ⟨a, haList, ha, b, hbList, hb, hab⟩
  · rintro ⟨a, haList, ha, b, hbList, hb, hab⟩
    exact ⟨a, haList, b, hbList, ⟨ha, hb⟩, hab⟩

/-- States of the cloud scan with one transition per pair: `running pairs found` holds the
remaining pairs and whether a hit has been seen. -/
inductive RawCloudScanState
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) where
  | running : List (RawCloudScanPair n) → Bool →
      RawCloudScanState c A B
  | halted : Bool → RawCloudScanState c A B

/-- One transition of the cloud scan: test the next pair and accumulate the result by `||`. -/
def rawCloudScanStep
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    RawCloudScanState c A B → RawCloudScanState c A B
  | .running [] found => .halted found
  | .running (pair :: remaining) found =>
      .running remaining (found || rawCloudScanHit? c A B pair)
  | .halted found => .halted found

/-- The cloud scan iterated for the given number of steps. -/
def rawCloudScanRun
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    ℕ → RawCloudScanState c A B → RawCloudScanState c A B
  | 0, state => state
  | steps + 1, state => rawCloudScanRun c A B steps (rawCloudScanStep c A B state)

/-- The initial state of the cloud scan: all `n * n` pairs remaining, no hit found. -/
def rawCloudScanInitial
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) : RawCloudScanState c A B :=
  .running (rawCloudScanPairs n) false

theorem rawCloudScanRun_length_succ_running
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n)
    (pairs : List (RawCloudScanPair n)) (found : Bool) :
    rawCloudScanRun c A B (pairs.length + 1) (.running pairs found) =
      .halted (found || pairs.any (rawCloudScanHit? c A B)) := by
  induction pairs generalizing found with
  | nil => simp [rawCloudScanRun, rawCloudScanStep]
  | cons pair pairs ih =>
      simp [rawCloudScanRun, rawCloudScanStep, ih, Bool.or_assoc]

/-- Run for one step more than the number of pairs, the cloud scan halts with
`rawCloudCompatible? c A B`. -/
theorem rawCloudScanRun_initial_eq_rawCloudCompatible?
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    rawCloudScanRun c A B ((rawCloudScanPairs n).length + 1)
        (rawCloudScanInitial c A B) =
      .halted (rawCloudCompatible? c A B) := by
  rw [rawCloudScanInitial, rawCloudScanRun_length_succ_running]
  simpa using rawCloudScanPairs_any_hit_eq_rawCloudCompatible? c A B

theorem rawCloudScanFinList_length (n : ℕ) :
    (ExecutableSourceEncoding.Raw.finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ExecutableSourceEncoding.Raw.finList, ih]

theorem rawCloudScanPairs_length (n : ℕ) :
    (rawCloudScanPairs n).length = n * n := by
  simp [rawCloudScanPairs, rawCloudScanFinList_length]

/-- The number of transitions of the cloud scan over `Fin (2^ell)`: one per pair, plus the
halting step. -/
def rawCloudScanTransitionCount (ell : ℕ) : ℕ :=
  (rawCloudScanPairs (2 ^ ell)).length + 1

theorem rawCloudScanTransitionCount_eq_work_add_one (ell : ℕ) :
    rawCloudScanTransitionCount ell = cloudCompatibilityScanWorkAt ell + 1 := by
  simp [rawCloudScanTransitionCount, rawCloudScanPairs_length,
    cloudCompatibilityScanWorkAt, pow_two]

theorem rawCloudScanTransitionCount_le_two_mul_workAt (ell : ℕ) :
    rawCloudScanTransitionCount ell ≤ 2 * cloudCompatibilityScanWorkAt ell := by
  rw [rawCloudScanTransitionCount_eq_work_add_one]
  have hwork : 1 ≤ cloudCompatibilityScanWorkAt ell := by
    change 1 ≤ (2 ^ ell) ^ 2
    exact Nat.one_le_pow _ _ (by positivity)
  omega

/-- States of the cloud scan with three transitions per pair, one for each of the tests
performed by `rawCloudHitStep`. Each state carries the remaining pairs and the accumulated
answer; the intermediate states also carry the current pair and the bits read so far. -/
inductive RawCloudMicroScanState
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) where
  | scanning : List (RawCloudScanPair n) → Bool →
      RawCloudMicroScanState c A B
  | checkRight : List (RawCloudScanPair n) → Bool →
      RawCloudScanPair n → Bool → RawCloudMicroScanState c A B
  | checkAccept : List (RawCloudScanPair n) → Bool →
      RawCloudScanPair n → Bool → Bool → RawCloudMicroScanState c A B
  | halted : Bool → RawCloudMicroScanState c A B

/-- One transition of the three-steps-per-pair cloud scan. The constraint is consulted only
when both cloud bits are set. -/
def rawCloudMicroScanStep
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    RawCloudMicroScanState c A B → RawCloudMicroScanState c A B
  | .scanning [] found => .halted found
  | .scanning (pair :: remaining) found =>
      .checkRight remaining found pair (A pair.left)
  | .checkRight remaining found pair leftBit =>
      .checkAccept remaining found pair leftBit
        (if leftBit then B pair.right else false)
  | .checkAccept remaining found pair leftBit rightBit =>
      .scanning remaining
        (if leftBit && rightBit then
          found || rawConstraintMapsAccepts? c pair.left pair.right
        else found)
  | .halted found => .halted found

/-- The three-steps-per-pair cloud scan iterated for the given number of steps. -/
def rawCloudMicroScanRun
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    ℕ → RawCloudMicroScanState c A B → RawCloudMicroScanState c A B
  | 0, state => state
  | steps + 1, state =>
      rawCloudMicroScanRun c A B steps (rawCloudMicroScanStep c A B state)

/-- The initial state of the three-steps-per-pair cloud scan. -/
def rawCloudMicroScanInitial
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) : RawCloudMicroScanState c A B :=
  .scanning (rawCloudScanPairs n) false

theorem rawCloudMicroScanRun_add
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (a b : ℕ)
    (state : RawCloudMicroScanState c A B) :
    rawCloudMicroScanRun c A B (a + b) state =
      rawCloudMicroScanRun c A B b
        (rawCloudMicroScanRun c A B a state) := by
  induction a generalizing state with
  | zero => simp [rawCloudMicroScanRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawCloudMicroScanRun] using
        ih (state := rawCloudMicroScanStep c A B state)

theorem rawCloudMicroScanRun_fuel_scanning
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n)
    (pairs : List (RawCloudScanPair n)) (found : Bool) :
    rawCloudMicroScanRun c A B (3 * pairs.length + 1) (.scanning pairs found) =
      .halted (found || pairs.any (rawCloudScanHit? c A B)) := by
  induction pairs generalizing found with
  | nil => simp [rawCloudMicroScanRun, rawCloudMicroScanStep]
  | cons pair pairs ih =>
      simp only [List.length_cons]
      have hfuel : 3 * (pairs.length + 1) + 1 =
          3 + (3 * pairs.length + 1) := by omega
      rw [hfuel, rawCloudMicroScanRun_add]
      by_cases hleft : A pair.left = true
      · by_cases hright : B pair.right = true
        · have hinner :
              rawCloudMicroScanRun c A B 3 (.scanning (pair :: pairs) found) =
                .scanning pairs (found || rawConstraintMapsAccepts? c pair.left pair.right) := by
            simp [rawCloudMicroScanRun, rawCloudMicroScanStep, hleft, hright]
          rw [hinner]
          simpa [rawCloudScanHit?, hleft, hright, Bool.or_assoc] using
            (ih (found := found || rawConstraintMapsAccepts? c pair.left pair.right))
        · have hinner :
              rawCloudMicroScanRun c A B 3 (.scanning (pair :: pairs) found) =
                .scanning pairs found := by
            simp [rawCloudMicroScanRun, rawCloudMicroScanStep, hleft, hright]
          rw [hinner]
          simpa [rawCloudScanHit?, hleft, hright] using (ih (found := found))
      · have hinner :
            rawCloudMicroScanRun c A B 3 (.scanning (pair :: pairs) found) =
              .scanning pairs found := by
          simp [rawCloudMicroScanRun, rawCloudMicroScanStep, hleft]
        rw [hinner]
        simpa [rawCloudScanHit?, hleft] using (ih (found := found))

/-- Run for `3 * (number of pairs) + 1` steps, the three-steps-per-pair cloud scan halts with
`rawCloudCompatible? c A B`. -/
theorem rawCloudMicroScanRun_initial_eq_rawCloudCompatible?
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    rawCloudMicroScanRun c A B (3 * (rawCloudScanPairs n).length + 1)
        (rawCloudMicroScanInitial c A B) =
      .halted (rawCloudCompatible? c A B) := by
  rw [rawCloudMicroScanInitial, rawCloudMicroScanRun_fuel_scanning]
  simpa using rawCloudScanPairs_any_hit_eq_rawCloudCompatible? c A B

/-- The number of transitions of the three-steps-per-pair cloud scan over `Fin (2^ell)`. -/
def rawCloudMicroScanTransitionCount (ell : ℕ) : ℕ :=
  3 * (rawCloudScanPairs (2 ^ ell)).length + 1

theorem rawCloudMicroScanTransitionCount_eq_work_add_one (ell : ℕ) :
    rawCloudMicroScanTransitionCount ell =
      3 * cloudCompatibilityScanWorkAt ell + 1 := by
  simp [rawCloudMicroScanTransitionCount, rawCloudScanPairs_length,
    cloudCompatibilityScanWorkAt, pow_two]

theorem rawCloudMicroScanTransitionCount_le_four_mul_workAt (ell : ℕ) :
    rawCloudMicroScanTransitionCount ell ≤ 4 * cloudCompatibilityScanWorkAt ell := by
  rw [rawCloudMicroScanTransitionCount_eq_work_add_one]
  have hwork : 1 ≤ cloudCompatibilityScanWorkAt ell := by
    change 1 ≤ (2 ^ ell) ^ 2
    exact Nat.one_le_pow _ _ (by positivity)
  omega

/-- States of the machine that selects the constraint between two valid candidates: check for
equal candidates, run the one-to-one rank test, run the two-to-two rank test, build the
corresponding colour tables, or halted with the resulting constraint maps (`none` if the pair
carries no constraint). -/
inductive RawValidCandidateConstraintState
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) where
  | checkDiagonal :
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | checkOneToOne :
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | checkTwoToTwo :
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | evaluateOneToOne :
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | evaluateTwoToTwo
      (hTwoRaw : rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
        rightCandidate.1 rightCandidate.2 = true) :
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | halted : Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) →
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid

/-- One transition of the constraint-selection machine. Equal candidates get the identity
permutation; a pair passing the one-to-one rank test gets the colour permutation
`rawOneToOneColorIndexTable?`; a pair passing the two-to-two rank test gets the two projections
to the common side colours; any other pair gets `none`, as does a pair whose colour tables
fail to build. -/
noncomputable def rawValidCandidateConstraintStep
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid →
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | .checkDiagonal =>
      if rawCandidatePairCodeEq? leftCandidate rightCandidate = true then
        .halted (some (.inl (fun i => i)))
      else
        .checkOneToOne
  | .checkOneToOne =>
      if rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 = true then
        .evaluateOneToOne
      else
        .checkTwoToTwo
  | .checkTwoToTwo =>
      if hTwoRaw : rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 = true then
        .evaluateTwoToTwo hTwoRaw
      else
        .halted none
  | .evaluateOneToOne =>
      let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
        rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
      let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
        rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
      let hleftU : bitsFinset leftCandidate.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
      let hrightU : bitsFinset rightCandidate.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
      let hleftCount :
          (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
      let hrightCount :
          (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
      match rawOneToOneColorIndexTable? T leftCandidate.1 rightCandidate.1
          hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
          hleftCount hrightCount with
      | some rawMap => .halted (some (.inl rawMap))
      | none => .halted none
  | .evaluateTwoToTwo hTwoRaw =>
      let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
        rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
      let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
        rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
      let hleftU : bitsFinset leftCandidate.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
      let hrightU : bitsFinset rightCandidate.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
      let hleftCount :
          (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
      let hrightCount :
          (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
      let hcommonCount :
          (rawTwoToTwoCommonSideColorCodes T leftCandidate.1 rightCandidate.1
            hleftSupport hrightSupport leftCandidate.2 rightCandidate.2).length =
              2 ^ (ell - 1) :=
        rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
          leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
          hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
          hTwoRaw
      match rawTwoToTwoCommonSideColorIndexLeftTable? T leftCandidate.1 rightCandidate.1
          hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
          hleftCount hcommonCount,
          rawTwoToTwoCommonSideColorIndexRightTable? T leftCandidate.1 rightCandidate.1
            hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
            hrightCount hcommonCount with
      | some leftMap, some rightMap => .halted (some (.inr (leftMap, rightMap)))
      | _, _ => .halted none
  | .halted result => .halted result

/-- The constraint-selection machine iterated for the given number of steps. -/
noncomputable def rawValidCandidateConstraintRun
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    ℕ → RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid →
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid
  | 0, state => state
  | steps + 1, state =>
      rawValidCandidateConstraintRun T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid steps
        (rawValidCandidateConstraintStep T hcard hthin hdegree hell leftCandidate rightCandidate
          hleftHeader hleftValid hrightHeader hrightValid state)

/-- The initial state of the constraint-selection machine. -/
def rawValidCandidateConstraintInitial
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid :=
  .checkDiagonal

/-- Within four steps the constraint-selection machine halts with
`rawCandidateConstraintMapsFromScan?`. -/
theorem rawValidCandidateConstraintRun_four_initial_eq_scan
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    rawValidCandidateConstraintRun T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid 4
      (rawValidCandidateConstraintInitial T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid) =
      .halted (rawCandidateConstraintMapsFromScan? (ell := ell) T
        leftCandidate rightCandidate) := by
  by_cases hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate = true
  · simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
      rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
      hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal]
  · by_cases hOneRaw : rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
        rightCandidate.1 rightCandidate.2 = true
    · let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
          rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
      let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
          rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
      let hleftU : bitsFinset leftCandidate.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
      let hrightU : bitsFinset rightCandidate.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
      let hleftCount :
          (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
      let hrightCount :
          (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
      let table := rawOneToOneColorIndexTable? T leftCandidate.1 rightCandidate.1
        hleftSupport hrightSupport leftCandidate.2 rightCandidate.2 hleftCount hrightCount
      cases htable : table with
      | none =>
          simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
            rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
            hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw,
            hleftSupport, hrightSupport, hleftCount, hrightCount, table, htable]
      | some rawMap =>
          simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
            rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
            hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw,
            hleftSupport, hrightSupport, hleftCount, hrightCount, table, htable]
    · by_cases hTwoRaw : rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 = true
      · let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
            rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
        let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
            rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
        let hleftU : bitsFinset leftCandidate.1 ∈
            legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
          (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
        let hrightU : bitsFinset rightCandidate.1 ∈
            legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
          (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
        let hleftCount :
            (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
              2 ^ ell :=
          rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
            leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
        let hrightCount :
            (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
              2 ^ ell :=
          rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
            rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
        let hcommonCount :
            (rawTwoToTwoCommonSideColorCodes T leftCandidate.1 rightCandidate.1
              hleftSupport hrightSupport leftCandidate.2 rightCandidate.2).length =
                2 ^ (ell - 1) :=
          rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
            leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
            hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport hTwoRaw
        let leftTable := rawTwoToTwoCommonSideColorIndexLeftTable? T leftCandidate.1
          rightCandidate.1 hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
          hleftCount hcommonCount
        let rightTable := rawTwoToTwoCommonSideColorIndexRightTable? T leftCandidate.1
          rightCandidate.1 hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
          hrightCount hcommonCount
        cases hleftTable : leftTable with
        | none =>
            cases hrightTable : rightTable with
            | none =>
                simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
                  rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
                  hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw,
                  hTwoRaw, hleftSupport, hrightSupport, hleftCount, hrightCount,
                  hcommonCount, leftTable, rightTable, hleftTable, hrightTable]
            | some rightMap =>
                simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
                  rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
                  hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw,
                  hTwoRaw, hleftSupport, hrightSupport, hleftCount, hrightCount,
                  hcommonCount, leftTable, rightTable, hleftTable, hrightTable]
        | some leftMap =>
            cases hrightTable : rightTable with
            | none =>
                simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
                  rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
                  hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw,
                  hTwoRaw, hleftSupport, hrightSupport, hleftCount, hrightCount,
                  hcommonCount, leftTable, rightTable, hleftTable, hrightTable]
            | some rightMap =>
                simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
                  rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
                  hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw,
                  hTwoRaw, hleftSupport, hrightSupport, hleftCount, hrightCount,
                  hcommonCount, leftTable, rightTable, hleftTable, hrightTable]
      · simp [rawValidCandidateConstraintRun, rawValidCandidateConstraintStep,
          rawValidCandidateConstraintInitial, rawCandidateConstraintMapsFromScan?,
          hleftHeader, hleftValid, hrightHeader, hrightValid, hdiagonal, hOneRaw, hTwoRaw]

/-- The word of the ordered pair `((x, A'), (y, B'))`, where `x, y` are the output vertices
decoded from the two candidates and `A', B'` are the cube labels transported along the
candidates' colour equivalences. A slot emits this word when the clouds are incompatible. -/
noncomputable def rawCandidatePairCanonicalWordWhenNoCloud
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    rawCandidateColorEquivOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    rawCandidateColorEquivOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  exact (canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode
    ((localCharacteristicGlobalBlockVertexEncode I x, permuteCube sourceEquiv leftCube),
      (localCharacteristicGlobalBlockVertexEncode I y, permuteCube targetEquiv rightCube))

/-- States of the cloud phase of one slot, for fixed constraint maps `raw`: the
three-steps-per-pair cloud scan of the two cube labels, or halted with the slot's word. -/
inductive RawCandidatePairCloudState
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) where
  | scanning : RawCloudMicroScanState raw leftCube rightCube →
      RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw
  | halted : Option (RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree) →
      RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw

/-- One transition of the cloud phase: advance the cloud scan; once it halts, emit
`rawCandidatePairCanonicalWordWhenNoCloud` if no hit was found and nothing otherwise. -/
noncomputable def rawCandidatePairCloudStep
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) :
    RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw →
      RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw
  | .scanning (.scanning pairs found) =>
      .scanning (rawCloudMicroScanStep raw leftCube rightCube (.scanning pairs found))
  | .scanning (.checkRight remaining found pair leftBit) =>
      .scanning (rawCloudMicroScanStep raw leftCube rightCube
        (.checkRight remaining found pair leftBit))
  | .scanning (.checkAccept remaining found pair leftBit rightBit) =>
      .scanning (rawCloudMicroScanStep raw leftCube rightCube
        (.checkAccept remaining found pair leftBit rightBit))
  | .scanning (.halted found) =>
      .halted (if found then none else
        some (rawCandidatePairCanonicalWordWhenNoCloud T hcard hthin hdegree
          leftCandidate rightCandidate leftCube rightCube hleftHeader hleftValid
          hrightHeader hrightValid))
  | .halted result => .halted result

/-- The cloud phase of one slot iterated for the given number of steps. -/
noncomputable def rawCandidatePairCloudRun
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) :
    ℕ → RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw →
      RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw
  | 0, state => state
  | steps + 1, state =>
      rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw steps
        (rawCandidatePairCloudStep T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw state)

/-- The initial state of the cloud phase: the cloud scan at its start. -/
noncomputable def rawCandidatePairCloudInitial
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) :
    RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw :=
  .scanning (rawCloudMicroScanInitial raw leftCube rightCube)

theorem rawCandidatePairCloudRun_add
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (a b : ℕ)
    (state : RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw) :
    rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw (a + b) state =
      rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw b
        (rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw a state) := by
  induction a generalizing state with
  | zero => simp [rawCandidatePairCloudRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawCandidatePairCloudRun] using
        ih (state := rawCandidatePairCloudStep T hcard hthin hdegree hell leftCandidate
          rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw state)

theorem rawCandidatePairCloudRun_fuel_scanning
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (pairs : List (RawCloudScanPair (2 ^ ell))) (found : Bool) :
    rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw
      (3 * pairs.length + 2)
      (.scanning (.scanning pairs found)) =
      .halted (if (found || pairs.any (rawCloudScanHit? raw leftCube rightCube)) = true then none else
        some (rawCandidatePairCanonicalWordWhenNoCloud T hcard hthin hdegree
          leftCandidate rightCandidate leftCube rightCube hleftHeader hleftValid
          hrightHeader hrightValid)) := by
  induction pairs generalizing found with
  | nil => simp [rawCandidatePairCloudRun, rawCandidatePairCloudStep, rawCloudMicroScanStep]
  | cons pair pairs ih =>
      simp only [List.length_cons]
      have hfuel : 3 * (pairs.length + 1) + 2 = 3 + (3 * pairs.length + 2) := by omega
      rw [hfuel, rawCandidatePairCloudRun_add]
      by_cases hleft : leftCube pair.left = true
      · by_cases hright : rightCube pair.right = true
        · have hinner :
              rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
                leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw 3
                (.scanning (.scanning (pair :: pairs) found)) =
                .scanning (.scanning pairs
                  (found || rawConstraintMapsAccepts? raw pair.left pair.right)) := by
            simp [rawCandidatePairCloudRun, rawCandidatePairCloudStep, rawCloudMicroScanStep,
              hleft, hright]
          rw [hinner]
          simpa [rawCloudScanHit?, hleft, hright, Bool.or_assoc] using
            (ih (found := found || rawConstraintMapsAccepts? raw pair.left pair.right))
        · have hinner :
              rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
                leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw 3
                (.scanning (.scanning (pair :: pairs) found)) =
                .scanning (.scanning pairs found) := by
            simp [rawCandidatePairCloudRun, rawCandidatePairCloudStep, rawCloudMicroScanStep,
              hleft, hright]
          rw [hinner]
          simpa [rawCloudScanHit?, hleft, hright] using (ih (found := found))
      · have hinner :
            rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
              leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw 3
              (.scanning (.scanning (pair :: pairs) found)) =
              .scanning (.scanning pairs found) := by
          simp [rawCandidatePairCloudRun, rawCandidatePairCloudStep, rawCloudMicroScanStep, hleft]
        rw [hinner]
        simpa [rawCloudScanHit?, hleft] using (ih (found := found))

/-- If the constraint maps of the two candidates are `raw`, the cloud phase run for
`rawCandidatePairCloudTransitionCount ell` steps halts with the slot's word
`rawCandidatePairWordFromRawScanCanonicalOfValid`. -/
theorem rawCandidatePairCloudRun_initial_eq_word_of_eval
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some raw) :
    rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw
      (3 * (rawCloudScanPairs (2 ^ ell)).length + 2)
      (rawCandidatePairCloudInitial T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw) =
      .halted (rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
        leftCandidate rightCandidate leftCube rightCube hleftHeader hleftValid
        hrightHeader hrightValid) := by
  rw [rawCandidatePairCloudInitial, rawCloudMicroScanInitial,
    rawCandidatePairCloudRun_fuel_scanning]
  unfold rawCandidatePairWordFromRawScanCanonicalOfValid
  rw [heval]
  simp only [rawCandidatePairCanonicalWordWhenNoCloud]
  rw [rawCloudScanPairs_any_hit_eq_rawCloudCompatible? raw leftCube rightCube]
  simp

/-- The number of transitions of the cloud phase: the cloud scan plus one emission step. -/
def rawCandidatePairCloudTransitionCount (ell : ℕ) : ℕ :=
  3 * (rawCloudScanPairs (2 ^ ell)).length + 2

theorem rawCandidatePairCloudTransitionCount_eq_micro_add_one (ell : ℕ) :
    rawCandidatePairCloudTransitionCount ell =
      rawCloudMicroScanTransitionCount ell + 1 := by
  simp [rawCandidatePairCloudTransitionCount, rawCloudMicroScanTransitionCount]

theorem rawCandidatePairCloudTransitionCount_le_four_mul_workAt_add_one (ell : ℕ) :
    rawCandidatePairCloudTransitionCount ell ≤
      4 * cloudCompatibilityScanWorkAt ell + 1 := by
  rw [rawCandidatePairCloudTransitionCount_eq_micro_add_one]
  exact Nat.add_le_add_right
    (rawCloudMicroScanTransitionCount_le_four_mul_workAt ell) 1

/-- States of the refined single-slot machine: the constraint-selection phase with a counter
of its remaining steps, the cloud phase for the selected constraint maps, or halted with the
slot's word. -/
inductive RawAcceptedPairSlotState
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) where
  | constraint (remaining : ℕ) :
      RawValidCandidateConstraintState T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid →
      RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
  | cloud {raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))} :
      RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw →
      RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
  | halted : Option (RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree) →
      RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid

/-- One transition of the refined single-slot machine. The constraint phase runs for its fixed
four steps; it then halts with no word if no constraint was selected and enters the cloud phase
otherwise. -/
noncomputable def rawAcceptedPairSlotStep
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid →
      RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
  | .constraint 0 (.halted none) => .halted none
  | .constraint 0 (.halted (some raw)) =>
      .cloud (rawCandidatePairCloudInitial T hcard hthin hdegree hell leftCandidate
        rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw)
  | .constraint 0 state => .constraint 0 state
  | .constraint (remaining + 1) state =>
      .constraint remaining
        (rawValidCandidateConstraintStep T hcard hthin hdegree hell leftCandidate rightCandidate
          hleftHeader hleftValid hrightHeader hrightValid state)
  | .cloud (.scanning state) =>
      match rawCandidatePairCloudStep T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid _
          (.scanning state) with
      | .scanning cloudState => .cloud (.scanning cloudState)
      | .halted result => .halted result
  | .cloud (.halted result) => .halted result
  | .halted result => .halted result

/-- The refined single-slot machine iterated for the given number of steps. -/
noncomputable def rawAcceptedPairSlotRun
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    ℕ → RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid →
      RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
  | 0, state => state
  | steps + 1, state =>
      rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid steps
        (rawAcceptedPairSlotStep T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid state)

/-- The initial state of the refined single-slot machine: the constraint phase with four steps
to run. -/
noncomputable def rawAcceptedPairSlotInitial
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid :=
  .constraint 4
    (rawValidCandidateConstraintInitial T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid)

theorem rawAcceptedPairSlotRun_add
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (a b : ℕ)
    (state : RawAcceptedPairSlotState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid) :
    rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid (a + b) state =
      rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid b
        (rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid a state) := by
  induction a generalizing state with
  | zero => simp [rawAcceptedPairSlotRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawAcceptedPairSlotRun] using
        ih (state := rawAcceptedPairSlotStep T hcard hthin hdegree hell leftCandidate
          rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid state)

theorem rawAcceptedPairSlotRun_halted
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (steps : ℕ) (result : Option (RawCandidatePairScanWord (ell := ell) (k := k)
      T hcard hthin hdegree)) :
    rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid steps (.halted result) =
      .halted result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawAcceptedPairSlotRun, rawAcceptedPairSlotStep] using ih

theorem rawCandidatePairCloudRun_halted
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (steps : ℕ) (result : Option (RawCandidatePairScanWord (ell := ell) (k := k)
      T hcard hthin hdegree)) :
    rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw steps
      (.halted result) = .halted result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawCandidatePairCloudRun, rawCandidatePairCloudStep] using ih

theorem rawAcceptedPairSlotRun_cloud
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (steps : ℕ)
    (state : RawCandidatePairCloudState T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw) :
    rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid (steps + 1) (.cloud state) =
      match rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw (steps + 1) state with
      | .scanning cloudState => .cloud (.scanning cloudState)
      | .halted result => .halted result := by
  induction steps generalizing state with
  | zero =>
      cases state with
      | scanning cloudState => cases cloudState <;> rfl
      | halted result => rfl
  | succ steps ih =>
      cases state with
      | scanning cloudState =>
          change rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
              leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid (steps + 1)
              (rawAcceptedPairSlotStep T hcard hthin hdegree hell leftCandidate rightCandidate
                leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
                (.cloud (.scanning cloudState))) =
            match rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
                leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid _ (steps + 1)
                (rawCandidatePairCloudStep T hcard hthin hdegree hell leftCandidate rightCandidate
                  leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
                  _ (.scanning cloudState)) with
            | .scanning next => .cloud (.scanning next)
            | .halted result => .halted result
          cases hcloud : rawCandidatePairCloudStep T hcard hthin hdegree hell leftCandidate
              rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
              _ (.scanning cloudState) with
          | scanning next =>
              have hstep :
                  rawAcceptedPairSlotStep T hcard hthin hdegree hell leftCandidate rightCandidate
                      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
                      (.cloud (.scanning cloudState)) = .cloud (.scanning next) := by
                simp [rawAcceptedPairSlotStep, hcloud]
              simpa only [hstep, hcloud] using (ih (state := .scanning next))
          | halted result =>
              have hstep :
                  rawAcceptedPairSlotStep T hcard hthin hdegree hell leftCandidate rightCandidate
                      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
                      (.cloud (.scanning cloudState)) = .halted result := by
                simp [rawAcceptedPairSlotStep, hcloud]
              simp only [hstep]
              rw [rawAcceptedPairSlotRun_halted T hcard hthin hdegree hell leftCandidate
                rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
                (steps + 1) result]
              rw [rawCandidatePairCloudRun_halted T hcard hthin hdegree hell leftCandidate
                rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
                _ (steps + 1) result]
      | halted result =>
          simp only [rawAcceptedPairSlotRun, rawAcceptedPairSlotStep,
            rawCandidatePairCloudRun, rawCandidatePairCloudStep]
          rw [rawAcceptedPairSlotRun_halted T hcard hthin hdegree hell leftCandidate
            rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
            steps result]
          rw [rawCandidatePairCloudRun_halted T hcard hthin hdegree hell leftCandidate
            rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
            _ steps result]

/-- The number of transitions of the refined single-slot machine: four constraint steps, one
step into the cloud phase, and the cloud phase. -/
def rawAcceptedPairSlotTransitionCount (ell : ℕ) : ℕ :=
  4 + (1 + rawCandidatePairCloudTransitionCount ell)

theorem rawAcceptedPairSlotTransitionCount_eq_cloud_add_five (ell : ℕ) :
    rawAcceptedPairSlotTransitionCount ell =
      rawCandidatePairCloudTransitionCount ell + 5 := by
  simp [rawAcceptedPairSlotTransitionCount]
  omega

/-- For two valid candidates, the refined single-slot machine run for
`rawAcceptedPairSlotTransitionCount ell` steps halts with the slot's word
`rawCandidatePairWordFromRawScanCanonicalOfValid`. -/
theorem rawAcceptedPairSlotRun_initial_eq_word_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
      leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
      (rawAcceptedPairSlotTransitionCount ell)
      (rawAcceptedPairSlotInitial T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid) =
      .halted (rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
        leftCandidate rightCandidate leftCube rightCube hleftHeader hleftValid
        hrightHeader hrightValid) := by
  classical
  rw [rawAcceptedPairSlotTransitionCount]
  rw [rawAcceptedPairSlotRun_add T hcard hthin hdegree hell leftCandidate rightCandidate
    leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid 4
    (1 + rawCandidatePairCloudTransitionCount ell)]
  have hphase :
      rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
        leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid 4
        (rawAcceptedPairSlotInitial T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid) =
        .constraint 0
          (rawValidCandidateConstraintRun T hcard hthin hdegree hell leftCandidate rightCandidate
            hleftHeader hleftValid hrightHeader hrightValid 4
            (rawValidCandidateConstraintInitial T hcard hthin hdegree hell leftCandidate
              rightCandidate hleftHeader hleftValid hrightHeader hrightValid)) := by
    rfl
  rw [hphase]
  rw [rawValidCandidateConstraintRun_four_initial_eq_scan T hcard hthin hdegree hell
    leftCandidate rightCandidate hleftHeader hleftValid hrightHeader hrightValid]
  rw [rawAcceptedPairSlotRun_add T hcard hthin hdegree hell leftCandidate rightCandidate
    leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid 1
    (rawCandidatePairCloudTransitionCount ell)]
  cases hscan : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate with
  | none =>
      have hhandoff :
          rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
            leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid 1
            (.constraint 0 (.halted none)) = .halted none := by
        rfl
      rw [hhandoff]
      simpa [rawCandidatePairWordFromRawScanCanonicalOfValid, hscan] using
        (rawAcceptedPairSlotRun_halted T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
          (rawCandidatePairCloudTransitionCount ell) none)
  | some raw =>
      have hhandoff :
          rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
            leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid 1
            (.constraint 0 (.halted (some raw))) =
            .cloud (rawCandidatePairCloudInitial T hcard hthin hdegree hell leftCandidate
              rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw) := by
        rfl
      rw [hhandoff]
      have hphaseCloud := rawAcceptedPairSlotRun_cloud T hcard hthin hdegree hell
        leftCandidate rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader
        hrightValid raw (3 * (rawCloudScanPairs (2 ^ ell)).length + 1)
        (rawCandidatePairCloudInitial T hcard hthin hdegree hell leftCandidate rightCandidate
          leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw)
      have hphaseCloud' :
          rawAcceptedPairSlotRun T hcard hthin hdegree hell leftCandidate rightCandidate
            leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid
            (rawCandidatePairCloudTransitionCount ell)
            (.cloud (rawCandidatePairCloudInitial T hcard hthin hdegree hell leftCandidate
              rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw)) =
            match rawCandidatePairCloudRun T hcard hthin hdegree hell leftCandidate rightCandidate
                leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw
                (rawCandidatePairCloudTransitionCount ell)
                (rawCandidatePairCloudInitial T hcard hthin hdegree hell leftCandidate
                  rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader hrightValid raw) with
            | .scanning cloudState => .cloud (.scanning cloudState)
            | .halted result => .halted result := by
        simpa [rawCandidatePairCloudTransitionCount] using hphaseCloud
      rw [hphaseCloud']
      rw [rawCandidatePairCloudTransitionCount]
      rw [rawCandidatePairCloudRun_initial_eq_word_of_eval T hcard hthin hdegree hell
        leftCandidate rightCandidate leftCube rightCube hleftHeader hleftValid hrightHeader
        hrightValid raw hscan]

/-- States of the relation-table machine on a validated source table: the outer scan, or
halted with the relation table as a `Finset` of words. -/
inductive RawValidatedRelationTableMachineState
    {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell k : ℕ) where
  | scanning :
      RawCandidatePairScanState T hcard hthin hdegree ell k →
      RawValidatedRelationTableMachineState T hcard hthin hdegree ell k
  | halted :
      Finset (RawCandidatePairScanWord (ell := ell) (k := k) T hcard hthin hdegree) →
      RawValidatedRelationTableMachineState T hcard hthin hdegree ell k

/-- One transition of the relation-table machine: advance the outer scan; when it halts,
convert its word list to a `Finset`. -/
noncomputable def rawValidatedRelationTableMachineStep
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    RawValidatedRelationTableMachineState T hcard hthin hdegree ell k →
      RawValidatedRelationTableMachineState T hcard hthin hdegree ell k
  | .scanning (.running slots emittedRev) =>
      .scanning (rawCandidatePairScanStep (ell := ell) T hcard hthin hdegree
        (.running slots emittedRev))
  | .scanning (.halted emitted) => .halted emitted.toFinset
  | .halted table => .halted table

/-- The relation-table machine iterated for the given number of steps. -/
noncomputable def rawValidatedRelationTableMachineRun
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    ℕ → RawValidatedRelationTableMachineState T hcard hthin hdegree ell k →
      RawValidatedRelationTableMachineState T hcard hthin hdegree ell k
  | 0, state => state
  | steps + 1, state =>
      rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree steps
        (rawValidatedRelationTableMachineStep (ell := ell) T hcard hthin hdegree state)

/-- The initial state of the relation-table machine: the outer scan at its start. -/
noncomputable def rawValidatedRelationTableMachineInitial
    {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (ell k : ℕ) :
    RawValidatedRelationTableMachineState T hcard hthin hdegree ell k :=
  .scanning (rawCandidatePairScanInitial T hcard hthin hdegree ell k)

theorem rawValidatedRelationTableMachineRun_add
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) (a b : ℕ)
    (state : RawValidatedRelationTableMachineState T hcard hthin hdegree ell k) :
    rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree (a + b) state =
      rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree b
        (rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree a state) := by
  induction a generalizing state with
  | zero => simp [rawValidatedRelationTableMachineRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawValidatedRelationTableMachineRun] using
        ih (state := rawValidatedRelationTableMachineStep (ell := ell) T hcard hthin hdegree state)

theorem rawValidatedRelationTableMachineRun_halted
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) (steps : ℕ)
    (table : Finset (RawCandidatePairScanWord (ell := ell) (k := k)
      T hcard hthin hdegree)) :
    rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree steps
        (.halted table) = .halted table := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawValidatedRelationTableMachineRun, rawValidatedRelationTableMachineStep] using ih

theorem rawValidatedRelationTableMachineRun_length_succ_scanning_running
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (slots : List (RawCandidatePairScanSlot m ell k))
    (emittedRev : List (RawCandidatePairScanWord (ell := ell) (k := k)
      T hcard hthin hdegree)) :
    rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree (slots.length + 1)
        (.scanning (.running slots emittedRev)) =
      .scanning (.halted
        (emittedRev.reverse ++
          slots.filterMap (rawCandidatePairScanSlotWord (ell := ell) T hcard hthin hdegree))) := by
  induction slots generalizing emittedRev with
  | nil =>
      simp [rawValidatedRelationTableMachineRun, rawValidatedRelationTableMachineStep,
        rawCandidatePairScanStep]
  | cons slot slots ih =>
      cases hword : rawCandidatePairScanSlotWord (ell := ell) T hcard hthin hdegree slot with
      | none =>
          simp [rawValidatedRelationTableMachineRun, rawValidatedRelationTableMachineStep,
            rawCandidatePairScanStep, hword, ih]
      | some word =>
          simp [rawValidatedRelationTableMachineRun, rawValidatedRelationTableMachineStep,
            rawCandidatePairScanStep, hword, ih]

/-- The number of transitions of the relation-table machine: the outer scan plus one
conversion step. -/
noncomputable def rawValidatedRelationTableMachineTransitionCount
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) : ℕ :=
  rawCandidatePairScanTransitionCount (ell := ell) (k := k) T + 1

theorem rawValidatedRelationTableMachineTransitionCount_eq_scan_add_one
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T =
    rawCandidatePairScanTransitionCount (ell := ell) (k := k) T + 1 := by
  rfl

theorem rawValidatedRelationTableMachineTransitionCount_le_slotMachineWorkAt_add_two
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T ≤
      rawCandidatePairSlotMachineWorkAt ell k m + 2 := by
  calc
    rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T =
        rawCandidatePairScanTransitionCount (ell := ell) (k := k) T + 1 := rfl
    _ ≤ (rawCandidatePairSlotMachineWorkAt ell k m + 1) + 1 := by
      exact Nat.add_le_add_right
        (rawCandidatePairScanTransitionCount_le_slotMachineWorkAt (ell := ell) (k := k) T) 1
    _ = rawCandidatePairSlotMachineWorkAt ell k m + 2 := by omega

/-- The relation-table machine halts with
`rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical` after
`rawValidatedRelationTableMachineTransitionCount` steps. -/
theorem rawValidatedRelationTableMachineRun_initial_eq_raw_table
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree
        (rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T)
        (rawValidatedRelationTableMachineInitial T hcard hthin hdegree ell k) =
      .halted (rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical (ell := ell) T hcard hthin hdegree) := by
  classical
  rw [rawValidatedRelationTableMachineTransitionCount]
  rw [rawValidatedRelationTableMachineRun_add (ell := ell) T hcard hthin hdegree
    (rawCandidatePairScanTransitionCount (ell := ell) (k := k) T) 1
    (rawValidatedRelationTableMachineInitial T hcard hthin hdegree ell k)]
  have hscan := rawValidatedRelationTableMachineRun_length_succ_scanning_running (ell := ell) T hcard hthin hdegree (rawCandidatePairScanSlots (ell := ell) (k := k) T) []
  have hscan' :
      rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree
          (rawCandidatePairScanTransitionCount (ell := ell) (k := k) T)
          (rawValidatedRelationTableMachineInitial T hcard hthin hdegree ell k) =
        .scanning (.halted (rawCandidatePairWordsFromRawScanCanonical? (ell := ell) T hcard hthin hdegree)) := by
    rw [rawCandidatePairScanSlots_filterMap_eq_words (ell := ell) T hcard hthin hdegree] at hscan
    simpa [rawCandidatePairScanTransitionCount, rawValidatedRelationTableMachineInitial,
      rawCandidatePairScanInitial] using hscan
  rw [hscan']
  simp [rawValidatedRelationTableMachineRun, rawValidatedRelationTableMachineStep,
    rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical,
    rawCandidatePairWordsFromRawScanCanonical?]

/-- The relation-table machine on a validated source table halts with the relation table
`encodedLocalCharacteristicBLCRelationTableFromRawScan` after
`rawValidatedRelationTableMachineTransitionCount` steps. -/
theorem rawValidatedRelationTableMachineRun_initial_eq_validated_relation_table
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree
        (rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T)
        (rawValidatedRelationTableMachineInitial T hcard hthin hdegree ell k) =
      .halted (encodedLocalCharacteristicBLCRelationTableFromRawScan
        T hcard hthin hdegree hell) := by
  calc
    rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree
          (rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T)
          (rawValidatedRelationTableMachineInitial T hcard hthin hdegree ell k) =
        .halted (rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical (ell := ell) T hcard hthin hdegree) :=
      rawValidatedRelationTableMachineRun_initial_eq_raw_table (ell := ell) T hcard hthin hdegree
    _ = .halted (encodedLocalCharacteristicBLCRelationTableFromRawScan
          T hcard hthin hdegree hell) := by
      rw [rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical_eq_scan,
        encodedLocalCharacteristicBLCRelationTableFromRawScan_eq_scan]

/-- States of the machine started on raw source bits: check that each equation has three
variables, check pairwise thinness, check degree five, run the relation-table machine on the
decoded table, or halted. The result is `none` when a check fails, and otherwise the bundled
instance with its relation table. -/
inductive RawDirectRelationTableState (n m ell k : ℕ) where
  | checkCard (bits : Fin (m * (n + 1)) → Bool) :
      RawDirectRelationTableState n m ell k
  | checkThin (bits : Fin (m * (n + 1)) → Bool)
      (hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset
          (ExecutableSourceEncoding.Raw.sourceTableDecode bits) e).card = 3) :
      RawDirectRelationTableState n m ell k
  | checkDegree (bits : Fin (m * (n + 1)) → Bool)
      (hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset
          (ExecutableSourceEncoding.Raw.sourceTableDecode bits) e).card = 3)
      (hthin : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset
          (ExecutableSourceEncoding.Raw.sourceTableDecode bits) e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset
            (ExecutableSourceEncoding.Raw.sourceTableDecode bits) e').card ≤ 1) :
      RawDirectRelationTableState n m ell k
  | scanning (T : ExecutableSourceEncoding.Raw.SourceTable n m)
      (hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
      (hthin : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
      (hdegree : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
      (state : RawValidatedRelationTableMachineState T hcard hthin hdegree ell k) :
      RawDirectRelationTableState n m ell k
  | halted :
      Option (Σ I : BundledThreeLin,
        Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) →
      RawDirectRelationTableState n m ell k

/-- The degree-five check as run by the universal machine: for every variable `i`, the
universal machine on the program of `rawSourceDegreeUniversalTable` with the unary argument
`n - 1 - i` accepts the binary row word within `rawSourceDegreeVariableWork bits i` steps. -/
noncomputable def rawSourceDegreePhysical?
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) : Bool := by
  classical
  exact if h : ∀ i : Fin n, universalMachine
      (universalEncodeProgram
        (universalTableProgram rawSourceDegreeUniversalTable) ++
        universalEncodeWord (universalUnaryNat (n - 1 - i.val)))
      (rawSourceDegreeVariableWork bits i)
      (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).length
      (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).get then
    true
  else
    false

theorem rawSourceDegreePhysical?_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceDegreePhysical? bits = true ↔
      ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true := by
  classical
  unfold rawSourceDegreePhysical?
  split <;> simp_all [rawSourceDegreeVariableUniversalMachine_all_accept_iff]

/-- One transition of the machine started on raw source bits. Each of the three source checks
takes one step and halts with `none` on failure; after them the relation-table machine runs and
its halting table is returned with the bundled instance. -/
noncomputable def rawDirectRelationTableStep
    {n m ell k : ℕ} :
    RawDirectRelationTableState n m ell k → RawDirectRelationTableState n m ell k
  | .checkCard bits =>
      if hcard : rawSourceRowsCardMachineValid? bits = true then
        .checkThin bits
          (ExecutableSourceEncoding.Raw.sourceCardValid_condition bits
            (rawSourceRowsCardMachineValid?_iff bits |>.1 hcard))
      else
        .halted none
  | .checkThin bits hcard =>
      if hthin : rawSourceThinPhysical? bits = true then
        have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true := by
          rw [← rawSourceThinIndexPairs_all_accept_physical_iff bits]
          exact hthin
        .checkDegree bits hcard
          (ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition bits hthinSemantic)
      else
        .halted none
  | .checkDegree bits hcard hthin =>
      if hdegree : rawSourceDegreePhysical? bits = true then
        have hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true := by
          exact (rawSourceDegreePhysical?_iff bits).1 hdegree
        let T := ExecutableSourceEncoding.Raw.sourceTableDecode bits
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈
                ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
          ExecutableSourceEncoding.Raw.sourceDegreeFive_condition bits hdegreeSemantic
        .scanning T hcard hthin hdegree'
          (rawValidatedRelationTableMachineInitial T hcard hthin hdegree' ell k)
      else
        .halted none
  | .scanning T hcard hthin hdegree state =>
      match rawValidatedRelationTableMachineStep (ell := ell) T hcard hthin hdegree state with
      | .scanning next => .scanning T hcard hthin hdegree (.scanning next)
      | .halted table =>
          .halted (some ⟨
            ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree,
            table⟩)
  | .halted result => .halted result

/-- The machine started on raw source bits iterated for the given number of steps. -/
noncomputable def rawDirectRelationTableRun
    {n m ell k : ℕ} :
    ℕ → RawDirectRelationTableState n m ell k → RawDirectRelationTableState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawDirectRelationTableRun steps (rawDirectRelationTableStep state)

/-- The initial state of the machine started on raw source bits. -/
def rawDirectRelationTableInitial
    {n m ell k : ℕ} (bits : Fin (m * (n + 1)) → Bool) :
    RawDirectRelationTableState n m ell k :=
  .checkCard bits

theorem rawDirectRelationTableRun_add
    {n m ell k : ℕ} (a b : ℕ)
    (state : RawDirectRelationTableState n m ell k) :
    rawDirectRelationTableRun (a + b) state =
      rawDirectRelationTableRun b (rawDirectRelationTableRun a state) := by
  induction a generalizing state with
  | zero => simp [rawDirectRelationTableRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawDirectRelationTableRun] using
        ih (state := rawDirectRelationTableStep state)

theorem rawDirectRelationTableRun_halted
    {n m ell k : ℕ} (steps : ℕ)
    (result : Option (Σ I : BundledThreeLin,
      Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool))) :
    rawDirectRelationTableRun steps
        (RawDirectRelationTableState.halted (n := n) (m := m) result) =
      RawDirectRelationTableState.halted (n := n) (m := m) result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawDirectRelationTableRun, rawDirectRelationTableStep] using ih

theorem rawDirectRelationTableRun_scanning
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (scanState : RawCandidatePairScanState T hcard hthin hdegree ell k)
    (steps : ℕ) :
    rawDirectRelationTableRun steps
        (.scanning T hcard hthin hdegree (.scanning scanState)) =
      match rawValidatedRelationTableMachineRun (ell := ell) T hcard hthin hdegree steps
          (.scanning scanState) with
      | .scanning next => .scanning T hcard hthin hdegree (.scanning next)
      | .halted table =>
          .halted (some ⟨
            ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree,
            table⟩) := by
  induction steps generalizing scanState with
  | zero => rfl
  | succ steps ih =>
      cases hstep : rawValidatedRelationTableMachineStep (ell := ell) T hcard hthin hdegree
          (.scanning scanState) with
      | scanning next =>
          simpa [rawDirectRelationTableRun, rawDirectRelationTableStep,
            rawValidatedRelationTableMachineRun, hstep] using
            ih (scanState := next)
      | halted table =>
          rw [rawDirectRelationTableRun, rawDirectRelationTableStep,
            rawValidatedRelationTableMachineRun, hstep]
          rw [rawDirectRelationTableRun_halted]
          rw [rawValidatedRelationTableMachineRun_halted]

/-- The number of transitions of the machine started on raw source bits: `1`, `2` or `3` if the
cardinality, thinness or degree check fails, and otherwise `3` plus the transitions of the
relation-table machine on the decoded table. -/
noncomputable def rawDirectRelationTableTransitionCount
    {n m ell k : ℕ} (bits : Fin (m * (n + 1)) → Bool) : ℕ :=
  if rawSourceRowsCardMachineValid? bits = true then
    if ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true then
      if ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true then
        3 + rawValidatedRelationTableMachineTransitionCount
          (ell := ell) (k := k) (ExecutableSourceEncoding.Raw.sourceTableDecode bits)
      else
        3
    else
      2
    else
      1

/-- For `1 ≤ m`, the machine started on raw source bits halts within
`rawDirectRelationTableMachineWorkAt ell k m` transitions. -/
theorem rawDirectRelationTableTransitionCount_le_workAt
    {n m ell k : ℕ}
    (bits : Fin (m * (n + 1)) → Bool) (hm : 1 ≤ m) :
    rawDirectRelationTableTransitionCount (ell := ell) (k := k) bits ≤
      rawDirectRelationTableMachineWorkAt ell k m := by
  have hmPow : 1 ≤ m ^ 3 := one_le_pow_of_one_le' hm 3
  have hsource : 5 ≤ 11 * m ^ 3 := by omega
  by_cases hcardMachine : rawSourceRowsCardMachineValid? bits = true
  · by_cases hthin : Raw.sourcePairwiseThin? bits = true
    · by_cases hdegree : Raw.sourceDegreeFive? bits = true
      · let T := Raw.sourceTableDecode bits
        have hcount := rawValidatedRelationTableMachineTransitionCount_le_slotMachineWorkAt_add_two
          (ell := ell) (k := k) T
        unfold rawDirectRelationTableTransitionCount
        simp only [hcardMachine, hthin, hdegree, ↓reduceIte]
        have hcount' :
            3 + rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T ≤
              rawCandidatePairSlotMachineWorkAt ell k m + 5 := by
          omega
        dsimp [T] at hcount'
        unfold rawDirectRelationTableMachineWorkAt rawValidatedRelationTableMachineWorkAt
        omega
      · unfold rawDirectRelationTableTransitionCount
        simp [hcardMachine, hthin, hdegree]
        unfold rawDirectRelationTableMachineWorkAt rawValidatedRelationTableMachineWorkAt
        omega
    · unfold rawDirectRelationTableTransitionCount
      simp [hcardMachine, hthin]
      unfold rawDirectRelationTableMachineWorkAt rawValidatedRelationTableMachineWorkAt
      omega
  · unfold rawDirectRelationTableTransitionCount
    simp [hcardMachine]
    unfold rawDirectRelationTableMachineWorkAt rawValidatedRelationTableMachineWorkAt
    omega

/-- The machine started on raw source bits halts with
`encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect` after
`rawDirectRelationTableTransitionCount` steps. -/
theorem rawDirectRelationTableRun_initial_eq_direct
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool) :
    rawDirectRelationTableRun
        (rawDirectRelationTableTransitionCount (ell := ell) (k := k) bits)
        (rawDirectRelationTableInitial bits) =
      .halted (encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect n m ell k hell bits) := by
  classical
  by_cases hcardMachine : rawSourceRowsCardMachineValid? bits = true
  · have hcard : ExecutableSourceEncoding.Raw.sourceCardValid? bits = true :=
      (rawSourceRowsCardMachineValid?_iff bits).1 hcardMachine
    by_cases hthin : ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true
    · have hphysical : rawSourceThinPhysical? bits = true := by
        rw [rawSourceThinIndexPairs_all_accept_physical_iff bits]
        exact hthin
      by_cases hdegree : ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true
      · have hdegreePhysical : rawSourceDegreePhysical? bits = true :=
          (rawSourceDegreePhysical?_iff bits).2 hdegree
        let T := ExecutableSourceEncoding.Raw.sourceTableDecode bits
        let hcard' : ∀ e : Fin m,
            (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
          ExecutableSourceEncoding.Raw.sourceCardValid_condition bits hcard
        let hthin' : ∀ e e' : Fin m, e ≠ e' →
            (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
              ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
          ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition bits hthin
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈
                ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
          ExecutableSourceEncoding.Raw.sourceDegreeFive_condition bits hdegree
        have hpre :
            rawDirectRelationTableRun 3 (rawDirectRelationTableInitial bits) =
              .scanning T hcard' hthin' hdegree'
                (rawValidatedRelationTableMachineInitial T hcard' hthin' hdegree' ell k) := by
          simp [rawDirectRelationTableRun, rawDirectRelationTableStep,
            rawDirectRelationTableInitial, hcardMachine, hphysical, 
            hdegreePhysical, T,
            rawValidatedRelationTableMachineInitial]
        rw [rawDirectRelationTableTransitionCount]
        simp only [hcardMachine, hthin, hdegree, ↓reduceIte]
        rw [rawDirectRelationTableRun_add 3
          (rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T)
          (rawDirectRelationTableInitial bits)]
        rw [hpre]
        rw [rawValidatedRelationTableMachineInitial]
        rw [rawDirectRelationTableRun_scanning T hcard' hthin' hdegree'
          (rawCandidatePairScanInitial T hcard' hthin' hdegree' ell k)
          (rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T)]
        have hscan :
            rawValidatedRelationTableMachineRun (ell := ell) T hcard' hthin' hdegree'
                (rawValidatedRelationTableMachineTransitionCount (ell := ell) (k := k) T)
                (.scanning (rawCandidatePairScanInitial T hcard' hthin' hdegree' ell k)) =
              .halted (encodedLocalCharacteristicBLCRelationTableFromRawScan
                T hcard' hthin' hdegree' hell) := by
          simpa [rawValidatedRelationTableMachineInitial] using
            (rawValidatedRelationTableMachineRun_initial_eq_validated_relation_table
              T hcard' hthin' hdegree' hell)
        rw [hscan]
        simp [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect, T, hcard, hthin,
          hdegree]
      · have hdegreePhysical : ¬ rawSourceDegreePhysical? bits = true := by
          intro h
          apply hdegree
          exact (rawSourceDegreePhysical?_iff bits).1 h
        simp [rawDirectRelationTableTransitionCount, rawDirectRelationTableRun,
          rawDirectRelationTableStep, rawDirectRelationTableInitial, hcardMachine, hcard,
          hphysical, hthin, hdegree, hdegreePhysical,
          encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect]
    · have hphysical : ¬ rawSourceThinPhysical? bits = true := by
        intro h
        apply hthin
        rw [← rawSourceThinIndexPairs_all_accept_physical_iff bits]
        exact h
      simp [rawDirectRelationTableTransitionCount, rawDirectRelationTableRun,
        rawDirectRelationTableStep, rawDirectRelationTableInitial, hcardMachine, hcard, hthin,
        hphysical, encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect]
  · have hcard : ¬ ExecutableSourceEncoding.Raw.sourceCardValid? bits = true := by
      intro h
      exact hcardMachine ((rawSourceRowsCardMachineValid?_iff bits).2 h)
    simp [rawDirectRelationTableTransitionCount, rawDirectRelationTableRun,
      rawDirectRelationTableStep, rawDirectRelationTableInitial, hcardMachine, hcard,
      encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect]

/-- Reading the first `m * (n + 1)` cells of a tape loaded with the source bits returns the
source bits. -/
theorem rawSourceBits_readSegment_loadWord
    {n m : ℕ} {Q : Type*} (qStart : Q) (bits : Fin (m * (n + 1)) → Bool) :
    PCP.BGHSV05.TapeConfig.readSegment
        (PCP.BGHSV05.TapeConfig.loadWord false qStart (List.ofFn bits)) 0
          (m * (n + 1)) = bits := by
  funext i
  simp only [PCP.BGHSV05.TapeConfig.readSegment, PCP.BGHSV05.TapeConfig.loadWord, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  exact List.getElem_ofFn (by simp)

end ComputationalEncoding
end UniqueGames.KMS
