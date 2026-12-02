import UniqueGames.KMS.Raw.Machine
import PCP.BGHSV05.Machine.Universal.TwoTape

/-!
# KMS: universal-table machine for one cloud hit

Given raw constraint maps `c` and Boolean indicator vectors `A B` on `Fin n` (the two color
clouds), an ordered pair `(a, b)` is a *hit* when `A a`, `B b` and `c` accepts `(a, b)`
(`rawCloudScanHit?`). This file realizes that three-step test as a five-state two-tape
`UniversalMachineTable`: the left and right tapes hold the bits `A a` and `B b`, while `c` and the
pair are fixed in the transition table. The main result,
`rawCloudHitUniversalRun_three_accept_iff`, says the table accepts after three steps exactly on a
hit. The scan over all ordered pairs is in `UniqueGames.KMS.Raw.CloudFold`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

/-- The state of index `i < 5` of the cloud-hit table: `0` start, `1` left bit read, `2` right bit
read, `3` accept, `4` reject. -/
def rawCloudHitState (i : ℕ) (hi : i < 5) : Fin 5 :=
  ⟨i, hi⟩

/-- Transition of the cloud-hit table for `c` and `pair`: state `0` moves to `1` on a left bit
`true`, state `1` moves to `2` on a right bit `true`, state `2` moves to `3` if `c` accepts the
pair, and every failed test moves to the reject state `4`. Tapes are rewritten unchanged and heads
stay put. -/
def rawCloudHitUniversalTransition
    {n t : ℕ} (c : RawConstraintMaps n t) (pair : RawCloudScanPair n)
    (state : Fin 5) (left right : Bool) : UniversalTableTransition 5 :=
  let next : Fin 5 :=
    if state.val = 0 then
      if left then rawCloudHitState 1 (by omega) else rawCloudHitState 4 (by omega)
    else if state.val = 1 then
      if right then rawCloudHitState 2 (by omega) else rawCloudHitState 4 (by omega)
    else if state.val = 2 then
      if rawConstraintMapsAccepts? c pair.left pair.right then
        rawCloudHitState 3 (by omega)
      else rawCloudHitState 4 (by omega)
    else state
  { nextState := next
    writeLeft := left
    writeRight := right
    moveLeft := .stay
    moveRight := .stay }

/-- The five-state universal table that accepts exactly when `pair` is a hit for `c` and the two
cube bits on its tapes. -/
def rawCloudHitUniversalTable
    {n t : ℕ} (c : RawConstraintMaps n t) (pair : RawCloudScanPair n) :
    UniversalMachineTable :=
  { stateCount := 5
    startState := rawCloudHitState 0 (by omega)
    acceptState := rawCloudHitState 3 (by omega)
    transition := rawCloudHitUniversalTransition c pair }

/-- Loading `A pair.left` on the left tape and `B pair.right` on the right tape, the cloud-hit table
is in its accept state after three steps iff `rawCloudScanHit? c A B pair = true`. -/
theorem rawCloudHitUniversalRun_three_accept_iff
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (pair : RawCloudScanPair n) :
    (universalTableRun (rawCloudHitUniversalTable c pair) 3
      (UniversalTableConfig.load (rawCloudHitUniversalTable c pair)
        [A pair.left] [B pair.right])).state =
        (rawCloudHitUniversalTable c pair).acceptState ↔
      rawCloudScanHit? c A B pair = true := by
  by_cases hleft : A pair.left = true
  · by_cases hright : B pair.right = true
    · simp [rawCloudHitUniversalTable, rawCloudHitUniversalTransition, rawCloudHitState,
        UniversalTableConfig.load, universalTableRun, universalTableStep, universalMove,
        universalLoadTape, rawCloudScanHit?, hleft, hright]
    · simp [rawCloudHitUniversalTable, rawCloudHitUniversalTransition, rawCloudHitState,
        UniversalTableConfig.load, universalTableRun, universalTableStep, universalMove,
        universalLoadTape, rawCloudScanHit?, hleft, hright]
  · simp [rawCloudHitUniversalTable, rawCloudHitUniversalTransition, rawCloudHitState,
      UniversalTableConfig.load, universalTableRun, universalTableStep, universalMove,
      universalLoadTape, rawCloudScanHit?, hleft]

end ComputationalEncoding
end UniqueGames.KMS
