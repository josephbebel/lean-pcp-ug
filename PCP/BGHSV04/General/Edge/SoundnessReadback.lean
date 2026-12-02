import PCP.BGHSV04.General.Edge.ShiftBridge
import PCP.BGHSV04.General.PhysicalCompleteness

/-!
# Reading the Edge values back from an arbitrary bundled proof, over a general ambient space

Part of the general-`m` proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. For soundness the decoded
bundled proof is an arbitrary function on `F^m`. Equation (5) is inverted component by component
(`generalEdgeAssignmentOfOracle`, `generalEdgeConstraintOfOracle`) to recover assignment and
constraint tables from it. This file proves the pointwise readback used for the Edge alternative of
Lemma 8.8: the five values the Edge test reads on its two lines are the values of the recovered
tables at the shifted point `S^(⌊i/h⌋+1)(x)` of the paper
(`bundledPhysicalGeneralEdge_values_eq_shifted`).

Unlike `bundledPhysicalEdgeFieldViewLast_eq_paper`, no polynomial family or completeness hypothesis
is used. The only hypothesis on the routing graph is the block-index condition needed at the last
layer, whose successor wraps around to layer `0`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The assignment table recovered from an arbitrary bundled oracle: `A_i(x)` is the assignment
slot `i` of the oracle at `S^{-(⌊i/shiftHeight⌋+1)}(x)`. The extra `+1` in the exponent is the
global relabelling of the last-axis convention. -/
def generalEdgeAssignmentOfOracle
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (oracle : (Fin m → F) → bundledProofAlphabet F l m)
    (i : Fin l) (x : Fin m → F) : F :=
  oracle (leftCyclicShiftIterate (i.1 / shiftHeight + 1) x) (assignmentSlot i)

/-- The constraint table recovered from an arbitrary bundled oracle: `P_{i,j}^{(b)}(x)` is the
constraint slot `(i, j, b)` of the oracle at `S^{-(j+⌊i/shiftHeight⌋+1)}(x)`. The extra `+1` in the
exponent is the global relabelling of the last-axis convention. -/
def generalEdgeConstraintOfOracle
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (oracle : (Fin m → F) → bundledProofAlphabet F l m)
    (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) (x : Fin m → F) : F :=
  oracle (leftCyclicShiftIterate (j.1 + i.1 / shiftHeight + 1) x)
    (constraintSlot i j b)

/-- Every ambient point is the point on its own last-coordinate fiber with its original last
coordinate. -/
theorem lastCoordinateFiberPoint_index_self
    {F : Type*} {n : ℕ} (x : Fin (n + 1) → F) :
    lastCoordinateFiberPoint (lastCoordinateFiberIndex x) (x (Fin.last n)) = x := by
  funext q
  induction q using Fin.lastCases with
  | last => simp [lastCoordinateFiberPoint]
  | cast q => simp [lastCoordinateFiberPoint, lastCoordinateFiberIndex]

/-- Applying the outgoing component's Equation (5) shift to the outgoing Edge query point gives
the shifted ambient point of the current component. -/
theorem bundledPhysicalGeneralEdgeNeighbor_zero_shifted
    {F : Type*} [Field F] {l n shiftHeight : ℕ}
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l,
      (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
        (nextLayer i).1 / shiftHeight % (n + 1) =
          (i.1 / shiftHeight + 1) % (n + 1))
    (i : Fin l) (x : Fin (n + 1) → F) :
    rightCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
        (bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer) (fun _ => 0) i x) =
      rightCyclicShiftIterate (i.1 / shiftHeight + 1) x := by
  have hpoint :
      bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer) (fun _ => 0) i x =
        if (nextLayer i).1 / shiftHeight = i.1 / shiftHeight then x
        else leftCyclicShift x := by
    by_cases hsame : (nextLayer i).1 / shiftHeight = i.1 / shiftHeight
    · simp [bundledPhysicalGeneralEdgeNeighbor, bundledPhysicalEdgeLineFlag, hsame,
        bundledPhysicalAlgebraicEdgePoint_zero]
      exact lastCoordinateFiberPoint_index_self x
    · have hflag : bundledPhysicalEdgeLineFlag shiftHeight nextLayer i = 1 := by
        simp [bundledPhysicalEdgeLineFlag, hsame]
      rw [ite_eq_right hsame]
      simp only [bundledPhysicalGeneralEdgeNeighbor, hflag]
      change bundledPhysicalAlgebraicEdgePoint (lastCoordinateFiberIndex x)
          ((1 : Fin 2), x (Fin.last n) + 0) = leftCyclicShift x
      simp only [add_zero]
      change leftCyclicShift
          (axisLinePoint (Fin.last n) (partitionAxisBase (lastCoordinateFiberIndex x))
            (x (Fin.last n))) = leftCyclicShift x
      rw [← lastCoordinateFiberPoint_eq_axisLinePoint,
        lastCoordinateFiberPoint_index_self]
  rw [hpoint]
  exact edgeLast_outgoing_shift_eq nextLayer i (hnext i) x

/-- Applying the outgoing component's Equation (5) shift to the nudged outgoing Edge query point
gives the structured neighbour of the shifted ambient point of the current component. -/
theorem bundledPhysicalGeneralEdgeNeighbor_one_shifted
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f l n shiftHeight : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l,
      (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
        (nextLayer i).1 / shiftHeight % (n + 1) =
          (i.1 / shiftHeight + 1) % (n + 1))
    (i : Fin l) (x : Fin (n + 1) → F) :
    rightCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
        (bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i x) =
      structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1) x) := by
  let fiber := lastCoordinateFiberIndex x
  let t := x (Fin.last n)
  let c := bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh i
  have hx : lastCoordinateFiberPoint fiber t = x := by
    exact lastCoordinateFiberPoint_index_self x
  have hphysical :
      bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i x =
        if (nextLayer i).1 / shiftHeight = i.1 / shiftHeight then
          lastCoordinateFiberPoint fiber (t + c)
        else leftCyclicShift (lastCoordinateFiberPoint fiber (t + c)) := by
    by_cases hsame : (nextLayer i).1 / shiftHeight = i.1 / shiftHeight
    · simp [bundledPhysicalGeneralEdgeNeighbor, bundledPhysicalEdgeLineFlag, hsame,
        bundledPhysicalAlgebraicEdgePoint_zero, fiber, t, c]
    · have hflag : bundledPhysicalEdgeLineFlag shiftHeight nextLayer i = 1 := by
        simp [bundledPhysicalEdgeLineFlag, hsame]
      rw [ite_eq_right hsame]
      simp only [bundledPhysicalGeneralEdgeNeighbor, hflag]
      change leftCyclicShift
          (axisLinePoint (Fin.last n) (partitionAxisBase (lastCoordinateFiberIndex x))
            (x (Fin.last n) + bundledPhysicalEdgeBasisNudge basis hhf hhh i)) =
        leftCyclicShift (lastCoordinateFiberPoint fiber (t + c))
      apply congrArg leftCyclicShift
      rw [← lastCoordinateFiberPoint_eq_axisLinePoint]
  rw [hphysical]
  calc
    rightCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
        (if (nextLayer i).1 / shiftHeight = i.1 / shiftHeight then
          lastCoordinateFiberPoint fiber (t + c)
        else leftCyclicShift (lastCoordinateFiberPoint fiber (t + c))) =
        rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint fiber (t + c)) :=
      edgeLast_outgoing_shift_eq nextLayer i (hnext i) _
    _ = structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
          (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
            (lastCoordinateFiberPoint fiber t)) := by
      simp only [c, bundledPhysicalEdgeBasisNudge]
      simpa only [lastCoordinateFiberPoint_eq_axisLinePoint] using
        structuredNeighborOneAt_shifted_update_last basis hhf hhh i.1
          (partitionAxisBase fiber) t
    _ = structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
          (rightCyclicShiftIterate (i.1 / shiftHeight + 1) x) := by rw [hx]

/-- **Readback of the Edge values from an arbitrary bundled proof.**

For an arbitrary bundled oracle and a routing graph satisfying the block-index condition `hnext`,
the five values read by the Edge test at `x` (the two stage-zero constraint slots and the
assignment slot at `x`, and the assignment slot of `nextLayer i` at the two neighbour points) are
the `shiftedEdgeValue`s of the recovered tables `generalEdgeConstraintOfOracle` and
`generalEdgeAssignmentOfOracle`. This turns the closeness hypotheses of the Edge alternative of
Lemma 8.8 into the five closeness hypotheses of the Claim 8.3 bound. -/
theorem bundledPhysicalGeneralEdge_values_eq_shifted
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f l n shiftHeight : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l,
      (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
        (nextLayer i).1 / shiftHeight % (n + 1) =
          (i.1 / shiftHeight + 1) % (n + 1))
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (i : Fin l) (x : Fin (n + 1) → F) :
    oracle x (constraintSlot i (0 : Fin (n + 2)) 0) =
        shiftedEdgeValue shiftHeight
          (fun z => generalEdgeConstraintOfOracle shiftHeight oracle z.1 0 0 z.2) (i, x) ∧
      oracle x (constraintSlot i (0 : Fin (n + 2)) 1) =
        shiftedEdgeValue shiftHeight
          (fun z => generalEdgeConstraintOfOracle shiftHeight oracle z.1 0 1 z.2) (i, x) ∧
      oracle x (assignmentSlot i) =
        shiftedEdgeValue shiftHeight
          (fun z => generalEdgeAssignmentOfOracle shiftHeight oracle z.1 z.2) (i, x) ∧
      oracle (bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer) (fun _ => 0) i x)
          (assignmentSlot (nextLayer i)) =
        shiftedEdgeValue shiftHeight
          (fun z => generalEdgeAssignmentOfOracle shiftHeight oracle (nextLayer z.1) z.2)
          (i, x) ∧
      oracle (bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i x)
          (assignmentSlot (nextLayer i)) =
        shiftedEdgeValue shiftHeight
          (fun z => generalEdgeAssignmentOfOracle shiftHeight oracle (nextLayer z.1)
            (structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh z.1.1 z.2))
          (i, x) := by
  have hleft (k : ℕ) (y : Fin (n + 1) → F) :
      leftCyclicShiftIterate k (rightCyclicShiftIterate k y) = y :=
    leftCyclicShiftIterate_rightCyclicShiftIterate k y
  constructor
  · simp [shiftedEdgeValue, generalEdgeConstraintOfOracle, hleft]
  constructor
  · simp [shiftedEdgeValue, generalEdgeConstraintOfOracle, hleft]
  constructor
  · simp [shiftedEdgeValue, generalEdgeAssignmentOfOracle, hleft]
  constructor
  · simp only [shiftedEdgeValue, generalEdgeAssignmentOfOracle]
    have hpoint :
        bundledPhysicalGeneralEdgeNeighbor
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer) (fun _ => 0) i x =
          leftCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
            (rightCyclicShiftIterate (i.1 / shiftHeight + 1) x) := by
      calc
        _ = leftCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
            (rightCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
              (bundledPhysicalGeneralEdgeNeighbor
                (bundledPhysicalEdgeLineFlag shiftHeight nextLayer) (fun _ => 0) i x)) :=
          (hleft _ _).symm
        _ = _ := congrArg (leftCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1))
          (bundledPhysicalGeneralEdgeNeighbor_zero_shifted nextLayer hnext i x)
    rw [hpoint]
  · simp only [shiftedEdgeValue, generalEdgeAssignmentOfOracle]
    have hpoint :
        bundledPhysicalGeneralEdgeNeighbor
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
            (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i x =
          leftCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
            (structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
              (rightCyclicShiftIterate (i.1 / shiftHeight + 1) x)) := by
      calc
        _ = leftCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
            (rightCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1)
              (bundledPhysicalGeneralEdgeNeighbor
                (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
                (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i x)) :=
          (hleft _ _).symm
        _ = _ := congrArg (leftCyclicShiftIterate ((nextLayer i).1 / shiftHeight + 1))
          (bundledPhysicalGeneralEdgeNeighbor_one_shifted basis hhf hhh nextLayer hnext i x)
    rw [hpoint]

end

end
end PCP.BGHSV04
