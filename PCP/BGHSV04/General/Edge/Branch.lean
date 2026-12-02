import PCP.BGHSV04.General.BranchProjection
import PCP.BGHSV04.General.Edge.Claim83
import PCP.BGHSV04.Bundle.Physical.EdgePartition

/-!
# Claim 8.3 for the Edge test of the general-`m` verifier

Part of the proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*.
`algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_general`
(in `PCP.BGHSV04.General.Edge.Claim83`) is Claim 8.3 over a general ambient space: if the five
tables the Edge-Consistency Test reads are each `8ε`-close to a candidate and the candidates rarely
satisfy Equation (3), then the `Fin 5 × F` part of the view of one component has expected distance
at least `(1 - 41ε)/5` from the Edge code. It is stated for the abstract view
`algebraicTestFieldView`, which reads the tables directly.

This file transfers it to the local view of the general-`m` verifier on the bundled proof (the
`bundledPhysical…` definitions), for an arbitrary proof oracle `Π`, not only the canonical one, as
soundness requires. Three identifications are used:

* `bundledFieldOracle_ofProofOracle`: every bundled proof oracle is a `bundledFieldOracle`, for the
  assignment and constraint tables obtained by reading its own slots;
* `bundledPhysicalGeneralEdgeNeighbor`: the neighbour maps `Γ̃_{i,0}` and `Γ̃_{i,1}` of the paper at
  general `m` are the neighbour maps of the two lines the Edge test reads, written as functions of
  the ambient point (the last coordinate is the line parameter, the others index the fiber), so
  they can be given to `algebraicTestFieldView`, which fixes them before the random string;
* `bundledPhysicalGeneralEdgeComponentCode_eq_shifted`: applying the Edge rule at the shifted
  well-formedness point `S^{⌊i/h⌋+1}(x)` of the paper is the same as applying the shifted rule
  `shiftedEdgeRule` at the unshifted point, because `edgeConsistencyCode ψ₀ ψ₁ x` depends on `x`
  only through `ψ₀ x` and `ψ₁ x`.

The main result is `bundledPhysicalGeneralEdgeBranch_avg_distance_ge_claim83`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-! ## An arbitrary proof oracle is a bundled field oracle -/

/-- Every bundled proof oracle is the `bundledFieldOracle` of the assignment and constraint tables
obtained by reading its own slots. -/
theorem bundledFieldOracle_ofProofOracle
    {F : Type*} {l d : ℕ}
    (oracle : (Fin d → F) → proofOracleSlot l d → F) :
    bundledFieldOracle (fun i x => oracle x (assignmentSlot i))
      (fun i j b x => oracle x (constraintSlot i j b)) = oracle := by
  funext x s
  cases s with
  | inl i => rfl
  | inr q => obtain ⟨i, j, b⟩ := q; rfl

/-! ## The general-`m` Edge neighbour maps -/

/-- The fiber index of an ambient point, for the last-coordinate partition. -/
def lastCoordinateFiberIndex {F : Type*} {n : ℕ} (x : Fin (n + 1) → F) :
    partitionRandom F n := fun j => x j.castSucc

@[simp] theorem lastCoordinateFiberIndex_lastCoordinateFiberPoint
    {F : Type*} {n : ℕ} (fiberIndex : partitionRandom F n) (t : F) :
    lastCoordinateFiberIndex (lastCoordinateFiberPoint fiberIndex t) = fiberIndex := by
  funext j
  simp [lastCoordinateFiberIndex, lastCoordinateFiberPoint]

@[simp] theorem lastCoordinateFiberPoint_apply_last
    {F : Type*} {n : ℕ} (fiberIndex : partitionRandom F n) (t : F) :
    lastCoordinateFiberPoint fiberIndex t (Fin.last n) = t := by
  simp [lastCoordinateFiberPoint]

/-- The neighbour map `Γ̃` of the paper for the general-`m` Edge test, written as a function of the
ambient point: stay on the point's own last-coordinate fiber, move the line parameter by
`shift i`, and select the line `edgeFlag i`. -/
def bundledPhysicalGeneralEdgeNeighbor
    {F : Type*} [Field F] {l n : ℕ}
    (edgeFlag : Fin l → Fin 2) (shift : Fin l → F)
    (i : Fin l) (x : Fin (n + 1) → F) : Fin (n + 1) → F :=
  bundledPhysicalAlgebraicEdgePoint (lastCoordinateFiberIndex x)
    (edgeFlag i, x (Fin.last n) + shift i)

theorem bundledPhysicalGeneralEdgeNeighbor_lastCoordinateFiberPoint
    {F : Type*} [Field F] {l n : ℕ}
    (edgeFlag : Fin l → Fin 2) (shift : Fin l → F)
    (fiberIndex : partitionRandom F n) (i : Fin l) (t : F) :
    bundledPhysicalGeneralEdgeNeighbor edgeFlag shift i
        (lastCoordinateFiberPoint fiberIndex t) =
      bundledPhysicalAlgebraicEdgePoint fiberIndex (edgeFlag i, t + shift i) := by
  simp [bundledPhysicalGeneralEdgeNeighbor]

theorem bundledPhysicalAlgebraicEdgePoint_zero
    {F : Type*} [Field F] {n : ℕ} (fiberIndex : partitionRandom F n) (t : F) :
    bundledPhysicalAlgebraicEdgePoint fiberIndex ((0 : Fin 2), t) =
      lastCoordinateFiberPoint fiberIndex t := by
  rw [lastCoordinateFiberPoint_eq_axisLinePoint]
  rfl

/-! ## The Edge part of the local view is the abstract Edge view -/

set_option maxHeartbeats 1200000 in
/-- **The Edge queries of the general-`m` local view form the abstract Edge view.**

For an arbitrary proof oracle, the component-`i` Edge part of the local view on the two lines is
`edgeConsistencyFieldView` for the neighbour maps `bundledPhysicalGeneralEdgeNeighbor`, along the
sampled last-coordinate fiber. -/
theorem bundledPhysicalGeneralEdgeProjection_eq_edgeConsistencyFieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (i : Fin l) (q : Fin 5 × F) :
    oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber
          (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))
        (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1) =
      edgeConsistencyFieldView oracle nextLayer
        (bundledPhysicalGeneralEdgeNeighbor edgeFlag (fun _ => 0))
        (bundledPhysicalGeneralEdgeNeighbor edgeFlag edgeNudge)
        i (lastCoordinateFiberPoint r.edgeFiber q.2) q.1 := by
  obtain ⟨k, t⟩ := q
  fin_cases k <;>
    simp [bundledPhysicalEdgeSlotIndex, bundledPhysicalAlgebraicEdgeSlot,
      edgeConsistencyFieldView, bundledPhysicalGeneralEdgeNeighbor_lastCoordinateFiberPoint,
      bundledPhysicalAlgebraicEdgePoint_zero]

/-- The Edge part of the abstract algebraic view `algebraicTestFieldView`, unfolded. -/
theorem algebraicTestFieldView_edge_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (i : Fin l) (k : Fin 5) (t : F) :
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, k, t))) =
      edgeConsistencyFieldView (bundledFieldOracle assignment constraint) nextLayer
        gamma₀ gamma₁ i (lastCoordinateFiberPoint r.edgeFiber t) k := rfl

/-! ## The shifted Edge rule -/

/-- The Edge rule applied at the shifted well-formedness point of the paper: at layer `i` the point
`x` is replaced by `S^{⌊i/shiftHeight⌋+1}(x)`, with `S` the right cyclic coordinate shift. -/
def shiftedEdgeRule
    {F : Type*} [Field F] {l n : ℕ} (shiftHeight : ℕ)
    (rule : (Fin l × (Fin (n + 1) → F)) → F → F → F → F) :
    (Fin l × (Fin (n + 1) → F)) → F → F → F → F :=
  fun z => rule (z.1, rightCyclicShiftIterate (z.1.1 / shiftHeight + 1) z.2)

/-- Taking the Edge rule at the shifted point is the same as taking the shifted rule at the
unshifted point: `edgeConsistencyCode ψ₀ ψ₁ x` depends on `x` only through `ψ₀ x` and `ψ₁ x`. -/
theorem bundledPhysicalGeneralEdgeComponentCode_eq_shifted
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight : ℕ)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) :
    bundledPhysicalGeneralEdgeComponentCode pivot shiftHeight edgeRule₀ edgeRule₁ r i =
      bundledPhysicalAlgebraicEdgeComponentCode pivot
        (shiftedEdgeRule shiftHeight edgeRule₀) (shiftedEdgeRule shiftHeight edgeRule₁) r i :=
  rfl

/-! ## The composition -/

set_option maxHeartbeats 2400000 in
/-- **Claim 8.3 for the general-`m` local view.**

If, at component `i`, the five tables the Edge test reads are each `8ε`-close to candidates
`p₀', p₁', a', b₀', b₁'`, and these satisfy Equation (3) for the shifted rules `shiftedEdgeRule`
with probability at most `ε`, then the component-`i` Edge view (`Fin 5 × F` queries) of the
general-`m` local view has expected distance at least `(1 - 41ε)/5` from
`bundledPhysicalGeneralEdgeComponentCode`. -/
theorem bundledPhysicalGeneralEdgeBranch_avg_distance_ge_claim83
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h : ℕ} {ε : ℝ} (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (shiftHeight : ℕ)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (i : Fin l)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin (n + 1) → F)) → F)
    (hclose₀ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle x (constraintSlot i (0 : Fin (n + 1 + 1)) 0) ≠ p₀' (i, x)) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle x (constraintSlot i (0 : Fin (n + 1 + 1)) 1) ≠ p₁' (i, x)) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle x (assignmentSlot i) ≠ a' (i, x)) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle (bundledPhysicalGeneralEdgeNeighbor edgeFlag (fun _ => 0) i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle (bundledPhysicalGeneralEdgeNeighbor edgeFlag edgeNudge i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε)
    (hidentity : Probability.eventProb (fun x : Fin (n + 1) → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode (shiftedEdgeRule shiftHeight edgeRule₀)
          (shiftedEdgeRule shiftHeight edgeRule₁) (i, x)) ≤ ε) :
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          (bundledPhysicalGeneralEdgeComponentCode pivot shiftHeight edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))
              (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))) := by
  classical
  have horacle := bundledFieldOracle_ofProofOracle oracle
  have hclaim := algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_general
    (Y := Y) (h := h) (ε := ε) hl
    (fun i x => oracle x (assignmentSlot i))
    (fun i j b x => oracle x (constraintSlot i j b))
    direction pivot nodes nextLayer
    (bundledPhysicalGeneralEdgeNeighbor edgeFlag (fun _ => 0))
    (bundledPhysicalGeneralEdgeNeighbor edgeFlag edgeNudge)
    (shiftedEdgeRule shiftHeight edgeRule₀) (shiftedEdgeRule shiftHeight edgeRule₁)
    i p₀' p₁' a' b₀' b₁'
    (by rw [horacle]; exact hclose₀)
    (by rw [horacle]; exact hclose₁)
    (by rw [horacle]; exact hclose₂)
    (by rw [horacle]; exact hclose₃)
    (by rw [horacle]; exact hclose₄)
    hidentity
  refine hclaim.trans_eq ?_
  refine congrArg Probability.avg (funext fun r => ?_)
  rw [bundledPhysicalGeneralEdgeComponentCode_eq_shifted]
  refine congrArg _ (funext fun q => ?_)
  rw [algebraicTestFieldView_edge_eq, horacle]
  exact (bundledPhysicalGeneralEdgeProjection_eq_edgeConsistencyFieldView
    pivot nextLayer edgeFlag edgeNudge r oracle i q).symm

end

end
end PCP.BGHSV04
