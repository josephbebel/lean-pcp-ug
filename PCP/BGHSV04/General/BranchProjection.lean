import PCP.BGHSV04.General.FieldDistance

/-!
# Per-test component projections for the general-`m` verifier

The robustness claims of §8.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan are statements about
field-valued polynomial tables, one component (layer `i`, flag `b`) at a time.  The verifier reads
bundled proof symbols, each holding all components at one point.  At ambient dimension one,
`PCP.BGHSV04.Bundle.Physical.FieldDistance` shows that for each test the distance of the bundled
view to the bundled accepting code dominates the distance of one fixed component's view to that
component's accepting code: `bundledPhysicalAlgebraicEdgeDistance_ge_componentDistance`,
`bundledPhysicalAlgebraicZeroDistance_ge_componentDistance` and
`bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance`.

This file proves the general-`m` analogues for two of the three tests:

* **Edge.**  The component code is taken at the shifted well-formedness point `S^{⌊i/h⌋+1}(x)`,
  matching `generalAlgebraicTestFieldAccepts` and `bundledPhysicalGeneralEdgeAccepts`.  The
  multiplicity argument is the same as for `m = 1`: for a fixed component at most five Edge
  occurrences share one queried point.
* **Zero-Propagation.**  At `m = 1` the two sides of Equation (4) are read at the same query
  slot, so the projection has fan-in `2` and the bound has a factor `1/2`.  At general `m` the
  queries are indexed by `zeroPropagationQueryIndex F h` itself, so the projection reads one
  bundle coordinate per query and there is no constant.  Since the general-`m` test checks every
  `(i, c, b)`, the projection holds at every component `(i, b)` and every stage `c`.

For the Identity test the test and its accepting code are the same as at `m = 1`, so
`bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance` applies directly.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-! ## The Edge test -/

/-- The Edge-Consistency accepting words of the single component `i` at general `m`: words on
`Fin 5 × F` whose five values at each line parameter `t` lie in `edgeConsistencyCode` at the
shifted point `S^{⌊i/h⌋+1}` of the Edge line. -/
def bundledPhysicalGeneralEdgeComponentCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight : ℕ)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) : Set (Fin 5 × F → F) :=
  {w | ∀ t : F, (fun k : Fin 5 => w (k, t)) ∈
    edgeConsistencyCode edgeRule₀ edgeRule₁
      (i, rightCyclicShiftIterate (i.1 / shiftHeight + 1)
        (lastCoordinateFiberPoint r.edgeFiber t))}

set_option maxHeartbeats 1200000 in
/-- **Per-component Edge projection at general `m`.**

The analogue of `bundledPhysicalAlgebraicEdgeDistance_ge_componentDistance`: for a fixed component
`i`, `|F|` times the distance of component `i`'s Edge view to its component code is at most
`|Fin 2 × F|` times the distance of the bundled view to the bundled Edge accepting code.  The five
Edge occurrences at each line parameter are read from at most five of the `2|F|` queried points,
so there is no loss in the number `l` of components. -/
theorem bundledPhysicalGeneralEdgeDistance_ge_componentDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight : ℕ)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l)
    (hC : (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : (Fin 2 × F) → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralEdgeComponentCode pivot shiftHeight edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            view (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1)
              (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)) ≤
      (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
            edgeNudge edgeRule₀ edgeRule₁ r) view := by
  classical
  let : Nonempty (Fin 2 × F) := ⟨(0, 0)⟩
  let : Nonempty (Fin 5 × F) := ⟨(0, 0)⟩
  have hmain := distanceToCode_bundled_ge_multiplicity_projection
    (C := bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ r)
    (D := bundledPhysicalGeneralEdgeComponentCode pivot shiftHeight edgeRule₀ edgeRule₁ r i)
    (site := fun q : Fin 5 × F => bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1)
    (coordinate := fun q : Fin 5 × F => bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)
    (mult := 5)
    (fun b => bundledPhysicalEdgeSlotIndex_component_fiber_card_le edgeFlag edgeNudge i b)
    (fun c hc => by
      intro t
      exact hc i t)
    hC view
  have hcard : (Fintype.card (Fin 5 × F) : ℝ) = 5 * (Fintype.card F : ℝ) := by
    simp [Fintype.card_prod]
  rw [hcard] at hmain
  have hpos : (0 : ℝ) < 5 := by norm_num
  refine le_of_mul_le_mul_left ?_ hpos
  refine le_trans (le_of_eq (by ring)) (hmain.trans (le_of_eq (by push_cast; ring)))

/-! ## The Zero-Propagation test -/

/-- The bundle coordinate read by a general-`m` zero-propagation query for the component `(i, b)`
at stage `c`: the constraint slot of stage `c + 1` or `c`, according to the side flag of the query
index (the two sides of Equation (4)). -/
def bundledPhysicalGeneralZeroComponentCoordinate
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n h : ℕ} (c : Fin (n + 1)) (i : Fin l) (b : Fin 2) :
    zeroPropagationQueryIndex F h → proofOracleSlot l (n + 1)
  | Sum.inl ⟨side, _⟩ =>
      constraintSlot i (if side = 0 then c.succ else c.castSucc) b
  | Sum.inr _ => constraintSlot i c.castSucc b

/-- The all-zero bundled word passes the general-`m` Robust Zero Propagation Test. -/
theorem bundledPhysicalGeneralZeroAcceptingCode_nonempty
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l n h : ℕ}
    (constraintDegree : ℕ) (nodes : Fin h → F) :
    (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n)
      constraintDegree nodes).Nonempty := by
  refine ⟨fun _ _ => 0, ?_⟩
  intro i c b
  refine ⟨⟨0, by simp, fun t => by simp⟩, ⟨0, by simp, fun t => by simp⟩, ?_, ?_⟩
  · intro t
    simp
  · intro k
    rfl

set_option maxHeartbeats 1200000 in
/-- **Per-component, per-stage Zero-Propagation projection at general `m`.**

The analogue of `bundledPhysicalAlgebraicZeroDistance_ge_componentDistance`, without its factor
`1/2`: for every component `(i, b)` and stage `c`, the distance of the bundled view to the
general-`m` Zero-Propagation accepting code is at least the distance of its `(i, c, b)` coordinate
view to `algebraicZeroPropagationAccepts`.  Each query reads one bundle coordinate, so
`distanceToCode_bundled_ge_query_coordinate` applies directly; every `(i, c, b)` is available
because `bundledPhysicalGeneralZeroPropagationAccepts` checks all of them. -/
theorem bundledPhysicalGeneralZeroDistance_ge_componentDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n h : ℕ}
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (c : Fin (n + 1)) (i : Fin l) (b : Fin 2)
    (view : zeroPropagationQueryIndex F h → bundledProofAlphabet F l (n + 1)) :
    distanceToCode
        (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree nodes)
        view ≥
      distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes w}
        (fun q => view q (bundledPhysicalGeneralZeroComponentCoordinate c i b q)) := by
  classical
  let : Nonempty (zeroPropagationQueryIndex F h) := ⟨Sum.inl (0, 0)⟩
  apply distanceToCode_bundled_ge_query_coordinate
    (C := bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree nodes)
    (D := {w : zeroPropagationQueryIndex F h → F |
      algebraicZeroPropagationAccepts constraintDegree nodes w})
    (coordinate := bundledPhysicalGeneralZeroComponentCoordinate c i b)
    (hC := bundledPhysicalGeneralZeroAcceptingCode_nonempty constraintDegree nodes)
    (w := view)
  intro u hu
  change bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes u at hu
  change algebraicZeroPropagationAccepts constraintDegree nodes
    (fun q => u q (bundledPhysicalGeneralZeroComponentCoordinate c i b q))
  simpa [algebraicZeroPropagationAccepts,
    bundledPhysicalGeneralZeroComponentCoordinate] using hu i c b

end

end
end PCP.BGHSV04
