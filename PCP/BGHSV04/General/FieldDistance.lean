import PCP.BGHSV04.General.Zero.QueryCarrier
import PCP.BGHSV04.Bundle.Physical.FieldDistance

/-!
# Field-valued carrier decomposition for the general-`m` physical bundle

The module `PCP.BGHSV04.Bundle.Physical.FieldDistance` decomposes the `m = 1` physical query
carrier `bundledPhysicalAlgebraicQuerySlot F h = F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F))` into its
Low-Degree, Edge, Zero-Propagation and Identity parts and transports `distanceToCode` across
that decomposition.

This file does the same for the general-`m` carrier
`bundledPhysicalGeneralQuerySlot F h = F ⊕ ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F))`
(module `PCP.BGHSV04.General.Zero.QueryCarrier`), whose Zero-Propagation summand carries the
second line flag. Compared with `m = 1`:

* the Edge test reads at the shifted point `S^{⌊i/h⌋+1}(x)`, matching
  `generalAlgebraicTestFieldAccepts`;
* the Zero-Propagation physical index is the logical index `zeroPropagationQueryIndex F h`, so
  the `m = 1` collapse of the two sides onto a single physical slot (multiplicity `2`) does not
  occur, and the Zero-Propagation code is `bundledPhysicalGeneralZeroPropagationAccepts` itself;
* the Identity test is unchanged, so `bundledPhysicalAlgebraicIdentityAccepts` and its code are
  reused.

The `sumCode` lemmas of `PCP.BGHSV04.Verifier.CarrierDistance` do not depend on the carrier or
the dimension, so the two decomposition inequalities are proved as at `m = 1`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-! ## The acceptance predicates -/

/-- The general-`m` field predicate: the four-test predicate `generalAlgebraicTestFieldAccepts`
on the reconstructed logical view, conjoined with the Robust Zero Propagation check on all
components (`bundledPhysicalGeneralZeroPropagationAccepts`). -/
def bundledPhysicalGeneralFieldAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) : Prop :=
  generalAlgebraicTestFieldAccepts pivot shiftHeight assignmentDegree constraintDegree
    edgeRule₀ edgeRule₁ r
    (bundledPhysicalGeneralFieldView pivot nextLayer edgeFlag edgeNudge r view) ∧
  bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
    (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))

/-- Field-valued accepting words for one general-`m` physical algebraic query sample. -/
def bundledPhysicalGeneralFieldAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set (bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalGeneralFieldAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}

/-- The general-`m` Edge test: for every layer `i` and line parameter `t`, the five bundled reads
satisfy the edge-consistency rule at the shifted point `S^{⌊i/h⌋+1}(x)`. -/
def bundledPhysicalGeneralEdgeAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight : ℕ)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (Fin 2 × F) → bundledProofAlphabet F l (n + 1)) : Prop :=
  ∀ i : Fin l, ∀ t : F,
    edgeConsistencyAccepts edgeRule₀ edgeRule₁
      (fun k : Fin 5 => view (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k)
        (bundledPhysicalAlgebraicEdgeSlot nextLayer i k))
      (i, rightCyclicShiftIterate (i.1 / shiftHeight + 1)
        (lastCoordinateFiberPoint r.edgeFiber t))

/-- The set of views accepted by the general-`m` Edge test. -/
def bundledPhysicalGeneralEdgeAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight : ℕ)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set ((Fin 2 × F) → bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalGeneralEdgeAccepts pivot shiftHeight nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r view}

/-- The general-`m` Zero-Propagation code. Unlike at `m = 1`, the physical index is the logical
index `zeroPropagationQueryIndex F h`, so no projection is needed. -/
def bundledPhysicalGeneralZeroAcceptingCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n h : ℕ}
    (constraintDegree : ℕ)
    (nodes : Fin h → F) :
    Set (zeroPropagationQueryIndex F h → bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalGeneralZeroPropagationAccepts (l := l) (n := n)
      constraintDegree nodes view}

/-- The joint Zero-Propagation and Identity test on the summand
`zeroPropagationQueryIndex F h ⊕ F`. -/
def bundledPhysicalGeneralZeroIdentityAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n h : ℕ}
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (view : zeroPropagationQueryIndex F h ⊕ F →
      bundledProofAlphabet F l (n + 1)) : Prop :=
  bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
    (fun q => view (Sum.inl q)) ∧
  bundledPhysicalAlgebraicIdentityAccepts (fun q => view (Sum.inr q))

/-- The set of views accepted by `bundledPhysicalGeneralZeroIdentityAccepts`. -/
def bundledPhysicalGeneralZeroIdentityAcceptingCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n h : ℕ}
    (constraintDegree : ℕ)
    (nodes : Fin h → F) :
    Set ((zeroPropagationQueryIndex F h ⊕ F) →
      bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalGeneralZeroIdentityAccepts (l := l) (n := n)
      constraintDegree nodes view}

/-- The test on the tail carrier `(Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F)`: the Edge
test on the first summand and the Zero-Propagation and Identity tests on the second. -/
def bundledPhysicalGeneralTailAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F) →
      bundledProofAlphabet F l (n + 1)) : Prop :=
  bundledPhysicalGeneralEdgeAccepts pivot shiftHeight nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r (fun q => view (Sum.inl q)) ∧
    bundledPhysicalGeneralZeroIdentityAccepts constraintDegree nodes
      (fun q => view (Sum.inr q))

/-- The set of tail views accepted by `bundledPhysicalGeneralTailAccepts`. -/
def bundledPhysicalGeneralTailAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F) →
      bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalGeneralTailAccepts pivot shiftHeight constraintDegree nodes nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}

/-! ## The two carrier-decomposition inequalities -/

/-- An accepted general-`m` physical word restricts to an accepting tail word. -/
theorem bundledPhysicalGeneralFieldAccepts_tailProjection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hview : bundledPhysicalGeneralFieldAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view) :
    (fun q => view (Sum.inr q)) ∈
      bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
        nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r := by
  obtain ⟨hfield, hzero⟩ := hview
  refine ⟨?_, hzero, ?_⟩
  · intro i t
    have hi := hfield.2.2.1 i t
    simpa [bundledPhysicalGeneralFieldView] using hi
  · intro i t
    have hi := hfield.2.2.2 i t
    simpa [bundledPhysicalGeneralFieldView] using hi

set_option maxHeartbeats 1200000 in
/-- **Low-Degree / tail split of the general-`m` physical carrier.** If the accepting code is
nonempty, the weighted distances of the Low-Degree part and of the tail part to their codes sum to
at most the weighted distance of the whole view to `bundledPhysicalGeneralFieldAcceptingCode`. -/
theorem bundledPhysicalGeneralFieldDistance_ge_lowDegree_add_tail
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
          (fun t : F => view (Sum.inl t)) +
      (Fintype.card ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F)) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
            nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          (fun q => view (Sum.inr q)) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  let : Nonempty ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F)) :=
    ⟨Sum.inr (Sum.inr 0)⟩
  exact distanceToCode_sum_ge_add
    (A := F)
    (B := (Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F))
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (CA := bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
    (CB := bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (w := view)
    (by
      intro c hc
      change ∀ s, (fun t : F => c (Sum.inl t) s) ∈
        bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s
      obtain ⟨hc, _⟩ := hc
      intro s
      cases s with
      | inl i =>
          change lowDegreeLineAccepts assignmentDegree
            (fun t : F => c (Sum.inl t) (assignmentSlot i))
          simpa [bundledPhysicalGeneralFieldView] using hc.1 i
      | inr q =>
          rcases q with ⟨i, j, b⟩
          change lowDegreeLineAccepts constraintDegree
            (fun t : F => c (Sum.inl t) (constraintSlot i j b))
          simpa [bundledPhysicalGeneralFieldView] using hc.2.1 i j b)
    (fun c hc => bundledPhysicalGeneralFieldAccepts_tailProjection
      pivot shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r c hc)
    hC

set_option maxHeartbeats 1200000 in
/-- **Edge / Zero-Propagation / Identity split of the general-`m` tail carrier.** If the tail code
is nonempty, the weighted distances of the three parts to their codes sum to at most the weighted
distance of the tail view to `bundledPhysicalGeneralTailAcceptingCode`. -/
theorem bundledPhysicalGeneralTailDistance_ge_edge_add_zero_add_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : (Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F) →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
            edgeNudge edgeRule₀ edgeRule₁ r)
          (fun q => view (Sum.inl q)) +
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree nodes)
          (fun q => view (Sum.inr (Sum.inl q))) +
      (Fintype.card F : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
          (fun q => view (Sum.inr (Sum.inr q))) ≤
      (Fintype.card ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F)) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
            nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  let : Nonempty (Fin 2 × F) := ⟨(0, 0)⟩
  let : Nonempty (zeroPropagationQueryIndex F h) := ⟨Sum.inl (0, 0)⟩
  let : Nonempty (zeroPropagationQueryIndex F h ⊕ F) := ⟨Sum.inl (Sum.inl (0, 0))⟩
  let : Nonempty ((Fin 2 × F) ⊕ (zeroPropagationQueryIndex F h ⊕ F)) :=
    ⟨Sum.inl (0, 0)⟩
  have hfirst := distanceToCode_sum_ge_add
    (A := Fin 2 × F)
    (B := zeroPropagationQueryIndex F h ⊕ F)
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (CA := bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ r)
    (CB := bundledPhysicalGeneralZeroIdentityAcceptingCode (l := l) (n := n)
      constraintDegree nodes)
    (w := view)
    (fun c hc => hc.1)
    (fun c hc => hc.2)
    hC
  have hsecond := distanceToCode_sum_ge_add
    (A := zeroPropagationQueryIndex F h)
    (B := F)
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalGeneralZeroIdentityAcceptingCode (l := l) (n := n)
      constraintDegree nodes)
    (CA := bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree nodes)
    (CB := bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
    (w := fun q => view (Sum.inr q))
    (fun c hc => hc.1)
    (fun c hc => hc.2)
    (by
      obtain ⟨c, hc⟩ := hC
      exact ⟨fun q => c (Sum.inr q), hc.2⟩)
  have hcard :
      (Fintype.card ((zeroPropagationQueryIndex F h) ⊕ F) : ℝ) =
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) + (Fintype.card F : ℝ) := by
    simp [Fintype.card_sum]
  linarith [hfirst, hsecond]

end

end
end PCP.BGHSV04
