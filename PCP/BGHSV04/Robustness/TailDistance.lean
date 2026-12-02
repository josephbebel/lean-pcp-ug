import PCP.BGHSV04.Robustness.FieldDistance
import PCP.BGHSV04.Robustness.Claim83
import PCP.BGHSV04.Common.Identity.TailTransport
import PCP.BGHSV04.Robustness.Claim82
import PCP.BGHSV04.Verifier.CarrierDistance
import PCP.BGHSV04.Robustness.Claim84

/-!
# §8.2: distance of the remaining algebraic test components

In §8.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, the
query carrier of the algebraic test after the low-degree component is the right-associated sum of
the Edge-Consistency, Zero-Propagation and Identity queries.  This file splits the distance of
that part of the view into the three component distances, keeping each component's weight, and
bounds the edge component by Claim 8.3 and the zero-propagation component by Claim 8.4.  The
averages over the verifier's randomness are taken component by component, never replaced by a
pointwise bound.

## Main results

* `algebraicTailDistance_ge_edge_add_zero_add_identity` and its averaged form
  `algebraicTailDistance_avg_ge_edge_add_zero_add_identity`.
* `algebraicTestFieldView_edgeDistance_avg_ge_claim83`: Claim 8.3 for the edge component.
* `algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84`: Claim 8.4 for the
  zero-propagation component.
* `zeroPropagationFieldView_distance_ge_claim84_at`: Claim 8.4 for one fixed component and bit.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- Acceptance of the edge component of the algebraic test for the random choice `r`: the
edge-consistency test accepts the five values read at every component `i` and every point of the
sampled fiber. -/
def algebraicEdgeAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : edgeQuerySlot F l → F) : Prop :=
  ∀ i : Fin l, ∀ t : F,
    edgeConsistencyAccepts edgeRule₀ edgeRule₁
      (fun k : Fin 5 => view (i, k, t))
      (i, lastCoordinateFiberPoint r.edgeFiber t)

/-- Acceptance of the zero-propagation component: `zeroPropagationQueryAccepts` on the view, with
coordinate `1` as the previous line, coordinate `0` as the current line and the interpolation-node
answers. -/
def algebraicZeroPropagationAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ}
    (constraintDegree : ℕ) (nodes : Fin h → F)
    (view : zeroPropagationQueryIndex F h → F) : Prop :=
  zeroPropagationQueryAccepts constraintDegree
    nodes
    (fun t : F => view (Sum.inl ((1 : Fin 2), t)))
    (fun t : F => view (Sum.inl ((0 : Fin 2), t)))
    (fun k : Fin h => view (Sum.inr k))

/-- Joint acceptance of the zero-propagation and identity components. -/
def algebraicZeroIdentityAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l h : ℕ}
    (constraintDegree : ℕ) (nodes : Fin h → F)
    (view : zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l → F) : Prop :=
  algebraicZeroPropagationAccepts constraintDegree nodes
    (fun q => view (Sum.inl q)) ∧
  algebraicIdentityAccepts
    (fun q => view (Sum.inr q))

/-- Splitting the distance of the remaining components: the edge, zero-propagation and identity
distances, each weighted by its component size, sum to at most the distance from
`algebraicTailAccepts`, weighted by the size of the whole carrier. -/
theorem algebraicTailDistance_ge_edge_add_zero_add_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    [Nonempty (edgeQuerySlot F l)]
    [Nonempty (zeroPropagationQueryIndex F h)]
    [Nonempty (identityQuerySlot F l)]
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (fieldView : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l → F)
    (hC : ({view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l → F |
      algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (edgeQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inl q)) +
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q => fieldView (Sum.inr (Sum.inl q))) +
      (Fintype.card (identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F l → F |
            algebraicIdentityAccepts view}
          (fun q => fieldView (Sum.inr (Sum.inr q))) ≤
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
            identityQuerySlot F l → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          fieldView := by
  let C : Set (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l → F) :=
    {view | algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
  let CE : Set (edgeQuerySlot F l → F) :=
    {view | algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
  let CZI : Set ((zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l) → F) :=
    {view | algebraicZeroIdentityAccepts constraintDegree nodes view}
  let CZ : Set (zeroPropagationQueryIndex F h → F) :=
    {view | algebraicZeroPropagationAccepts constraintDegree nodes view}
  let CI : Set (identityQuerySlot F l → F) :=
    {view | algebraicIdentityAccepts view}
  have hprojE : ∀ c ∈ C,
      (fun e => c (Sum.inl e)) ∈ CE := by
    intro c hc
    change algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r c at hc
    change algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r
      (fun e => c (Sum.inl e))
    unfold algebraicEdgeAccepts
    exact hc.1
  have hprojZI : ∀ c ∈ C,
      (fun zi => c (Sum.inr zi)) ∈ CZI := by
    intro c hc
    change algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r c at hc
    change algebraicZeroIdentityAccepts constraintDegree nodes
      (fun zi => c (Sum.inr zi))
    unfold algebraicZeroIdentityAccepts
    constructor
    · unfold algebraicZeroPropagationAccepts
      exact hc.2.1
    · unfold algebraicIdentityAccepts
      exact hc.2.2
  have hfirst := distanceToCode_sum_ge_add
    (A := edgeQuerySlot F l)
    (B := zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l)
    (Alphabet := F) (C := C) (CA := CE) (CB := CZI) (w := fieldView)
    hprojE hprojZI hC
  have hprojZ : ∀ c ∈ CZI,
      (fun z => c (Sum.inl z)) ∈ CZ := by
    intro c hc
    change algebraicZeroIdentityAccepts constraintDegree nodes c at hc
    change algebraicZeroPropagationAccepts constraintDegree nodes
      (fun z => c (Sum.inl z))
    unfold algebraicZeroIdentityAccepts at hc
    unfold algebraicZeroPropagationAccepts
    exact hc.1
  have hprojI : ∀ c ∈ CZI,
      (fun i => c (Sum.inr i)) ∈ CI := by
    intro c hc
    change algebraicZeroIdentityAccepts constraintDegree nodes c at hc
    change algebraicIdentityAccepts (fun i => c (Sum.inr i))
    unfold algebraicZeroIdentityAccepts at hc
    unfold algebraicIdentityAccepts
    exact hc.2
  have hCZI : CZI.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    refine ⟨fun zi => c (Sum.inr zi), ?_⟩
    change algebraicZeroIdentityAccepts constraintDegree nodes
      (fun zi => c (Sum.inr zi))
    unfold algebraicZeroIdentityAccepts
    constructor
    · unfold algebraicZeroPropagationAccepts
      exact hc.2.1
    · unfold algebraicIdentityAccepts
      exact hc.2.2
  have hsecond := distanceToCode_sum_ge_add
    (A := zeroPropagationQueryIndex F h)
    (B := identityQuerySlot F l)
    (Alphabet := F) (C := CZI) (CA := CZ) (CB := CI)
    (w := fun zi => fieldView (Sum.inr zi))
    hprojZ hprojI hCZI
  calc
    (Fintype.card (edgeQuerySlot F l) : ℝ) *
          distanceToCode CE (fun q => fieldView (Sum.inl q)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
          distanceToCode CZ (fun q => fieldView (Sum.inr (Sum.inl q))) +
        (Fintype.card (identityQuerySlot F l) : ℝ) *
          distanceToCode CI (fun q => fieldView (Sum.inr (Sum.inr q))) =
        (Fintype.card (edgeQuerySlot F l) : ℝ) *
          distanceToCode CE (fun q => fieldView (Sum.inl q)) +
        ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
          distanceToCode CZ (fun q => fieldView (Sum.inr (Sum.inl q))) +
        (Fintype.card (identityQuerySlot F l) : ℝ) *
          distanceToCode CI (fun q => fieldView (Sum.inr (Sum.inr q)))) := by
            ring
    _ ≤ (Fintype.card (edgeQuerySlot F l) : ℝ) *
          distanceToCode CE (fun q => fieldView (Sum.inl q)) +
        (Fintype.card (zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l) : ℝ) *
          distanceToCode CZI (fun zi => fieldView (Sum.inr zi)) := by
      linarith [hsecond]
    _ ≤ (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l) : ℝ) *
          distanceToCode C fieldView := hfirst

set_option maxHeartbeats 800000 in
/-- The averaged form of `algebraicTailDistance_ge_edge_add_zero_add_identity` over the verifier's
randomness. -/
theorem algebraicTailDistance_avg_ge_edge_add_zero_add_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    [Nonempty (edgeQuerySlot F l)]
    [Nonempty (zeroPropagationQueryIndex F h)]
    [Nonempty (identityQuerySlot F l)]
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (fieldView : AlgebraicTestRandom F Y l n h pivot →
      edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l → F)
    (hC : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      ({view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l → F |
        algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (edgeQuerySlot F l) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView r (Sum.inl q))) +
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (fun q => fieldView r (Sum.inr (Sum.inl q)))) +
      (Fintype.card (identityQuerySlot F l) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : identityQuerySlot F l → F |
              algebraicIdentityAccepts view}
            (fun q => fieldView r (Sum.inr (Sum.inr q)))) ≤
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fieldView r)) := by
  have hpoint : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      (Fintype.card (edgeQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView r (Sum.inl q)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (fun q => fieldView r (Sum.inr (Sum.inl q))) +
        (Fintype.card (identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : identityQuerySlot F l → F |
              algebraicIdentityAccepts view}
            (fun q => fieldView r (Sum.inr (Sum.inr q))) ≤
        (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fieldView r) := by
    intro r
    exact algebraicTailDistance_ge_edge_add_zero_add_identity
      pivot constraintDegree nodes edgeRule₀ edgeRule₁ r (fieldView r) (hC r)
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left,
    Probability.avg_mul_left, Probability.avg_mul_left] at havg
  exact havg

set_option maxHeartbeats 2000000 in
theorem algebraicTestFieldView_edgeDistance_eq_avg
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    [Nonempty (edgeQuerySlot F l)]
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    distanceToCode
        {view : edgeQuerySlot F l → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
        (fun q : edgeQuerySlot F l =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inl q))) =
      Probability.avg (fun a : Fin l × F =>
        edgeConsistencyDistance edgeRule₀ edgeRule₁
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint z.2
              (constraintSlot z.1 (0 : Fin (n + 1 + 1)) 0))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint z.2
              (constraintSlot z.1 (0 : Fin (n + 1 + 1)) 1))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint z.2 (assignmentSlot z.1))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint (gamma₀ z.1 z.2)
              (assignmentSlot (nextLayer z.1)))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint (gamma₁ z.1 z.2)
              (assignmentSlot (nextLayer z.1)))
          (a.1, lastCoordinateFiberPoint r.edgeFiber a.2)) := by
  let : Nonempty (Fin l) := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (edgeQuerySlot F l))
    exact ⟨q.1⟩
  let C : (Fin l × F) → Set (Fin 5 → F) := fun a =>
    edgeConsistencyCode edgeRule₀ edgeRule₁
      (a.1, lastCoordinateFiberPoint r.edgeFiber a.2)
  have hC : ∀ a : Fin l × F, (C a).Nonempty := by
    intro a
    exact edgeConsistencyCode_nonempty edgeRule₀ edgeRule₁
      (a.1, lastCoordinateFiberPoint r.edgeFiber a.2)
  have hCprod : (productCode C).Nonempty := by
    choose c hc using hC
    exact ⟨fun p => c p.1 p.2, fun a => hc a⟩
  let e : (Fin l × F) × Fin 5 ≃ edgeQuerySlot F l :=
    { toFun := fun p => (p.1.1, p.2, p.1.2)
      invFun := fun q => ((q.1, q.2.2), q.2.1)
      left_inv := by
        intro p
        rcases p with ⟨⟨i, t⟩, k⟩
        rfl
      right_inv := by
        intro q
        rcases q with ⟨i, k, t⟩
        rfl }
  let fieldView : edgeQuerySlot F l → F := fun q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r (Sum.inr (Sum.inl q))
  have hcode :
      {view : edgeQuerySlot F l → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view} =
        {view : edgeQuerySlot F l → F |
          PCP.RobustLTC.MProduct.reindexWord e.symm view ∈ productCode C} := by
    ext view
    simp [algebraicEdgeAccepts, edgeConsistencyAccepts, productCode, C,
      PCP.RobustLTC.MProduct.reindexWord, e]
  have hdist := PCP.RobustLTC.MProduct.distanceToCode_reindex_eq
    e.symm (productCode C) hCprod fieldView
  have hproduct := distanceToCode_product_eq_avg C hC
    (PCP.RobustLTC.MProduct.reindexWord e.symm fieldView)
  calc
    distanceToCode
        {view : edgeQuerySlot F l → F |
          algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
        (fun q : edgeQuerySlot F l =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inl q))) =
        distanceToCode
          {view : edgeQuerySlot F l → F |
            PCP.RobustLTC.MProduct.reindexWord e.symm view ∈ productCode C}
          fieldView := by
            rw [hcode]
    _ = distanceToCode (productCode C)
          (PCP.RobustLTC.MProduct.reindexWord e.symm fieldView) := hdist
    _ = Probability.avg (fun a : Fin l × F =>
          distanceToCode (C a)
            (fun k : Fin 5 =>
              PCP.RobustLTC.MProduct.reindexWord e.symm fieldView (a, k))) := hproduct
    _ = _ := by
      apply congrArg Probability.avg
      funext a
      congr 1

set_option maxHeartbeats 5000000 in
theorem algebraicTestFieldView_edgeDistance_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h : ℕ}
    [Nonempty (edgeQuerySlot F l)]
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) =
      Probability.avg (fun z : Fin l × (Fin (n + 1) → F) =>
        edgeConsistencyDistance edgeRule₀ edgeRule₁
          (fun x : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint x.2
              (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 0))
          (fun x : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint x.2
              (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 1))
          (fun x : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
          (fun x : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
              (assignmentSlot (nextLayer x.1)))
          (fun x : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
              (assignmentSlot (nextLayer x.1))) z) := by
  let edgeDist : (Fin l × (Fin (n + 1) → F)) → ℝ := fun z =>
    edgeConsistencyDistance edgeRule₀ edgeRule₁
      (fun x : Fin l × (Fin (n + 1) → F) =>
        bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 0))
      (fun x : Fin l × (Fin (n + 1) → F) =>
        bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 1))
      (fun x : Fin l × (Fin (n + 1) → F) =>
        bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
      (fun x : Fin l × (Fin (n + 1) → F) =>
        bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
          (assignmentSlot (nextLayer x.1)))
      (fun x : Fin l × (Fin (n + 1) → F) =>
        bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
          (assignmentSlot (nextLayer x.1))) z
  have hfixed (r : AlgebraicTestRandom F Y l n h pivot) :
      distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q))) =
        Probability.avg (fun a : Fin l × F =>
          edgeDist (a.1, lastCoordinateFiberPoint r.edgeFiber a.2)) := by
    simpa [edgeDist] using
      (algebraicTestFieldView_edgeDistance_eq_avg assignment constraint direction pivot nodes
        nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r)
  have hsource :
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q : edgeQuerySlot F l =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) =
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          Probability.avg (fun a : Fin l × F =>
            edgeDist (a.1, lastCoordinateFiberPoint r.edgeFiber a.2))) := by
    apply congrArg Probability.avg
    funext r
    exact hfixed r
  let : Nonempty (Fin l) := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (edgeQuerySlot F l))
    exact ⟨q.1⟩
  let i₀ : Fin l := Classical.choice (inferInstance : Nonempty (Fin l))
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let : Nonempty (partitionRandom F n) := ⟨fun _ => 0⟩
  let zeroSample : zeroPropagationRandom F l (n + 1) :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (zeroPropagationRandom F l (n + 1)) := ⟨zeroSample⟩
  let B := partitionRandom F n × zeroPropagationRandom F l (n + 1) × partitionRandom F n
  let : Nonempty B := by
    exact ⟨⟨fun _ => 0, ⟨zeroSample, fun _ => 0⟩⟩⟩
  let g : partitionRandom F n → ℝ := fun edge =>
    Probability.avg (fun a : Fin l × F =>
      edgeDist (a.1, lastCoordinateFiberPoint edge a.2))
  let f : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → B → ℝ := fun _ b => g b.1
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct
      (F := F) (Y := Y) (l := l) (n := n) (h := h) (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y l n h pivot =>
      Probability.avg (fun a : Fin l × F =>
        edgeDist (a.1, lastCoordinateFiberPoint r.edgeFiber a.2)))
  have hreindex :
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          Probability.avg (fun a : Fin l × F =>
            edgeDist (a.1, lastCoordinateFiberPoint r.edgeFiber a.2))) =
        Probability.avg (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B =>
          f p.1 p.2) := by
    simpa [f, g, B, algebraicTestRandomEquivProduct] using hequiv.symm
  have hcollapse :
      Probability.avg (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B =>
          f p.1 p.2) =
        Probability.avg g := by
    calc
      _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun b : B => f line b)) := Probability.avg_prod_eq_avg_avg f
      _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun edge : partitionRandom F n =>
            Probability.avg (fun zi : zeroPropagationRandom F l (n + 1) × partitionRandom F n =>
              f line (edge, zi)))) := by
        apply congrArg Probability.avg
        funext line
        exact Probability.avg_prod_eq_avg_avg (fun edge zi => f line (edge, zi))
      _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg g) := by
        apply congrArg Probability.avg
        funext line
        apply congrArg Probability.avg
        funext edge
        rw [show Probability.avg (fun zi : zeroPropagationRandom F l (n + 1) × partitionRandom F n =>
              f line (edge, zi)) = Probability.avg (fun _ => g edge) by
          congr 1, Probability.avg_const]
      _ = Probability.avg g := by
        rw [Probability.avg_const]
  let eLast : partitionRandom F n × F ≃ (Fin (n + 1) → F) :=
    { toFun := fun p => lastCoordinateFiberPoint p.1 p.2
      invFun := fun x => (lastCoordinatePrefix x, x (Fin.last n))
      left_inv := by
        intro p
        rcases p with ⟨edge, t⟩
        apply Prod.ext
        · funext j
          simp [lastCoordinatePrefix, lastCoordinateFiberPoint]
        · simp [lastCoordinateFiberPoint]
      right_inv := by
        intro x
        apply funext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [lastCoordinateFiberPoint]
        · simp [lastCoordinatePrefix, lastCoordinateFiberPoint] }
  have hambient :
      Probability.avg g =
        Probability.avg (fun z : Fin l × (Fin (n + 1) → F) => edgeDist z) := by
    calc
      Probability.avg g = Probability.avg (fun a : Fin l × F =>
          Probability.avg (fun edge : partitionRandom F n =>
            edgeDist (a.1, lastCoordinateFiberPoint edge a.2))) := by
        exact Probability.avg_avg_comm (fun (edge : partitionRandom F n) (a : Fin l × F) =>
          edgeDist (a.1, lastCoordinateFiberPoint edge a.2))
      _ = Probability.avg (fun i : Fin l =>
          Probability.avg (fun t : F =>
            Probability.avg (fun edge : partitionRandom F n =>
              edgeDist (i, lastCoordinateFiberPoint edge t)))) := by
        exact Probability.avg_prod_eq_avg_avg
          (fun i t => Probability.avg (fun edge : partitionRandom F n =>
            edgeDist (i, lastCoordinateFiberPoint edge t)))
      _ = Probability.avg (fun i : Fin l =>
          Probability.avg (fun p : partitionRandom F n × F =>
            edgeDist (i, lastCoordinateFiberPoint p.1 p.2))) := by
        apply congrArg Probability.avg
        funext i
        rw [Probability.avg_avg_comm]
        exact (Probability.avg_prod_eq_avg_avg (fun edge t =>
          edgeDist (i, lastCoordinateFiberPoint edge t))).symm
      _ = Probability.avg (fun i : Fin l =>
          Probability.avg (fun x : Fin (n + 1) → F => edgeDist (i, x))) := by
        apply congrArg Probability.avg
        funext i
        exact Probability.avg_equiv eLast (fun x : Fin (n + 1) → F => edgeDist (i, x))
      _ = Probability.avg (fun z : Fin l × (Fin (n + 1) → F) => edgeDist z) := by
        exact (Probability.avg_prod_eq_avg_avg (fun i x => edgeDist (i, x))).symm
  calc
    _ = Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          Probability.avg (fun a : Fin l × F =>
            edgeDist (a.1, lastCoordinateFiberPoint r.edgeFiber a.2))) := hsource
    _ = Probability.avg (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B =>
          f p.1 p.2) := hreindex
    _ = Probability.avg g := hcollapse
    _ = _ := by simpa [edgeDist] using hambient

set_option maxHeartbeats 5000000 in
/-- **Claim 8.3** for the edge component: if the five oracle tables read by the edge test are each
`8ε`-close to corrected tables, and the corrected values satisfy the edge rule with probability
at most `ε`, then the average distance of the edge view from its accepting code is at least
`(1 - 41ε) / 5`. -/
theorem algebraicTestFieldView_edgeDistance_avg_ge_claim83
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h : ℕ} {ε : ℝ}
    [Nonempty (edgeQuerySlot F l)]
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin (n + 1) → F)) → F)
    (hclose₀ : Probability.eventProb (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 0) ≠ p₀' x) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 1) ≠ p₁' x) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1) ≠ a' x) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
          (assignmentSlot (nextLayer x.1)) ≠ b₀' x) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
          (assignmentSlot (nextLayer x.1)) ≠ b₁' x) ≤ 8 * ε)
    (hidentity : Probability.eventProb (fun x : Fin l × (Fin (n + 1) → F) =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ x) ≤ ε) :
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) := by
  let : Nonempty (Fin l) := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (edgeQuerySlot F l))
    exact ⟨q.1⟩
  rw [algebraicTestFieldView_edgeDistance_avg_eq assignment constraint direction pivot nodes
    nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁]
  exact edgeConsistency_expectedDistance_ge_claim83
    edgeRule₀ edgeRule₁
    (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint x.2
        (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 0))
    (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint x.2
        (constraintSlot x.1 (0 : Fin (n + 1 + 1)) 1))
    (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
    (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
        (assignmentSlot (nextLayer x.1)))
    (fun x : Fin l × (Fin (n + 1) → F) =>
      bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
        (assignmentSlot (nextLayer x.1)))
    p₀' p₁' a' b₀' b₁' hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity

/-- The common random string of the algebraic test is a product, so in dimension one a function of
its zero-propagation coordinate alone has the same average over the whole string as over that
coordinate: the low-degree, edge and identity samples average out. -/
theorem algebraicTestRandom_avg_comp_zeroLine
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {L H : ℕ}
    (hL : 0 < L)
    (pivot : Y → Fin 1)
    (f : zeroPropagationRandom F L 1 → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => f r.zeroLine) =
      Probability.avg f := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let : Nonempty (partitionRandom F 0) :=
    ⟨fun x => Fin.elim0 x⟩
  let i₀ : Fin L := ⟨0, hL⟩
  let zeroSample : zeroPropagationRandom F L 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let : Nonempty (zeroPropagationRandom F L 1) := ⟨zeroSample⟩
  let B := partitionRandom F 0 × zeroPropagationRandom F L 1 × partitionRandom F 0
  let : Nonempty B := by
    exact ⟨⟨fun x => Fin.elim0 x, ⟨zeroSample, fun x => Fin.elim0 x⟩⟩⟩
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct
      (F := F) (Y := Y) (l := L) (n := 0) (h := H) (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y L 0 H pivot => f r.zeroLine)
  calc
    Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => f r.zeroLine) =
        Probability.avg (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B =>
          f p.2.2.1) := by
      simpa [B, algebraicTestRandomEquivProduct] using hequiv.symm
    _ = Probability.avg (fun _ : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun b : B => f b.2.1)) := by
      simpa [B] using
        (Probability.avg_prod_eq_avg_avg
          (fun (_ : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) (b : B) => f b.2.1))
    _ = Probability.avg (fun _ : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot => Probability.avg f) := by
      apply congrArg Probability.avg
      funext line
      calc
        Probability.avg (fun b : B => f b.2.1) =
            Probability.avg (fun z : zeroPropagationRandom F L 1 × partitionRandom F 0 => f z.1) := by
          change Probability.avg (fun b : partitionRandom F 0 ×
              (zeroPropagationRandom F L 1 × partitionRandom F 0) => f b.2.1) = _
          calc
            _ = Probability.avg (fun _ : partitionRandom F 0 =>
                Probability.avg (fun z : zeroPropagationRandom F L 1 × partitionRandom F 0 => f z.1)) := by
              simpa using
                (Probability.avg_prod_eq_avg_avg
                  (fun (_ : partitionRandom F 0)
                    (z : zeroPropagationRandom F L 1 × partitionRandom F 0) => f z.1))
            _ = _ := by rw [Probability.avg_const]
        _ = Probability.avg f := by
          calc
            Probability.avg (fun z : zeroPropagationRandom F L 1 × partitionRandom F 0 => f z.1) =
                Probability.avg (fun zero : zeroPropagationRandom F L 1 =>
                  Probability.avg (fun _ : partitionRandom F 0 => f zero)) := by
              simpa using
                (Probability.avg_prod_eq_avg_avg
                  (fun (zero : zeroPropagationRandom F L 1)
                    (_ : partitionRandom F 0) => f zero))
            _ = Probability.avg f := by
              apply congrArg Probability.avg
              funext zero
              rw [Probability.avg_const]
    _ = Probability.avg f := by
      rw [Probability.avg_const]

theorem algebraicTestFieldView_zeroPropagation_n0_eq_constraint
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h : ℕ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (side : Fin 2) (t : F) :
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t))))) =
      constraint r.zeroLine.2.1
        (if side = 0 then (1 : Fin 2) else 0)
        r.zeroLine.2.2.1
        (fun _ : Fin 1 => t) := by
  rcases r with ⟨lowLine, edgeFiber, ⟨j, ⟨i, ⟨b, base⟩⟩⟩, identityFiber⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  have hpoint : Function.update base.1 (0 : Fin 1) t =
      (fun _ : Fin 1 => t) := by
    funext x
    fin_cases x
    simp [Function.update]
  simp [algebraicTestFieldView, zeroPropagationFieldViewOfRandom,
    zeroPropagationFieldView, axisLinePoint, bundledFieldOracle,
    constraintSlot, hpoint]

set_option maxHeartbeats 3000000 in
theorem algebraicTestFieldView_zeroPropagationRestriction_avg_eq
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ}
    (hL : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (p : Fin l → Fin 2 → Fin 2 → Polynomial F)
    (side : Fin 2) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      relativeDistance
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t))))))
        (fun t =>
          (p r.zeroLine.2.1 (if side = 0 then (1 : Fin 2) else 0)
            r.zeroLine.2.2.1).eval t)) =
      Probability.avg (fun ib : Fin l × Fin 2 =>
        relativeDistance
          (fun x : Fin 1 → F =>
            constraint ib.1 (if side = 0 then (1 : Fin 2) else 0) ib.2 x)
          (fun x =>
            (p ib.1 (if side = 0 then (1 : Fin 2) else 0) ib.2).eval (x 0))) := by
  let stage : Fin 2 := if side = 0 then (1 : Fin 2) else 0
  let f : zeroPropagationRandom F l 1 → ℝ := fun z =>
    relativeDistance
      (fun t : F =>
        constraint z.2.1 stage z.2.2.1 (fun _ : Fin 1 => t))
      (fun t => (p z.2.1 stage z.2.2.1).eval t)
  have hsource :
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        relativeDistance
          (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
            nextLayer gamma₀ gamma₁ r
            (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t))))))
          (fun t =>
            (p r.zeroLine.2.1 stage r.zeroLine.2.2.1).eval t)) =
        Probability.avg (fun z : zeroPropagationRandom F l 1 => f z) := by
    calc
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot => f r.zeroLine) := by
        apply congrArg Probability.avg
        funext r
        unfold f
        congr 1
        · funext t
          rw [algebraicTestFieldView_zeroPropagation_n0_eq_constraint
            assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ r side t]
      _ = _ := algebraicTestRandom_avg_comp_zeroLine hL pivot f
  let eZero : (Fin l × Fin 2) ≃ zeroPropagationRandom F l 1 :=
    { toFun := fun ib =>
        ⟨0, ⟨ib.1, ⟨ib.2, ⟨fun _ => 0, by simp⟩⟩⟩⟩
      invFun := fun z => (z.2.1, z.2.2.1)
      left_inv := by
        intro ib
        rfl
      right_inv := by
        intro z
        rcases z with ⟨j, ⟨i, ⟨b, base⟩⟩⟩
        have hj : j = (0 : Fin 1) := Fin.eq_zero j
        subst j
        have hbase : base =
            (⟨fun _ : Fin 1 => 0, by simp⟩ : axisLineBase F 1 0) := by
          apply Subtype.ext
          funext x
          fin_cases x
          simpa using base.property
        subst base
        rfl }
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext j
        fin_cases j
        rfl }
  calc
    _ = Probability.avg (fun z : zeroPropagationRandom F l 1 => f z) := hsource
    _ = Probability.avg (fun ib : Fin l × Fin 2 => f (eZero ib)) :=
      (Probability.avg_equiv eZero f).symm
    _ = Probability.avg (fun ib : Fin l × Fin 2 =>
        relativeDistance
          (fun x : Fin 1 → F => constraint ib.1 stage ib.2 x)
          (fun x => (p ib.1 stage ib.2).eval (x 0))) := by
      apply congrArg Probability.avg
      funext ib
      dsimp [f, eZero]
      simpa [eOne] using
        (relativeDistance_comp_equiv eOne
          (fun x : Fin 1 → F => constraint ib.1 stage ib.2 x)
          (fun x : Fin 1 → F => (p ib.1 stage ib.2).eval (x 0)))
    _ = _ := by
      simp [stage]

set_option maxHeartbeats 4000000 in
/-- **Claim 8.4** for the zero-propagation component in dimension one, from corrected constraint
tables: if every constraint table is `ε`-close to a polynomial of total degree `≤ d` and the
corrected identity of Equation (4) holds on the sampled line with probability at most `η`, the
average distance of the zero-propagation view is at least the carrier ratio times
`(1 - d / |F| - 2ε) / 2 - η`. -/
theorem algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84_of_correctedConstraintTables
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε η : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hclose : ∀ i j b,
      relativeDistance (constraint i j b)
          (fun x => MvPolynomial.eval x (P i j b)) < ε)
    (hidentity : Probability.eventProb (fun r : AlgebraicTestRandom F Y l 0 h pivot => ∀ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P r.zeroLine.2.1 (1 : Fin (1 + 1)) r.zeroLine.2.2.1)).eval t =
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P r.zeroLine.2.1 (0 : Fin (1 + 1)) r.zeroLine.2.2.1)) nodes).eval t) ≤ η) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - (d : ℝ) / (Fintype.card F : ℝ) - 2 * ε) / 2 - η) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes view}
          (fun q : zeroPropagationQueryIndex F h =>
            algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inl q))))) := by
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let lineBase : Fin 1 → F := fun _ => 0
  let lineDirection : Fin 1 → F := fun _ => 1
  let pTable : Fin l → Fin (1 + 1) → Fin 2 → Polynomial F :=
    fun i j b => canonicalLineRestriction lineBase lineDirection (P i j b)
  let pprev : AlgebraicTestRandom F Y l 0 h pivot → Polynomial F := fun r =>
    pTable r.zeroLine.2.1 (0 : Fin (1 + 1)) r.zeroLine.2.2.1
  let pcurrent : AlgebraicTestRandom F Y l 0 h pivot → Polynomial F := fun r =>
    pTable r.zeroLine.2.1 (1 : Fin (1 + 1)) r.zeroLine.2.2.1
  have hlineEval : ∀ i j b (x : Fin 1 → F),
      (pTable i j b).eval (x 0) = MvPolynomial.eval x (P i j b) := by
    intro i j b x
    dsimp [pTable, lineBase, lineDirection]
    rw [canonicalLineRestriction_eval]
    have hx : (fun k : Fin 1 => (0 : F) + x 0 * 1) = x := by
      funext k
      fin_cases k
      simp
    rw [hx]
    rfl
  have hdegreeTable : ∀ i j b, (pTable i j b).natDegree ≤ d := by
    intro i j b
    dsimp [pTable, lineBase, lineDirection]
    exact (canonicalLineRestriction_natDegree_le (fun _ : Fin 1 => 0)
      (fun _ : Fin 1 => 1) (P i j b)).trans (hdegree i j b)
  have htableAvg : ∀ side : Fin 2,
      Probability.avg (fun ib : Fin l × Fin 2 =>
        relativeDistance
          (fun x : Fin 1 → F =>
            constraint ib.1 (if side = 0 then (1 : Fin 2) else 0) ib.2 x)
          (fun x =>
            (pTable ib.1 (if side = 0 then (1 : Fin (1 + 1)) else 0) ib.2).eval
              (x 0))) ≤ ε := by
    intro side
    rw [← Probability.avg_const (α := Fin l × Fin 2) ε]
    apply Probability.avg_le_avg
    intro ib
    have heval : (fun x : Fin 1 → F =>
        (pTable ib.1 (if side = 0 then (1 : Fin (1 + 1)) else 0) ib.2).eval (x 0)) =
        (fun x : Fin 1 → F =>
          MvPolynomial.eval x
            (P ib.1 (if side = 0 then (1 : Fin (1 + 1)) else 0) ib.2)) := by
      funext x
      exact hlineEval ib.1 (if side = 0 then (1 : Fin (1 + 1)) else 0) ib.2 x
    rw [heval]
    exact le_of_lt (hclose ib.1 (if side = 0 then (1 : Fin 2) else 0) ib.2)
  have hclosePrev : Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      relativeDistance
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((1 : Fin 2), t))))))
        (fun t => (pprev r).eval t)) ≤ ε := by
    dsimp [pprev]
    calc
      _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          relativeDistance
            (fun x : Fin 1 → F => constraint ib.1 0 ib.2 x)
            (fun x => (pTable ib.1 0 ib.2).eval (x 0))) := by
        simpa [pTable, lineBase, lineDirection] using
          (algebraicTestFieldView_zeroPropagationRestriction_avg_eq
            (hL := hl) assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
            pTable (side := (1 : Fin 2)))
      _ ≤ ε := by simpa using htableAvg (1 : Fin 2)
  have hcloseCurr : Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      relativeDistance
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((0 : Fin 2), t))))))
        (fun t => (pcurrent r).eval t)) ≤ ε := by
    dsimp [pcurrent]
    calc
      _ = Probability.avg (fun ib : Fin l × Fin 2 =>
          relativeDistance
            (fun x : Fin 1 → F => constraint ib.1 1 ib.2 x)
            (fun x => (pTable ib.1 1 ib.2).eval (x 0))) := by
        simpa [pTable, lineBase, lineDirection] using
          (algebraicTestFieldView_zeroPropagationRestriction_avg_eq
            (hL := hl) assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
            pTable (side := (0 : Fin 2)))
      _ ≤ ε := by simpa using htableAvg (0 : Fin 2)
  have hdegPrev : ∀ r, (pprev r).natDegree ≤ d := by
    intro r
    exact hdegreeTable r.zeroLine.2.1 (0 : Fin (1 + 1)) r.zeroLine.2.2.1
  have hdegCurr : ∀ r, (pcurrent r).natDegree ≤ d := by
    intro r
    exact hdegreeTable r.zeroLine.2.1 (1 : Fin (1 + 1)) r.zeroLine.2.2.1
  have hidentity' : Probability.eventProb (fun r : AlgebraicTestRandom F Y l 0 h pivot => ∀ t : F,
      (pcurrent r).eval t =
        (zeroPropagationInterpolant (pprev r) nodes).eval t) ≤ η := by
    simpa [pprev, pcurrent, pTable, lineBase, lineDirection] using hidentity
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let i₀ : Fin l := ⟨0, hl⟩
  let zeroSample : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
    Classical.choice (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := by
    exact ⟨{
      lowLine := line
      edgeFiber := fun _ => 0
      zeroLine := zeroSample
      identityFiber := fun _ => 0 }⟩
  let queryView : AlgebraicTestRandom F Y l 0 h pivot →
      zeroPropagationQueryIndex F h → F := fun r q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q)))
  have hviewPrev : ∀ r t,
      queryView r (Sum.inl ((1 : Fin 2), t)) =
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((1 : Fin 2), t)))))) t := by
    intro r t
    rfl
  have hviewCurr : ∀ r t,
      queryView r (Sum.inl ((0 : Fin 2), t)) =
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((0 : Fin 2), t)))))) t := by
    intro r t
    rfl
  have hquery := zeroPropagationQuery_expectedDistance_ge_accepts
    d d nodes queryView
    (fun r t => algebraicTestFieldView assignment constraint direction pivot nodes
      nextLayer gamma₀ gamma₁ r
      (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((1 : Fin 2), t))))))
    (fun r t => algebraicTestFieldView assignment constraint direction pivot nodes
      nextLayer gamma₀ gamma₁ r
      (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((0 : Fin 2), t))))))
    pprev pcurrent hviewPrev hviewCurr hdegPrev hdegCurr le_rfl hclosePrev hcloseCurr hidentity'
  simpa [queryView, algebraicZeroPropagationAccepts] using hquery

set_option maxHeartbeats 3000000 in
/-- **Claim 8.4** for the zero-propagation component: if the two line restrictions in the view are
on average `ε`-close to polynomials of degree `≤ d` that satisfy Equation (4) with probability at
most `η`, the average distance of the zero-propagation view from its accepting code is at least the
carrier ratio times `(1 - d / |F| - 2ε) / 2 - η`. -/
theorem algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h d : ℕ} {ε η : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (pprev pcurrent : AlgebraicTestRandom F Y l n h pivot → Polynomial F)
    (hdegPrev : ∀ r, (pprev r).natDegree ≤ d)
    (hdegCurr : ∀ r, (pcurrent r).natDegree ≤ d)
    (hclosePrev : Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
      relativeDistance
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl
            (Sum.inl ((1 : Fin 2), t))))))
        (fun t => (pprev r).eval t)) ≤ ε)
    (hcloseCurr : Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
      relativeDistance
        (fun t : F => algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (Sum.inr (Sum.inr (Sum.inl
            (Sum.inl ((0 : Fin 2), t))))))
        (fun t => (pcurrent r).eval t)) ≤ ε)
    (hidentity : Probability.eventProb (fun r : AlgebraicTestRandom F Y l n h pivot => ∀ t : F,
      (pcurrent r).eval t =
        (zeroPropagationInterpolant (pprev r) nodes).eval t) ≤ η) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - (d : ℝ) / (Fintype.card F : ℝ) - 2 * ε) / 2 - η) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes view}
          (fun q : zeroPropagationQueryIndex F h =>
            algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inl q))))) := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let i₀ : Fin l := ⟨0, hl⟩
  let zeroSample : zeroPropagationRandom F l (n + 1) :=
    ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot :=
    Classical.choice (inferInstance :
      Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot))
  let : Nonempty (AlgebraicTestRandom F Y l n h pivot) := by
    exact ⟨{
      lowLine := line
      edgeFiber := fun _ => 0
      zeroLine := zeroSample
      identityFiber := fun _ => 0 }⟩
  let queryView : AlgebraicTestRandom F Y l n h pivot →
      zeroPropagationQueryIndex F h → F := fun r q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q)))
  let previous : AlgebraicTestRandom F Y l n h pivot → F → F := fun r t =>
    queryView r (Sum.inl ((1 : Fin 2), t))
  let current : AlgebraicTestRandom F Y l n h pivot → F → F := fun r t =>
    queryView r (Sum.inl ((0 : Fin 2), t))
  have hviewPrev : ∀ r t,
      queryView r (Sum.inl ((1 : Fin 2), t)) = previous r t := by
    intro r t
    rfl
  have hviewCurr : ∀ r t,
      queryView r (Sum.inl ((0 : Fin 2), t)) = current r t := by
    intro r t
    rfl
  have h := zeroPropagationQuery_expectedDistance_ge_accepts
    d d nodes queryView previous current pprev pcurrent
    hviewPrev hviewCurr hdegPrev hdegCurr le_rfl
    (by simpa [previous, queryView] using hclosePrev)
    (by simpa [current, queryView] using hcloseCurr)
    hidentity
  simpa [queryView, algebraicZeroPropagationAccepts] using h

set_option maxHeartbeats 5000000 in
/-- **Undiluted Claim 8.4 at one component.**

The `1 / (2l)` in
`algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84_at_correctedConstraint` comes only
from `AlgebraicTestRandom.zeroLine` *sampling* the component `i` and the bit `b`; the paper's Robust
Zero Propagation Test runs every `(i, b)` on the same line.  This is the fixed-`(i, b)` content of
Claim 8.4, with no dilution: the violating component's own zero-propagation view is `(1 - 19ε)/2`
far (relative to the two-line part of the query carrier) from the accepting code. -/
theorem zeroPropagationFieldView_distance_ge_claim84_at
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l h d : ℕ} {ε : ℝ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (i : Fin l) (b : Fin 2)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ j b, (P i j b).totalDegree ≤ d)
    (hclosePrev : relativeDistance (constraint i 0 b)
        (fun x => MvPolynomial.eval x (P i 0 b)) ≤ 8 * ε)
    (hcloseCurr : relativeDistance (constraint i 1 b)
        (fun x => MvPolynomial.eval x (P i 1 b)) ≤ 8 * ε)
    (hnonidentity : ∃ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (1 : Fin (1 + 1)) b)).eval t ≠
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)) nodes).eval t)
    (hdegreeField : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2) ≤
      distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts d nodes w}
        (zeroPropagationFieldViewOfRandom assignment constraint nodes
          (⟨0, ⟨i, ⟨b, ⟨fun _ : Fin 1 => 0, by simp⟩⟩⟩⟩ :
            zeroPropagationRandom F l 1)) := by
  classical
  let : Nonempty (Fin l) := ⟨i⟩
  let lineBase : Fin 1 → F := fun _ => 0
  let lineDirection : Fin 1 → F := fun _ => 1
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t _ => t
      invFun := fun x => x 0
      left_inv := by intro t; rfl
      right_inv := by
        intro x
        funext j
        fin_cases j
        rfl }
  let pprev : Polynomial F :=
    canonicalLineRestriction lineBase lineDirection
      (P i (0 : Fin (1 + 1)) b)
  let pcurrent : Polynomial F :=
    canonicalLineRestriction lineBase lineDirection
      (P i (1 : Fin (1 + 1)) b)
  have hlineEval : ∀ j (x : Fin 1 → F),
      (canonicalLineRestriction lineBase lineDirection (P i j b)).eval (x 0) =
        MvPolynomial.eval x (P i j b) := by
    intro j x
    dsimp [lineBase, lineDirection]
    rw [canonicalLineRestriction_eval]
    have hx : (fun k : Fin 1 => (0 : F) + x 0 * 1) = x := by
      funext k
      fin_cases k
      simp
    rw [hx]
    rfl
  have hdegreePrev : pprev.natDegree ≤ d := by
    dsimp [pprev]
    exact (canonicalLineRestriction_natDegree_le lineBase lineDirection
      (P i (0 : Fin (1 + 1)) b)).trans (hdegree 0 b)
  have hdegreeCurr : pcurrent.natDegree ≤ d := by
    dsimp [pcurrent]
    exact (canonicalLineRestriction_natDegree_le lineBase lineDirection
      (P i (1 : Fin (1 + 1)) b)).trans (hdegree 1 b)
  have hclosePrevLine : relativeDistance
      (fun t : F => constraint i 0 b (fun _ : Fin 1 => t))
      (fun t => pprev.eval t) ≤ 8 * ε := by
    have hword : (fun t : F => constraint i 0 b (fun _ : Fin 1 => t)) =
        (fun t : F => constraint i 0 b (eOne t)) := by
      funext t
      simp [eOne]
    have hpoly : (fun t : F => pprev.eval t) =
        (fun t : F => MvPolynomial.eval (eOne t) (P i 0 b)) := by
      funext t
      have h := hlineEval (0 : Fin (1 + 1)) (eOne t)
      simpa [pprev, eOne] using h
    rw [hword, hpoly]
    rw [relativeDistance_comp_equiv eOne
      (fun x : Fin 1 → F => constraint i 0 b x)
      (fun x : Fin 1 → F => MvPolynomial.eval x (P i 0 b))]
    exact hclosePrev
  have hcloseCurrLine : relativeDistance
      (fun t : F => constraint i 1 b (fun _ : Fin 1 => t))
      (fun t => pcurrent.eval t) ≤ 8 * ε := by
    have hword : (fun t : F => constraint i 1 b (fun _ : Fin 1 => t)) =
        (fun t : F => constraint i 1 b (eOne t)) := by
      funext t
      simp [eOne]
    have hpoly : (fun t : F => pcurrent.eval t) =
        (fun t : F => MvPolynomial.eval (eOne t) (P i 1 b)) := by
      funext t
      have h := hlineEval (1 : Fin (1 + 1)) (eOne t)
      simpa [pcurrent, eOne] using h
    rw [hword, hpoly]
    rw [relativeDistance_comp_equiv eOne
      (fun x : Fin 1 → F => constraint i 1 b x)
      (fun x : Fin 1 → F => MvPolynomial.eval x (P i 1 b))]
    exact hcloseCurr
  let z : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i, ⟨b, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  let C : Set (zeroPropagationQueryIndex F h → F) :=
    {view | algebraicZeroPropagationAccepts d nodes view}
  let f : zeroPropagationRandom F l 1 → ℝ := fun z =>
    distanceToCode C (zeroPropagationFieldViewOfRandom assignment constraint nodes z)
  let queryView : Unit → zeroPropagationQueryIndex F h → F := fun _ q =>
    zeroPropagationFieldViewOfRandom assignment constraint nodes z q
  let previous : Unit → F → F := fun _ t =>
    zeroPropagationFieldViewOfRandom assignment constraint nodes z (Sum.inl ((1 : Fin 2), t))
  let current : Unit → F → F := fun _ t =>
    zeroPropagationFieldViewOfRandom assignment constraint nodes z (Sum.inl ((0 : Fin 2), t))
  have hviewPrev : ∀ u t, queryView u (Sum.inl ((1 : Fin 2), t)) = previous u t := by
    intro u t
    rfl
  have hviewCurr : ∀ u t, queryView u (Sum.inl ((0 : Fin 2), t)) = current u t := by
    intro u t
    rfl
  have hpoint (t : F) :
      Function.update (fun _ : Fin 1 => 0) (0 : Fin 1) t =
        (fun _ : Fin 1 => t) := by
    funext x
    fin_cases x
    simp [Function.update]
  have hprevious : (fun t : F =>
      zeroPropagationFieldViewOfRandom assignment constraint nodes z
        (Sum.inl ((1 : Fin 2), t))) =
      (fun t : F => constraint i 0 b (fun _ : Fin 1 => t)) := by
    funext t
    simp [zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
      axisLinePoint, bundledFieldOracle, constraintSlot, z, hpoint]
  have hcurrent : (fun t : F =>
      zeroPropagationFieldViewOfRandom assignment constraint nodes z
        (Sum.inl ((0 : Fin 2), t))) =
      (fun t : F => constraint i 1 b (fun _ : Fin 1 => t)) := by
    funext t
    simp [zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
      axisLinePoint, bundledFieldOracle, constraintSlot, z, hpoint]
  have hclosePrevUnit : Probability.avg (fun _ : Unit =>
      relativeDistance (previous () ) (fun t => pprev.eval t)) ≤ 8 * ε := by
    rw [Probability.avg_const]
    rw [show previous () = (fun t : F =>
      zeroPropagationFieldViewOfRandom assignment constraint nodes z
        (Sum.inl ((1 : Fin 2), t))) by rfl, hprevious]
    exact hclosePrevLine
  have hcloseCurrUnit : Probability.avg (fun _ : Unit =>
      relativeDistance (current ()) (fun t => pcurrent.eval t)) ≤ 8 * ε := by
    rw [Probability.avg_const]
    rw [show current () = (fun t : F =>
      zeroPropagationFieldViewOfRandom assignment constraint nodes z
        (Sum.inl ((0 : Fin 2), t))) by rfl, hcurrent]
    exact hcloseCurrLine
  have hnotidentity : ¬ (∀ t : F, pcurrent.eval t =
      (zeroPropagationInterpolant pprev nodes).eval t) := by
    intro hall
    rcases hnonidentity with ⟨t, ht⟩
    exact ht (hall t)
  have hidentityUnit : Probability.eventProb (fun _ : Unit => ∀ t : F,
      pcurrent.eval t = (zeroPropagationInterpolant pprev nodes).eval t) ≤ 0 := by
    simp [hnotidentity]
  have hfixed := zeroPropagationQuery_expectedDistance_ge_accepts
    (ε := 8 * ε) (η := 0) d d nodes queryView previous current
    (fun _ => pprev) (fun _ => pcurrent) hviewPrev hviewCurr
    (fun _ => hdegreePrev) (fun _ => hdegreeCurr) le_rfl
    hclosePrevUnit hcloseCurrUnit hidentityUnit
  have hfixed' :
      ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - (d : ℝ) / (Fintype.card F : ℝ) - 2 * (8 * ε)) / 2) ≤ f z := by
    have hfixed0 := hfixed
    change _ ≤ Probability.avg (fun _ : Unit =>
      distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          zeroPropagationQueryAccepts d nodes
            (fun t => w (Sum.inl ((1 : Fin 2), t)))
            (fun t => w (Sum.inl ((0 : Fin 2), t)))
            (fun k => w (Sum.inr k))}
        (zeroPropagationFieldViewOfRandom assignment constraint nodes z)) at hfixed0
    rw [Probability.avg_const] at hfixed0
    simpa [f, C, algebraicZeroPropagationAccepts] using hfixed0
  have hqnonneg : (0 : ℝ) ≤
      (Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) := by positivity
  show ((Fintype.card (Fin 2 × F) : ℝ) /
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
      ((1 - 19 * ε) / 2) ≤ f z
  apply (mul_le_mul_of_nonneg_left ?_ hqnonneg).trans hfixed'
  have heps : 0 ≤ ε := le_trans (by positivity :
    (0 : ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ)) hdegreeField
  linarith [hdegreeField, heps]


set_option maxHeartbeats 5000000 in
/-- Claim 8.4 averaged over the verifier's randomness, for a fixed violating component `i` and bit
`b` in dimension one.  The random zero-propagation line selects `(i, b)` with probability
`1 / (2l)`, which gives the extra factor `1 / |Fin l × Fin 2|` compared with
`zeroPropagationFieldView_distance_ge_claim84_at`. -/
theorem algebraicTestFieldView_zeroPropagationDistance_avg_ge_claim84_at_correctedConstraint
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (i : Fin l) (b : Fin 2)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ j b, (P i j b).totalDegree ≤ d)
    (hclosePrev : relativeDistance (constraint i 0 b)
        (fun x => MvPolynomial.eval x (P i 0 b)) ≤ 8 * ε)
    (hcloseCurr : relativeDistance (constraint i 1 b)
        (fun x => MvPolynomial.eval x (P i 1 b)) ≤ 8 * ε)
    (hnonidentity : ∃ t : F,
      (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
        (P i (1 : Fin (1 + 1)) b)).eval t ≠
      (zeroPropagationInterpolant
        (canonicalLineRestriction (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
          (P i (0 : Fin (1 + 1)) b)) nodes).eval t)
    (hdegreeField : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
        ((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts d nodes view}
          (fun q : zeroPropagationQueryIndex F h =>
            algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inl q))))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let C : Set (zeroPropagationQueryIndex F h → F) :=
    {view | algebraicZeroPropagationAccepts d nodes view}
  let f : zeroPropagationRandom F l 1 → ℝ := fun z =>
    distanceToCode C (zeroPropagationFieldViewOfRandom assignment constraint nodes z)
  let z : zeroPropagationRandom F l 1 :=
    ⟨0, ⟨i, ⟨b, ⟨fun _ => 0, by simp⟩⟩⟩⟩
  have hfixedFinal :
      ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - 19 * ε) / 2) ≤ f z :=
    zeroPropagationFieldView_distance_ge_claim84_at assignment constraint nodes i b P
      hdegree hclosePrev hcloseCurr hnonidentity hdegreeField
  have hsource : Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      distanceToCode C (fun q =>
        algebraicTestFieldView assignment constraint direction pivot nodes
          nextLayer gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q))))) =
      Probability.avg f := by
    calc
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot => f r.zeroLine) := by
        apply congrArg Probability.avg
        funext r
        rfl
      _ = _ := algebraicTestRandom_avg_comp_zeroLine hl pivot f
  let eZero : (Fin l × Fin 2) ≃ zeroPropagationRandom F l 1 :=
    { toFun := fun ib =>
        ⟨0, ⟨ib.1, ⟨ib.2, ⟨fun _ => 0, by simp⟩⟩⟩⟩
      invFun := fun z => (z.2.1, z.2.2.1)
      left_inv := by intro ib; rfl
      right_inv := by
        intro z
        rcases z with ⟨j, ⟨i', ⟨b', base⟩⟩⟩
        have hj : j = (0 : Fin 1) := Fin.eq_zero j
        subst j
        have hbase : base =
            (⟨fun _ : Fin 1 => 0, by simp⟩ : axisLineBase F 1 0) := by
          apply Subtype.ext
          funext x
          fin_cases x
          simpa using base.property
        subst base
        rfl }
  have hselected : (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * f z ≤
      Probability.avg (fun ib : Fin l × Fin 2 => f (eZero ib)) := by
    let g : Fin l × Fin 2 → ℝ := fun ib => f (eZero ib)
    have hz : z = eZero (i, b) := by
      simp [z, eZero]
    have hg : ∀ ib, 0 ≤ g ib := by
      intro ib
      exact distanceToCode_nonneg C
        (zeroPropagationFieldViewOfRandom assignment constraint nodes (eZero ib))
    have hsum : g (i, b) ≤ ∑ ib : Fin l × Fin 2, g ib := by
      exact Finset.single_le_sum (fun ib _ => hg ib) (Finset.mem_univ (i, b))
    have hcard : (0 : ℝ) ≤ (Fintype.card (Fin l × Fin 2) : ℝ) := by
      exact Nat.cast_nonneg _
    calc
      _ = g (i, b) / (Fintype.card (Fin l × Fin 2) : ℝ) := by
        rw [show f z = g (i, b) by simp [g, hz]]
        ring
      _ ≤ (∑ ib : Fin l × Fin 2, g ib) /
          (Fintype.card (Fin l × Fin 2) : ℝ) :=
        div_le_div_of_nonneg_right hsum hcard
      _ = Probability.avg g := by rfl
  calc
    _ = Probability.avg f := hsource
    _ = Probability.avg (fun ib : Fin l × Fin 2 => f (eZero ib)) :=
      (Probability.avg_equiv eZero f).symm
    _ ≥ (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * f z := hselected
    _ ≥ (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) *
        (((Fintype.card (Fin 2 × F) : ℝ) /
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
          ((1 - 19 * ε) / 2)) := by
      gcongr
    _ = _ := by ring

end

end
end PCP.BGHSV04
