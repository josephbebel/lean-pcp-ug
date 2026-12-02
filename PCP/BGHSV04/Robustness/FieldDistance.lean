import PCP.BGHSV04.Verifier.BinaryPredicate
import PCP.BGHSV04.Verifier.CommonView
import PCP.BGHSV04.Transform.ErrorReduction
import PCP.BGHSV04.Verifier.LocalAcceptingCode
import PCP.BGHSV04.LowDegree.Rejection
import PCP.BGHSV04.Verifier.CarrierDistance

/-!
# §8.2: distance of the field-valued algebraic test view

Section 8.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, bounds
the distance of the verifier's field-valued view from its accepting code.  The four algebraic tests
occupy a right-associated disjoint query carrier.  This file splits that carrier into the two
low-degree components (assignment and constraint lines) and the remaining edge-consistency,
zero-propagation and identity components.  It keeps the full finite-carrier distance and both
component cardinalities, so Claims 8.1--8.4 can be applied to each component before they are
averaged together.

## Main results

* `algebraicTestFieldDistance_ge_lowDegree_add_tail`: the weighted sum of the two component
  distances is at most the weighted distance of the whole view.
* `lowDegreeDimensionOne_algebraicTestFieldDistance_avg_ge_weighted_lowDegree_add_tail`: the
  averaged form in dimension one, with the low-degree part bounded below by univariate farness.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- Acceptance of the low-degree component of the algebraic test: every assignment line has degree
`≤ assignmentDegree` and every constraint line has degree `≤ constraintDegree`. -/
def algebraicLowDegreeAccepts
    {F : Type*} [Field F]
    {l n : ℕ}
    (assignmentDegree constraintDegree : ℕ)
    (view : lowDegreeQuerySlot F l (n + 1) → F) : Prop :=
  (∀ i : Fin l,
    lowDegreeLineAccepts assignmentDegree
      (fun t : F => view (Sum.inl (i, t)))) ∧
  (∀ i : Fin l, ∀ j : Fin (n + 2), ∀ b : Fin 2,
    lowDegreeLineAccepts constraintDegree
      (fun t : F => view (Sum.inr (i, j, b, t))))

/-- Acceptance of the remaining components of the algebraic test for the random choice `r`: every
edge-consistency query accepts, the zero-propagation query accepts, and every identity-test entry
is `0`. -/
def algebraicTailAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ) (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : edgeQuerySlot F l ⊕
      zeroPropagationQueryIndex F h ⊕ identityQuerySlot F l → F) : Prop :=
  (∀ i : Fin l, ∀ t : F,
    edgeConsistencyAccepts edgeRule₀ edgeRule₁
      (fun k : Fin 5 => view (Sum.inl (i, k, t)))
      (i, lastCoordinateFiberPoint r.edgeFiber t)) ∧
  (zeroPropagationQueryAccepts constraintDegree nodes
    (fun t : F =>
      view (Sum.inr (Sum.inl (Sum.inl ((1 : Fin 2), t)))))
    (fun t : F =>
      view (Sum.inr (Sum.inl (Sum.inl ((0 : Fin 2), t)))))
    (fun k : Fin h =>
      view (Sum.inr (Sum.inl (Sum.inr k))))) ∧
  (∀ i : Fin l, ∀ t : F,
    view (Sum.inr (Sum.inr (i, (0 : Fin 2), t))) = 0 ∧
    view (Sum.inr (Sum.inr (i, (1 : Fin 2), t))) = 0)

set_option maxHeartbeats 800000 in
/-- Splitting the algebraic test view: the distances of its low-degree part and of its remaining
part from their accepting codes, weighted by the component sizes, sum to at most the distance of the
whole view from `algebraicTestFieldAccepts`, weighted by the full carrier size. -/
theorem algebraicTestFieldDistance_ge_lowDegree_add_tail
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    [Fintype (lowDegreeQuerySlot F l (n + 1))]
    [Fintype (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l)]
    [DecidableEq (lowDegreeQuerySlot F l (n + 1))]
    [DecidableEq (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l)]
    [Nonempty (lowDegreeQuerySlot F l (n + 1))]
    [Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l)]
    (fieldView : algebraicQuerySlot F l n h → F)
    (hC : ({view : algebraicQuerySlot F l n h → F |
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (lowDegreeQuerySlot F l (n + 1)) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F l (n + 1) → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => fieldView (Sum.inl q)) +
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
              identityQuerySlot F l → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr q)) ≤
      (Fintype.card (algebraicQuerySlot F l n h) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l n h → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          fieldView := by
  let C : Set (algebraicQuerySlot F l n h → F) :=
    {view | algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r view}
  let CA : Set (lowDegreeQuerySlot F l (n + 1) → F) :=
    {view | algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
  let CB : Set (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l → F) :=
    {view | algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
  have hprojA : ∀ c ∈ C,
      (fun a => c (Sum.inl a)) ∈ CA := by
    intro c hc
    change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r c at hc
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree
      (fun a => c (Sum.inl a))
    simpa [C, CA, algebraicLowDegreeAccepts, algebraicTestFieldAccepts] using
      And.intro hc.1 hc.2.1
  have hprojB : ∀ c ∈ C,
      (fun b => c (Sum.inr b)) ∈ CB := by
    intro c hc
    change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r c at hc
    change algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r
      (fun b => c (Sum.inr b))
    simpa [C, CB, algebraicTailAccepts, algebraicTestFieldAccepts] using
      And.intro hc.2.2.1 (And.intro hc.2.2.2.1 hc.2.2.2.2)
  simpa only [C, CA, CB] using
    (distanceToCode_sum_ge_add
      (A := lowDegreeQuerySlot F l (n + 1))
      (B := edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l)
      (Alphabet := F) (C := C) (CA := CA) (CB := CB) (w := fieldView)
      hprojA hprojB hC)

set_option maxHeartbeats 800000 in
/-- The averaged form of `algebraicTestFieldDistance_ge_lowDegree_add_tail` over the verifier's
randomness. -/
theorem algebraicTestFieldDistance_avg_ge_lowDegree_add_tail
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (fieldView : AlgebraicTestRandom F Y l n h pivot →
      algebraicQuerySlot F l n h → F)
    [Fintype (lowDegreeQuerySlot F l (n + 1))]
    [Fintype (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l)]
    [DecidableEq (lowDegreeQuerySlot F l (n + 1))]
    [DecidableEq (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l)]
    [Nonempty (lowDegreeQuerySlot F l (n + 1))]
    [Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l)]
    (hC : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      ({view : algebraicQuerySlot F l n h → F |
        algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (lowDegreeQuerySlot F l (n + 1)) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l (n + 1) → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q => fieldView r (Sum.inl q))) +
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView r (Sum.inr q))) ≤
      (Fintype.card (algebraicQuerySlot F l n h) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            {view : algebraicQuerySlot F l n h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view}
            (fieldView r)) := by
  have hpoint : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      (Fintype.card (lowDegreeQuerySlot F l (n + 1)) : ℝ) *
          distanceToCode
            {view : lowDegreeQuerySlot F l (n + 1) → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q => fieldView r (Sum.inl q)) +
        (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
            identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView r (Sum.inr q)) ≤
        (Fintype.card (algebraicQuerySlot F l n h) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l n h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view}
            (fieldView r) := by
    intro r
    exact algebraicTestFieldDistance_ge_lowDegree_add_tail
      pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r
      (fieldView r) (hC r)
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left, Probability.avg_mul_left] at havg
  exact havg

set_option maxHeartbeats 800000 in
/-- Product-code average for the assignment half of the low-degree component in dimension one: if
each assignment oracle `i` is `8ε`-far from every polynomial of degree `≤ d`, then the average
over canonical lines of the distance of the assignment line views from the accepting code is at
least `8ε`.  The component index `i` is the outer coordinate and the line parameter the inner
coordinate. -/
theorem lowDegreeDimensionOne_assignment_avg_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (oracle : Fin l → (Fin 1 → F) → F)
    (hfar : ∀ i : Fin l, ∀ p : Polynomial F, p.natDegree ≤ d →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        oracle i x ≠ p.eval (x 0))) :
    8 * ε ≤
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {view : Fin l × F → F |
            ∀ i : Fin l, lowDegreeLineAccepts d (fun t : F => view (i, t))}
          (fun q : Fin l × F =>
            oracle q.1 (canonicalLinePoint direction pivot line q.2))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let C : Fin l → Set (F → F) :=
    fun _ => {v | lowDegreeLineAccepts d v}
  let assignmentCode : Set (Fin l × F → F) :=
    {view | ∀ i : Fin l, lowDegreeLineAccepts d (fun t : F => view (i, t))}
  let componentDistance : Fin l → PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun i line => distanceToCode (C i)
      (fun t : F => oracle i (canonicalLinePoint direction pivot line t))
  let assignmentDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode assignmentCode
      (fun q : Fin l × F =>
        oracle q.1 (canonicalLinePoint direction pivot line q.2))
  change 8 * ε ≤ Probability.avg assignmentDistance
  have hC : ∀ i : Fin l, (C i).Nonempty := by
    intro i
    refine ⟨fun _ => 0, ?_⟩
    exact lowDegreeLineAccepts_zero d
  have hfixed : ∀ i : Fin l,
      8 * ε ≤ Probability.avg (componentDistance i) := by
    intro i
    dsimp [componentDistance]
    exact lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness
      direction pivot hdir (oracle i) (hfar i)
  have hcode : productCode C = assignmentCode := by
    ext view
    simp [productCode, assignmentCode, C]
  have hprod (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      assignmentDistance line = Probability.avg (fun i : Fin l => componentDistance i line) := by
    dsimp [assignmentDistance]
    rw [← hcode]
    exact distanceToCode_product_eq_avg C hC _
  have hcomponent :
      8 * ε ≤ Probability.avg (fun i : Fin l => Probability.avg (componentDistance i)) := by
    rw [← Probability.avg_const (α := Fin l) (8 * ε)]
    exact Probability.avg_le_avg hfixed
  have hcomm :
      Probability.avg (fun i : Fin l => Probability.avg (componentDistance i)) =
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun i : Fin l => componentDistance i line)) :=
    by
      exact Probability.avg_avg_comm (fun i line => componentDistance i line)
  calc
    8 * ε ≤ Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun i : Fin l => componentDistance i line)) := by
      rw [← hcomm]
      exact hcomponent
    _ = Probability.avg assignmentDistance := by
      apply congrArg Probability.avg
      funext line
      exact (hprod line).symm

set_option maxHeartbeats 800000 in
/-- The constraint-line counterpart of
`lowDegreeDimensionOne_assignment_avg_distance_ge_of_univariate_farness`. -/
theorem lowDegreeDimensionOne_constraint_avg_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (oracle : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hfar : ∀ i : Fin l, ∀ j b : Fin 2, ∀ p : Polynomial F, p.natDegree ≤ d →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        oracle i j b x ≠ p.eval (x 0))) :
    8 * ε ≤
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {view : Fin l × Fin 2 × Fin 2 × F → F |
            ∀ i : Fin l, ∀ j b : Fin 2,
              lowDegreeLineAccepts d (fun t : F => view (i, j, b, t))}
          (fun q : Fin l × Fin 2 × Fin 2 × F =>
            oracle q.1 q.2.1 q.2.2.1
              (canonicalLinePoint direction pivot line q.2.2.2))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let C : Fin 2 → Set (F → F) :=
    fun _ => {v | lowDegreeLineAccepts d v}
  let middleCode : Fin l → Fin 2 → Set (Fin 2 × F → F) :=
    fun _ _ => productCode C
  let innerCode : Fin l → Set (Fin 2 × (Fin 2 × F) → F) :=
    fun i => productCode (fun j : Fin 2 => middleCode i j)
  let constraintCode : Set (Fin l × (Fin 2 × (Fin 2 × F)) → F) :=
    productCode innerCode
  let componentDistance : Fin l → Fin 2 → Fin 2 →
      PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun i j b line => distanceToCode (C b)
      (fun t : F => oracle i j b
        (canonicalLinePoint direction pivot line t))
  let constraintDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode constraintCode
      (fun q : Fin l × (Fin 2 × (Fin 2 × F)) =>
        oracle q.1 q.2.1 q.2.2.1
          (canonicalLinePoint direction pivot line q.2.2.2))
  change 8 * ε ≤ Probability.avg constraintDistance
  have hC : ∀ b : Fin 2, (C b).Nonempty := by
    intro b
    refine ⟨fun _ => 0, ?_⟩
    exact lowDegreeLineAccepts_zero d
  have hMiddleC : ∀ i : Fin l, ∀ j : Fin 2, (middleCode i j).Nonempty := by
    intro i j
    choose c hc using hC
    exact ⟨fun q => c q.1 q.2, by
      intro b
      exact hc b⟩
  have hInnerC : ∀ i : Fin l, (innerCode i).Nonempty := by
    intro i
    choose c hc using hMiddleC i
    exact ⟨fun q => c q.1 q.2, by
      intro j
      exact hc j⟩
  have hfixed : ∀ i : Fin l, ∀ j b : Fin 2,
      8 * ε ≤ Probability.avg (componentDistance i j b) := by
    intro i j b
    dsimp [componentDistance]
    exact lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness
      direction pivot hdir (oracle i j b) (hfar i j b)
  have hcomponentB : ∀ i : Fin l, ∀ j : Fin 2,
      8 * ε ≤ Probability.avg (fun b : Fin 2 => Probability.avg (componentDistance i j b)) := by
    intro i j
    rw [← Probability.avg_const (α := Fin 2) (8 * ε)]
    exact Probability.avg_le_avg (hfixed i j)
  have hcomponentJ : ∀ i : Fin l,
      8 * ε ≤ Probability.avg (fun j : Fin 2 =>
        Probability.avg (fun b : Fin 2 => Probability.avg (componentDistance i j b))) := by
    intro i
    rw [← Probability.avg_const (α := Fin 2) (8 * ε)]
    exact Probability.avg_le_avg (hcomponentB i)
  have hcomponent :
      8 * ε ≤ Probability.avg (fun i : Fin l =>
        Probability.avg (fun j : Fin 2 =>
          Probability.avg (fun b : Fin 2 => Probability.avg (componentDistance i j b)))) := by
    rw [← Probability.avg_const (α := Fin l) (8 * ε)]
    exact Probability.avg_le_avg hcomponentJ
  have hmiddle (i : Fin l) (j : Fin 2)
      (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      distanceToCode (middleCode i j)
          (fun q : Fin 2 × F =>
            oracle i j q.1
              (canonicalLinePoint direction pivot line q.2)) =
        Probability.avg (fun b : Fin 2 => componentDistance i j b line) := by
    dsimp [middleCode, componentDistance]
    exact distanceToCode_product_eq_avg C hC _
  have hinner (i : Fin l) (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      distanceToCode (innerCode i)
          (fun q : Fin 2 × (Fin 2 × F) =>
            oracle i q.1 q.2.1
              (canonicalLinePoint direction pivot line q.2.2)) =
        Probability.avg (fun j : Fin 2 =>
          Probability.avg (fun b : Fin 2 => componentDistance i j b line)) := by
    dsimp [innerCode]
    rw [distanceToCode_product_eq_avg (fun j : Fin 2 => middleCode i j)
      (hMiddleC i)]
    apply congrArg Probability.avg
    funext j
    rw [hmiddle]
  have houter (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      constraintDistance line =
          Probability.avg (fun i : Fin l =>
          Probability.avg (fun j : Fin 2 =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line))) := by
    dsimp [constraintDistance]
    rw [show constraintCode = productCode innerCode by rfl]
    rw [distanceToCode_product_eq_avg innerCode hInnerC]
    apply congrArg Probability.avg
    funext i
    rw [hinner]
  have hcommB :
      Probability.avg (fun i : Fin l =>
        Probability.avg (fun j : Fin 2 =>
          Probability.avg (fun b : Fin 2 => Probability.avg (componentDistance i j b)))) =
      Probability.avg (fun i : Fin l =>
        Probability.avg (fun j : Fin 2 =>
          Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line)))) := by
    apply congrArg Probability.avg
    funext i
    apply congrArg Probability.avg
    funext j
    exact Probability.avg_avg_comm (fun b line => componentDistance i j b line)
  have hcommJ :
      Probability.avg (fun i : Fin l =>
        Probability.avg (fun j : Fin 2 =>
          Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line)))) =
      Probability.avg (fun i : Fin l =>
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun j : Fin 2 =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line)))) := by
    apply congrArg Probability.avg
    funext i
    exact Probability.avg_avg_comm (fun j line =>
      Probability.avg (fun b : Fin 2 => componentDistance i j b line))
  have hcommLine :
      Probability.avg (fun i : Fin l =>
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun j : Fin 2 =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line)))) =
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun i : Fin l =>
          Probability.avg (fun j : Fin 2 =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line)))) := by
    exact Probability.avg_avg_comm _
  have hcode : constraintCode =
      {view : Fin l × Fin 2 × Fin 2 × F → F |
        ∀ i : Fin l, ∀ j b : Fin 2,
          lowDegreeLineAccepts d (fun t : F => view (i, j, b, t))} := by
    ext view
    simp [constraintCode, innerCode, middleCode, productCode, C]
  calc
    8 * ε ≤ Probability.avg (fun i : Fin l =>
        Probability.avg (fun j : Fin 2 =>
          Probability.avg (fun b : Fin 2 => Probability.avg (componentDistance i j b)))) := hcomponent
    _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun i : Fin l =>
          Probability.avg (fun j : Fin 2 =>
            Probability.avg (fun b : Fin 2 => componentDistance i j b line)))) := by
      rw [hcommB, hcommJ, hcommLine]
    _ = Probability.avg constraintDistance := by
      apply congrArg Probability.avg
      funext line
      exact (houter line).symm
    _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {view : Fin l × Fin 2 × Fin 2 × F → F |
            ∀ i : Fin l, ∀ j b : Fin 2,
              lowDegreeLineAccepts d (fun t : F => view (i, j, b, t))}
          (fun q : Fin l × Fin 2 × Fin 2 × F =>
            oracle q.1 q.2.1 q.2.2.1
              (canonicalLinePoint direction pivot line q.2.2.2))) := by
      apply congrArg Probability.avg
      funext line
      rw [← hcode]

set_option maxHeartbeats 800000 in
/-- The low-degree component in dimension one: if all assignment and constraint oracles are `8ε`-far
from low-degree univariate polynomials, the weighted average distance of the low-degree line view
is at least `8ε` times the combined size of the assignment and constraint carriers. -/
theorem lowDegreeDimensionOne_weighted_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignmentOracle : Fin l → (Fin 1 → F) → F)
    (constraintOracle : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hfarAssignment : ∀ i : Fin l, ∀ p : Polynomial F, p.natDegree ≤ assignmentDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        assignmentOracle i x ≠ p.eval (x 0)))
    (hfarConstraint : ∀ i : Fin l, ∀ j b : Fin 2, ∀ p : Polynomial F,
        p.natDegree ≤ constraintDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        constraintOracle i j b x ≠ p.eval (x 0))) :
    (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
        (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              match q with
              | Sum.inl ⟨i, t⟩ =>
                  assignmentOracle i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraintOracle i j b (canonicalLinePoint direction pivot line t))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let assignmentCode : Set ((Fin l × F) → F) :=
    {view | ∀ i : Fin l,
      lowDegreeLineAccepts assignmentDegree (fun t : F => view (i, t))}
  let constraintCode : Set ((Fin l × Fin 2 × Fin 2 × F) → F) :=
    {view | ∀ i : Fin l, ∀ j b : Fin 2,
      lowDegreeLineAccepts constraintDegree (fun t : F => view (i, j, b, t))}
  let fullCode : Set (lowDegreeQuerySlot F l 1 → F) :=
    {view | algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
  let fullWord : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot →
      lowDegreeQuerySlot F l 1 → F :=
    fun line q => match q with
    | Sum.inl ⟨i, t⟩ => assignmentOracle i (canonicalLinePoint direction pivot line t)
    | Sum.inr ⟨i, j, b, t⟩ =>
        constraintOracle i j b (canonicalLinePoint direction pivot line t)
  let assignmentDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode assignmentCode
      (fun a : Fin l × F => fullWord line (Sum.inl a))
  let constraintDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode constraintCode
      (fun b : Fin l × Fin 2 × Fin 2 × F => fullWord line (Sum.inr b))
  let fullDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode fullCode (fullWord line)
  change (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
      (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) ≤
    (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fullDistance
  have hAssignment :=
    lowDegreeDimensionOne_assignment_avg_distance_ge_of_univariate_farness
      (d := assignmentDegree) hl direction pivot hdir assignmentOracle hfarAssignment
  have hConstraint :=
    lowDegreeDimensionOne_constraint_avg_distance_ge_of_univariate_farness
      (d := constraintDegree) hl direction pivot hdir constraintOracle hfarConstraint
  have hfull : fullCode.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree (fun _ => 0)
    constructor
    · intro i
      exact lowDegreeLineAccepts_zero assignmentDegree
    · intro i j b
      exact lowDegreeLineAccepts_zero constraintDegree
  have hprojA : ∀ c ∈ fullCode,
      (fun a : Fin l × F => c (Sum.inl a)) ∈ assignmentCode := by
    intro c hc
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree c at hc
    change ∀ i : Fin l,
      lowDegreeLineAccepts assignmentDegree (fun t : F => c (Sum.inl (i, t)))
    simpa [assignmentCode, algebraicLowDegreeAccepts] using hc.1
  have hprojB : ∀ c ∈ fullCode,
      (fun b : Fin l × Fin 2 × Fin 2 × F => c (Sum.inr b)) ∈ constraintCode := by
    intro c hc
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree c at hc
    change ∀ i : Fin l, ∀ j b : Fin 2,
      lowDegreeLineAccepts constraintDegree
        (fun t : F => c (Sum.inr (i, j, b, t)))
    simpa [constraintCode, algebraicLowDegreeAccepts] using hc.2
  have hsplit (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      (Fintype.card (Fin l × F) : ℝ) * assignmentDistance line +
          (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * constraintDistance line ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * fullDistance line := by
    dsimp [assignmentDistance, constraintDistance, fullDistance]
    simpa [assignmentCode, constraintCode, fullCode, fullWord] using
      (distanceToCode_sum_ge_add
        (A := Fin l × F)
        (B := Fin l × Fin 2 × Fin 2 × F)
        (Alphabet := F)
        (C := fullCode)
        (CA := assignmentCode)
        (CB := constraintCode)
        (w := fullWord line) hprojA hprojB hfull)
  have hlower :
      (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
          (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) ≤
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          (Fintype.card (Fin l × F) : ℝ) * assignmentDistance line +
            (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * constraintDistance line) := by
    calc
      (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
            (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) ≤
          (Fintype.card (Fin l × F) : ℝ) * Probability.avg assignmentDistance +
            (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) *
              Probability.avg constraintDistance := by
        gcongr
      _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          (Fintype.card (Fin l × F) : ℝ) * assignmentDistance line +
            (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * constraintDistance line) := by
        rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
  have hupper :
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          (Fintype.card (Fin l × F) : ℝ) * assignmentDistance line +
            (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * constraintDistance line) ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fullDistance := by
    calc
      _ ≤ Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * fullDistance line) :=
        Probability.avg_le_avg hsplit
      _ = _ := by
        rw [Probability.avg_mul_left]
  exact hlower.trans hupper

theorem algebraicTestFieldView_lowDegree_n0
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
    (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot)
    (q : lowDegreeQuerySlot F l 1) :
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q) =
      match q with
      | Sum.inl ⟨i, t⟩ =>
          assignment i (canonicalLinePoint direction pivot line t)
      | Sum.inr ⟨i, j, b, t⟩ =>
          constraint i j b (canonicalLinePoint direction pivot line t) := by
  cases q with
  | inl q =>
      rcases q with ⟨i, t⟩
      simp [algebraicTestFieldView, lowDegreeFieldView]
  | inr q =>
      rcases q with ⟨i, j, b, t⟩
      simp [algebraicTestFieldView, lowDegreeFieldView]

set_option maxHeartbeats 5000000 in
theorem lowDegreeDimensionOne_algebraicTestFieldView_weighted_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hfarAssignment : ∀ i : Fin l, ∀ p : Polynomial F,
        p.natDegree ≤ assignmentDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        assignment i x ≠ p.eval (x 0)))
    (hfarConstraint : ∀ i : Fin l, ∀ j b : Fin 2, ∀ p : Polynomial F,
        p.natDegree ≤ constraintDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        constraint i j b x ≠ p.eval (x 0))) :
    (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
        (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q))) := by
  have h := lowDegreeDimensionOne_weighted_distance_ge_of_univariate_farness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    hl direction pivot hdir assignment constraint hfarAssignment hfarConstraint
  have hview (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      (fun q : lowDegreeQuerySlot F l 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q)) =
      (fun q : lowDegreeQuerySlot F l 1 => match q with
        | Sum.inl ⟨i, t⟩ =>
            assignment i (canonicalLinePoint direction pivot line t)
        | Sum.inr ⟨i, j, b, t⟩ =>
            constraint i j b (canonicalLinePoint direction pivot line t)) := by
    funext q
    exact algebraicTestFieldView_lowDegree_n0 assignment constraint direction pivot
      nodes nextLayer gamma₀ gamma₁ r line q
  calc
    _ ≤ (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 => match q with
              | Sum.inl ⟨i, t⟩ =>
                  assignment i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraint i j b (canonicalLinePoint direction pivot line t))) := h
    _ = _ := by
      congr 2
      funext line
      congr 1
      exact (hview line).symm

set_option maxHeartbeats 5000000 in
theorem lowDegreeDimensionOne_algebraicTestFieldView_avg_eq_lowLine
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (assignmentDegree constraintDegree : ℕ) :
    Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
      distanceToCode
        {view : lowDegreeQuerySlot F l 1 → F |
          algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
        (fun q : lowDegreeQuerySlot F l 1 =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r' (Sum.inl q))) =
    Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
      distanceToCode
        {view : lowDegreeQuerySlot F l 1 → F |
          algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
        (fun q : lowDegreeQuerySlot F l 1 =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q))) := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let : Nonempty (lowDegreeQuerySlot F l 1) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, 0⟩)⟩
  let : Nonempty (partitionRandom F 0) := by
    exact ⟨fun x => Fin.elim0 x⟩
  let : Nonempty (zeroPropagationRandom F l 1) := by
    exact ⟨⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨0, by simp⟩⟩⟩⟩⟩
  let B := partitionRandom F 0 × zeroPropagationRandom F l 1 × partitionRandom F 0
  let : Nonempty B := by
    let emptyPartition : partitionRandom F 0 := fun x => Fin.elim0 x
    let zeroSample : zeroPropagationRandom F l 1 :=
      ⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨0, by simp⟩⟩⟩⟩
    exact ⟨⟨emptyPartition, ⟨zeroSample, emptyPartition⟩⟩⟩
  let lowDist : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ := fun line =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q))
  have hconst (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot)
      (b : B) :
      distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q : lowDegreeQuerySlot F l 1 =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁
                (algebraicTestRandomEquivProduct
                  (F := F) (Y := Y) (l := l) (n := 0) (h := h) (pivot := pivot)
                  (line, b.1, b.2.1, b.2.2)) (Sum.inl q)) =
        lowDist line := by
    congr 1
  let f : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → B → ℝ := fun line b =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁
            (algebraicTestRandomEquivProduct
              (F := F) (Y := Y) (l := l) (n := 0) (h := h) (pivot := pivot)
              (line, b.1, b.2.1, b.2.2))) (Sum.inl q))
  have hprod :
      Probability.avg (fun p :
          PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B =>
        f p.1 p.2) =
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun b : B => lowDist line)) := by
    rw [Probability.avg_prod_eq_avg_avg]
    apply congrArg Probability.avg
    funext line
    apply congrArg Probability.avg
    funext b
    simpa [f] using hconst line b
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct
      (F := F) (Y := Y) (l := l) (n := 0) (h := h) (pivot := pivot))
    (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
      distanceToCode
        {view : lowDegreeQuerySlot F l 1 → F |
          algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
        (fun q : lowDegreeQuerySlot F l 1 =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r' (Sum.inl q)))
  calc
    _ = Probability.avg (fun p :
          PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B => f p.1 p.2) := by
      simpa [f, algebraicTestRandomEquivProduct] using hequiv.symm
    _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          Probability.avg (fun b : B => lowDist line)) := hprod
    _ = Probability.avg lowDist := by
      apply congrArg Probability.avg
      funext line
      rw [Probability.avg_const]
    _ = _ := by
      rfl

set_option maxHeartbeats 5000000 in
theorem lowDegreeDimensionOne_algebraicTestFieldView_avg_weighted_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hfarAssignment : ∀ i : Fin l, ∀ p : Polynomial F,
        p.natDegree ≤ assignmentDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        assignment i x ≠ p.eval (x 0)))
    (hfarConstraint : ∀ i : Fin l, ∀ j b : Fin 2, ∀ p : Polynomial F,
        p.natDegree ≤ constraintDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        constraint i j b x ≠ p.eval (x 0))) :
    (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
        (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r' (Sum.inl q))) := by
  have hline := lowDegreeDimensionOne_algebraicTestFieldView_weighted_distance_ge_of_univariate_farness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    hl direction pivot hdir assignment constraint nodes nextLayer gamma₀ gamma₁ r
    hfarAssignment hfarConstraint
  have hreindex := lowDegreeDimensionOne_algebraicTestFieldView_avg_eq_lowLine
    hl direction pivot nodes nextLayer gamma₀ gamma₁ r assignment constraint
      assignmentDegree constraintDegree
  calc
    _ ≤ (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q))) := hline
    _ = (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r' (Sum.inl q))) := by
      rw [hreindex]

set_option maxHeartbeats 20000000 in
/-- The averaged distance of the dimension-one algebraic test view from its accepting code, weighted
by the carrier size, is at least `8ε` times the combined size of the assignment and constraint
carriers, plus the weighted average distance of the remaining components from their accepting
code. -/
theorem lowDegreeDimensionOne_algebraicTestFieldDistance_avg_ge_weighted_lowDegree_add_tail
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    [DecidableEq (algebraicQuerySlot F l 0 h)]
    (hfarAssignment : ∀ i : Fin l, ∀ p : Polynomial F,
        p.natDegree ≤ assignmentDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        assignment i x ≠ p.eval (x 0)))
    (hfarConstraint : ∀ i : Fin l, ∀ j b : Fin 2, ∀ p : Polynomial F,
        p.natDegree ≤ constraintDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        constraint i j b x ≠ p.eval (x 0))) :
    (Fintype.card (Fin l × F) : ℝ) * (8 * ε) +
        (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * (8 * ε) +
        (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
          Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                  identityQuerySlot F l → F |
                algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r' view}
              (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
                nextLayer gamma₀ gamma₁ r' (Sum.inr q))) ≤
      (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
        Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : algebraicQuerySlot F l 0 h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r' view}
            (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r')) := by
  let : Nonempty (lowDegreeQuerySlot F l 1) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, 0⟩)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, ⟨0, 0⟩⟩)⟩
  have hlow := lowDegreeDimensionOne_algebraicTestFieldView_avg_weighted_distance_ge_of_univariate_farness
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    hl direction pivot hdir assignment constraint nodes nextLayer gamma₀ gamma₁ r
    hfarAssignment hfarConstraint
  have hsplit := algebraicTestFieldDistance_avg_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁
    (fun r' q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r' q)
    (fun r' => algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
      nodes edgeRule₀ edgeRule₁ r')
  calc
    _ ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
            Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
              distanceToCode
                {view : lowDegreeQuerySlot F l 1 → F |
                  algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
                (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
                  nextLayer gamma₀ gamma₁ r' (Sum.inl q))) +
          (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
            identityQuerySlot F l) : ℝ) *
            Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
              distanceToCode
                {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                    identityQuerySlot F l → F |
                  algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r' view}
                (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
                  nextLayer gamma₀ gamma₁ r' (Sum.inr q))) := by
      have hadd := add_le_add_left hlow
        ((Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
          Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                  identityQuerySlot F l → F |
                algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r' view}
              (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
                nextLayer gamma₀ gamma₁ r' (Sum.inr q))))
      simpa [add_assoc, add_comm, add_left_comm] using hadd
    _ ≤ _ := by
      convert hsplit using 1
      congr 2
      funext r'
      congr 1

end

end
end PCP.BGHSV04
