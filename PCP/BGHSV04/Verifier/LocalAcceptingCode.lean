import PCP.BGHSV04.Verifier.CarrierAssembly

/-!
# The short verifier has an accepting local view

`distanceToCode` is zero on an empty code, so the paper's local distance calculation needs an
accepting local view at every random string.  This file constructs one
(`shortQueryAccepts_nonempty`): zero polynomials pass the low-degree, zero-propagation and
identity tests, the edge tests take a word of their nonempty Edge-Consistency code, and the
proximity test takes the zero polynomial together with the binary zero input.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The zero function on a line passes the low-degree line test. -/
theorem lowDegreeLineAccepts_zero
    {F : Type*} [Field F] (degreeBound : ℕ) :
    lowDegreeLineAccepts degreeBound (fun _ : F => 0) := by
  refine ⟨0, ?_, ?_⟩
  · simp
  · intro t
    simp

/-- The zero functions pass the zero-propagation test. -/
theorem zeroPropagationQueryAccepts_zero
    {F : Type*} [Field F] [Fintype F] {h : ℕ} (degreeBound : ℕ)
    (_nodes : Fin h → F) :
    zeroPropagationQueryAccepts degreeBound
      _nodes
      (fun _ : F => 0) (fun _ : F => 0) (fun _ : Fin h => 0) := by
  refine ⟨lowDegreeLineAccepts_zero degreeBound,
    lowDegreeLineAccepts_zero degreeBound, ?_, ?_⟩
  intro t
  simp
  intro k
  simp

/-- At every random string the algebraic tests (low-degree, Edge, zero-propagation and Identity)
have an accepting field-valued view. -/
theorem algebraicTestFieldAccepts_nonempty
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    ∃ view : algebraicQuerySlot F l n h → F,
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view := by
  let edgeView : ∀ i : Fin l, ∀ t : F, Fin 5 → F := fun i t =>
    Classical.choose (edgeConsistencyCode_nonempty edgeRule₀ edgeRule₁
      (i, lastCoordinateFiberPoint r.edgeFiber t))
  let view : algebraicQuerySlot F l n h → F := fun q =>
    match q with
    | Sum.inl q => 0
    | Sum.inr (Sum.inl q) => edgeView q.1 q.2.2 q.2.1
    | Sum.inr (Sum.inr (Sum.inl q)) => 0
    | Sum.inr (Sum.inr (Sum.inr q)) => 0
  refine ⟨view, ?_⟩
  unfold algebraicTestFieldAccepts
  constructor
  · intro i
    exact lowDegreeLineAccepts_zero assignmentDegree
  constructor
  · intro i j b
    exact lowDegreeLineAccepts_zero constraintDegree
  constructor
  · intro i t
    change (fun k => edgeView i t k) ∈
      edgeConsistencyCode edgeRule₀ edgeRule₁
        (i, lastCoordinateFiberPoint r.edgeFiber t)
    exact Classical.choose_spec (edgeConsistencyCode_nonempty edgeRule₀ edgeRule₁
      (i, lastCoordinateFiberPoint r.edgeFiber t))
  constructor
  · exact zeroPropagationQueryAccepts_zero constraintDegree nodes
  · intro i t
    simp [view]

/-- At every line the structured proximity test has an accepting view, which reads the binary zero
symbol at every input position. -/
theorem structuredProximityAccepts_nonempty
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : PCP.BGHSV04.canonicalLineCarrier (m := n + 1) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    ∃ view : proximityQuerySlot direction pivot line assignmentPoint →
        Fin (2 ^ answerBits),
      structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
        direction pivot line view ∧
      ∀ i : proximityInputSlot direction pivot line assignmentPoint,
        view (Sum.inr i) = binarySymbolEncode hbits 0 := by
  let view : proximityQuerySlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard 0
    | Sum.inr _ => binarySymbolEncode hbits 0
  refine ⟨view, ?_, ?_⟩
  · refine ⟨0, by simp, ?_, ?_⟩
    · intro t
      simpa [view] using (fieldSymbolDecode_encode hcard (0 : F))
    · intro i t hpoint
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [view, binarySymbolEncode]
  · intro i
    simp [view, binarySymbolEncode]

/-- **The short verifier's local accepting set is nonempty.**  At every random string `r` there is
a local view accepted by `shortQueryAccepts`, and it reads the binary zero symbol at every input
position. -/
theorem shortQueryAccepts_nonempty
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    ∃ view : shortQuerySlotOfRandom assignmentPoint direction pivot r →
        Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view ∧
      ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
        view (Sum.inr (Sum.inr i)) = binarySymbolEncode hbits 0 := by
  rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
      nodes edgeRule₀ edgeRule₁ r with ⟨aView, ha⟩
  rcases structuredProximityAccepts_nonempty basis hh4 assignmentPoint hbits degreeBound
      direction pivot r.lowLine hcard with ⟨pView, hp, hpzero⟩
  let view : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits) := fun q =>
    match q with
    | Sum.inl q => fieldSymbolEncode hcard (aView q)
    | Sum.inr q => pView q
  refine ⟨view, ?_, ?_⟩
  · unfold shortQueryAccepts
    constructor
    · have hb := algebraicTestBinaryAccepts_of_fieldView pivot assignmentDegree
        constraintDegree nodes edgeRule₀ edgeRule₁ r hcard aView ha
      simpa [view] using hb
    · simpa [view] using hp
  · intro i
    simpa [view] using hpzero i

end

end
end PCP.BGHSV04
