import PCP.BGHSV04.Bundle.Physical.Verifier
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Verifier.CarrierDistance

/-!
# Field-valued distance on the physical bundled carrier

The physical carrier of the bundled algebraic test (§8.2 of Ben-Sasson, Goldreich, Harsha, Sudan,
Vadhan, *Robust PCPs of proximity, shorter PCPs and applications to coding*) has one `F`-indexed
low-degree line branch and the Edge, Zero-Propagation and Identity occurrences.  The bundle
coordinate belongs to the answer alphabet, so the low-degree branch is a bundled code on `F` rather
than a repeated `(component, point)` carrier.  This file proves that the field-valued distance of a
physical local view to its accepting code dominates a weighted sum of the four branch distances
(`bundledPhysicalAlgebraicFieldDistance_ge_branch_sum` and its per-component form
`bundledPhysicalAlgebraicFieldDistance_ge_componentBranch_sum`), with constant losses only, and
transfers the bound to binary encodings of the answers.  These bounds feed the robustness analysis
of §8.3.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The field predicate obtained after projecting each physical whole-symbol answer into the
logical algebraic query view, together with the paper's all-component Robust Zero Propagation
check (`bundledPhysicalAlgebraicZeroPropagationAccepts`), which the reconstructed logical view
cannot express because `algebraicQuerySlot`'s zero summand carries no component index. -/
def bundledPhysicalAlgebraicFieldAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) : Prop :=
  algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r
    (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view) ∧
  bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
    (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))

/-- Field-valued accepting words for one physical algebraic query sample. -/
def bundledPhysicalAlgebraicFieldAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set (bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalAlgebraicFieldAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}

/-! ### Tail predicates

The physical tail predicates keep the bundle coordinate in the answer alphabet. -/

/-- The physical Edge-Consistency predicate: for every component `i` and line parameter `t`, the
five values read from the two physical Edge lines (at the bundle coordinates
`bundledPhysicalAlgebraicEdgeSlot nextLayer i k`) pass `edgeConsistencyAccepts` at the point
`(i, lastCoordinateFiberPoint r.edgeFiber t)`. -/
def bundledPhysicalAlgebraicEdgeAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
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
      (i, lastCoordinateFiberPoint r.edgeFiber t)

/-- The bundle coordinate read by each zero-propagation occurrence at the component
`(r.zeroLine.2.1, r.zeroLine.2.2.1)` sampled by the random string: a line occurrence reads layer
`succ` (side `0`) or `castSucc` (side `1`) of `r.zeroLine.1`, a node occurrence reads layer
`castSucc`. -/
def bundledPhysicalAlgebraicZeroCoordinate
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n h pivot) :
    zeroPropagationQueryIndex F h → proofOracleSlot l (n + 1)
  | Sum.inl ⟨side, _⟩ =>
      constraintSlot r.zeroLine.2.1
        (if side = 0 then r.zeroLine.1.succ else r.zeroLine.1.castSucc)
        r.zeroLine.2.2.1
  | Sum.inr _ =>
      constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc r.zeroLine.2.2.1

/-- The logical field-valued zero-propagation view at the sampled component, read off the physical
zero-propagation bundle symbols through `bundledPhysicalAlgebraicZeroCoordinate`. -/
def bundledPhysicalAlgebraicZeroFieldProjection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) :
    zeroPropagationQueryIndex F h → F
  | Sum.inl ⟨side, t⟩ =>
      view (Sum.inl t) (bundledPhysicalAlgebraicZeroCoordinate pivot r (Sum.inl (side, t)))
  | Sum.inr k =>
      view (Sum.inr k) (bundledPhysicalAlgebraicZeroCoordinate pivot r (Sum.inr k))

/-- The bundle coordinate read by a zero-propagation occurrence *for a fixed component* `(i, b)`,
rather than for the component `(r.zeroLine.2.1, r.zeroLine.2.2.1)` sampled by the random string.

The paper's Robust Zero Propagation Test runs every component on the same line, so every `(i, b)`
is available from the same physical symbols; `bundledPhysicalAlgebraicZeroCoordinate` is the
special case `i = r.zeroLine.2.1`, `b = r.zeroLine.2.2.1`. -/
def bundledPhysicalAlgebraicZeroComponentCoordinate
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) (b : Fin 2) :
    zeroPropagationQueryIndex F h → proofOracleSlot l (n + 1)
  | Sum.inl ⟨side, _⟩ =>
      constraintSlot i
        (if side = 0 then r.zeroLine.1.succ else r.zeroLine.1.castSucc) b
  | Sum.inr _ =>
      constraintSlot i r.zeroLine.1.castSucc b

/-- The logical zero-propagation view of the fixed component `(i, b)`, read off the physical
zero-propagation bundle symbols. -/
def bundledPhysicalAlgebraicZeroComponentProjection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) (b : Fin 2)
    (view : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) :
    zeroPropagationQueryIndex F h → F
  | Sum.inl ⟨side, t⟩ =>
      view (Sum.inl t)
        (bundledPhysicalAlgebraicZeroComponentCoordinate pivot r i b (Sum.inl (side, t)))
  | Sum.inr k =>
      view (Sum.inr k)
        (bundledPhysicalAlgebraicZeroComponentCoordinate pivot r i b (Sum.inr k))

theorem bundledPhysicalAlgebraicZeroFieldProjection_eq_component
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) :
    bundledPhysicalAlgebraicZeroFieldProjection pivot r view =
      bundledPhysicalAlgebraicZeroComponentProjection pivot r
        r.zeroLine.2.1 r.zeroLine.2.2.1 view := by
  funext q
  cases q with
  | inl q => rcases q with ⟨side, t⟩; rfl
  | inr k => rfl

/-- The physical Identity predicate: at every point `t` of the Identity line and for every component
`i`, both last-layer constraint coordinates `constraintSlot i (Fin.last (n + 1)) b` vanish. -/
def bundledPhysicalAlgebraicIdentityAccepts
    {F : Type*} [Field F]
    {l n : ℕ}
    (view : F → bundledProofAlphabet F l (n + 1)) : Prop :=
  ∀ i : Fin l, ∀ t : F,
    view t (constraintSlot i (Fin.last (n + 1)) (0 : Fin 2)) = 0 ∧
    view t (constraintSlot i (Fin.last (n + 1)) (1 : Fin 2)) = 0

/-- The logical Identity view on `identityQuerySlot F l`: occurrence `(i, b, t)` reads the
coordinate `constraintSlot i (Fin.last (n + 1)) b` of the physical symbol at `t`. -/
def bundledPhysicalAlgebraicIdentityFieldProjection
    {F : Type*} [Field F]
    {l n : ℕ}
    (view : F → bundledProofAlphabet F l (n + 1)) : identityQuerySlot F l → F :=
  fun q => view q.2.2 (constraintSlot q.1 (Fin.last (n + 1)) q.2.1)

/-- The conjunction of the physical Zero-Propagation and Identity predicates on their joint
carrier `(F ⊕ Fin h) ⊕ F`. -/
def bundledPhysicalAlgebraicZeroIdentityAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (F ⊕ Fin h) ⊕ F → bundledProofAlphabet F l (n + 1)) : Prop :=
  bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
    (fun q => view (Sum.inl q)) ∧
  bundledPhysicalAlgebraicIdentityAccepts (fun q => view (Sum.inr q))

/-- The physical tail predicate: the Edge predicate on the two-line carrier together with the
Zero-Propagation and Identity predicates, i.e. every test of the bundled view except Low-Degree. -/
def bundledPhysicalAlgebraicTailAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F) →
      bundledProofAlphabet F l (n + 1)) : Prop :=
  bundledPhysicalAlgebraicEdgeAccepts pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r (fun q => view (Sum.inl q)) ∧
    bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r
      (fun q => view (Sum.inr q))

/-- The set of physical Edge views accepted by `bundledPhysicalAlgebraicEdgeAccepts`. -/
def bundledPhysicalAlgebraicEdgeAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set ((Fin 2 × F) → bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalAlgebraicEdgeAccepts pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r view}

/-- The set of physical Zero-Propagation views accepted by
`bundledPhysicalAlgebraicZeroPropagationAccepts`. -/
def bundledPhysicalAlgebraicZeroAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set ((F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r view}

/-- The set of physical Identity views accepted by `bundledPhysicalAlgebraicIdentityAccepts`. -/
def bundledPhysicalAlgebraicIdentityAcceptingCode
    {l n : ℕ} (F : Type*) [Field F] :
    Set (F → bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalAlgebraicIdentityAccepts view}

/-- The set of physical views accepted by `bundledPhysicalAlgebraicZeroIdentityAccepts`. -/
def bundledPhysicalAlgebraicZeroIdentityAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set (((F ⊕ Fin h) ⊕ F) → bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r view}

/-- The set of physical tail views accepted by `bundledPhysicalAlgebraicTailAccepts`. -/
def bundledPhysicalAlgebraicTailAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F) →
      bundledProofAlphabet F l (n + 1)) :=
  {view | bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}

/-! A whole-symbol mismatch remains visible under a query-dependent coordinate projection. -/

theorem distanceToCode_bundled_ge_query_coordinate
    {I B F : Type*}
    [Fintype I] [Fintype B] [Fintype F] [Fintype (I → F)]
    [DecidableEq B] [DecidableEq F] [DecidableEq (I → F)] [Nonempty B]
    {C : Set (B → I → F)} {D : Set (B → F)}
    (coordinate : B → I)
    (hproj : ∀ c ∈ C, (fun b => c b (coordinate b)) ∈ D)
    (hC : C.Nonempty)
    (w : B → I → F) :
    distanceToCode C w ≥ distanceToCode D (fun b => w b (coordinate b)) := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_closest_word (C := C) (r := w) hC
  have hcomponent :
      distanceToCode D (fun b => w b (coordinate b)) ≤
        relativeDistance (fun b => w b (coordinate b))
          (fun b => c b (coordinate b)) := by
    exact distanceToCode_le (hproj c hc)
  have hham :
      hammingDistance (fun b => w b (coordinate b))
          (fun b => c b (coordinate b)) ≤
        hammingDistance w c := by
    unfold hammingDistance
    apply Finset.card_le_card
    intro b hb
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ b
    · intro heq
      exact (Finset.mem_filter.mp hb).2
        (congrFun heq (coordinate b))
  have hrelative :
      relativeDistance (fun b => w b (coordinate b))
          (fun b => c b (coordinate b)) ≤
        relativeDistance w c := by
    unfold relativeDistance
    apply (div_le_div_iff_of_pos_right ?_).mpr
    · exact_mod_cast hham
    · exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty B from inferInstance))
  rw [hmin]
  exact hcomponent.trans hrelative

/-- A mismatch count on a logical carrier is at most `mult` times the mismatch count on the
physical carrier that answers it, when no physical position answers more than `mult` logical
occurrences. -/
theorem hammingDistance_siteProjection_le_multiplicity
    {A B I F : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq F] [DecidableEq (I → F)]
    (site : A → B) (coordinate : A → I) (mult : ℕ)
    (hmult : ∀ b : B, (Finset.univ.filter (fun a : A => site a = b)).card ≤ mult)
    (w c : B → I → F) :
    hammingDistance (fun a => w (site a) (coordinate a))
        (fun a => c (site a) (coordinate a)) ≤
      mult * hammingDistance w c := by
  classical
  set badB : Finset B := Finset.univ.filter (fun b => w b ≠ c b) with hbadB
  have hsubset :
      (Finset.univ.filter fun a : A =>
          w (site a) (coordinate a) ≠ c (site a) (coordinate a)) ⊆
        Finset.univ.filter (fun a : A => site a ∈ badB) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hsame
    exact (Finset.mem_filter.mp ha).2 (congrFun hsame (coordinate a))
  have hfiber :
      (Finset.univ.filter (fun a : A => site a ∈ badB)).card ≤ mult * badB.card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := site) (s := Finset.univ.filter (fun a : A => site a ∈ badB)) (t := badB)
      (fun a ha => (Finset.mem_filter.mp ha).2)]
    calc
      ∑ b ∈ badB,
            ((Finset.univ.filter (fun a : A => site a ∈ badB)).filter
              (fun a => site a = b)).card ≤ ∑ _b ∈ badB, mult := by
        refine Finset.sum_le_sum ?_
        intro b _
        refine le_trans (Finset.card_le_card ?_) (hmult b)
        intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      _ = mult * badB.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact le_trans (le_trans (Finset.card_le_card hsubset) hfiber)
    (le_of_eq (by rw [hammingDistance, hbadB]))

/-- The §8.2 bundled-robustness transfer when several logical occurrences share one physical
position.

`site` sends each logical occurrence to the physical position that answers it and `coordinate`
selects the bundle component read there.  If no physical position answers more than `mult`
logical occurrences, a physical word far from the physical accepting code projects to a logical
word that is far from the logical accepting code, up to the factor `mult`.

This is what keeps the collapsed Edge branch robust: its `5 * l * |F|` logical occurrences are
carried by only `2 * |F|` physical points, each answering at most `5 * l` of them, so the two
sides of the inequality differ by a constant. -/
theorem distanceToCode_bundled_ge_multiplicity_projection
    {A B I F : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype F] [Fintype (I → F)]
    [DecidableEq A] [DecidableEq B] [DecidableEq F] [DecidableEq (I → F)]
    [Nonempty A] [Nonempty B]
    {C : Set (B → I → F)} {D : Set (A → F)}
    (site : A → B) (coordinate : A → I) (mult : ℕ)
    (hmult : ∀ b : B, (Finset.univ.filter (fun a : A => site a = b)).card ≤ mult)
    (hproj : ∀ c ∈ C, (fun a => c (site a) (coordinate a)) ∈ D)
    (hC : C.Nonempty)
    (w : B → I → F) :
    (Fintype.card A : ℝ) *
        distanceToCode D (fun a => w (site a) (coordinate a)) ≤
      (mult : ℝ) * ((Fintype.card B : ℝ) * distanceToCode C w) := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_closest_word (C := C) (r := w) hC
  have hcardA : (0 : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hcardB : (0 : ℝ) < (Fintype.card B : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have hham :
      (hammingDistance (fun a => w (site a) (coordinate a))
          (fun a => c (site a) (coordinate a)) : ℝ) ≤
        (mult : ℝ) * (hammingDistance w c : ℝ) := by
    exact_mod_cast hammingDistance_siteProjection_le_multiplicity site coordinate mult hmult w c
  have hstep :
      (Fintype.card A : ℝ) *
          distanceToCode D (fun a => w (site a) (coordinate a)) ≤
        (Fintype.card A : ℝ) *
          relativeDistance (fun a => w (site a) (coordinate a))
            (fun a => c (site a) (coordinate a)) := by
    exact mul_le_mul_of_nonneg_left (distanceToCode_le (hproj c hc)) hcardA.le
  refine hstep.trans ?_
  rw [hmin]
  unfold relativeDistance
  have h1 : (Fintype.card A : ℝ) *
      ((hammingDistance (fun a => w (site a) (coordinate a))
        (fun a => c (site a) (coordinate a)) : ℝ) / (Fintype.card A : ℝ)) =
      (hammingDistance (fun a => w (site a) (coordinate a))
        (fun a => c (site a) (coordinate a)) : ℝ) := by
    field_simp
  have h2 : (mult : ℝ) * ((Fintype.card B : ℝ) *
      ((hammingDistance w c : ℝ) / (Fintype.card B : ℝ))) =
      (mult : ℝ) * (hammingDistance w c : ℝ) := by
    field_simp
  rw [h1, h2]
  exact hham

/-- The line parameter of an Edge occurrence is determined by its physical two-line position. -/
theorem bundledPhysicalEdgeSlotIndex_param_injective
    {F : Type*} [Field F] {l : ℕ}
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (i : Fin l) (k : Fin 5) (t t' : F)
    (h : bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k =
      bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t' k) : t = t' := by
  fin_cases k <;>
    simpa [bundledPhysicalEdgeSlotIndex, Prod.ext_iff] using h

/-- No physical Edge position answers more than `5 * l` logical Edge occurrences.

This is the multiplicity bound behind the §8.2 collapse: the `5 * l * |F|` logical Edge
occurrences are answered by the `2 * |F|` points of the two lines `L` and `S^{-1}(L)`, and the
line parameter of an occurrence is determined by its component, its role among the five, and the
physical position. -/
theorem bundledPhysicalEdgeSlotIndex_fiber_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F) (b : Fin 2 × F) :
    (Finset.univ.filter (fun q : edgeQuerySlot F l =>
        bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1 = b)).card ≤ 5 * l := by
  classical
  have hcard :
      (Finset.univ.filter (fun q : edgeQuerySlot F l =>
          bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1 = b)).card ≤
        (Finset.univ : Finset (Fin l × Fin 5)).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2.1))
      (fun q _ => Finset.mem_univ _) ?_
    intro q hq q' hq' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hq1, hq2⟩ := heq
    have hb : bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1 = b :=
      (Finset.mem_filter.mp hq).2
    have hb' : bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q'.1 q'.2.2 q'.2.1 = b :=
      (Finset.mem_filter.mp hq').2
    have ht : q.2.2 = q'.2.2 := by
      apply bundledPhysicalEdgeSlotIndex_param_injective edgeFlag edgeNudge q.1 q.2.1
      rw [hb, ← hb', hq1, hq2]
    exact Prod.ext hq1 (Prod.ext hq2 ht)
  simpa [Finset.card_univ, Nat.mul_comm] using hcard

/-- The §8.2 Edge-branch robustness transfer on the collapsed two-line carrier.

The `5 * l * |F|` logical Edge occurrences are read from `2 * |F|` physical bundle symbols, so a
physical word far from the physical Edge accepting code projects to a logical word far from the
logical Edge accepting code, up to the multiplicity `5 * l`.  Since the logical carrier itself has
`5 * l * |F|` positions, the two normalizations cancel: the surviving loss is the constant `5/2`,
not a factor `l`. -/
theorem bundledPhysicalAlgebraicEdgeDistance_ge_fieldDistance_multiplicity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (hl : 0 < l)
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty)
    (view : (Fin 2 × F) → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card (edgeQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => view (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)
            (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) ≤
      ((5 * l : ℕ) : ℝ) *
        ((Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r) view) := by
  let : Nonempty (Fin 2 × F) := ⟨(0, 0)⟩
  let : Nonempty (edgeQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  refine distanceToCode_bundled_ge_multiplicity_projection
    (C := bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r)
    (D := {view : edgeQuerySlot F l → F |
      algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view})
    (site := fun q => bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)
    (coordinate := fun q => bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)
    (mult := 5 * l)
    (fun b => bundledPhysicalEdgeSlotIndex_fiber_card_le edgeFlag edgeNudge b)
    ?_ hC view
  intro c hc
  change bundledPhysicalAlgebraicEdgeAccepts pivot nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ r c at hc
  change algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r
    (fun q => c (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)
      (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1))
  unfold algebraicEdgeAccepts
  exact hc

/-- The Edge branch after cancelling the multiplicity against the logical carrier size.

`|edgeQuerySlot F l| = 5 * l * |F|` and the multiplicity is `5 * l`, so the Edge branch's
certified mass on the collapsed carrier is `|F|` times its logical distance — the same
`Θ(|F|)` order as the Low-Degree, Zero-Propagation and Identity branches, which is exactly what
makes the whole bundled local view robustly rejecting with a constant factor. -/
theorem bundledPhysicalAlgebraicEdgeDistance_ge_fieldDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (hl : 0 < l)
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty)
    (view : (Fin 2 × F) → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => view (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)
            (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) ≤
      (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ r) view := by
  have hmain := bundledPhysicalAlgebraicEdgeDistance_ge_fieldDistance_multiplicity
    hl pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r hC view
  rw [edgeQuerySlot_card] at hmain
  have hpos : (0 : ℝ) < ((5 * l : ℕ) : ℝ) := by
    have hl' : 0 < 5 * l := by omega
    exact_mod_cast hl'
  refine le_of_mul_le_mul_left ?_ hpos
  refine le_trans (le_of_eq ?_) hmain
  push_cast
  ring

/-- The Edge-Consistency accepting words of *one* component `i`, on that component's own
`Fin 5 × F` sub-carrier. -/
def bundledPhysicalAlgebraicEdgeComponentCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) : Set (Fin 5 × F → F) :=
  {w | ∀ t : F, (fun k : Fin 5 => w (k, t)) ∈
    edgeConsistencyCode edgeRule₀ edgeRule₁ (i, lastCoordinateFiberPoint r.edgeFiber t)}

/-- At a fixed component, at most five logical Edge occurrences share one physical point. -/
theorem bundledPhysicalEdgeSlotIndex_component_fiber_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F) (i : Fin l) (b : Fin 2 × F) :
    (Finset.univ.filter (fun q : Fin 5 × F =>
        bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1 = b)).card ≤ 5 := by
  classical
  have hcard :
      (Finset.univ.filter (fun q : Fin 5 × F =>
          bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1 = b)).card ≤
        (Finset.univ : Finset (Fin 5)).card := by
    refine Finset.card_le_card_of_injOn (fun q => q.1)
      (fun q _ => Finset.mem_univ _) ?_
    intro q hq q' hq' heq
    have hb : bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1 = b :=
      (Finset.mem_filter.mp hq).2
    have hb' : bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q'.2 q'.1 = b :=
      (Finset.mem_filter.mp hq').2
    have heq' : q.1 = q'.1 := heq
    have ht : q.2 = q'.2 := by
      apply bundledPhysicalEdgeSlotIndex_param_injective edgeFlag edgeNudge i q.1
      rw [hb, ← hb', heq']
    exact Prod.ext heq' ht
  simpa [Finset.card_univ] using hcard

/-- **Per-component Edge projection.**

At a fixed component `i`, the five Edge occurrences at each line parameter are read from at most
five of the `2 * |F|` physical points, so the physical Edge distance dominates that component's own
Edge distance up to the constant `2`.  Since the component's sub-carrier has `5 * |F|` positions,
the certified Edge mass is `|F| * d_i` — with no `1 / l` loss, unlike the projection onto the full
`l`-component logical carrier `edgeQuerySlot F l`. -/
theorem bundledPhysicalAlgebraicEdgeDistance_ge_componentDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l)
    (hC : (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty)
    (view : (Fin 2 × F) → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            view (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1)
              (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)) ≤
      (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ r) view := by
  classical
  let : Nonempty (Fin 2 × F) := ⟨(0, 0)⟩
  let : Nonempty (Fin 5 × F) := ⟨(0, 0)⟩
  have hmain := distanceToCode_bundled_ge_multiplicity_projection
    (C := bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r)
    (D := bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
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

/-- The Identity accepting code on the collapsed physical carrier is nonempty. -/
theorem bundledPhysicalAlgebraicIdentityAcceptingCode_nonempty
    {F : Type*} [Field F] {l n : ℕ} :
    (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F).Nonempty :=
  ⟨fun _ _ => 0, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Per-component Identity projection.**

The physical Identity carrier is the single line `F`, and for a *fixed* component `i` and bit `b`
exactly one bundle coordinate is read at each of its `|F|` points.  So the physical Identity
distance dominates that component's own distance from the all-zero code — with no `1 / l` loss,
unlike the projection onto the full `l`-component logical carrier `identityQuerySlot F l`.

Together with `commonTwoIndex_terminalAlternative_identityComponentDistance` (the undiluted
Claim 8.2) this is what turns the Identity branch of the bundled threshold from `Θ(1/l)` into
`Θ(1)`. -/
theorem bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l n : ℕ}
    (i : Fin l) (b : Fin 2)
    (view : F → bundledProofAlphabet F l (n + 1)) :
    distanceToCode (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F) view ≥
      distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t => view t (constraintSlot i (Fin.last (n + 1)) b)) := by
  classical
  apply distanceToCode_bundled_ge_query_coordinate
    (C := bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
    (D := ({fun _ => 0} : Set (F → F)))
    (coordinate := fun _ => constraintSlot i (Fin.last (n + 1)) b)
    (hC := bundledPhysicalAlgebraicIdentityAcceptingCode_nonempty) (w := view)
  intro c hc
  change bundledPhysicalAlgebraicIdentityAccepts c at hc
  funext t
  fin_cases b
  · exact (hc i t).1
  · exact (hc i t).2

/-- **Per-component zero-propagation projection.**

At a fixed component `(i, b)` — not only at the sampled `(r.zeroLine.2.1, r.zeroLine.2.2.1)` — the
physical zero-propagation distance dominates that component's own logical zero-propagation
distance.  This is legitimate exactly because
`bundledPhysicalAlgebraicZeroPropagationAccepts` is the paper's all-component test: every physical
accepting word satisfies Equation (7) for every `(i, b)`.

The `2 * |F| + h` logical occurrences are read from `|F| + h` physical points with fan-in `2`, so
the two normalizations cancel to the constant `1/2`. -/
theorem bundledPhysicalAlgebraicZeroDistance_ge_componentDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) (b : Fin 2)
    (hC : (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r).Nonempty)
    (view : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view) ≤
      (Fintype.card (F ⊕ Fin h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r) view := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_closest_word
    (C := bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
    (r := view) hC
  have hfieldCode :
      bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c ∈
        {view : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes view} := by
    change bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r c at hc
    change algebraicZeroPropagationAccepts constraintDegree nodes
      (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c)
    simpa [bundledPhysicalAlgebraicZeroComponentProjection,
      bundledPhysicalAlgebraicZeroComponentCoordinate, algebraicZeroPropagationAccepts] using
      hc i b
  have hfield :
      distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view) ≤
        relativeDistance
          (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
          (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) :=
    distanceToCode_le hfieldCode
  let badField : Finset (zeroPropagationQueryIndex F h) :=
    Finset.univ.filter (fun q =>
      bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view q ≠
        bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c q)
  let badPhysical : Finset (F ⊕ Fin h) :=
    Finset.univ.filter (fun q => view q ≠ c q)
  let tag : zeroPropagationQueryIndex F h → Fin 2 := fun q =>
    match q with
    | Sum.inl ⟨side, _⟩ => side
    | Sum.inr _ => 0
  let physicalIndex : zeroPropagationQueryIndex F h → F ⊕ Fin h := fun q =>
    match q with
    | Sum.inl ⟨_, t⟩ => Sum.inl t
    | Sum.inr k => Sum.inr k
  let e : zeroPropagationQueryIndex F h ↪ Fin 2 × (F ⊕ Fin h) :=
    { toFun := fun q => (tag q, physicalIndex q)
      inj' := by
        intro q q' heq
        cases q with
        | inl q =>
            cases q with
            | mk side t =>
                cases q' with
                | inl q' =>
                    cases q' with
                    | mk side' t' =>
                        simp [tag, physicalIndex] at heq ⊢
                        exact heq
                | inr k =>
                    simp [tag, physicalIndex] at heq
        | inr k =>
            cases q' with
            | inl q' =>
                simp [tag, physicalIndex] at heq
            | inr k' =>
                simp [tag, physicalIndex] at heq ⊢
                exact heq }
  have hprojection (u : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1))
      (q : zeroPropagationQueryIndex F h) :
      bundledPhysicalAlgebraicZeroComponentProjection pivot r i b u q =
        u (physicalIndex q) (bundledPhysicalAlgebraicZeroComponentCoordinate pivot r i b q) := by
    cases q <;> rfl
  let target : Finset (Fin 2 × (F ⊕ Fin h)) :=
    (Finset.univ : Finset (Fin 2 × (F ⊕ Fin h))).filter
      (fun q => q.2 ∈ badPhysical)
  have hsubset : badField.map e ⊆ target := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change physicalIndex q₀ ∈ badPhysical
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_univ _
      · intro hphysical
        apply (Finset.mem_filter.mp hq₀).2
        rw [hprojection view q₀, hprojection c q₀, hphysical]
  have hcard : badField.card ≤ target.card := by
    simpa using (Finset.card_le_card hsubset)
  have htarget : target =
      (Finset.univ : Finset (Fin 2)) ×ˢ badPhysical := by
    ext q
    simp [target]
  have htargetCard : target.card = 2 * badPhysical.card := by
    rw [htarget]
    simp [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hcard' : badField.card ≤ 2 * badPhysical.card := hcard.trans_eq htargetCard
  have hham :
      hammingDistance
          (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
          (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) ≤
        2 * hammingDistance view c := by
    simpa [hammingDistance, badField, badPhysical] using hcard'
  have hcardField : 0 < (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (zeroPropagationQueryIndex F h))
  have hcardPhysical : 0 < (Fintype.card (F ⊕ Fin h) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (F ⊕ Fin h))
  have hrel :
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          relativeDistance
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) ≤
        (Fintype.card (F ⊕ Fin h) : ℝ) * relativeDistance view c := by
    have hhamReal :
        (hammingDistance
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) : ℝ) ≤
          2 * (hammingDistance view c : ℝ) := by
      exact_mod_cast hham
    unfold relativeDistance
    calc
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
            ((hammingDistance
                (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
                (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) =
          (hammingDistance
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) : ℝ) / 2 := by
        field_simp [ne_of_gt hcardField]
      _ ≤ (hammingDistance view c : ℝ) := by linarith
      _ = (Fintype.card (F ⊕ Fin h) : ℝ) *
          ((hammingDistance view c : ℝ) /
            (Fintype.card (F ⊕ Fin h) : ℝ)) := by
        field_simp [ne_of_gt hcardPhysical]
  calc
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view) ≤
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          relativeDistance
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b view)
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b c) :=
      mul_le_mul_of_nonneg_left hfield (by positivity)
    _ ≤ (Fintype.card (F ⊕ Fin h) : ℝ) * relativeDistance view c := hrel
    _ = (Fintype.card (F ⊕ Fin h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r) view := by
      rw [hmin]

/-- The zero-propagation projection at the component sampled by the random string. -/
theorem bundledPhysicalAlgebraicZeroDistance_ge_fieldDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r).Nonempty)
    (view : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
        distanceToCode
          {w : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes w}
          (bundledPhysicalAlgebraicZeroFieldProjection pivot r view) ≤
      (Fintype.card (F ⊕ Fin h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r) view := by
  rw [bundledPhysicalAlgebraicZeroFieldProjection_eq_component]
  exact bundledPhysicalAlgebraicZeroDistance_ge_componentDistance
    pivot constraintDegree nodes r r.zeroLine.2.1 r.zeroLine.2.2.1 hC view

theorem bundledPhysicalAlgebraicIdentityDistance_ge_fieldDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n : ℕ}
    (hl : 0 < l)
    (hC : (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n)).Nonempty)
    (view : F → bundledProofAlphabet F l (n + 1)) :
    distanceToCode
        (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n)) view ≥
      distanceToCode
        {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
        (bundledPhysicalAlgebraicIdentityFieldProjection view) := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_closest_word
    (C := bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
    (r := view) hC
  have hfieldCode :
      bundledPhysicalAlgebraicIdentityFieldProjection c ∈
        {view : identityQuerySlot F l → F | algebraicIdentityAccepts view} := by
    change bundledPhysicalAlgebraicIdentityAccepts c at hc
    change algebraicIdentityAccepts (bundledPhysicalAlgebraicIdentityFieldProjection c)
    simpa [bundledPhysicalAlgebraicIdentityAccepts,
      bundledPhysicalAlgebraicIdentityFieldProjection, algebraicIdentityAccepts] using hc
  have hfield :
      distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (bundledPhysicalAlgebraicIdentityFieldProjection view) ≤
        relativeDistance
          (bundledPhysicalAlgebraicIdentityFieldProjection view)
          (bundledPhysicalAlgebraicIdentityFieldProjection c) :=
    distanceToCode_le hfieldCode
  let badField : Finset (identityQuerySlot F l) :=
    Finset.univ.filter (fun q =>
      bundledPhysicalAlgebraicIdentityFieldProjection view q ≠
        bundledPhysicalAlgebraicIdentityFieldProjection c q)
  let badPhysical : Finset F := Finset.univ.filter (fun t => view t ≠ c t)
  let e : identityQuerySlot F l ↪ (Fin l × Fin 2) × F :=
    { toFun := fun q => ((q.1, q.2.1), q.2.2)
      inj' := by
        intro q q' heq
        rcases q with ⟨i, b, t⟩
        rcases q' with ⟨i', b', t'⟩
        simp at heq ⊢
        exact ⟨heq.1.1, heq.1.2, heq.2⟩ }
  let target : Finset ((Fin l × Fin 2) × F) :=
    (Finset.univ : Finset ((Fin l × Fin 2) × F)).filter
      (fun q => q.2 ∈ badPhysical)
  have hsubset : badField.map e ⊆ target := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change q₀.2.2 ∈ badPhysical
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_univ _
      · intro hphysical
        apply (Finset.mem_filter.mp hq₀).2
        simpa [bundledPhysicalAlgebraicIdentityFieldProjection] using
          congrFun hphysical (constraintSlot q₀.1 (Fin.last (n + 1)) q₀.2.1)
  have hcard : badField.card ≤ target.card := by
    simpa using (Finset.card_le_card hsubset)
  have htarget : target =
      (Finset.univ : Finset (Fin l × Fin 2)) ×ˢ badPhysical := by
    ext q
    simp [target]
  have htargetCard : target.card =
      Fintype.card (Fin l × Fin 2) * badPhysical.card := by
    rw [htarget]
    simp [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hcard' : badField.card ≤
      Fintype.card (Fin l × Fin 2) * badPhysical.card := hcard.trans_eq htargetCard
  have hham :
      hammingDistance
          (bundledPhysicalAlgebraicIdentityFieldProjection view)
          (bundledPhysicalAlgebraicIdentityFieldProjection c) ≤
        Fintype.card (Fin l × Fin 2) * hammingDistance view c := by
    simpa [hammingDistance, badField, badPhysical] using hcard'
  let : Nonempty (identityQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (Fin l × Fin 2) := ⟨(⟨0, hl⟩, 0)⟩
  have hcardField : 0 < (Fintype.card (identityQuerySlot F l) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (identityQuerySlot F l))
  have hcardTag : 0 < (Fintype.card (Fin l × Fin 2) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin l × Fin 2))
  have hcardPhysical : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hcardIdentity :
      Fintype.card (identityQuerySlot F l) =
        Fintype.card (Fin l × Fin 2) * Fintype.card F := by
    simp [identityQuerySlot, Nat.mul_left_comm, Nat.mul_comm]
  have hrel :
      relativeDistance
          (bundledPhysicalAlgebraicIdentityFieldProjection view)
          (bundledPhysicalAlgebraicIdentityFieldProjection c) ≤
        relativeDistance view c := by
    have hhamReal :
        (hammingDistance
            (bundledPhysicalAlgebraicIdentityFieldProjection view)
            (bundledPhysicalAlgebraicIdentityFieldProjection c) : ℝ) ≤
          (Fintype.card (Fin l × Fin 2) : ℝ) * (hammingDistance view c : ℝ) := by
      exact_mod_cast hham
    unfold relativeDistance
    calc
      (hammingDistance
          (bundledPhysicalAlgebraicIdentityFieldProjection view)
          (bundledPhysicalAlgebraicIdentityFieldProjection c) : ℝ) /
            (Fintype.card (identityQuerySlot F l) : ℝ) ≤
          ((Fintype.card (Fin l × Fin 2) : ℝ) * (hammingDistance view c : ℝ)) /
            (Fintype.card (identityQuerySlot F l) : ℝ) :=
        div_le_div_of_nonneg_right hhamReal (le_of_lt hcardField)
      _ = (hammingDistance view c : ℝ) / (Fintype.card F : ℝ) := by
        rw [hcardIdentity]
        push_cast
        field_simp [ne_of_gt hcardTag, ne_of_gt hcardPhysical]
  calc
    distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (bundledPhysicalAlgebraicIdentityFieldProjection view) ≤
        relativeDistance
          (bundledPhysicalAlgebraicIdentityFieldProjection view)
          (bundledPhysicalAlgebraicIdentityFieldProjection c) := hfield
    _ ≤ relativeDistance view c := hrel
    _ = distanceToCode
        (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n)) view := by
      rw [hmin]

/-- **Four-branch split of a bundled local view.**

For `0 < l` and a nonempty accepting code, `|Q|` times the distance of a physical view to the
physical field accepting code (`Q = bundledPhysicalAlgebraicQuerySlot F h`) dominates the sum of
`|F|` times the Low-Degree distance to `bundledLowDegreeCode`, `|F|` times the logical Edge distance
on `edgeQuerySlot F l`, `|zeroPropagationQueryIndex F h| / 2` times the logical Zero-Propagation
distance at the sampled component, and `|F|` times the physical Identity distance. -/
theorem bundledPhysicalAlgebraicFieldDistance_ge_branch_sum
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (hl : 0 < l)
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t => view (Sum.inl t)) +
        (Fintype.card F : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q => view (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)))
              (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (bundledPhysicalAlgebraicZeroFieldProjection pivot r
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
            (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  let : Nonempty (Fin 2 × F) := ⟨(0, 0)⟩
  let : Nonempty (F ⊕ Fin h) := ⟨Sum.inl 0⟩
  let : Nonempty ((F ⊕ Fin h) ⊕ F) := ⟨Sum.inl (Sum.inl 0)⟩
  let : Nonempty ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) :=
    ⟨Sum.inl (0, 0)⟩
  have hCtail :
      (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r).Nonempty := by
    rcases hC with ⟨c, hc⟩
    refine ⟨fun q => c (Sum.inr q), ?_⟩
    change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r (fun q => c (Sum.inr q))
    obtain ⟨hc, hczero⟩ := hc
    change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
        (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r c) at hc
    constructor
    · unfold bundledPhysicalAlgebraicEdgeAccepts
      intro i t
      simpa [bundledPhysicalAlgebraicFieldView,
        bundledPhysicalAlgebraicEdgeAccepts] using hc.2.2.1 i t
    · constructor
      · exact hczero
      · unfold bundledPhysicalAlgebraicIdentityAccepts
        have hi := hc.2.2.2.2
        simpa [bundledPhysicalAlgebraicFieldView,
          bundledPhysicalAlgebraicIdentityAccepts] using hi
  have hCE :
      (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty := by
    rcases hCtail with ⟨c, hc⟩
    change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r c at hc
    exact ⟨fun q => c (Sum.inl q), hc.1⟩
  have hCZ :
      (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r).Nonempty := by
    rcases hCtail with ⟨c, hc⟩
    change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r c at hc
    exact ⟨fun q => c (Sum.inr (Sum.inl q)), hc.2.1⟩
  have hCI :
      (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n)).Nonempty := by
    rcases hCtail with ⟨c, hc⟩
    change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r c at hc
    exact ⟨fun q => c (Sum.inr (Sum.inr q)), hc.2.2⟩
  have hsplit := distanceToCode_sum_ge_add
    (A := F)
    (B := (Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F))
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (CA := bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
    (CB := bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r)
    (w := view)
    (by
      intro c hc
      change ∀ s, (fun t : F => c (Sum.inl t) s) ∈
        bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s
      obtain ⟨hc, hczero⟩ := hc
      change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
          (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r c) at hc
      intro s
      cases s with
      | inl i =>
          change lowDegreeLineAccepts assignmentDegree
            (fun t : F => c (Sum.inl t) (assignmentSlot i))
          simpa [bundledPhysicalAlgebraicFieldView] using hc.1 i
      | inr q =>
          rcases q with ⟨i, j, b⟩
          change lowDegreeLineAccepts constraintDegree
            (fun t : F => c (Sum.inl t) (constraintSlot i j b))
          simpa [bundledPhysicalAlgebraicFieldView] using hc.2.1 i j b)
    (by
      intro c hc
      change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r (fun q => c (Sum.inr q))
      obtain ⟨hc, hczero⟩ := hc
      change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
          (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r c) at hc
      constructor
      · unfold bundledPhysicalAlgebraicEdgeAccepts
        intro i t
        simpa [bundledPhysicalAlgebraicFieldView,
          bundledPhysicalAlgebraicEdgeAccepts] using hc.2.2.1 i t
      · constructor
        · exact hczero
        · unfold bundledPhysicalAlgebraicIdentityAccepts
          have hi := hc.2.2.2.2
          simpa [bundledPhysicalAlgebraicFieldView,
            bundledPhysicalAlgebraicIdentityAccepts] using hi)
    hC
  have htail :
      (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr (Sum.inl q))) +
        (Fintype.card (F ⊕ Fin h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F)
            (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) ≤
      (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ r)
          (fun q => view (Sum.inr q)) := by
    have hfirst := distanceToCode_sum_ge_add
      (A := Fin 2 × F)
      (B := (F ⊕ Fin h) ⊕ F)
      (Alphabet := bundledProofAlphabet F l (n + 1))
      (C := bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r)
      (CA := bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
      (CB := bundledPhysicalAlgebraicZeroIdentityAcceptingCode pivot constraintDegree nodes r)
      (w := fun q => view (Sum.inr q))
      (by
        intro c hc
        change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
          edgeRule₀ edgeRule₁ r c at hc
        change bundledPhysicalAlgebraicEdgeAccepts pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
          (fun q => c (Sum.inl q))
        exact hc.1)
      (by
        intro c hc
        change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
          edgeRule₀ edgeRule₁ r c at hc
        change bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r
          (fun q => c (Sum.inr q))
        exact hc.2)
      hCtail
    have hsecond := distanceToCode_sum_ge_add
      (A := F ⊕ Fin h)
      (B := F)
      (Alphabet := bundledProofAlphabet F l (n + 1))
      (C := bundledPhysicalAlgebraicZeroIdentityAcceptingCode pivot constraintDegree nodes r)
      (CA := bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
      (CB := bundledPhysicalAlgebraicIdentityAcceptingCode F)
      (w := fun q => view (Sum.inr (Sum.inr q)))
      (by
        intro c hc
        change bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r c at hc
        change bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
          (fun q => c (Sum.inl q))
        exact hc.1)
      (by
        intro c hc
        change bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r c at hc
        change bundledPhysicalAlgebraicIdentityAccepts (fun q => c (Sum.inr q))
        exact hc.2)
      (by
        obtain ⟨c, hc⟩ := hCtail
        exact ⟨fun q => c (Sum.inr q), hc.2⟩)
    calc
      (Fintype.card (Fin 2 × F) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
              (fun q => view (Sum.inr (Sum.inl q))) +
          (Fintype.card (F ⊕ Fin h) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) +
          (Fintype.card F : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicIdentityAcceptingCode F)
              (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) =
          (Fintype.card (Fin 2 × F) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
              (fun q => view (Sum.inr (Sum.inl q))) +
          ((Fintype.card (F ⊕ Fin h) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) +
          (Fintype.card F : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicIdentityAcceptingCode F)
              (fun q => view (Sum.inr (Sum.inr (Sum.inr q))))) := by
        ring
      _ ≤ (Fintype.card (Fin 2 × F) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
              (fun q => view (Sum.inr (Sum.inl q))) +
          (Fintype.card ((F ⊕ Fin h) ⊕ F) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicZeroIdentityAcceptingCode pivot constraintDegree nodes r)
              (fun q => view (Sum.inr (Sum.inr q))) := by
        linarith [hsecond]
      _ ≤ (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
                edgeRule₀ edgeRule₁ r)
              (fun q => view (Sum.inr q)) := hfirst
  have hedge := bundledPhysicalAlgebraicEdgeDistance_ge_fieldDistance
    hl pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r hCE
      (fun q => view (Sum.inr (Sum.inl q)))
  have hzero := bundledPhysicalAlgebraicZeroDistance_ge_fieldDistance
    pivot constraintDegree nodes r hCZ
      (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))
  have hedge' := mul_le_mul_of_nonneg_left hedge
    (show (0 : ℝ) ≤ (Fintype.card (Fin 2 × F) : ℝ) from Nat.cast_nonneg _)
  have hbranches :
      (Fintype.card F : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l → F |
              algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
            (fun q => view (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge q.1 q.2.2 q.2.1)))
              (bundledPhysicalAlgebraicEdgeSlot nextLayer q.1 q.2.1)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {view : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (bundledPhysicalAlgebraicZeroFieldProjection pivot r
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
            (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) ≤
      (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr (Sum.inl q))) +
        (Fintype.card (F ⊕ Fin h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
            (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) := by
    linarith [hedge', hzero]
  calc
    _ ≤ (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t => view (Sum.inl t)) +
        ((Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr (Sum.inl q))) +
        (Fintype.card (F ⊕ Fin h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
            (fun q => view (Sum.inr (Sum.inr (Sum.inr q))))) := by
      convert add_le_add_left hbranches
        ((Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t => view (Sum.inl t))) using 1 <;> ring
    _ ≤ (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t => view (Sum.inl t)) +
        (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr q)) := by
      convert add_le_add_left htail
        ((Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t => view (Sum.inl t))) using 1 <;> ring
    _ ≤ _ := hsplit

theorem bundledPhysicalAlgebraicFieldAccepts_tailProjection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hview : bundledPhysicalAlgebraicFieldAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view) :
    (fun q => view (Sum.inr q)) ∈
      bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r := by
  obtain ⟨hview, hviewzero⟩ := hview
  change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r
      (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view) at hview
  change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ r (fun q => view (Sum.inr q))
  constructor
  · unfold bundledPhysicalAlgebraicEdgeAccepts
    intro i t
    have hi := hview.2.2.1 i t
    simpa [bundledPhysicalAlgebraicFieldView,
      bundledPhysicalAlgebraicEdgeAccepts] using hi
  · constructor
    · exact hviewzero
    · unfold bundledPhysicalAlgebraicIdentityAccepts
      have hi := hview.2.2.2.2
      simpa [bundledPhysicalAlgebraicFieldView,
        bundledPhysicalAlgebraicIdentityAccepts] using hi

theorem bundledPhysicalAlgebraicFieldDistance_ge_lowDegree_add_tail
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
          (fun t : F => view (Sum.inl t)) +
      (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ r)
          (fun q => view (Sum.inr q)) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  let : Nonempty ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) :=
    ⟨Sum.inr (Sum.inr 0)⟩
  exact distanceToCode_sum_ge_add
    (A := F)
    (B := (Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F))
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (CA := bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
    (CB := bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r)
    (w := view)
    (by
      intro c hc
      change ∀ s, (fun t : F => c (Sum.inl t) s) ∈
        bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s
      obtain ⟨hc, hczero⟩ := hc
      change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
          (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r c) at hc
      intro s
      cases s with
      | inl i =>
          change lowDegreeLineAccepts assignmentDegree
            (fun t : F => c (Sum.inl t) (assignmentSlot i))
          simpa [bundledPhysicalAlgebraicFieldView] using hc.1 i
      | inr q =>
          rcases q with ⟨i, j, b⟩
          change lowDegreeLineAccepts constraintDegree
            (fun t : F => c (Sum.inl t) (constraintSlot i j b))
          simpa [bundledPhysicalAlgebraicFieldView] using hc.2.1 i j b)
    (fun c hc => bundledPhysicalAlgebraicFieldAccepts_tailProjection
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c hc)
    hC

theorem bundledPhysicalAlgebraicTailDistance_ge_edge_add_zero_add_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r).Nonempty)
    (view : (Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F) →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          (fun q => view (Sum.inl q)) +
      (Fintype.card (F ⊕ Fin h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
          (fun q => view (Sum.inr (Sum.inl q))) +
      (Fintype.card F : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode F)
          (fun q => view (Sum.inr (Sum.inr q))) ≤
      (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ r) view := by
  let : Nonempty (Fin 2 × F) := ⟨(0, 0)⟩
  let : Nonempty (F ⊕ Fin h) := ⟨Sum.inl 0⟩
  let : Nonempty ((F ⊕ Fin h) ⊕ F) := ⟨Sum.inl (Sum.inl 0)⟩
  let : Nonempty ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) :=
    ⟨Sum.inl (0, 0)⟩
  have hfirst := distanceToCode_sum_ge_add
    (A := Fin 2 × F)
    (B := (F ⊕ Fin h) ⊕ F)
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r)
    (CA := bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (CB := bundledPhysicalAlgebraicZeroIdentityAcceptingCode pivot constraintDegree nodes r)
    (w := view)
    (by
      intro c hc
      change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r c at hc
      change bundledPhysicalAlgebraicEdgeAccepts pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
        (fun q => c (Sum.inl q))
      exact hc.1)
    (by
      intro c hc
      change bundledPhysicalAlgebraicTailAccepts pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r c at hc
      change bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r
        (fun q => c (Sum.inr q))
      exact hc.2)
    hC
  have hsecond := distanceToCode_sum_ge_add
    (A := F ⊕ Fin h)
    (B := F)
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalAlgebraicZeroIdentityAcceptingCode pivot constraintDegree nodes r)
    (CA := bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
    (CB := bundledPhysicalAlgebraicIdentityAcceptingCode F)
    (w := fun q => view (Sum.inr q))
    (by
      intro c hc
      change bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r c at hc
      change bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
        (fun q => c (Sum.inl q))
      exact hc.1)
    (by
      intro c hc
      change bundledPhysicalAlgebraicZeroIdentityAccepts pivot constraintDegree nodes r c at hc
      change bundledPhysicalAlgebraicIdentityAccepts (fun q => c (Sum.inr q))
      exact hc.2)
    (by
      obtain ⟨c, hc⟩ := hC
      exact ⟨fun q => c (Sum.inr q), hc.2⟩)
  calc
    (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inl q)) +
        (Fintype.card (F ⊕ Fin h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr (Sum.inl q))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F)
            (fun q => view (Sum.inr (Sum.inr q))) =
        (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inl q)) +
        ((Fintype.card (F ⊕ Fin h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr (Sum.inl q))) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F)
            (fun q => view (Sum.inr (Sum.inr q)))) := by
      ring
    _ ≤ (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inl q)) +
        (Fintype.card ((F ⊕ Fin h) ⊕ F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroIdentityAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr q)) := by
      linarith [hsecond]
    _ ≤ (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r) view := hfirst

/-- An accepted physical word has a bundled low-degree word on its physical line branch. -/
theorem bundledPhysicalAlgebraicFieldAccepts_lowDegreeProjection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hview : bundledPhysicalAlgebraicFieldAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view) :
    (fun t : F => view (Sum.inl t)) ∈
      bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) := by
  change ∀ s, (fun t : F => view (Sum.inl t) s) ∈
    bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s
  obtain ⟨hview, hviewzero⟩ := hview
  change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r
      (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view) at hview
  intro s
  cases s with
  | inl i =>
      change lowDegreeLineAccepts assignmentDegree
        (fun t : F => view (Sum.inl t) (assignmentSlot i))
      have hi := hview.1 i
      simpa [bundledPhysicalAlgebraicFieldView] using hi
  | inr q =>
      rcases q with ⟨i, j, b⟩
      change lowDegreeLineAccepts constraintDegree
        (fun t : F => view (Sum.inl t) (constraintSlot i j b))
      have hijb := hview.2.1 i j b
      simpa [bundledPhysicalAlgebraicFieldView] using hijb

/-- Binary accepting words for the physical bundled algebraic predicate. -/
def bundledPhysicalAlgebraicBinaryAcceptingCode
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    Set (bundledPhysicalAlgebraicQuerySlot F h → Fin (2 ^ bundleBits)) :=
  {answers | bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r answers}

/-- On the all-valid branch, physical binary distance dominates the decoded field distance. -/
theorem bundledPhysicalAlgebraicBinaryDistance_ge_fieldDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (answers : bundledPhysicalAlgebraicQuerySlot F h → Fin (2 ^ bundleBits))
    (decoded : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      (answers q) = some (decoded q))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    distanceToCode
        (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        decoded ≤
      distanceToCode
        (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits) pivot
          assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        answers := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_closest_word
    (C := bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (r := answers) hC
  change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c at hc
  rcases hc with ⟨bundleView, hcdecode, hfield⟩
  have hfield' : bundleView ∈
      bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r := hfield
  have hfield_le := distanceToCode_le
    (C := bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (r := decoded)
    (c := bundleView) hfield'
  have hview_encode :
      (fun q => fieldSymbolEncode hcard (decoded q)) = answers := by
    funext q
    exact fieldSymbolEncode_decode_of_some hcard (hdecode q)
  have hc_encode :
      (fun q => fieldSymbolEncode hcard
        (bundleView q)) = c := by
    funext q
    exact fieldSymbolEncode_decode_of_some hcard (hcdecode q)
  have hham :
      hammingDistance decoded bundleView =
        hammingDistance answers c := by
    unfold hammingDistance
    apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← congrFun hview_encode q, ← congrFun hc_encode q]
    exact (fieldSymbolEncode_injective hcard).ne_iff.symm
  rw [hmin]
  exact hfield_le.trans (by
    unfold relativeDistance
    rw [hham])

/-- Reindexing the physical binary code through the verifier's finite query numbering preserves
the exact local distance. -/
theorem bundledPhysicalAlgebraicBinaryAcceptingCode_fin_reindex
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (x : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits)) :
    distanceToCode
        {y : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (fun q => y (Fintype.equivFin
            (bundledPhysicalAlgebraicQuerySlot F h) q)) ∈
            bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
              pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r}
        x =
      distanceToCode
        (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
          pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        (fun q => x (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) := by
  let e : Fin (bundledPhysicalAlgebraicQueryCount F h) ≃
      bundledPhysicalAlgebraicQuerySlot F h :=
    (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)).symm
  have hreindex (y : Fin (bundledPhysicalAlgebraicQueryCount F h) →
      Fin (2 ^ bundleBits)) :
      PCP.RobustLTC.MProduct.reindexWord e y =
        (fun q => y (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) := by
    funext q
    simp [PCP.RobustLTC.MProduct.reindexWord, e]
  have hcode :
      {y : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        PCP.RobustLTC.MProduct.reindexWord e y ∈
          bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
            pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r} =
        {y : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (fun q => y (Fintype.equivFin
            (bundledPhysicalAlgebraicQuerySlot F h) q)) ∈
            bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
              pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r} := by
    ext y
    change
      (PCP.RobustLTC.MProduct.reindexWord e y ∈
        bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
          pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) ↔
      ((fun q => y (Fintype.equivFin
        (bundledPhysicalAlgebraicQuerySlot F h) q)) ∈
        bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
          pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    rw [hreindex y]
  have h := PCP.RobustLTC.MProduct.distanceToCode_reindex_eq e
    (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    hC x
  rw [hcode, hreindex x] at h
  exact h

/-- The concrete physical verifier inherits the all-valid field-distance lower bound after its
`Fin` query numbering is unfolded. -/
theorem bundledPhysicalAlgebraicVerifier_fieldDistance_le_localDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (answers : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits))
    (decoded : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (hdecode : ∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      (answers (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) =
        some (decoded q))
    (hC : (bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    distanceToCode
        (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
        decoded ≤
      distanceToCode
        {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () r w}
        answers := by
  let C := bundledPhysicalAlgebraicBinaryAcceptingCode (bundleBits := bundleBits)
    pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
  have hphys := bundledPhysicalAlgebraicBinaryDistance_ge_fieldDistance_of_valid
    hcard pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
    (fun q => answers (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q))
    decoded hdecode hC
  have hreindex := bundledPhysicalAlgebraicBinaryAcceptingCode_fin_reindex
    pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r hC answers
  have hcode :
      {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () r w} =
        {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (fun q => w (Fintype.equivFin
            (bundledPhysicalAlgebraicQuerySlot F h) q)) ∈ C} := by
    ext w
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => w (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) ↔
      (fun q => w (Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h) q)) ∈ C
    rfl
  calc
    distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) decoded ≤
        distanceToCode C
          (fun q => answers (Fintype.equivFin
            (bundledPhysicalAlgebraicQuerySlot F h) q)) := hphys
    _ = distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            (fun q => w (Fintype.equivFin
              (bundledPhysicalAlgebraicQuerySlot F h) q)) ∈ C} answers :=
      hreindex.symm
    _ = distanceToCode
          {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
            (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
              assignment constraint).acceptLocal () r w} answers := by
      rw [hcode]

/-- The physical low-degree branch retains its whole-symbol distance before any component
projection. -/
theorem bundledPhysicalAlgebraicFieldDistance_ge_bundledLowDegree
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
          (fun t : F => view (Sum.inl t)) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  exact distanceToCode_sum_ge_left
    (A := F)
    (B := (Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F))
    (Alphabet := bundledProofAlphabet F l (n + 1))
    (C := bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (CA := bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
    (w := view)
    (fun c hc => bundledPhysicalAlgebraicFieldAccepts_lowDegreeProjection
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c hc)
    hC

/-- The physical branch projection followed by the bundled coordinate bound. -/
theorem bundledPhysicalAlgebraicFieldDistance_ge_component
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (s : proofOracleSlot l (n + 1)) :
    (Fintype.card F : ℝ) *
        distanceToCode
          (bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
          (fun t : F => view (Sum.inl t) s) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  exact (mul_le_mul_of_nonneg_left
      (distanceToCode_bundledLowDegree_ge_component
        (w := fun t : F => view (Sum.inl t)) s)
      (Nat.cast_nonneg _)).trans
    (bundledPhysicalAlgebraicFieldDistance_ge_bundledLowDegree
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r hC view)

/-- The physical tail accepting code inherits nonemptiness from the whole-view accepting code. -/
theorem bundledPhysicalAlgebraicTailAcceptingCode_nonempty_of_field
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hC : (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty) :
    (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ r).Nonempty := by
  obtain ⟨c, hc⟩ := hC
  exact ⟨fun q => c (Sum.inr q),
    bundledPhysicalAlgebraicFieldAccepts_tailProjection pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c hc⟩

set_option maxHeartbeats 4000000 in
/-- **The undiluted four-branch split of a bundled local view.**

Same as `bundledPhysicalAlgebraicFieldDistance_ge_branch_sum`, except that the Edge and Identity
branches are measured on the *violating component's own* sub-carriers — `Fin 5 × F` for Edge and
the line `F` for Identity — instead of on the `l`-component logical carriers `edgeQuerySlot F l`
and `identityQuerySlot F l`.  Both certified masses are again `|F|` times a component distance, but
that distance is the one Claims 8.3 and 8.2 bound *without* a `1 / l` factor. -/
theorem bundledPhysicalAlgebraicFieldDistance_ge_componentBranch_sum
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (i : Fin l) (b : Fin 2)
    (hC : (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1)) :
    (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F => view (Sum.inl t)) +
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
            (fun q : Fin 5 × F =>
              view (Sum.inr (Sum.inl
                  (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1)))
                (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)) +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {w : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes w}
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))) +
        (Fintype.card F : ℝ) *
          distanceToCode ({fun _ => 0} : Set (F → F))
            (fun t : F =>
              view (Sum.inr (Sum.inr (Sum.inr t)))
                (constraintSlot i (Fin.last (n + 1)) b)) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view := by
  have hCtail := bundledPhysicalAlgebraicTailAcceptingCode_nonempty_of_field
    pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ r hC
  have hCE :
      (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r).Nonempty := by
    obtain ⟨c, hc⟩ := hCtail
    exact ⟨fun q => c (Sum.inl q), hc.1⟩
  have hCZ :
      (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r).Nonempty := by
    obtain ⟨c, hc⟩ := hCtail
    exact ⟨fun q => c (Sum.inr (Sum.inl q)), hc.2.1⟩
  have hedge :
      (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
            (fun q : Fin 5 × F =>
              view (Sum.inr (Sum.inl
                  (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1)))
                (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)) ≤
        (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr (Sum.inl q))) :=
    bundledPhysicalAlgebraicEdgeDistance_ge_componentDistance
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r i hCE
      (fun q => view (Sum.inr (Sum.inl q)))
  have hzero :
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          distanceToCode
            {w : zeroPropagationQueryIndex F h → F |
              algebraicZeroPropagationAccepts constraintDegree nodes w}
            (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))) ≤
        (Fintype.card (F ⊕ Fin h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
            (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) :=
    bundledPhysicalAlgebraicZeroDistance_ge_componentDistance
      pivot constraintDegree nodes r i b hCZ (fun q => view (Sum.inr (Sum.inr (Sum.inl q))))
  have hidentity :
      distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F =>
            view (Sum.inr (Sum.inr (Sum.inr t)))
              (constraintSlot i (Fin.last (n + 1)) b)) ≤
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
          (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) :=
    bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance
      (l := l) (n := n) i b (fun q => view (Sum.inr (Sum.inr (Sum.inr q))))
  have hidentity' :
      (Fintype.card F : ℝ) *
          distanceToCode ({fun _ => 0} : Set (F → F))
            (fun t : F =>
              view (Sum.inr (Sum.inr (Sum.inr t)))
                (constraintSlot i (Fin.last (n + 1)) b)) ≤
        (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
            (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) :=
    mul_le_mul_of_nonneg_left hidentity (Nat.cast_nonneg _)
  have htail :
      (Fintype.card (Fin 2 × F) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicEdgeAcceptingCode pivot nextLayer edgeFlag edgeNudge
                edgeRule₀ edgeRule₁ r)
              (fun q => view (Sum.inr (Sum.inl q))) +
          (Fintype.card (F ⊕ Fin h) : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicZeroAcceptingCode pivot constraintDegree nodes r)
              (fun q => view (Sum.inr (Sum.inr (Sum.inl q)))) +
          (Fintype.card F : ℝ) *
            distanceToCode
              (bundledPhysicalAlgebraicIdentityAcceptingCode F (l := l) (n := n))
              (fun q => view (Sum.inr (Sum.inr (Sum.inr q)))) ≤
        (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr q)) :=
    bundledPhysicalAlgebraicTailDistance_ge_edge_add_zero_add_identity
      pivot constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r hCtail
      (fun q => view (Sum.inr q))
  have hsplit :
      (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F => view (Sum.inl t)) +
        (Fintype.card ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicTailAcceptingCode pivot constraintDegree nodes nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => view (Sum.inr q)) ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r) view :=
    bundledPhysicalAlgebraicFieldDistance_ge_lowDegree_add_tail
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r hC view
  linarith [hedge, hzero, hidentity', htail, hsplit]

end

end
end PCP.BGHSV04
