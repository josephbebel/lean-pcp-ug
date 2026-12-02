import PCP.BGHSV04.General.Readback

/-!
# The general-`m` readback, in both directions

`bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts` is the completeness direction of the
general-`m` analogue of `bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded`: from facts about
the polynomial families it concludes that the canonical bundled proof passes
`generalAlgebraicTestFieldAccepts`.

Soundness needs the converse: from the fact that a decoded bundled proof passes the verifier's
local predicate, conclude a statement about the underlying families.  At ambient dimension one
this is immediate, because the verifier's view is the view of the families
(`bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded`).  At `m ≥ 2` it is
not: the bundle stores `Ã_i ∘ S^{⌊i/h⌋}` and `P^{(b)}_{i,j} ∘ S^{j+⌊i/h⌋}` (`S` the cyclic
coordinate shift), and the verifier samples Edge lines parallel to the last axis, so every test
is read at a shifted point.

This file proves the readbacks of the Low-Degree (assignment and constraint) and Identity tests as
equalities that hold for an arbitrary bundle, and combines them with the Edge readback
`bundledPhysicalGeneralFieldView_edge_eq_paper` into

* `generalAlgebraicTestFieldAccepts_canonical_iff_paper`, and
* `generalAlgebraicTestFieldAccepts_iff_of_decoded`,

the general-`m` analogue of `bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded`.  The
predicate on the families is `generalAlgebraicTestPaperAccepts`: the four clauses of §6.2/§8.2,
each asserted at the shifted point that the verifier reads.

The Zero-Propagation test is not among the four: at general `m` the verifier reads it on its own
family of first-axis line pairs, and the corresponding check is the all-`(i, c, b)` predicate
`bundledPhysicalGeneralZeroPropagationAccepts`, which `bundledPhysicalGeneralBinaryAccepts`
includes as a separate conjunct.  `bundledPhysicalGeneralBinaryAccepts_canonical_iff` gives the
resulting equivalence for the verifier's local predicate at canonical answers.

The oracle convention is the relabeled bundle `Π ∘ S` of
`bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts`, so that the two compose directly; as
a result every shift exponent gains a `+ 1`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree

noncomputable section

/-- **The Low-Degree assignment readback, as an equality.**

The relabeled bundle stores `Ã_i ∘ S^{⌊i/h⌋+1}`, and the Low-Degree query point is the canonical
line point, so the assignment read along the line is `Ã_i` restricted to the `S^{⌊i/h⌋+1}`-image of
that line.  This holds for an arbitrary `assignment`. -/
theorem bundledPhysicalGeneralCanonicalFieldView_assignmentLine
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (i : Fin l) (t : F) :
    bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
        edgeFlag edgeNudge
        (fun j z => assignment j (rightCyclicShift z))
        (fun j jj b z => constraint j jj b (rightCyclicShift z))
        r zeroBase (Sum.inl (Sum.inl (i, t))) =
      assignment i (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
        (canonicalLinePoint direction pivot r.lowLine t)) := by
  show assignment i (rightCyclicShift (rightCyclicShiftIterate (i.1 / shiftHeight)
    (canonicalLinePoint direction pivot r.lowLine t))) = _
  rw [rightCyclicShiftIterate_succ_of_shift]

/-- **The Low-Degree constraint readback, as an equality.**  Equation (5) stores `P^{(b)}_{i,j}` at
shift `S^{j+⌊i/h⌋}`, hence at `S^{j+⌊i/h⌋+1}` after the global relabeling. -/
theorem bundledPhysicalGeneralCanonicalFieldView_constraintLine
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (t : F) :
    bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
        edgeFlag edgeNudge
        (fun j' z => assignment j' (rightCyclicShift z))
        (fun j' jj b' z => constraint j' jj b' (rightCyclicShift z))
        r zeroBase (Sum.inl (Sum.inr (i, j, b, t))) =
      constraint i j b (rightCyclicShiftIterate (j.1 + i.1 / shiftHeight + 1)
        (canonicalLinePoint direction pivot r.lowLine t)) := by
  show constraint i j b (rightCyclicShift (rightCyclicShiftIterate (j.1 + i.1 / shiftHeight)
    (canonicalLinePoint direction pivot r.lowLine t))) = _
  rw [rightCyclicShiftIterate_succ_of_shift]

/-- **The Identity readback, as an equality.**

The Identity query reads the terminal constraint slot at one point of the identity fiber line; by
`bundledPhysicalFieldOracle_constraintSlot_last` (which uses only `S^m = id`) the stored exponent
`m + ⌊i/h⌋` collapses to `⌊i/h⌋`, and the relabeling contributes the remaining `+ 1`. -/
theorem bundledPhysicalGeneralCanonicalFieldView_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (i : Fin l) (b : Fin 2) (t : F) :
    bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
        edgeFlag edgeNudge
        (fun j z => assignment j (rightCyclicShift z))
        (fun j jj b' z => constraint j jj b' (rightCyclicShift z))
        r zeroBase (Sum.inr (Sum.inr (Sum.inr (i, b, t)))) =
      constraint i (Fin.last (n + 1)) b
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint r.identityFiber t)) := by
  show bundledPhysicalFieldOracle shiftHeight
      (fun j z => assignment j (rightCyclicShift z))
      (fun j jj b' z => constraint j jj b' (rightCyclicShift z))
      (lastCoordinateFiberPoint r.identityFiber t)
      (constraintSlot i (Fin.last (n + 1)) b) = _
  rw [bundledPhysicalFieldOracle_constraintSlot_last]
  show constraint i (Fin.last (n + 1)) b (rightCyclicShift (rightCyclicShiftIterate
    (i.1 / shiftHeight) (lastCoordinateFiberPoint r.identityFiber t))) = _
  rw [rightCyclicShiftIterate_succ_of_shift]

/-- **The four-test predicate on the families, at general `m`.**

`generalAlgebraicTestFieldAccepts` is stated about the verifier's view; this is the same four
clauses stated about the families `Ã_i`, `P^{(b)}_{i,j}` themselves, each at the point the
verifier reads:

* the two Low-Degree clauses on the `S^{⌊i/h⌋+1}`- resp. `S^{j+⌊i/h⌋+1}`-image of the sampled
  canonical line;
* Equation (3) at `S^{⌊i/h⌋+1}(x)` for the sampled Edge fiber point `x`;
* the Identity clause `P^{(b)}_{i,m} = 0` at `S^{⌊i/h⌋+1}` of the sampled identity fiber point.

These clauses are asserted only at the sampled points, which is what an accepting run
certifies, whereas the completeness hypotheses (`hedge`, `hterminal`, the degree bounds) hold
everywhere. -/
def generalAlgebraicTestPaperAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) : Prop :=
  (∀ i : Fin l,
    lowDegreeLineAccepts assignmentDegree
      (fun t : F => assignment i (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
        (canonicalLinePoint direction pivot r.lowLine t)))) ∧
  (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
    lowDegreeLineAccepts constraintDegree
      (fun t : F => constraint i j b (rightCyclicShiftIterate (j.1 + i.1 / shiftHeight + 1)
        (canonicalLinePoint direction pivot r.lowLine t)))) ∧
  (∀ (i : Fin l) (t : F),
    edgeConsistencyAccepts edgeRule₀ edgeRule₁
      (edgeConsistencyFieldView (bundledFieldOracle assignment constraint) nextLayer
        (fun _ z => z)
        (fun j z => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 z) i
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint r.edgeFiber t)))
      (i, rightCyclicShiftIterate (i.1 / shiftHeight + 1)
        (lastCoordinateFiberPoint r.edgeFiber t))) ∧
  (∀ (i : Fin l) (t : F),
    constraint i (Fin.last (n + 1)) (0 : Fin 2)
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint r.identityFiber t)) = 0 ∧
      constraint i (Fin.last (n + 1)) (1 : Fin 2)
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint r.identityFiber t)) = 0)

/-- **The general-`m` readback, as an equivalence.**

The canonical relabeled bundle passes `generalAlgebraicTestFieldAccepts` at the random choice `r`
if and only if the underlying families satisfy `generalAlgebraicTestPaperAccepts`, the four
clauses at the sampled shifted points.  The `→` direction is the one soundness uses. -/
theorem generalAlgebraicTestFieldAccepts_canonical_iff_paper
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h shiftHeight assignmentDegree constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l, (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
      (nextLayer i).1 / shiftHeight % (n + 1) = (i.1 / shiftHeight + 1) % (n + 1))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) :
    generalAlgebraicTestFieldAccepts pivot shiftHeight assignmentDegree constraintDegree
        edgeRule₀ edgeRule₁ r
        (bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
          (fun j z => assignment j (rightCyclicShift z))
          (fun j jj b z => constraint j jj b (rightCyclicShift z))
          r zeroBase) ↔
      generalAlgebraicTestPaperAccepts basis shiftHeight assignmentDegree constraintDegree
        hhf hhh assignment constraint direction pivot nextLayer edgeRule₀ edgeRule₁ r := by
  unfold generalAlgebraicTestFieldAccepts generalAlgebraicTestPaperAccepts
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun i => ?_
    have hview : (fun t : F =>
          bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
            (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
            (fun j z => assignment j (rightCyclicShift z))
            (fun j jj b z => constraint j jj b (rightCyclicShift z))
            r zeroBase (Sum.inl (Sum.inl (i, t)))) =
        (fun t : F => assignment i (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (canonicalLinePoint direction pivot r.lowLine t))) := by
      funext t
      exact bundledPhysicalGeneralCanonicalFieldView_assignmentLine assignment constraint
        direction pivot nodes nextLayer _ _ r zeroBase i t
    rw [hview]
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun b => ?_
    have hview : (fun t : F =>
          bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
            (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
            (fun j' z => assignment j' (rightCyclicShift z))
            (fun j' jj b' z => constraint j' jj b' (rightCyclicShift z))
            r zeroBase (Sum.inl (Sum.inr (i, j, b, t)))) =
        (fun t : F => constraint i j b (rightCyclicShiftIterate (j.1 + i.1 / shiftHeight + 1)
          (canonicalLinePoint direction pivot r.lowLine t))) := by
      funext t
      exact bundledPhysicalGeneralCanonicalFieldView_constraintLine assignment constraint
        direction pivot nodes nextLayer _ _ r zeroBase i j b t
    rw [hview]
  · refine forall_congr' fun i => forall_congr' fun t => ?_
    have hview : (fun k : Fin 5 =>
          bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
            (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
            (fun j z => assignment j (rightCyclicShift z))
            (fun j jj b z => constraint j jj b (rightCyclicShift z))
            r zeroBase (Sum.inr (Sum.inl (i, k, t)))) =
        edgeConsistencyFieldView (bundledFieldOracle assignment constraint) nextLayer
          (fun _ z => z)
          (fun j z => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 z) i
          (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
            (lastCoordinateFiberPoint r.edgeFiber t)) := by
      funext k
      exact bundledPhysicalGeneralFieldView_edge_eq_paper basis hhf hhh assignment constraint
        direction pivot nodes nextLayer hnext r zeroBase i t k
    rw [hview]
  · refine forall_congr' fun i => forall_congr' fun t => ?_
    rw [bundledPhysicalGeneralCanonicalFieldView_identity assignment constraint direction pivot
        nodes nextLayer _ _ r zeroBase i 0 t,
      bundledPhysicalGeneralCanonicalFieldView_identity assignment constraint direction pivot
        nodes nextLayer _ _ r zeroBase i 1 t]

/-- **The general-`m` analogue of `bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded`.**

For any proof oracle whose global decoding `decodedAt` is the relabeled bundle of some pair of
families (as in the case of the soundness analysis where every symbol decodes), the verifier's
four-test predicate on the decoded view is equivalent to `generalAlgebraicTestPaperAccepts` for
those families.  The families are arbitrary: they need not be canonical or of low degree. -/
theorem generalAlgebraicTestFieldAccepts_iff_of_decoded
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h shiftHeight assignmentDegree constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l, (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
      (nextLayer i).1 / shiftHeight % (n + 1) = (i.1 / shiftHeight + 1) % (n + 1))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle shiftHeight
        (fun j z => assignment j (rightCyclicShift z))
        (fun j jj b z => constraint j jj b (rightCyclicShift z)) x = decodedAt x) :
    generalAlgebraicTestFieldAccepts pivot shiftHeight assignmentDegree constraintDegree
        edgeRule₀ edgeRule₁ r
        (bundledPhysicalGeneralFieldView pivot nextLayer
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) r
          (fun q => decodedAt
            (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q))) ↔
      generalAlgebraicTestPaperAccepts basis shiftHeight assignmentDegree constraintDegree
        hhf hhh assignment constraint direction pivot nextLayer edgeRule₀ edgeRule₁ r := by
  have horacle : (fun q => decodedAt
        (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q)) =
      (fun q => bundledPhysicalFieldOracle shiftHeight
        (fun j z => assignment j (rightCyclicShift z))
        (fun j jj b z => constraint j jj b (rightCyclicShift z))
        (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q)) := by
    funext q
    rw [hphysical]
  rw [horacle]
  exact generalAlgebraicTestFieldAccepts_canonical_iff_paper basis hhf hhh assignment constraint
    direction pivot nodes nextLayer hnext edgeRule₀ edgeRule₁ r zeroBase

/-- **The local-predicate equivalence at canonical answers.**

`bundledPhysicalGeneralBinaryAccepts` is the general-`m` verifier's local predicate: some decoding
of the answers satisfies the four field-level tests and the all-`(i, c, b)` Zero-Propagation
check.  On the canonical answers (the encoded relabeled bundle) the decoding is forced, so the
predicate is equivalent to `generalAlgebraicTestPaperAccepts` together with the Zero-Propagation
check on the first-axis line reads. -/
theorem bundledPhysicalGeneralBinaryAccepts_canonical_iff
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h bundleBits shiftHeight assignmentDegree constraintDegree : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l, (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
      (nextLayer i).1 / shiftHeight % (n + 1) = (i.1 / shiftHeight + 1) % (n + 1))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) :
    bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree nodes
        nextLayer (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
        (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) edgeRule₀ edgeRule₁ r
        (fun q => fieldSymbolEncode hcard
          (bundledPhysicalFieldOracle shiftHeight
            (fun j z => assignment j (rightCyclicShift z))
            (fun j jj b z => constraint j jj b (rightCyclicShift z))
            (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q))) ↔
      (generalAlgebraicTestPaperAccepts basis shiftHeight assignmentDegree constraintDegree
          hhf hhh assignment constraint direction pivot nextLayer edgeRule₀ edgeRule₁ r ∧
        bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
          (fun q => bundledPhysicalFieldOracle shiftHeight
            (fun j z => assignment j (rightCyclicShift z))
            (fun j jj b z => constraint j jj b (rightCyclicShift z))
            (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase
              (Sum.inr (Sum.inr (Sum.inl q)))))) := by
  classical
  set oracleView : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1) := fun q =>
    bundledPhysicalFieldOracle shiftHeight
      (fun j z => assignment j (rightCyclicShift z))
      (fun j jj b z => constraint j jj b (rightCyclicShift z))
      (bundledPhysicalGeneralPoint direction pivot nodes r zeroBase q) with horacleView
  constructor
  · rintro ⟨bundleView, hdecode, hfield, hzero⟩
    have hbundle : bundleView = oracleView := by
      funext q
      have h := hdecode q
      rw [fieldSymbolDecode_encode hcard] at h
      exact (Option.some_injective _ h).symm
    subst hbundle
    refine ⟨?_, hzero⟩
    exact (generalAlgebraicTestFieldAccepts_canonical_iff_paper basis hhf hhh assignment
      constraint direction pivot nodes nextLayer hnext edgeRule₀ edgeRule₁ r zeroBase).mp hfield
  · rintro ⟨hpaper, hzero⟩
    refine ⟨oracleView, ?_, ?_, hzero⟩
    · intro q
      exact fieldSymbolDecode_encode hcard _
    · exact (generalAlgebraicTestFieldAccepts_canonical_iff_paper basis hhf hhh assignment
        constraint direction pivot nodes nextLayer hnext edgeRule₀ edgeRule₁ r zeroBase).mpr hpaper

end

end
end PCP.BGHSV04
