import PCP.BGHSV04.General.Zero.QueryCarrier
import PCP.BGHSV04.General.Edge.Readback

/-!
# The general-`m` physical/logical readback

`bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded`
(`PCP.BGHSV04.Bundle.Physical.Readback`) identifies the decoded *physical* bundle view (the values
the verifier reads from the bundled oracle) with the *logical* four-test view (the paper's tests on
the polynomials), but only at ambient dimension one, where Equation (5)'s cyclic shift `S` is the
identity and the physical bundle is literally `bundledFieldOracle`.

At `m ≥ 2` the bundle stores `Ã_i ∘ S^{⌊i/h⌋}` and `P^{(b)}_{i,j} ∘ S^{j+⌊i/h⌋}`
(`bundledPhysicalFieldOracle_eq_bundledFieldOracle_shifted`), so the physical view is not
pointwise the logical view of the unshifted families.  This file proves the test-by-test readback
the paper uses:

* **Low-Degree.**  The bundle coordinate read on the canonical line is the logical polynomial
  restricted to the `S^{k}`-image of that line.  Since `S^k` is an invertible coordinate
  permutation, that restriction is again a low-degree univariate; this is the paper's remark
  ("the distance of `Ã_i` to being degree `k` is exactly the same as that of `Ã_i ∘ S^{⌊i/h⌋}`"),
  in its completeness direction: `lowDegreeLineAccepts_shiftedCanonicalLine`.
* **Edge-Consistency.**  The five bundled reads are the paper's
  `P^{(0)}_{i,0}, P^{(1)}_{i,0}, Ã_i, Ã_{i+1}, Ã_{i+1}∘Γ̃_{i,1}` at the shifted point
  `S^{⌊i/h⌋+1}(x)`: `bundledPhysicalGeneralFieldView_edge_eq_paper`, from
  `bundledPhysicalEdgeFieldViewLast_eq_paper`.
* **Identity.**  The terminal constraint slot reads `P^{(b)}_{i,m}` at a shifted point, and a
  canonical bundle has `P^{(b)}_{i,m} ≡ 0`:
  `bundledPhysicalGeneralIdentity_accepts_of_terminal_zero`.
* **Zero-Propagation** is not part of `generalAlgebraicTestFieldAccepts`: at general `m` the
  verifier reads a separate pair of first-axis lines for this test, and the corresponding check is
  the stronger all-`(i, c, b)` `bundledPhysicalGeneralZeroPropagationAccepts`, proved separately
  by `bundledPhysicalGeneralZeroPropagation_accepts_of_relation`; this file proves its low-degree
  part, `bundledPhysicalGeneralZeroLine_lowDegree`.

`bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts` combines the three tests into the
general-`m` analogue of the forward direction of
`bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded`: the canonical bundled oracle passes
`generalAlgebraicTestFieldAccepts`.  `bundledPhysicalGeneralVerifier_completenessOne` turns this
into perfect completeness of the verifier.

Its canonical oracle is the *relabeled* bundle `Π ∘ S` (each logical component precomposed with one
cyclic shift, `bundledPhysicalFieldOracle_precomp_shift`).  The relabeling is necessary: the
verifier's random tape samples last-axis-parallel Edge lines, where the paper's identity
`Γ̃_{i,1}(S^{k}(x)) = S^{k}(x')` holds at `k = ⌊i/h⌋ + 1` rather than `k = ⌊i/h⌋`
(`finRotate_iterate_last`, `structuredNeighborOneAt_shifted_update_last`).  Since `S` is a
bijection and `S(H^m) = H^m`, the relabeling changes neither degrees nor the zero-propagation
ladder.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- **Shifted canonical lines carry low-degree restrictions (completeness direction).**

A total-degree-`D` polynomial restricted to the `S^k`-image of a canonical line is a univariate of
degree at most `D`.  Equation (5) stores every logical component precomposed with a power of the
cyclic shift, so this is the form in which the physical Low-Degree test inherits the completeness
of the logical one.

The proof is the paper's: `S^k` acts on `F^m` by an invertible coordinate permutation, so
precomposing with it is `MvPolynomial.rename` by that permutation, which does not raise the total
degree. -/
theorem lowDegreeLineAccepts_shiftedCanonicalLine
    {F Y : Type*} [Field F] {n degreeBound : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (k : ℕ) (p : MvPolynomial (Fin (n + 1)) F)
    (hdeg : p.totalDegree ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound
      (fun t : F => MvPolynomial.eval
        (rightCyclicShiftIterate k (canonicalLinePoint direction pivot line t)) p) := by
  have hbase := lowDegreeLineAccepts_canonicalLineRestriction direction pivot line
    (MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) k)) p)
    ((MvPolynomial.totalDegree_rename_le _ p).trans hdeg)
  simp only [MvPolynomial.aeval_eq_eval] at hbase
  have heq : (fun t : F => MvPolynomial.eval
        (rightCyclicShiftIterate k (canonicalLinePoint direction pivot line t)) p) =
      (fun t : F => MvPolynomial.eval (canonicalLinePoint direction pivot line t)
        (MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) k)) p)) := by
    funext t
    rw [MvPolynomial.eval_rename, rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
  rw [heq]
  exact hbase

/-- A bounded-total-degree polynomial restricted to any affine line is a univariate of degree at
most the total degree.  `lowDegreeLineAccepts_canonicalLineRestriction` is the special case where
the line is one of the sampler's canonical lines; the general-`m` Zero-Propagation test needs the
same fact for the `S^k`-images of an axis-parallel line, which are not canonical lines. -/
theorem lowDegreeLineAccepts_of_affinePoint
    {F : Type*} [Field F] {n degreeBound : ℕ}
    (v : F → (Fin (n + 1) → F)) (base dir : Fin (n + 1) → F)
    (hv : ∀ (t : F) (i : Fin (n + 1)), v t i = base i + t * dir i)
    (p : MvPolynomial (Fin (n + 1)) F) (hdeg : p.totalDegree ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound (fun t : F => MvPolynomial.eval (v t) p) := by
  refine ⟨canonicalLineRestriction base dir p,
    (canonicalLineRestriction_natDegree_le base dir p).trans hdeg, ?_⟩
  intro t
  show MvPolynomial.eval (v t) p = (canonicalLineRestriction base dir p).eval t
  rw [canonicalLineRestriction_eval base dir p t,
    show v t = fun i => base i + t * dir i from funext (hv t),
    MvPolynomial.aeval_eq_eval]

/-- Reindexing an axis-parallel line by an arbitrary coordinate map still gives an affine line, so
a bounded-total-degree polynomial restricted to it is a low-degree univariate.  Every point the
general-`m` Zero-Propagation test reads is of this shape: `S^k` and `S^{-1}` both act on `F^m` by
precomposition with a coordinate map. -/
theorem lowDegreeLineAccepts_permutedAxisLine
    {F : Type*} [Field F] {n degreeBound : ℕ}
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (tau : Fin (n + 1) → Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) F) (hdeg : p.totalDegree ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound
      (fun t : F => MvPolynomial.eval
        (fun i => axisLinePoint (0 : Fin (n + 1)) zeroBase t (tau i)) p) := by
  classical
  refine lowDegreeLineAccepts_of_affinePoint _
    (fun i => if tau i = 0 then 0 else zeroBase.1 (tau i))
    (fun i => if tau i = 0 then 1 else 0) ?_ p hdeg
  intro t i
  by_cases hi : tau i = (0 : Fin (n + 1))
  · simp [axisLinePoint, hi]
  · simp [axisLinePoint, hi]

/-- **The Low-Degree part of the general-`m` Zero-Propagation check.**

Every read of the two-line Zero-Propagation test is a bounded-total-degree constraint polynomial
restricted to an affine line: the point read is the sampled first-axis line composed with a
coordinate map (Equation (5)'s `S^{j+⌊i/h⌋}`, and on side `0` one further `S^{-1}`). -/
theorem bundledPhysicalGeneralZeroLine_lowDegree
    {F : Type*} [Field F] {l n shiftHeight constraintDegree : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (constraintPoly : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F)
    (hconstraintEval : ∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (x : Fin (n + 1) → F),
      constraint i j b x = MvPolynomial.eval x (constraintPoly i j b))
    (hconstraintDeg : ∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (constraintPoly i j b).totalDegree ≤ constraintDegree)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (i : Fin l) (j : Fin (n + 2)) (b side : Fin 2) :
    lowDegreeLineAccepts constraintDegree
      (fun t : F => bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase t))
        (constraintSlot i j b)) := by
  classical
  set a : ℕ := j.1 + i.1 / shiftHeight with ha
  set tau : Fin (n + 1) → Fin (n + 1) := fun q =>
    if side = 0 then finRotate (n + 1) (cyclicShiftPerm (n + 1) a q)
    else cyclicShiftPerm (n + 1) a q with htau
  have hval : ∀ t : F,
      bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase t))
          (constraintSlot i j b) =
        MvPolynomial.eval
          (fun q => axisLinePoint (0 : Fin (n + 1)) zeroBase t (tau q))
          (constraintPoly i j b) := by
    intro t
    have hpt : rightCyclicShiftIterate a
        (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase t)) =
        (fun q => axisLinePoint (0 : Fin (n + 1)) zeroBase t (tau q)) := by
      funext q
      rw [rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
      by_cases hside : side = 0
      · simp [htau, hside, bundledPhysicalZeroLinePoint, leftCyclicShift, Function.comp]
      · simp [htau, hside, bundledPhysicalZeroLinePoint, Function.comp]
    show constraint i j b (rightCyclicShiftIterate a
      (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase t))) = _
    rw [hconstraintEval, hpt]
  have hfun : (fun t : F => bundledPhysicalFieldOracle shiftHeight assignment constraint
        (bundledPhysicalZeroLinePoint side (axisLinePoint (0 : Fin (n + 1)) zeroBase t))
        (constraintSlot i j b)) =
      (fun t : F => MvPolynomial.eval
        (fun q => axisLinePoint (0 : Fin (n + 1)) zeroBase t (tau q))
        (constraintPoly i j b)) := funext hval
  rw [hfun]
  exact lowDegreeLineAccepts_permutedAxisLine zeroBase tau _ (hconstraintDeg i j b)

/-- **The Edge-Consistency part of the general-`m` physical/logical readback.**

Against the relabeled canonical bundle, the five Edge reads of `bundledPhysicalGeneralFieldView`
are exactly the logical Edge view of the unshifted families at the shifted point
`S^{⌊i/h⌋+1}(x)`, which is the point at which `generalAlgebraicTestFieldAccepts` asserts
Equation (3).

The two slot-index conventions agree definitionally: `bundledPhysicalEdgeLineSlot` is
`bundledPhysicalEdgeSlotIndex` at `edgeFlag := bundledPhysicalEdgeLineFlag` and
`edgeNudge := bundledPhysicalEdgeBasisNudge`, so the verifier's slots and those of
`PCP.BGHSV04.General.Edge.Readback` need no translation. -/
theorem bundledPhysicalGeneralFieldView_edge_eq_paper
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h shiftHeight : ℕ}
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
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (i : Fin l) (t : F) (k : Fin 5) :
    bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
        (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
        (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
        (fun j z => assignment j (rightCyclicShift z))
        (fun j jj b z => constraint j jj b (rightCyclicShift z))
        r zeroBase (Sum.inr (Sum.inl (i, k, t))) =
      edgeConsistencyFieldView (bundledFieldOracle assignment constraint) nextLayer
        (fun _ z => z)
        (fun j z => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 z) i
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (lastCoordinateFiberPoint r.edgeFiber t)) k := by
  have hphys :
      bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
          (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
          (fun j z => assignment j (rightCyclicShift z))
          (fun j jj b z => constraint j jj b (rightCyclicShift z))
          r zeroBase (Sum.inr (Sum.inl (i, k, t))) =
        bundledPhysicalEdgeFieldViewLast basis hhf hhh assignment constraint nextLayer
          (partitionAxisBase r.edgeFiber) i t k := by
    fin_cases k <;> rfl
  rw [hphys, bundledPhysicalEdgeFieldViewLast_eq_paper basis hhf hhh assignment constraint
      nextLayer (partitionAxisBase r.edgeFiber) i t (hnext i),
    edgeConsistencyFieldView_eq_bundledFieldOracle,
    lastCoordinateFiberPoint_eq_axisLinePoint r.edgeFiber t]

/-- **The general-`m` physical/logical readback.**

The canonical bundled physical oracle at general ambient dimension passes the general-`m` logical
four-test predicate `generalAlgebraicTestFieldAccepts`, given three facts about the underlying
polynomial families that the §6.3 arithmetization supplies: they are given by bounded-total-degree
polynomials, they satisfy Equation (3) at every ambient point, and their terminal stage vanishes
identically.

This is the general-`m` analogue of the forward direction of
`bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded`.  The Zero-Propagation test is not part
of `generalAlgebraicTestFieldAccepts`; it is the separate, stronger all-`(i, c, b)` check
`bundledPhysicalGeneralZeroPropagationAccepts`, discharged by
`bundledPhysicalGeneralZeroPropagation_accepts_of_relation`. -/
theorem bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h shiftHeight assignmentDegree constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : shiftHeight ≤ f) (hhh : 0 < shiftHeight)
    (assignmentPoly : Fin l → MvPolynomial (Fin (n + 1)) F)
    (constraintPoly : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (hassignmentEval : ∀ (i : Fin l) (x : Fin (n + 1) → F),
      assignment i x = MvPolynomial.eval x (assignmentPoly i))
    (hconstraintEval : ∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (x : Fin (n + 1) → F),
      constraint i j b x = MvPolynomial.eval x (constraintPoly i j b))
    (hassignmentDeg : ∀ i : Fin l, (assignmentPoly i).totalDegree ≤ assignmentDegree)
    (hconstraintDeg : ∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (constraintPoly i j b).totalDegree ≤ constraintDegree)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (hnext : ∀ i : Fin l, (nextLayer i).1 / shiftHeight = i.1 / shiftHeight ∨
      (nextLayer i).1 / shiftHeight % (n + 1) = (i.1 / shiftHeight + 1) % (n + 1))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (hedge : ∀ (i : Fin l) (x : Fin (n + 1) → F),
      edgeConsistencyAccepts edgeRule₀ edgeRule₁
        (edgeConsistencyFieldView (bundledFieldOracle assignment constraint) nextLayer
          (fun _ z => z)
          (fun j z => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 z) i x)
        (i, x))
    (hterminal : ∀ (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F),
      constraint i (Fin.last (n + 1)) b x = 0)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) :
    generalAlgebraicTestFieldAccepts pivot shiftHeight assignmentDegree constraintDegree
      edgeRule₀ edgeRule₁ r
      (bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
        (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
        (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
        (fun j z => assignment j (rightCyclicShift z))
        (fun j jj b z => constraint j jj b (rightCyclicShift z))
        r zeroBase) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hview : (fun t : F =>
          bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
            (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
            (fun j z => assignment j (rightCyclicShift z))
            (fun j jj b z => constraint j jj b (rightCyclicShift z))
            r zeroBase (Sum.inl (Sum.inl (i, t)))) =
        (fun t : F => MvPolynomial.eval
          (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
            (canonicalLinePoint direction pivot r.lowLine t)) (assignmentPoly i)) := by
      funext t
      show assignment i (rightCyclicShift (rightCyclicShiftIterate (i.1 / shiftHeight)
        (canonicalLinePoint direction pivot r.lowLine t))) = _
      rw [rightCyclicShiftIterate_succ_of_shift, hassignmentEval]
    rw [hview]
    exact lowDegreeLineAccepts_shiftedCanonicalLine direction pivot r.lowLine _ _
      (hassignmentDeg i)
  · intro i j b
    have hview : (fun t : F =>
          bundledPhysicalGeneralCanonicalFieldView shiftHeight direction pivot nodes nextLayer
            (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
            (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
            (fun j' z => assignment j' (rightCyclicShift z))
            (fun j' jj b' z => constraint j' jj b' (rightCyclicShift z))
            r zeroBase (Sum.inl (Sum.inr (i, j, b, t)))) =
        (fun t : F => MvPolynomial.eval
          (rightCyclicShiftIterate (j.1 + i.1 / shiftHeight + 1)
            (canonicalLinePoint direction pivot r.lowLine t)) (constraintPoly i j b)) := by
      funext t
      show constraint i j b (rightCyclicShift (rightCyclicShiftIterate
        (j.1 + i.1 / shiftHeight) (canonicalLinePoint direction pivot r.lowLine t))) = _
      rw [rightCyclicShiftIterate_succ_of_shift, hconstraintEval]
    rw [hview]
    exact lowDegreeLineAccepts_shiftedCanonicalLine direction pivot r.lowLine _ _
      (hconstraintDeg i j b)
  · intro i t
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
    exact hedge i _
  · exact bundledPhysicalGeneralIdentity_accepts_of_terminal_zero shiftHeight
      (fun j z => assignment j (rightCyclicShift z))
      (fun j jj b z => constraint j jj b (rightCyclicShift z))
      direction pivot nodes nextLayer
      (bundledPhysicalEdgeLineFlag shiftHeight nextLayer)
      (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
      r zeroBase
      (fun i b x => hterminal i b (rightCyclicShift x))

/-- **The general-`m` bundled physical verifier accepts its canonical proof** on a random string,
given that the canonical bundle satisfies the local predicate there.

The verifier's query map is the physical point map composed with the enumeration of the query
positions, so its local view of the canonical binary proof is exactly the encoded bundle symbols at
the physical points (`bundledPhysicalGeneralBinaryProof_query_readback`). -/
theorem bundledPhysicalGeneralVerifier_accepts_canonical
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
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
    (R : GeneralTestRandom F Y l n h pivot)
    (hlocal : bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
      (fun q => fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))) :
    (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint).accepts ()
      (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint) R := by
  have hview : (fun q : bundledPhysicalGeneralQuerySlot F h =>
        bundledPhysicalBinaryProof hcard shiftHeight assignment constraint
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2
            ((Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h)).symm
              (Fintype.equivFin (bundledPhysicalGeneralQuerySlot F h) q)))) =
      (fun q : bundledPhysicalGeneralQuerySlot F h => fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))) := by
    funext q
    rw [Equiv.symm_apply_apply]
    exact bundledPhysicalGeneralBinaryProof_query_readback hcard shiftHeight assignment
      constraint direction pivot nodes R.1 R.2 q
  show bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree
    nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1 _
  simp only [PCP.QueryPCPVerifier.localView, bundledPhysicalGeneralVerifier]
  rw [hview]
  exact hlocal

/-- Perfect completeness of the general-`m` bundled physical verifier, given that the canonical
bundle satisfies the local predicate at every random string. -/
theorem bundledPhysicalGeneralVerifier_completenessOne
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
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
    (hlocal : ∀ R : GeneralTestRandom F Y l n h pivot,
      bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
        (fun q => fieldSymbolEncode hcard
          (bundledPhysicalFieldOracle shiftHeight assignment constraint
            (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))) :
    (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).CompletenessOne := by
  intro _ _
  refine ⟨bundledPhysicalBinaryProof hcard shiftHeight assignment constraint, fun R => ?_⟩
  exact bundledPhysicalGeneralVerifier_accepts_canonical hcard shiftHeight direction pivot
    assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
    assignment constraint R (hlocal R)

end

end
end PCP.BGHSV04
