import PCP.BSVW03.Structured.LocalDAG

/-!
# Perfect completeness of the structured local constraint

This file constructs the honest polynomial for the local (clause) test of Section 6.1 of
Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03). A satisfying assignment of the algebraic
circuit-satisfiability instance (Harsha–Sudan's AS-CktSAT) supplies the assignment-node
polynomials. Its two edge polynomials are extended through every step of the zero-propagation
chain of Equation (4), and the resulting finite family of node polynomials is combined into one
polynomial by Lagrange interpolation in an extra coordinate (`structuredBundleLocalNodes`).
The main results are `exists_structuredConstraintSatisfiedPolynomial` and its instance for the
canonical single-field reduction,
`exists_canonicalStructuredConstraintSatisfiedPolynomial_of_satisfiable`.
-/

namespace PCP.BSVW03
section

open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- Combine a family of polynomials indexed by the structured local-DAG nodes into one
polynomial in an extra first coordinate, by Lagrange interpolation at the labels `fs node`. -/
def structuredBundleLocalNodes
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (p : StructuredConstraintNode l m → MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (m + 1)) F :=
  let e := Fintype.equivFin (StructuredConstraintNode l m)
  PCP.HarshaSudan.bundleLocalNodes (fun i => fs (e.symm i)) (fun i => p (e.symm i))

/-- An injective first-coordinate labelling recovers every structured node polynomial exactly. -/
theorem structuredNodeSlice_structuredBundleLocalNodes
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F) (hfs : Function.Injective fs)
    (p : StructuredConstraintNode l m → MvPolynomial (Fin m) F)
    (node : StructuredConstraintNode l m) :
    structuredNodeSlice fs (structuredBundleLocalNodes fs p) node = p node := by
  classical
  let e := Fintype.equivFin (StructuredConstraintNode l m)
  let fsFin := fun i => fs (e.symm i)
  let pFin := fun i => p (e.symm i)
  have hfsFin : Function.Injective fsFin := hfs.comp e.symm.injective
  have h := PCP.HarshaSudan.localNodeSlice_bundleLocalNodes fsFin hfsFin pFin (e node)
  simpa [structuredNodeSlice, PCP.HarshaSudan.localNodeSlice, structuredBundleLocalNodes,
    e, fsFin, pFin] using h

/-- Combining the node polynomials raises the total degree by at most the degree
`(number of nodes) - 1` of a Lagrange selector in the new coordinate. -/
theorem totalDegree_structuredBundleLocalNodes_le
    {F : Type*} [Field F] [DecidableEq F] {l m D : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (p : StructuredConstraintNode l m → MvPolynomial (Fin m) F)
    (hp : ∀ node, (p node).totalDegree ≤ D) :
    (structuredBundleLocalNodes fs p).totalDegree ≤
      (Fintype.card (StructuredConstraintNode l m) - 1) + D := by
  classical
  let e := Fintype.equivFin (StructuredConstraintNode l m)
  exact PCP.HarshaSudan.totalDegree_bundleLocalNodes_le
    (fun i => fs (e.symm i)) (fun i => p (e.symm i)) D
    (fun i => hp (e.symm i))

/-- The honest polynomial at a local-DAG node: the assignment polynomial at an assignment node,
and the `j`-th zero-propagation polynomial (Equation (4)) of an edge polynomial at a propagation
node. -/
def structuredHonestNodePolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F) :
    StructuredConstraintNode l m → MvPolynomial (Fin m) F
  | Sum.inl i => assignmentPolynomial i
  | Sum.inr ((i, j), b) =>
      zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
        (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i b) j.1

/-- A common upper bound on the total degree of the honest polynomials at the assignment nodes
and along both zero-propagation chains. -/
def structuredHonestNodeDegree
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h : ℕ} (m : ℕ) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (psi1 : MvPolynomial (Fin 4) F)
    (gateDegree assignmentDegree : ℕ) : ℕ :=
  max assignmentDegree
    (max
      ((structuredAssignmentPolynomial basis hh4).natDegree * assignmentDegree)
      (psi1.totalDegree * max gateDegree assignmentDegree) +
      m * (Fintype.card (Fin h → ZMod 2) - 1))

/-- The total-degree bound for the combined honest polynomial, including the node-selector
coordinate. -/
def structuredHonestBundledDegree
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l : ℕ} (m : ℕ) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (psi1 : MvPolynomial (Fin 4) F)
    (gateDegree assignmentDegree : ℕ) : ℕ :=
  (Fintype.card (StructuredConstraintNode l m) - 1) +
    structuredHonestNodeDegree (h := h) m basis hh4 psi1 gateDegree assignmentDegree

theorem totalDegree_structuredHonestNodePolynomial_le
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (gateDegree assignmentDegree : ℕ)
    (hgate : ∀ i, (gatePolynomial i).totalDegree ≤ gateDegree)
    (hassignment : ∀ i, (assignmentPolynomial i).totalDegree ≤ assignmentDegree)
    (node : StructuredConstraintNode l m) :
    (structuredHonestNodePolynomial basis hh4 hhf hm hhh hl psi1
      gatePolynomial assignmentPolynomial node).totalDegree ≤
        structuredHonestNodeDegree (h := h) m basis hh4 psi1
          gateDegree assignmentDegree := by
  rcases node with i | node
  · exact (hassignment i).trans (le_max_left _ _)
  · rcases node with ⟨⟨i, j⟩, b⟩
    apply le_max_of_le_right
    refine (totalDegree_zeroPropagationPolynomialFamily_le
      (structuredHNodes basis hhf)
      (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
        psi1 gatePolynomial assignmentPolynomial i b) j.1).trans ?_
    have hedge := totalDegree_structuredASEdgePolynomial_le
      basis hh4 hhf hm hhh hl psi1 gatePolynomial assignmentPolynomial
      gateDegree assignmentDegree hgate hassignment i b
    exact Nat.add_le_add hedge
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt))

/-- A satisfying AS-CktSAT assignment produces one polynomial of total degree at most
`structuredHonestBundledDegree` satisfying every structured local constraint, stated by
evaluation at every field point. -/
theorem exists_structuredConstraintSatisfiedPolynomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (gateDegree assignmentDegree : ℕ)
    (hgate : ∀ i, (gatePolynomial i).totalDegree ≤ gateDegree)
    (hassignment : ∀ i, (assignmentPolynomial i).totalDegree ≤ assignmentDegree)
    (hzero : ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue basis hh4 hhf hm hhh hl
        psi1 gatePolynomial assignmentPolynomial i
        (fun q => structuredBinaryBlockNode basis hhf (u q)) = (0, 0))
    (fs : StructuredConstraintNode l m → F) (hfs : Function.Injective fs) :
    ∃ P : MvPolynomial (Fin (m + 1)) F,
      P.totalDegree ≤ structuredHonestBundledDegree (h := h) (l := l)
        m basis hh4 psi1 gateDegree assignmentDegree ∧
      ∀ x, structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl
        psi1 gatePolynomial fs P x := by
  classical
  let p := structuredHonestNodePolynomial basis hh4 hhf hm hhh hl
    psi1 gatePolynomial assignmentPolynomial
  let P := structuredBundleLocalNodes fs p
  have hnode (node : StructuredConstraintNode l m) (y : Fin m → F) :
      MvPolynomial.eval (Fin.cons (fs node) y) P =
        MvPolynomial.eval y (p node) := by
    rw [← eval_structuredNodeSlice,
      structuredNodeSlice_structuredBundleLocalNodes fs hfs p node]
  have hcard : Fintype.card (Fin h → ZMod 2) ≤ Fintype.card F :=
    Fintype.card_le_of_injective (structuredBinaryBlockNode basis hhf)
      (structuredBinaryBlockNode_injective basis hhf)
  have hterminal (i : Fin l) (b : Fin 2) (y : Fin m → F) :
      MvPolynomial.eval y
          (zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
            (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
              psi1 gatePolynomial assignmentPolynomial i b) m) = 0 := by
    rw [eval_zeroPropagationPolynomialFamily]
    apply (zeroPropagationFamily_zero_iff_m
      (structuredHNodes basis hhf) hcard
      (fun z => MvPolynomial.eval z
        (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i b))).mp
    · apply structuredStage_zero_of_carrier_zero basis hhf
      intro u
      simp only [zeroPropagationFamily]
      rw [eval_structuredASEdgePolynomial]
      have hz := hzero i u
      rw [hz]
      fin_cases b <;> rfl
    · intro k hk
      omega
  refine ⟨P, ?_, ?_⟩
  · apply totalDegree_structuredBundleLocalNodes_le
    intro node
    exact totalDegree_structuredHonestNodePolynomial_le
      basis hh4 hhf hm hhh hl psi1 gatePolynomial assignmentPolynomial
      gateDegree assignmentDegree hgate hassignment node
  · intro x
    unfold structuredConstraintSatisfiedBy structuredConstraintHolds
    constructor
    · intro i b
      simp only [structuredConstraintQueryPoint, structuredNodeQuery,
        structuredNeighborQuery]
      simp_rw [hnode]
      change MvPolynomial.eval x
          (zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
            (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
              psi1 gatePolynomial assignmentPolynomial i b) 0) = _
      simp only [zeroPropagationPolynomialFamily]
      rw [eval_structuredASEdgePolynomial]
      apply congrArg (fun value : F × F => ![value.1, value.2] b)
      apply congrArg
        (structuredPsiPrime (structuredAssignmentPolynomial basis hh4) psi1)
      funext q
      fin_cases q <;> rfl
    constructor
    · intro i j b
      simp only [structuredConstraintQueryPoint, structuredNodeQuery,
        structuredPropagationQuery]
      simp_rw [hnode]
      change MvPolynomial.eval x
          (zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
            (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
              psi1 gatePolynomial assignmentPolynomial i b) ((j : ℕ) + 1)) =
        ∑ k, MvPolynomial.eval
            (Function.update x j (structuredHNodes basis hhf k))
            (zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
              (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
                psi1 gatePolynomial assignmentPolynomial i b) (j : ℕ)) *
          x j ^ (k : ℕ)
      simp [zeroPropagationPolynomialFamily, j.isLt,
        eval_zeroPropagationPolynomialNext, zeroPropagationNext]
    · intro i b
      simp only [structuredConstraintQueryPoint, structuredNodeQuery]
      rw [hnode]
      change MvPolynomial.eval x
        (zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
          (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
            psi1 gatePolynomial assignmentPolynomial i b) m) = 0
      exact hterminal i b x

/-- Perfect completeness of the canonical single-field structured reduction: if the circuit `C`
is satisfiable, some polynomial of bounded total degree satisfies every structured local
constraint. The satisfying circuit assignment gives a satisfying AS-CktSAT assignment, to which
`exists_structuredConstraintSatisfiedPolynomial` applies; this polynomial is the one all three
honest provers use. -/
theorem exists_canonicalStructuredConstraintSatisfiedPolynomial_of_satisfiable
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f m h nNodes nVars : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hsat : C.Satisfiable)
    (fs : StructuredConstraintNode (5 * RouteDimension C) m → F)
    (hfs : Function.Injective fs) :
    ∃ P : MvPolynomial (Fin (m + 1)) F,
      P.totalDegree ≤ structuredHonestBundledDegree
        (h := h) (l := 5 * RouteDimension C) m basis hh4
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (m * (Fintype.card (Fin h → ZMod 2) - 1))
        (m * Fintype.card (Fin h → ZMod 2)) ∧
      ∀ x, structuredConstraintSatisfiedBy basis hh4 hhf hm hhh
        (show 0 < 5 * RouteDimension C by omega)
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf
          (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked C hmh hN))
        fs P x := by
  let hl : 0 < 5 * RouteDimension C := by omega
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate gateNodes
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := F))
  let gatePolynomial : Fin (5 * RouteDimension C) → MvPolynomial (Fin m) F :=
    structuredGateInterpolants basis hhf gateNodes
      (canonicalConstantGateTableBlocked C hmh hN)
  have hyes := (canonicalStructuredASCktSatYes_iff_satisfiable
    basis hh4 hhf hm hhh C hmh hNF hN hGateCard).mpr hsat
  rcases hyes with ⟨assignmentPolynomial, hassignment, hzero⟩
  have hgate : ∀ i, (gatePolynomial i).totalDegree ≤
      m * (Fintype.card (Fin h → ZMod 2) - 1) := by
    intro i
    exact totalDegree_structuredInterpolation basis hhf _
  have hresult := exists_structuredConstraintSatisfiedPolynomial
    basis hh4 hhf hm hhh hl psi1 gatePolynomial assignmentPolynomial
    (m * (Fintype.card (Fin h → ZMod 2) - 1))
    (m * Fintype.card (Fin h → ZMod 2))
    hgate hassignment hzero fs hfs
  simpa [hl, gateNodes, psi1, gatePolynomial] using hresult

end

end
end PCP.BSVW03
