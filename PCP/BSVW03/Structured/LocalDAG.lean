import PCP.BSVW03.Structured.SingleFieldReduction
import PCP.BGHSV04.Common.AllGood.CorrectedCktSAT
import PCP.BGHSV04.Structured.CktSATProximity
import PCP.HarshaSudan.GapPCS.LocalDAG

/-!
# The structured AS-CktSAT local polynomial DAG

This file constructs the local constraint used in the structured construction of BSVW03
(Ben-Sasson, Sudan, Vadhan, Wigderson), Section 6.1, for the algebraic circuit-satisfiability
problem AS-CktSAT, and proves its algebraic soundness: high agreement of a bundled low-degree
polynomial with the local constraint forces the source circuit to be satisfiable
(`canonicalStructuredConstraint_highAgreement_implies_satisfiable`). The two components of the
AS-CktSAT constraint are kept as multivariate polynomials (`structuredASEdgePolynomial`), whose
evaluation is exactly `structuredASConstraintValue`, including the affine wrapped-de-Bruijn
neighbor read. These are the base of the zero-propagation DAG.
-/

namespace PCP.BSVW03
section

open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The two polynomial components of the structured AS-CktSAT constraint for one layer.

The zeroth component applies the assignment-carrier polynomial to the current assignment value.
The first component substitutes the gate value and the three assignment reads into the gate-rule
polynomial.  In particular, the fourth coordinate retains the affine neighbor substitution as a
polynomial rather than evaluating it. -/
def structuredASEdgePolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (i : Fin l) (b : Fin 2) : MvPolynomial (Fin m) F :=
  let next := wrappedDeBruijnLayerSuccessor hl i
  let neighborPolynomial :=
    structuredNeighborOneAtPolynomial basis hhf hm hhh i.1
  if b = 0 then
    MvPolynomial.aeval (fun _ : Fin 1 => assignmentPolynomial i)
      (Polynomial.toMvPolynomial (0 : Fin 1)
        (structuredAssignmentPolynomial basis hh4))
  else
    MvPolynomial.aeval ![
      gatePolynomial i,
      assignmentPolynomial i,
      assignmentPolynomial next,
      MvPolynomial.aeval neighborPolynomial (assignmentPolynomial next)] psi1

/-- Evaluation of the two edge polynomials is exactly the paired AS-CktSAT constraint value. -/
theorem eval_structuredASEdgePolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (i : Fin l) (b : Fin 2) (x : Fin m → F) :
    MvPolynomial.eval x
        (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i b) =
      ![(structuredASConstraintValue basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i x).1,
        (structuredASConstraintValue basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i x).2] b := by
  classical
  let next := wrappedDeBruijnLayerSuccessor hl i
  let neighborPolynomial :=
    structuredNeighborOneAtPolynomial basis hhf hm hhh i.1
  fin_cases b
  · change MvPolynomial.eval x
        (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i 0) =
      (structuredASConstraintValue basis hh4 hhf hm hhh hl
        psi1 gatePolynomial assignmentPolynomial i x).1
    rw [structuredASEdgePolynomial, if_pos rfl]
    rw [eval_aeval_eq_aeval_eval, MvPolynomial.aeval_toMvPolynomial]
    simp [structuredASConstraintValue, structuredPsiPrime]
  · have hneighborEval :
        MvPolynomial.eval x
            (MvPolynomial.aeval neighborPolynomial (assignmentPolynomial next)) =
          MvPolynomial.aeval
            (structuredNeighborOneAt basis hhf hm hhh i.1 x)
            (assignmentPolynomial next) := by
      rw [eval_aeval_eq_aeval_eval,
        eval_structuredNeighborOneAtPolynomial basis hhf hm hhh i.1 x]
    change MvPolynomial.eval x
        (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
          psi1 gatePolynomial assignmentPolynomial i 1) =
      (structuredASConstraintValue basis hh4 hhf hm hhh hl
        psi1 gatePolynomial assignmentPolynomial i x).2
    rw [structuredASEdgePolynomial, if_neg (by decide)]
    rw [eval_aeval_eq_aeval_eval]
    simp only [structuredASConstraintValue, structuredPsiPrime]
    apply congrArg (fun v : Fin 4 → F => MvPolynomial.aeval v psi1)
    funext q
    fin_cases q
    · rfl
    · rfl
    · rfl
    · simpa [MvPolynomial.aeval_eq_eval] using hneighborEval

/-- Substitution by the affine structured-neighbor coordinates does not increase total degree. -/
theorem totalDegree_structuredNeighborSubstitution_le
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (i : ℕ)
    (p : MvPolynomial (Fin m) F) :
    (MvPolynomial.aeval
        (structuredNeighborOneAtPolynomial basis hhf hm hhh i) p).totalDegree ≤
      p.totalDegree := by
  have hcoordinate : ∀ q,
      (structuredNeighborOneAtPolynomial basis hhf hm hhh i q).totalDegree ≤ 1 := by
    intro q
    by_cases hq : q = ⟨(i / h) % m, Nat.mod_lt _ hm⟩
    · subst q
      simp only [structuredNeighborOneAtPolynomial, ↓reduceIte]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp [structuredNeighborOneAtPolynomial, hq]
  simpa using
    (PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one
      (structuredNeighborOneAtPolynomial basis hhf hm hhh i) hcoordinate p)

/-- A uniform degree bound for the paired edge polynomial.  It keeps the degree of the
gate table itself separate from the common degree bound on the repaired assignment nodes. -/
theorem totalDegree_structuredASEdgePolynomial_le
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (gateDegree assignmentDegree : ℕ)
    (hgate : ∀ i, (gatePolynomial i).totalDegree ≤ gateDegree)
    (hassignment : ∀ i, (assignmentPolynomial i).totalDegree ≤ assignmentDegree)
    (i : Fin l) (b : Fin 2) :
    (structuredASEdgePolynomial basis hh4 hhf hm hhh hl
        psi1 gatePolynomial assignmentPolynomial i b).totalDegree ≤
      max
        ((structuredAssignmentPolynomial basis hh4).natDegree * assignmentDegree)
        (psi1.totalDegree * max gateDegree assignmentDegree) := by
  classical
  let next := wrappedDeBruijnLayerSuccessor hl i
  let neighborPolynomial :=
    structuredNeighborOneAtPolynomial basis hhf hm hhh i.1
  by_cases hb : b = 0
  · subst b
    simp only [structuredASEdgePolynomial, ↓reduceIte]
    refine le_max_of_le_left ?_
    have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (fun _ : Fin 1 => assignmentPolynomial i)
      (fun _ => hassignment i)
      (Polynomial.toMvPolynomial (0 : Fin 1)
        (structuredAssignmentPolynomial basis hh4))
    calc
      _ ≤ (Polynomial.toMvPolynomial (0 : Fin 1)
            (structuredAssignmentPolynomial basis hh4)).totalDegree * assignmentDegree := hsub
      _ ≤ (structuredAssignmentPolynomial basis hh4).natDegree * assignmentDegree :=
        Nat.mul_le_mul_right assignmentDegree
          (totalDegree_polynomial_toMvPolynomial_le_natDegree
            (0 : Fin 1) (structuredAssignmentPolynomial basis hh4))
  · simp only [structuredASEdgePolynomial, hb, ↓reduceIte]
    refine le_max_of_le_right ?_
    have hneighbor :
        (MvPolynomial.aeval neighborPolynomial
          (assignmentPolynomial next)).totalDegree ≤ assignmentDegree :=
      (totalDegree_structuredNeighborSubstitution_le
        basis hhf hm hhh i.1 (assignmentPolynomial next)).trans (hassignment next)
    have hphi : ∀ q : Fin 4,
        (![
          gatePolynomial i,
          assignmentPolynomial i,
          assignmentPolynomial next,
          MvPolynomial.aeval neighborPolynomial (assignmentPolynomial next)] q).totalDegree ≤
          max gateDegree assignmentDegree := by
      intro q
      fin_cases q
      · exact (hgate i).trans (le_max_left _ _)
      · exact (hassignment i).trans (le_max_right _ _)
      · exact (hassignment next).trans (le_max_right _ _)
      · exact hneighbor.trans (le_max_right _ _)
    exact PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      _ hphi psi1

/-! ## The specialized query family -/

/-- Nodes bundled in the first polynomial coordinate: one assignment node per layer and two
zero-propagation chains per layer. -/
abbrev StructuredConstraintNode (l m : ℕ) :=
  Fin l ⊕ ((Fin l × Fin (m + 1)) × Fin 2)

/-- Queries of one complete structured constraint at `x`.  Same-point reads are stored once;
the other summands are the affine wrapped-neighbor read and the complete coordinate-update line. -/
abbrev StructuredConstraintQuery (h m l : ℕ) :=
  StructuredConstraintNode l m ⊕
    (Fin l ⊕ (((Fin l × Fin m) × Fin 2) ×
      Fin (Fintype.card (Fin h → ZMod 2))))

/-- The bundled node holding the assignment of layer `i`. -/
def structuredAssignmentNode {l m : ℕ} (i : Fin l) : StructuredConstraintNode l m :=
  Sum.inl i

/-- The bundled node at step `j` of zero-propagation chain `b` of layer `i`. -/
def structuredPropagationNode {l m : ℕ} (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) :
    StructuredConstraintNode l m :=
  Sum.inr ((i, j), b)

/-- The query reading a bundled node at the sampled point itself. -/
def structuredNodeQuery {h l m : ℕ} (node : StructuredConstraintNode l m) :
    StructuredConstraintQuery h m l :=
  Sum.inl node

/-- The query reading the assignment of the wrapped-de-Bruijn successor of layer `i` at the
affine neighbor point. -/
def structuredNeighborQuery {h l m : ℕ} (i : Fin l) : StructuredConstraintQuery h m l :=
  Sum.inr (Sum.inl i)

/-- The `k`-th point of the coordinate-update line for step `j` of zero-propagation chain `b` of
layer `i`: coordinate `j` of the sampled point is replaced by the `k`-th element
`structuredHNodes basis hhf k` of `H`. -/
def structuredPropagationQuery {h l m : ℕ}
    (i : Fin l) (j : Fin m) (b : Fin 2)
    (k : Fin (Fintype.card (Fin h → ZMod 2))) : StructuredConstraintQuery h m l :=
  Sum.inr (Sum.inr (((i, j), b), k))

/-- The ambient point read by each specialized structured-constraint query. -/
def structuredConstraintQueryPoint
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (fs : StructuredConstraintNode l m → F) (x : Fin m → F) :
    StructuredConstraintQuery h m l → (Fin (m + 1) → F)
  | Sum.inl node => Fin.cons (fs node) x
  | Sum.inr (Sum.inl i) =>
      Fin.cons (fs (structuredAssignmentNode (wrappedDeBruijnLayerSuccessor hl i)))
        (structuredNeighborOneAt basis hhf hm hhh i.1 x)
  | Sum.inr (Sum.inr (((i, j), b), k)) =>
      Fin.cons (fs (structuredPropagationNode i j.castSucc b))
        (Function.update x j ((structuredHNodes basis hhf) k))

/-- The complete local equation checked at one uniformly sampled constraint point. -/
def structuredConstraintHolds
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (x : Fin m → F) (w : StructuredConstraintQuery h m l → F) : Prop :=
  (∀ (i : Fin l) (b : Fin 2),
      w (structuredNodeQuery (structuredPropagationNode i 0 b)) =
        let value := structuredPsiPrime (structuredAssignmentPolynomial basis hh4) psi1 ![
          MvPolynomial.eval x (gatePolynomial i),
          w (structuredNodeQuery (structuredAssignmentNode i)),
          w (structuredNodeQuery
            (structuredAssignmentNode (wrappedDeBruijnLayerSuccessor hl i))),
          w (structuredNeighborQuery i)]
        ![value.1, value.2] b) ∧
    (∀ (i : Fin l) (j : Fin m) (b : Fin 2),
      w (structuredNodeQuery (structuredPropagationNode i j.succ b)) =
        ∑ k : Fin (Fintype.card (Fin h → ZMod 2)),
          w (structuredPropagationQuery i j b k) * x j ^ (k : ℕ)) ∧
    (∀ (i : Fin l) (b : Fin 2),
      w (structuredNodeQuery (structuredPropagationNode i (Fin.last m) b)) = 0)

/-- The event that one bundled polynomial satisfies the complete structured constraint at `x`. -/
def structuredConstraintSatisfiedBy
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) : Prop :=
  structuredConstraintHolds basis hh4 hl psi1 gatePolynomial x
    (fun q => MvPolynomial.eval
      (structuredConstraintQueryPoint basis hhf hm hhh hl fs x q) P)

/-- The polynomial slice represented by one bundled structured node. -/
def structuredNodeSlice
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (node : StructuredConstraintNode l m) :
    MvPolynomial (Fin m) F :=
  PCP.HarshaSudan.sliceCoord (fs node) P

theorem eval_structuredNodeSlice
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (node : StructuredConstraintNode l m)
    (x : Fin m → F) :
    MvPolynomial.eval x (structuredNodeSlice fs P node) =
      MvPolynomial.eval (Fin.cons (fs node) x) P := by
  exact PCP.HarshaSudan.eval_sliceCoord (fs node) P x

theorem totalDegree_structuredNodeSlice_le
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (node : StructuredConstraintNode l m) :
    (structuredNodeSlice fs P node).totalDegree ≤ P.totalDegree :=
  PCP.HarshaSudan.totalDegree_sliceCoord_le (fs node) P

/-- The slice of `P` holding the assignment polynomial of layer `i`. -/
def structuredAssignmentSlice
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (i : Fin l) : MvPolynomial (Fin m) F :=
  structuredNodeSlice fs P (structuredAssignmentNode i)

/-- The slice of `P` holding step `j` of zero-propagation chain `b` of layer `i`. -/
def structuredPropagationSlice
    {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F)
    (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) : MvPolynomial (Fin m) F :=
  structuredNodeSlice fs P (structuredPropagationNode i j b)

/-- The largest residual degree used by the specialized Schwartz--Zippel repair argument. -/
def structuredConstraintDegreeThreshold
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F) (gateDegree d : ℕ) : ℕ :=
  max d (max
    (max
      ((structuredAssignmentPolynomial basis hh4).natDegree * d)
      (psi1.totalDegree * max gateDegree d))
    (d + Fintype.card (Fin h → ZMod 2) - 1))

/-- Agreement above the largest Schwartz--Zippel threshold repairs every edge and propagation
equation exactly, so both AS-CktSAT components vanish on the binary block grid. -/
theorem structuredConstraint_highAgreement_implies_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (gateDegree d : ℕ)
    (hgate : ∀ i, (gatePolynomial i).totalDegree ≤ gateDegree)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hsat : (((structuredConstraintDegreeThreshold (h := h) basis hh4
        psi1 gateDegree d : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) <
      Probability.eventProb (structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl
        psi1 gatePolynomial fs P)) :
    ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue basis hh4 hhf hm hhh hl
          psi1 gatePolynomial (structuredAssignmentSlice fs P) i
          (fun q => structuredBinaryBlockNode basis hhf (u q)) = (0, 0) := by
  let threshold := structuredConstraintDegreeThreshold (h := h) basis hh4
    psi1 gateDegree d
  have hdThreshold : d ≤ threshold := by
    exact le_max_left _ _
  have hsliceDegree : ∀ node : StructuredConstraintNode l m,
      (structuredNodeSlice fs P node).totalDegree ≤ d := by
    intro node
    exact (totalDegree_structuredNodeSlice_le fs P node).trans hP
  have hterminal : ∀ (i : Fin l) (b : Fin 2),
      structuredPropagationSlice fs P i (Fin.last m) b = 0 := by
    intro i b
    apply PCP.HarshaSudan.eq_zero_of_totalDegree_le_of_eventProb_lt
        (d := threshold)
    · exact (hsliceDegree (structuredPropagationNode i (Fin.last m) b)).trans hdThreshold
    · refine lt_of_lt_of_le hsat (Probability.eventProb_mono ?_)
      intro x hx
      have hx' := hx.2.2 i b
      change MvPolynomial.eval x
          (structuredPropagationSlice fs P i (Fin.last m) b) = 0
      rw [structuredPropagationSlice, eval_structuredNodeSlice]
      exact hx'
  have hpropagation : ∀ (i : Fin l) (j : Fin m) (b : Fin 2),
      structuredPropagationSlice fs P i j.succ b =
        zeroPropagationPolynomialNext (structuredHNodes basis hhf) j
          (structuredPropagationSlice fs P i j.castSucc b) := by
    intro i j b
    apply PCP.HarshaSudan.eq_of_totalDegree_sub_le_of_eventProb_lt
        (d := threshold)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hsliceDegree (structuredPropagationNode i j.succ b)).trans hdThreshold
      · have hnext := totalDegree_zeroPropagationPolynomialNext_le
          (structuredHNodes basis hhf) j
          (structuredPropagationSlice fs P i j.castSucc b)
        have hsource :
            (structuredPropagationSlice fs P i j.castSucc b).totalDegree ≤ d :=
          hsliceDegree (structuredPropagationNode i j.castSucc b)
        refine hnext.trans ?_
        refine (Nat.add_le_add_right hsource _).trans ?_
        dsimp only [threshold, structuredConstraintDegreeThreshold]
        apply le_max_of_le_right
        apply le_max_of_le_right
        have hcard : 0 < Fintype.card (Fin h → ZMod 2) := Fintype.card_pos
        omega
    · refine lt_of_lt_of_le hsat (Probability.eventProb_mono ?_)
      intro x hx
      have hx' := hx.2.1 i j b
      simpa only [structuredPropagationSlice, eval_structuredNodeSlice,
        eval_zeroPropagationPolynomialNext, zeroPropagationNext, Fin.cons_update,
        structuredConstraintQueryPoint, structuredNodeQuery, structuredPropagationQuery]
        using hx'
  have hedge : ∀ (i : Fin l) (b : Fin 2),
      structuredPropagationSlice fs P i 0 b =
        structuredASEdgePolynomial basis hh4 hhf hm hhh hl
          psi1 gatePolynomial (structuredAssignmentSlice fs P) i b := by
    intro i b
    apply PCP.HarshaSudan.eq_of_totalDegree_sub_le_of_eventProb_lt
        (d := threshold)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hsliceDegree (structuredPropagationNode i 0 b)).trans hdThreshold
      · have hedgeDegree := totalDegree_structuredASEdgePolynomial_le
          basis hh4 hhf hm hhh hl psi1 gatePolynomial
          (structuredAssignmentSlice fs P) gateDegree d hgate
          (fun k => hsliceDegree (structuredAssignmentNode k)) i b
        exact hedgeDegree.trans (le_max_of_le_right (le_max_left _ _))
    · refine lt_of_lt_of_le hsat (Probability.eventProb_mono ?_)
      intro x hx
      have hx' := hx.1 i b
      rw [structuredPropagationSlice, eval_structuredNodeSlice,
        eval_structuredASEdgePolynomial]
      convert hx' using 1 <;>
        simp [structuredASConstraintValue, structuredAssignmentSlice,
          eval_structuredNodeSlice, MvPolynomial.aeval_eq_eval,
          structuredConstraintQueryPoint, structuredNodeQuery, structuredNeighborQuery]
      apply congrArg (fun value : F × F => ![value.1, value.2] b)
      apply congrArg
        (structuredPsiPrime (structuredAssignmentPolynomial basis hh4) psi1)
      funext q
      fin_cases q <;> rfl
  intro i u
  have hbase (b : Fin 2) :
      MvPolynomial.eval
          (fun q => structuredBinaryBlockNode basis hhf (u q))
          (structuredPropagationSlice fs P i 0 b) = 0 := by
    let family : Fin l → Fin (m + 1) → MvPolynomial (Fin m) F :=
      fun i j => structuredPropagationSlice fs P i j b
    apply correctedPolynomialBase_zero_on_structuredCarrier basis hhf family
    · intro k x
      change MvPolynomial.eval x
        (structuredPropagationSlice fs P k (Fin.last m) b) = 0
      rw [hterminal k b]
      simp
    · intro k j x
      change MvPolynomial.eval x (structuredPropagationSlice fs P k j.succ b) =
        zeroPropagationNext (structuredHNodes basis hhf) j
          (fun y => MvPolynomial.eval y
            (structuredPropagationSlice fs P k j.castSucc b)) x
      rw [hpropagation k j b, eval_zeroPropagationPolynomialNext]
  have hcomponent (b : Fin 2) :
      ![(structuredASConstraintValue basis hh4 hhf hm hhh hl
          psi1 gatePolynomial (structuredAssignmentSlice fs P) i
          (fun q => structuredBinaryBlockNode basis hhf (u q))).1,
        (structuredASConstraintValue basis hh4 hhf hm hhh hl
          psi1 gatePolynomial (structuredAssignmentSlice fs P) i
          (fun q => structuredBinaryBlockNode basis hhf (u q))).2] b = 0 := by
    rw [← eval_structuredASEdgePolynomial basis hh4 hhf hm hhh hl
      psi1 gatePolynomial (structuredAssignmentSlice fs P) i b]
    rw [← hedge i b]
    exact hbase b
  apply Prod.ext
  · simpa using hcomponent 0
  · simpa using hcomponent 1

/-- Exact vanishing of the structured AS constraints on the binary block grid already
decodes to a satisfying source-circuit assignment; no degree hypothesis on the repaired
polynomials is needed for this readback.  Degree is needed to obtain the identities by
Schwartz--Zippel, but not after those identities have been established. -/
theorem canonicalStructuredASConstraintZero_implies_satisfiable
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f m h nNodes nVars : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (A : Fin (5 * RouteDimension C) → MvPolynomial (Fin m) F)
    (hzero : ∀ (i : Fin (5 * RouteDimension C))
        (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue basis hh4 hhf hm hhh
          (show 0 < 5 * RouteDimension C by omega)
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked C hmh hN))
          A i (fun q => structuredBinaryBlockNode basis hhf (u q)) = (0, 0)) :
    C.Satisfiable := by
  let hl : 0 < 5 * RouteDimension C := by omega
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  have hgate : Set.InjOn gateNodes (Set.univ : Set ConstantGateType) :=
    canonicalConstantGateNodesOf_injective hGateCard
  let gateTable : Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → ConstantGateType :=
    canonicalConstantGateTableBlocked C hmh hN
  have hzero' : ∀ (i : Fin (5 * RouteDimension C))
      (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue basis hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hhf gateNodes gateTable)
          A i (fun q => structuredBinaryBlockNode basis hhf (u q)) = (0, 0) := by
    simpa [hl, gateNodes, gateTable] using hzero
  obtain ⟨assignmentTable, _htable, hlegal⟩ :=
    structuredASWitness_implies_exists_structuredCktSatLegal_with_eval
      basis hh4 hhf hm hhh hl gateNodes hgate
      (constantGateRule (F := F)) gateTable A hzero'
  have hlegalFull : structuredCktSatLegal hm hhh hl
      (paddedFourGateRule (F := F))
      (canonicalFullGateTableBlocked C hmh hN) assignmentTable := by
    apply structuredCktSatLegal_paddedFourGateRule_of_constantGateRule
      C hm hhh hl (canonicalFullGateTableBlocked C hmh hN) assignmentTable
    simpa [gateTable, paddedGateToConstantType_canonicalFullGateTableBlocked] using hlegal
  have hlegalZ : structuredCktSatLegal hm hhh hl
      (paddedFourGateRule (F := ZMod 2))
      (canonicalFullGateTableBlocked C hmh hN) assignmentTable :=
    structuredCktSatLegal_paddedFourGateRule_zmodTwo
      (F := F) C hm hhh hl _ _ hlegalFull
  obtain ⟨sigma, hsigma, _⟩ :=
    canonicalFullGateTableBlocked_reverse_witness
      C hm hhh hmh hNF hN assignmentTable hlegalZ
  exact ⟨sigma, hsigma⟩

/-- High agreement with the canonical structured local constraint forces the source circuit to
be satisfiable.  This is the algebraic soundness implication needed by the outer surface test:
Schwartz--Zippel repairs the bundled polynomial's local equations, and the exact structured
readback decodes their common zero set to a Boolean circuit witness. -/
theorem canonicalStructuredConstraint_highAgreement_implies_satisfiable
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f m h nNodes nVars : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (fs : StructuredConstraintNode (5 * RouteDimension C) m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (d : ℕ)
    (hP : P.totalDegree ≤ d)
    (hsat : (((structuredConstraintDegreeThreshold (h := h) basis hh4
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (m * (Fintype.card (Fin h → ZMod 2) - 1)) d : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) <
      Probability.eventProb (structuredConstraintSatisfiedBy basis hh4 hhf hm hhh
        (show 0 < 5 * RouteDimension C by omega)
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf
          (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked C hmh hN)) fs P)) :
    C.Satisfiable := by
  let hl : 0 < 5 * RouteDimension C := by omega
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  let gateTable : Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → ConstantGateType :=
    canonicalConstantGateTableBlocked C hmh hN
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate gateNodes
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := F))
  let gatePolynomial : Fin (5 * RouteDimension C) → MvPolynomial (Fin m) F :=
    structuredGateInterpolants basis hhf gateNodes gateTable
  have hgate : ∀ i, (gatePolynomial i).totalDegree ≤
      m * (Fintype.card (Fin h → ZMod 2) - 1) := by
    intro i
    exact totalDegree_structuredInterpolation basis hhf _
  apply canonicalStructuredASConstraintZero_implies_satisfiable
    basis hh4 hhf hm hhh C hmh hNF hN hGateCard (structuredAssignmentSlice fs P)
  apply structuredConstraint_highAgreement_implies_zero basis hh4 hhf hm hhh hl
    psi1 gatePolynomial (m * (Fintype.card (Fin h → ZMod 2) - 1)) d hgate fs P hP
  simpa [hl, gateNodes, gateTable, psi1, gatePolynomial] using hsat

/-- On a NO circuit, every degree-`d` bundled polynomial satisfies at most the exact
Schwartz--Zippel threshold fraction of the canonical structured constraints. -/
theorem canonicalStructuredConstraint_eventProb_le_of_not_satisfiable
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f m h nNodes nVars : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hno : ¬C.Satisfiable)
    (fs : StructuredConstraintNode (5 * RouteDimension C) m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    Probability.eventProb (structuredConstraintSatisfiedBy basis hh4 hhf hm hhh
        (show 0 < 5 * RouteDimension C by omega)
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf
          (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked C hmh hN)) fs P) ≤
      ((structuredConstraintDegreeThreshold (h := h) basis hh4
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (m * (Fintype.card (Fin h → ZMod 2) - 1)) d : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
  by_contra hbound
  apply hno
  apply canonicalStructuredConstraint_highAgreement_implies_satisfiable
    basis hh4 hhf hm hhh C hmh hNF hN hGateCard fs P d hP
  exact lt_of_not_ge hbound

end

end
end PCP.BSVW03
