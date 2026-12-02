import PCP.BGHSV04.Verifier.LinePolynomial
import PCP.BGHSV04.Verifier.CommonView
import PCP.BGHSV04.Verifier.BinaryPredicate
import PCP.BGHSV04.Structured.CktSAT
import PCP.BGHSV04.Structured.IdentityCompleteness
import PCP.BGHSV04.Structured.ConstraintPolynomial
import PCP.MRAlmostLinear.PowerSubstitution

/-!
# Completeness of the algebraic tests for a legal Structured-CktSAT table

From a legal Structured-CktSAT table this file builds the canonical oracles of the §7.1 verifier:
the assignment interpolants `A_i`, the two coordinates `P_{i,0}`, `P_{i,1}` of the local
constraint (`structuredCanonicalConstraint₀`, `structuredCanonicalConstraint₁`), and their
zero-propagation stages (`structuredConstraintFamily`). It proves that these oracles pass each of
the algebraic tests: the low-degree test on sampled lines, the zero-propagation test, the identity
test and the edge-consistency test. The combined statements are
`structuredCanonical_algebraicTestFieldAccepts_of_legal` (field-valued view) and
`structuredCanonical_algebraicTestBinaryAccepts_of_legal` (binary encoding of the view).
Agreement of the assignment with the input oracle on the input locations `I` is a separate
statement and is not proved here.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The stage-indexed constraint oracle of the paper: component `b` of layer `i` starts at
`p_b(i, ·)` and stage `j` is its `j`-th zero-propagation stage over `nodes`. -/
def structuredConstraintFamily
    {F : Type*} [Field F] {l m h : ℕ}
    (nodes : Fin h → F)
    (p₀ p₁ : (Fin l × (Fin m → F)) → F)
    (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) (x : Fin m → F) : F :=
  zeroPropagationFamily nodes (fun z =>
    if b = 0 then p₀ (i, z) else p₁ (i, z)) (j : ℕ) x

theorem structuredConstraintFamily_eq_eval_zeroPropagationPolynomialFamily
    {F : Type*} [Field F] {l m h : ℕ}
    (nodes : Fin h → F)
    (p₀ p₁ : Fin l → MvPolynomial (Fin m) F)
    (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) (x : Fin m → F) :
    structuredConstraintFamily nodes
        (fun z => MvPolynomial.eval z.2 (p₀ z.1))
        (fun z => MvPolynomial.eval z.2 (p₁ z.1)) i j b x =
      MvPolynomial.eval x
        (zeroPropagationPolynomialFamily nodes
          (if b = 0 then p₀ i else p₁ i) (j : ℕ)) := by
  unfold structuredConstraintFamily
  rw [eval_zeroPropagationPolynomialFamily]
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb]

/-- The polynomial map `F^m → F^m` adding the basis vector `i % h` to coordinate `(i / h) % m`;
it evaluates to `structuredNeighborOneAt` (`eval_structuredNeighborOneAtPolynomial`). -/
def structuredNeighborOneAtPolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (i : ℕ) :
    Fin m → MvPolynomial (Fin m) F := fun q =>
  let t : Fin m := ⟨(i / h) % m, Nat.mod_lt _ hm⟩
  let u : Fin h := ⟨i % h, Nat.mod_lt _ hhh⟩
  if q = t then
    MvPolynomial.X q +
      MvPolynomial.C (basis ⟨u.1, Nat.lt_of_lt_of_le u.2 hhf⟩)
  else MvPolynomial.X q

theorem eval_structuredNeighborOneAtPolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (i : ℕ)
    (x : Fin m → F) :
    (fun q => MvPolynomial.eval x
      (structuredNeighborOneAtPolynomial basis hhf hm hhh i q)) =
      structuredNeighborOneAt basis hhf hm hhh i x := by
  funext q
  by_cases hq : q = ⟨(i / h) % m, Nat.mod_lt _ hm⟩
  · subst q
    simp [structuredNeighborOneAtPolynomial, structuredNeighborOneAt,
      structuredNeighborOne, Function.update_self]
  · simp [structuredNeighborOneAtPolynomial, structuredNeighborOneAt,
    structuredNeighborOne, hq]

/-- The interpolated gate rule has total degree at most `(|Gate| - 1) + 3 (|B| - 1)`, the sum of
its degree bounds in the gate variable and the three assignment variables. -/
theorem totalDegree_gateRuleInterpolate_le
    {F Gate : Type*} [Field F] [Fintype Gate] [DecidableEq Gate]
    {B : Type*} [Fintype B] [DecidableEq B]
    (gateNodes : Gate → F) (assignmentNodes : B → F)
    (rule : Gate → B → B → B → F) :
    (gateRuleInterpolate gateNodes assignmentNodes rule).totalDegree ≤
      (Fintype.card Gate - 1) + 3 * (Fintype.card B - 1) := by
  calc
    (gateRuleInterpolate gateNodes assignmentNodes rule).totalDegree ≤
        ∑ q : Fin 4, (gateRuleInterpolate gateNodes assignmentNodes rule).degreeOf q :=
      totalDegree_le_sum_degreeOf _
    _ ≤ ∑ q : Fin 4,
        (if q = 0 then Fintype.card Gate - 1 else Fintype.card B - 1) := by
      apply Finset.sum_le_sum
      intro q hq
      exact degreeOf_gateRuleInterpolate gateNodes assignmentNodes rule q
    _ = (Fintype.card Gate - 1) + 3 * (Fintype.card B - 1) := by
      simp [Fin.sum_univ_succ]

/-- Both coordinates of the local constraint built from the interpolants of the tables are given by
polynomials on `F^(n+1)`, the first of total degree at most `2⁴ · (n + 1) · 2^h` and the second of
total degree at most `((|Gate| - 1) + 3 · (2⁴ - 1)) · (n + 1) · 2^h`. -/
theorem canonicalStructuredASConstraintValue_stageZero_polynomials
    {F Gate : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l n : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (i : Fin l) :
    ∃ p₀ p₁ : MvPolynomial (Fin (n + 1)) F,
      (∀ x, MvPolynomial.eval x p₀ =
        (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants basis hhf gateNodes gateTable)
          (structuredAssignmentInterpolants basis hh4 hhf assignmentTable) i x).1) ∧
      (∀ x, MvPolynomial.eval x p₁ =
        (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants basis hhf gateNodes gateTable)
          (structuredAssignmentInterpolants basis hh4 hhf assignmentTable) i x).2) ∧
      p₀.totalDegree ≤ Fintype.card (Fin 4 → ZMod 2) *
        ((n + 1) * Fintype.card (Fin h → ZMod 2)) ∧
      p₁.totalDegree ≤
        ((Fintype.card Gate - 1) +
          3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
        ((n + 1) * Fintype.card (Fin h → ZMod 2)) := by
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0
  let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredGateInterpolants basis hhf gateNodes gateTable
  let assignmentPolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredAssignmentInterpolants basis hh4 hhf assignmentTable
  let psi0 : Polynomial F := structuredAssignmentPolynomial basis hh4
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate gateNodes assignmentNodes rule
  let next : Fin l := wrappedDeBruijnLayerSuccessor hl i
  let neighborPolynomial : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
    structuredNeighborOneAtPolynomial basis hhf (Nat.succ_pos n) hhh i.1
  let phi : Fin 4 → MvPolynomial (Fin (n + 1)) F := ![
    gatePolynomial i,
    assignmentPolynomial i,
    assignmentPolynomial next,
    MvPolynomial.aeval neighborPolynomial (assignmentPolynomial next)]
  let pZero : MvPolynomial (Fin (n + 1)) F :=
    MvPolynomial.aeval (fun _ : Fin 1 => assignmentPolynomial i)
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0)
  let pOne : MvPolynomial (Fin (n + 1)) F := MvPolynomial.aeval phi psi1
  have hassignment (j : Fin l) :
      (assignmentPolynomial j).totalDegree ≤
        (n + 1) * Fintype.card (Fin h → ZMod 2) := by
    simpa [assignmentPolynomial, structuredAssignmentInterpolants] using
      (totalDegree_structuredInterpolation_le_card basis hhf (fun w =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1)
          (assignmentTable j (structuredBlockFlatten w)) 0))
  have hgate (j : Fin l) :
      (gatePolynomial j).totalDegree ≤
        (n + 1) * Fintype.card (Fin h → ZMod 2) := by
    simpa [gatePolynomial, structuredGateInterpolants] using
      (totalDegree_structuredInterpolation_le_card basis hhf (fun w =>
        gateNodes (gateTable j (structuredBlockFlatten w))))
  have hneighbor (q : Fin (n + 1)) :
      (neighborPolynomial q).totalDegree ≤ 1 := by
    by_cases hq : q = ⟨(i.1 / h) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    · subst q
      simp only [neighborPolynomial, structuredNeighborOneAtPolynomial, ↓reduceIte]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp [neighborPolynomial, structuredNeighborOneAtPolynomial, hq]
  have hneighborAssignment :
      (MvPolynomial.aeval neighborPolynomial (assignmentPolynomial next)).totalDegree ≤
        (n + 1) * Fintype.card (Fin h → ZMod 2) := by
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      neighborPolynomial hneighbor (assignmentPolynomial next)
    calc
      _ ≤ (assignmentPolynomial next).totalDegree * 1 := hcomp
      _ ≤ ((n + 1) * Fintype.card (Fin h → ZMod 2)) * 1 :=
        Nat.mul_le_mul_right 1 (hassignment next)
      _ = (n + 1) * Fintype.card (Fin h → ZMod 2) := by simp
  have hpsi0 :
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0).totalDegree ≤
        Fintype.card (Fin 4 → ZMod 2) := by
    calc
      _ ≤ psi0.natDegree :=
        totalDegree_polynomial_toMvPolynomial_le_natDegree (0 : Fin 1) psi0
      _ = Fintype.card (Fin 4 → ZMod 2) := by
        simpa [psi0] using (natDegree_structuredAssignmentPolynomial_eq_card basis hh4)
  have hpsi1 :
      psi1.totalDegree ≤
        (Fintype.card Gate - 1) +
          3 * (Fintype.card (Fin 4 → ZMod 2) - 1) := by
    simpa [psi1, assignmentNodes] using
      (totalDegree_gateRuleInterpolate_le gateNodes assignmentNodes rule)
  have hphi : ∀ q : Fin 4, (phi q).totalDegree ≤
      (n + 1) * Fintype.card (Fin h → ZMod 2) := by
    intro q
    fin_cases q
    · exact hgate i
    · exact hassignment i
    · exact hassignment next
    · exact hneighborAssignment
  have hpZero :
      pZero.totalDegree ≤ Fintype.card (Fin 4 → ZMod 2) *
        ((n + 1) * Fintype.card (Fin h → ZMod 2)) := by
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (fun _ : Fin 1 => assignmentPolynomial i)
      (fun _ => hassignment i)
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0)
    calc
      _ ≤ (Polynomial.toMvPolynomial (0 : Fin 1) psi0).totalDegree *
          ((n + 1) * Fintype.card (Fin h → ZMod 2)) := by
        simpa [pZero] using hcomp
      _ ≤ Fintype.card (Fin 4 → ZMod 2) *
          ((n + 1) * Fintype.card (Fin h → ZMod 2)) :=
        Nat.mul_le_mul_right _ hpsi0
  have hpOne :
      pOne.totalDegree ≤
        ((Fintype.card Gate - 1) +
          3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
        ((n + 1) * Fintype.card (Fin h → ZMod 2)) := by
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (phi) hphi psi1
    calc
      _ ≤ psi1.totalDegree * ((n + 1) * Fintype.card (Fin h → ZMod 2)) := by
        simpa [pOne] using hcomp
      _ ≤ ((Fintype.card Gate - 1) +
          3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
          ((n + 1) * Fintype.card (Fin h → ZMod 2)) :=
        Nat.mul_le_mul_right _ hpsi1
  refine ⟨pZero, pOne, ?_, ?_, hpZero, hpOne⟩
  · intro x
    rw [show pZero = MvPolynomial.aeval (fun _ : Fin 1 => assignmentPolynomial i)
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0) by rfl]
    rw [eval_aeval_eq_aeval_eval, MvPolynomial.aeval_toMvPolynomial]
    simp [structuredASConstraintValue, structuredPsiPrime, assignmentPolynomial, psi0]
  · intro x
    rw [show pOne = MvPolynomial.aeval phi psi1 by rfl]
    rw [eval_aeval_eq_aeval_eval]
    have hneighborEval :
        MvPolynomial.eval x
            (MvPolynomial.aeval neighborPolynomial (assignmentPolynomial next)) =
          MvPolynomial.aeval (structuredNeighborOneAt basis hhf
            (Nat.succ_pos n) hhh i.1 x) (assignmentPolynomial next) := by
      rw [eval_aeval_eq_aeval_eval, eval_structuredNeighborOneAtPolynomial]
    have hphiEval :
        (fun q => MvPolynomial.eval x (phi q)) =
          ![MvPolynomial.eval x (gatePolynomial i),
            MvPolynomial.eval x (assignmentPolynomial i),
            MvPolynomial.eval x (assignmentPolynomial next),
            MvPolynomial.aeval (structuredNeighborOneAt basis hhf
              (Nat.succ_pos n) hhh i.1 x) (assignmentPolynomial next)] := by
      funext q
      fin_cases q
      · rfl
      · rfl
      · rfl
      · exact hneighborEval
    rw [hphiEval]
    apply congrArg (fun v : Fin 4 → F => MvPolynomial.aeval v psi1)
    funext q
    fin_cases q <;> simp [assignmentPolynomial, gatePolynomial, next]

/-- The oracle `P_{i,0}`: the first coordinate of the local constraint built from the interpolants
of the gate and assignment tables. -/
def structuredCanonicalConstraint₀
    {F Gate : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l n : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2)) :
    (Fin l × (Fin (n + 1) → F)) → F := fun z =>
  (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
    (gateRuleInterpolate gateNodes
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
    (structuredGateInterpolants basis hhf gateNodes gateTable)
    (structuredAssignmentInterpolants basis hh4 hhf assignmentTable) z.1 z.2).1

/-- The oracle `P_{i,1}`: the second coordinate of the local constraint built from the
interpolants of the gate and assignment tables. -/
def structuredCanonicalConstraint₁
    {F Gate : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l n : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2)) :
    (Fin l × (Fin (n + 1) → F)) → F := fun z =>
  (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
    (gateRuleInterpolate gateNodes
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
    (structuredGateInterpolants basis hhf gateNodes gateTable)
    (structuredAssignmentInterpolants basis hh4 hhf assignmentTable) z.1 z.2).2

/-- Zero-propagation stage `j` of a polynomial of total degree `d` has degree at most
`d + j (h - 1)`, so its restriction to a line passes the low-degree test whenever this is at most
the degree bound. -/
theorem zeroPropagationPolynomialFamily_lowDegreeLineAccepts
    {F Y : Type*} [Field F]
    {n h degreeBound : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (nodes : Fin h → F)
    (p₀ p₁ : MvPolynomial (Fin (n + 1)) F)
    (j : Fin (n + 2)) (b : Fin 2)
    (hdegree : (if b = 0 then p₀.totalDegree else p₁.totalDegree) +
        (j : ℕ) * (h - 1) ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound
      (fun t : F => MvPolynomial.eval
        (canonicalLinePoint direction pivot line t)
        (zeroPropagationPolynomialFamily nodes
          (if b = 0 then p₀ else p₁) (j : ℕ))) := by
  have hpoly :
      (zeroPropagationPolynomialFamily nodes (if b = 0 then p₀ else p₁) (j : ℕ)).totalDegree ≤
        degreeBound := by
    by_cases hb : b = 0
    · simp [hb] at hdegree ⊢
      exact (totalDegree_zeroPropagationPolynomialFamily_le nodes p₀ (j : ℕ)).trans hdegree
    · simp [hb] at hdegree ⊢
      exact (totalDegree_zeroPropagationPolynomialFamily_le nodes p₁ (j : ℕ)).trans hdegree
  simpa only [MvPolynomial.aeval_eq_eval] using
    (lowDegreeLineAccepts_canonicalLineRestriction direction pivot line
      (zeroPropagationPolynomialFamily nodes (if b = 0 then p₀ else p₁) (j : ℕ)) hpoly)

/-- Every stage of the canonical constraint oracle restricts to a low-degree polynomial on every
line, under the stated degree bound. -/
theorem structuredCanonicalConstraint_lowDegreeLineAccepts
    {F Y Gate : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h H l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (i : Fin l) (j : Fin (n + 2)) (b : Fin 2)
    (hdegree :
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (H - 1) ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound
      (fun t : F => structuredConstraintFamily nodes
        (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable) i j b
        (canonicalLinePoint direction pivot line t)) := by
  obtain ⟨p₀, p₁, hp₀eval, hp₁eval, hp₀degree, hp₁degree⟩ :=
    canonicalStructuredASConstraintValue_stageZero_polynomials basis hh4 hhf hhh hl
      gateNodes rule gateTable assignmentTable i
  have hdegree' :
      (if b = 0 then p₀.totalDegree else p₁.totalDegree) +
          (j : ℕ) * (H - 1) ≤ degreeBound := by
    by_cases hb : b = 0
    · rw [ite_eq_left hb] at hdegree ⊢
      exact (Nat.add_le_add_right hp₀degree _).trans hdegree
    · rw [ite_eq_right hb] at hdegree ⊢
      exact (Nat.add_le_add_right hp₁degree _).trans hdegree
  have hline := zeroPropagationPolynomialFamily_lowDegreeLineAccepts
    direction pivot line nodes p₀ p₁ j b hdegree'
  let pZeroMap : Fin l → MvPolynomial (Fin (n + 1)) F :=
    fun k => if k = i then p₀ else 0
  let pOneMap : Fin l → MvPolynomial (Fin (n + 1)) F :=
    fun k => if k = i then p₁ else 0
  have hbase₀ :
      (fun x : Fin (n + 1) → F => MvPolynomial.eval x (pZeroMap i)) =
        (fun x => structuredCanonicalConstraint₀ basis hh4 hhf hhh hl
          gateNodes rule gateTable assignmentTable (i, x)) := by
    funext x
    simpa [pZeroMap, structuredCanonicalConstraint₀] using hp₀eval x
  have hbase₁ :
      (fun x : Fin (n + 1) → F => MvPolynomial.eval x (pOneMap i)) =
        (fun x => structuredCanonicalConstraint₁ basis hh4 hhf hhh hl
          gateNodes rule gateTable assignmentTable (i, x)) := by
    funext x
    simpa [pOneMap, structuredCanonicalConstraint₁] using hp₁eval x
  have hfamily (x : Fin (n + 1) → F) :
      structuredConstraintFamily nodes
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) i j b x =
        MvPolynomial.eval x
          (zeroPropagationPolynomialFamily nodes (if b = 0 then p₀ else p₁) (j : ℕ)) := by
    have h := structuredConstraintFamily_eq_eval_zeroPropagationPolynomialFamily nodes
      pZeroMap pOneMap i j b x
    have h' :
        zeroPropagationFamily nodes
            (fun z => if b = 0 then MvPolynomial.eval z p₀ else MvPolynomial.eval z p₁)
            (j : ℕ) x =
          MvPolynomial.eval x
            (zeroPropagationPolynomialFamily nodes (if b = 0 then p₀ else p₁) (j : ℕ)) := by
      simpa [structuredConstraintFamily, pZeroMap, pOneMap] using h
    unfold structuredConstraintFamily
    by_cases hb : b = 0
    · simp only [ite_eq_left hb]
      rw [← hbase₀]
      simpa [hb, pZeroMap] using h'
    · simp only [ite_eq_right hb]
      rw [← hbase₁]
      simpa [hb, pOneMap] using h'
  have hvalues :
      (fun t : F => structuredConstraintFamily nodes
        (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable) i j b
        (canonicalLinePoint direction pivot line t)) =
        (fun t : F => MvPolynomial.eval (canonicalLinePoint direction pivot line t)
          (zeroPropagationPolynomialFamily nodes (if b = 0 then p₀ else p₁) (j : ℕ))) := by
    funext t
    exact hfamily _
  rw [hvalues]
  exact hline

/-- The canonical constraint oracle passes the low-degree tests on the constraint lines of the
algebraic test view. -/
theorem structuredCanonicalConstraint_algebraicLowDegreeAccepts
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h H l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (degreeBound : ℕ)
    (hdegree : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (H - 1) ≤ degreeBound) :
    ∀ i : Fin l, ∀ j : Fin (n + 2), ∀ b : Fin 2,
      lowDegreeLineAccepts degreeBound
        (fun t : F => algebraicTestFieldView
          (fun k x => MvPolynomial.aeval x
            (structuredAssignmentInterpolants basis hh4 hhf assignmentTable k))
          (fun k j' b' x => structuredConstraintFamily nodes
            (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable)
            (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable) k j' b' x)
          direction pivot nodes nextLayer gamma₀ gamma₁ r
          (Sum.inl (Sum.inr (i, j, b, t)))) := by
  intro i j b
  have h := structuredCanonicalConstraint_lowDegreeLineAccepts basis hh4 hhf hhh hl
    gateNodes rule gateTable assignmentTable nodes direction pivot r.lowLine i j b
      (hdegree i j b)
  simpa [algebraicTestFieldView, lowDegreeFieldView] using h

/-- The canonical constraint oracle passes the zero-propagation test on every sampled line. -/
theorem structuredCanonicalConstraint_zeroPropagationAccepts
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h H l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (nodes : Fin H → F)
    (r : zeroPropagationRandom F l (n + 1))
    (degreeBound : ℕ)
    (hdegree : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (H - 1) ≤ degreeBound) :
    zeroPropagationQueryAccepts degreeBound nodes
      (fun t : F => structuredConstraintFamily nodes
        (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable) (r.2.1) r.1.castSucc r.2.2.1
        (axisLinePoint r.1 r.2.2.2 t))
      (fun t : F => structuredConstraintFamily nodes
        (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable) (r.2.1) r.1.succ r.2.2.1
        (axisLinePoint r.1 r.2.2.2 t))
      (fun k : Fin H => structuredConstraintFamily nodes
        (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable) (r.2.1) r.1.castSucc r.2.2.1
        (axisLinePoint r.1 r.2.2.2 (nodes k))) := by
  rcases r with ⟨j, i, b, base⟩
  let pivot : Unit → Fin (n + 1) := fun _ => j
  let direction : Unit → (Fin (n + 1) → F) := fun _ q => if q = j then 1 else 0
  let line : canonicalLineCarrier (F := F) pivot := ⟨(), base⟩
  have hpoint (t : F) :
      canonicalLinePoint direction pivot line t = axisLinePoint j base t := by
    funext q
    by_cases hq : q = j
    · subst q
      simp [canonicalLinePoint, axisLinePoint, direction, pivot, line, base.property]
    · simp [canonicalLinePoint, axisLinePoint, direction, pivot, line, hq]
  have hline (stage : Fin (n + 2))
      (hstage :
        (if b = 0 then
            Fintype.card (Fin 4 → ZMod 2) *
              ((n + 1) * Fintype.card (Fin h → ZMod 2))
          else
            ((Fintype.card Gate - 1) +
              3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
          (stage : ℕ) * (H - 1) ≤ degreeBound) :
      lowDegreeLineAccepts degreeBound
        (fun t : F => structuredConstraintFamily nodes
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) i stage b (axisLinePoint j base t)) := by
    have h := structuredCanonicalConstraint_lowDegreeLineAccepts basis hh4 hhf hhh hl
      gateNodes rule gateTable assignmentTable nodes direction pivot line i stage b hstage
    simpa only [hpoint] using h
  unfold zeroPropagationQueryAccepts
  constructor
  · exact hline j.castSucc (hdegree i j.castSucc b)
  constructor
  · exact hline j.succ (hdegree i j.succ b)
  constructor
  · intro t
    have heq := zeroPropagationFamily_succ_equation nodes
      (fun z => if b = 0 then
        structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable (i, z)
      else structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
        gateTable assignmentTable (i, z)) j
    simpa [structuredConstraintFamily, axisLinePoint, Function.update] using
      heq (axisLinePoint j base t)
  · intro k
    rfl

/-- The canonical constraint oracle passes the zero-propagation test of the algebraic test view. -/
theorem structuredCanonicalConstraint_algebraicZeroPropagationAccepts
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h H l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (degreeBound : ℕ)
    (hdegree : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (H - 1) ≤ degreeBound) :
    zeroPropagationQueryAccepts degreeBound nodes
      (fun t : F => algebraicTestFieldView assignment
        (fun k j b x => structuredConstraintFamily nodes
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) k j b x)
        direction pivot nodes nextLayer gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((1 : Fin 2), t))))))
      (fun t : F => algebraicTestFieldView assignment
        (fun k j b x => structuredConstraintFamily nodes
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) k j b x)
        direction pivot nodes nextLayer gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((0 : Fin 2), t))))))
      (fun k : Fin H => algebraicTestFieldView assignment
        (fun k' j b x => structuredConstraintFamily nodes
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) k' j b x)
        direction pivot nodes nextLayer gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))) := by
  have h := structuredCanonicalConstraint_zeroPropagationAccepts (Y := Y)
    basis hh4 hhf hhh hl
    gateNodes rule gateTable assignmentTable nodes r.zeroLine degreeBound hdegree
  simpa [algebraicTestFieldView, zeroPropagationFieldViewOfRandom,
    zeroPropagationFieldView, bundledFieldOracle, constraintSlot] using h

/-- The first edge-consistency rule: `ψ₀` (the assignment-validity polynomial) at the assignment
value `a`. -/
def structuredEdgeRule₀
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f l m : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f) :
    (Fin l × (Fin m → F)) → F → F → F → F :=
  fun _ a _ _ => (structuredAssignmentPolynomial basis hh4).eval a

/-- The second edge-consistency rule: `psi1` at the gate value `C_i(x)`, the assignment value and
the two successor assignment values. -/
def structuredEdgeRule₁
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {l m : ℕ} (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F) :
    (Fin l × (Fin m → F)) → F → F → F → F :=
  fun z a b₀ b₁ =>
    MvPolynomial.aeval
      ![MvPolynomial.aeval z.2 (gatePolynomial z.1), a, b₀, b₁] psi1

/-- The assignment interpolants have total degree at most `(n + 1) · 2^h`, so their restrictions to
lines pass the low-degree test under that bound. -/
theorem structuredAssignmentInterpolants_lowDegreeLineAccepts
    {F Y : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h l n degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (j : Fin l)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound
      (fun t : F =>
        MvPolynomial.aeval (canonicalLinePoint direction pivot line t)
          (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j)) := by
  apply lowDegreeLineAccepts_canonicalLineRestriction
  exact (totalDegree_structuredInterpolation_le_card basis hhf (fun w =>
      structuredBinaryBlockEmbedding basis hh4 (m := 1)
      (assignmentTable j (structuredBlockFlatten w)) 0)).trans hdegree

/-- If the last zero-propagation stage of each component `p_b(i, ·)` vanishes identically, then
both identity queries of the algebraic test view return `0`. -/
theorem structuredConstraintFamily_identityView_zero
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (hidentity₀ :
      ∀ i : Fin l,
        zeroPropagationStage (structuredHNodes basis hhf) (n + 1)
          (zeroPropagationFamily (structuredHNodes basis hhf)
            (fun z => p₀ (i, z)) (n + 1)))
    (hidentity₁ :
      ∀ i : Fin l,
        zeroPropagationStage (structuredHNodes basis hhf) (n + 1)
          (zeroPropagationFamily (structuredHNodes basis hhf)
            (fun z => p₁ (i, z)) (n + 1)))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n (Fintype.card (Fin h → ZMod 2)) pivot) :
    ∀ i : Fin l, ∀ t : F,
      algebraicTestFieldView assignment
          (structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁)
          direction pivot (structuredHNodes basis hhf) nextLayer gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inr (i, 0, t)))) = 0 ∧
      algebraicTestFieldView assignment
          (structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁)
          direction pivot (structuredHNodes basis hhf) nextLayer gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inr (i, 1, t)))) = 0 := by
  intro i t
  have hzero₀ : ∀ x : Fin (n + 1) → F,
      zeroPropagationFamily (structuredHNodes basis hhf)
        (fun z => p₀ (i, z)) (n + 1) x = 0 := by
    intro x
    apply hidentity₀ i x
    intro k hk
    omega
  have hzero₁ : ∀ x : Fin (n + 1) → F,
      zeroPropagationFamily (structuredHNodes basis hhf)
        (fun z => p₁ (i, z)) (n + 1) x = 0 := by
    intro x
    apply hidentity₁ i x
    intro k hk
    omega
  constructor
  · simpa [algebraicTestFieldView, identityQueryFieldValue, structuredConstraintFamily] using
      hzero₀ (lastCoordinateFiberPoint r.identityFiber t)
  · simpa [algebraicTestFieldView, identityQueryFieldValue, structuredConstraintFamily] using
      hzero₁ (lastCoordinateFiberPoint r.identityFiber t)

/-- If `(p₀, p₁)` is the local constraint value of the given polynomials, then every
edge-consistency query of the algebraic test view accepts. -/
theorem structuredConstraintFamily_edgeView_accepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (assignmentPolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (hdef : ∀ z, (p₀ z, p₁ z) =
      structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
        psi1 gatePolynomial assignmentPolynomial z.1 z.2)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n (Fintype.card (Fin h → ZMod 2)) pivot) :
    ∀ i : Fin l, ∀ t : F,
      edgeConsistencyAccepts
        (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial)
        (fun k : Fin 5 =>
          algebraicTestFieldView
            (fun j x => MvPolynomial.aeval x (assignmentPolynomial j))
            (structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁)
            direction pivot (structuredHNodes basis hhf)
            (fun j => wrappedDeBruijnLayerSuccessor hl j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
            r
            (Sum.inr (Sum.inl (i, k, t))))
        (i, lastCoordinateFiberPoint r.edgeFiber t) := by
  intro i t
  let x : Fin (n + 1) → F := lastCoordinateFiberPoint r.edgeFiber t
  have hp₀ :
      p₀ (i, x) =
        (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
          psi1 gatePolynomial assignmentPolynomial i x).1 :=
    congrArg Prod.fst (hdef (i, x))
  have hp₁ :
      p₁ (i, x) =
        (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
          psi1 gatePolynomial assignmentPolynomial i x).2 :=
    congrArg Prod.snd (hdef (i, x))
  unfold edgeConsistencyAccepts edgeConsistencyCode
  constructor
  · simp [algebraicTestFieldView, edgeConsistencyFieldView, structuredConstraintFamily,
      structuredEdgeRule₀, zeroPropagationFamily, hp₀, hp₁,
      structuredASConstraintValue, structuredPsiPrime, x]
  · simp [algebraicTestFieldView, edgeConsistencyFieldView, structuredConstraintFamily,
      structuredEdgeRule₁, zeroPropagationFamily, hp₀, hp₁,
      structuredASConstraintValue, structuredPsiPrime, x]
    apply congrArg (fun v : Fin 4 → F => MvPolynomial.aeval v psi1)
    funext q
    fin_cases q <;> simp

/-- The assignment interpolants pass the low-degree tests on the assignment lines of the algebraic
test view. -/
theorem structuredAssignmentInterpolants_algebraicLowDegreeAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h H l n degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (constraint : Fin l → (Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound) :
    ∀ i : Fin l,
      lowDegreeLineAccepts degreeBound
        (fun t : F => algebraicTestFieldView
          (fun j x => MvPolynomial.aeval x
            (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
          constraint direction pivot nodes nextLayer gamma₀ gamma₁ r
          (Sum.inl (Sum.inl (i, t)))) := by
  intro i
  simpa [algebraicTestFieldView, lowDegreeFieldView] using
    (structuredAssignmentInterpolants_lowDegreeLineAccepts basis hh4 hhf direction pivot
      r.lowLine assignmentTable i hdegree)

/-- **Completeness of the algebraic tests.** For a legal Structured-CktSAT table, the canonical
oracles (assignment interpolants and the stages of `P_{i,0}`, `P_{i,1}`) pass the field-valued
algebraic test predicate on every random choice, under the stated degree bounds. -/
theorem structuredCanonical_algebraicTestFieldAccepts_of_legal
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n assignmentDegree constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (Nat.succ_pos n) hhh hl rule gateTable assignmentTable)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n
      (Fintype.card (Fin h → ZMod 2)) pivot)
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
      (structuredHNodes basis hhf)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable))
      r
      (fun q => algebraicTestFieldView
        (fun j x => MvPolynomial.aeval x
          (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
        (fun j' k b x => structuredConstraintFamily (structuredHNodes basis hhf)
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) j' k b x)
        direction pivot (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
        r q) := by
  let psi₁ : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate gateNodes
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule
  let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredGateInterpolants basis hhf gateNodes gateTable
  let assignmentPolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredAssignmentInterpolants basis hh4 hhf assignmentTable
  let p₀ : (Fin l × (Fin (n + 1) → F)) → F :=
    structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
      gateTable assignmentTable
  let p₁ : (Fin l × (Fin (n + 1) → F)) → F :=
    structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
      gateTable assignmentTable
  have hdef : ∀ z, (p₀ z, p₁ z) =
      structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
        psi₁ gatePolynomial assignmentPolynomial z.1 z.2 := by
    intro z
    rfl
  have hzero : ∀ (i : Fin l) (u : Fin (n + 1) → Fin h → ZMod 2),
      p₀ (i, fun q => structuredBinaryBlockNode basis hhf (u q)) = 0 ∧
      p₁ (i, fun q => structuredBinaryBlockNode basis hhf (u q)) = 0 := by
    intro i u
    have hz := eval_structuredASConstraintValue_eq_zero_of_legal basis hh4 hhf
      (Nat.succ_pos n) hhh hl gateNodes hgate rule gateTable assignmentTable hlegal i u
    constructor
    · simpa only [p₀, structuredCanonicalConstraint₀] using congrArg Prod.fst hz
    · simpa only [p₁, structuredCanonicalConstraint₁] using congrArg Prod.snd hz
  have hidentity₀ :
      ∀ i : Fin l,
        zeroPropagationStage (structuredHNodes basis hhf) (n + 1)
          (zeroPropagationFamily (structuredHNodes basis hhf)
            (fun z => p₀ (i, z)) (n + 1)) := by
    exact structuredPZero_component_implies_identityFamily basis hhf p₀
      (fun i u => (hzero i u).1)
  have hidentity₁ :
      ∀ i : Fin l,
        zeroPropagationStage (structuredHNodes basis hhf) (n + 1)
          (zeroPropagationFamily (structuredHNodes basis hhf)
            (fun z => p₁ (i, z)) (n + 1)) := by
    exact structuredPZero_component_implies_identityFamily basis hhf p₁
      (fun i u => (hzero i u).2)
  unfold algebraicTestFieldAccepts
  constructor
  · simpa [p₀, p₁] using
      (structuredAssignmentInterpolants_algebraicLowDegreeAccepts basis hh4 hhf
        assignmentTable
        (fun k j b x => structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁
          k j b x)
        direction pivot (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
        r hassignment)
  constructor
  · simpa [p₀, p₁] using
      (structuredCanonicalConstraint_algebraicLowDegreeAccepts basis hh4 hhf hhh hl
        gateNodes rule gateTable assignmentTable direction pivot
        (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
        r constraintDegree hconstraint)
  constructor
  · simpa [psi₁, gatePolynomial, assignmentPolynomial, p₀, p₁] using
      (structuredConstraintFamily_edgeView_accepts basis hh4 hhf hhh hl
        psi₁ gatePolynomial assignmentPolynomial p₀ p₁ hdef direction pivot r)
  constructor
  · simpa [p₀, p₁] using
      (structuredCanonicalConstraint_algebraicZeroPropagationAccepts (Y := Y)
        basis hh4 hhf hhh hl gateNodes rule gateTable assignmentTable
        (fun j x => MvPolynomial.aeval x (assignmentPolynomial j))
        direction pivot (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
        r constraintDegree hconstraint)
  · simpa [p₀, p₁] using
      (structuredConstraintFamily_identityView_zero basis hhf
        (fun j x => MvPolynomial.aeval x (assignmentPolynomial j)) p₀ p₁
        hidentity₀ hidentity₁ direction pivot
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
        r)

/-- The binary form of `structuredCanonical_algebraicTestFieldAccepts_of_legal`: the canonical
oracles, with every field symbol encoded in `answerBits` bits, pass the binary algebraic test
predicate. -/
theorem structuredCanonical_algebraicTestBinaryAccepts_of_legal
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n assignmentDegree constraintDegree answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (Nat.succ_pos n) hhh hl rule gateTable assignmentTable)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n
      (Fintype.card (Fin h → ZMod 2)) pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree
      (structuredHNodes basis hhf)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable))
      r
      (fun q => fieldSymbolEncode hcard
        (algebraicTestFieldView
          (fun j x => MvPolynomial.aeval x
            (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
          (fun j' k b x => structuredConstraintFamily (structuredHNodes basis hhf)
            (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable)
            (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable) j' k b x)
          direction pivot (structuredHNodes basis hhf)
          (fun j => wrappedDeBruijnLayerSuccessor hl j)
          (fun _ x => x)
          (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 x)
          r q)) := by
  apply algebraicTestBinaryAccepts_of_fieldView pivot assignmentDegree constraintDegree
    (structuredHNodes basis hhf)
    (structuredEdgeRule₀ basis hh4)
    (structuredEdgeRule₁
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
      (structuredGateInterpolants basis hhf gateNodes gateTable)) r hcard
  exact structuredCanonical_algebraicTestFieldAccepts_of_legal basis hh4 hhf hhh hl
    gateNodes hgate rule gateTable assignmentTable hlegal direction pivot r hassignment hconstraint

end

end
end PCP.BGHSV04
