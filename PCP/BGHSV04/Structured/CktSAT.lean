import PCP.BGHSV04.Structured.ASConstraint

/-!
# §6.1: legality of a Structured-CktSAT instance

A Structured-CktSAT instance in the paper is a collection of layer-indexed gate and assignment
tables on the wrapped de Bruijn nodes. This file defines when an assignment table is legal
(`structuredCktSatLegal`), defines the interpolating polynomials of the tables, and proves that
legality is equivalent to the vanishing of the local AS-CktSAT constraint of Definition 6.9 on
`H^m` (`structuredCktSatLegal_iff_eval_structuredASConstraintValue_eq_zero`). The construction of
the tables from a circuit is not part of this file.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Legality of a Structured-CktSAT assignment table: at every layer `i` and node `v`, the gate
rule of the gate at `(i, v)` vanishes on the assignment at `(i, v)` and the assignments at the two
wrapped de Bruijn successors of `v` in layer `i + 1` (taken cyclically). -/
def structuredCktSatLegal
    {F Gate : Type*} [Field F] [Fintype Gate]
    {m h l : ℕ} (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2)) : Prop :=
  ∀ i v,
    rule (gateTable i v) (assignmentTable i v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor hl i) v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
        (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1 v)) = 0

/-- The gate polynomials: for each layer `j`, the interpolant over `H^m` of the embedded gate
table `w ↦ gateNodes (gateTable j w)`. -/
def structuredGateInterpolants
    {F Gate : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (gateNodes : Gate → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate) :
    Fin l → MvPolynomial (Fin m) F := fun j =>
  structuredInterpolation b hhf
    (fun w => gateNodes (gateTable j (structuredBlockFlatten w)))

/-- The assignment polynomials: for each layer `j`, the interpolant over `H^m` of the assignment
table, each assignment in `{0,1}⁴` embedded into `F`. -/
def structuredAssignmentInterpolants
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2)) :
    Fin l → MvPolynomial (Fin m) F := fun j =>
  structuredInterpolation b hhf (fun w =>
      structuredBinaryBlockEmbedding b hh4 (m := 1)
        (assignmentTable j (structuredBlockFlatten w)) 0)

/-- Coordinate `2` (in the basis `b`) of an assignment polynomial at a binary node is bit `2` of the
tabulated assignment. -/
theorem structuredAssignmentInterpolants_coordinate_two_eval
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (j : Fin l) (u : Fin m → Fin h → ZMod 2) :
    algebraMap (ZMod 2) F
        (b.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode b hhf (u q))
            (structuredAssignmentInterpolants b hh4 hhf assignmentTable j))
          ⟨2, by omega⟩) =
      algebraMap (ZMod 2) F (assignmentTable j (structuredBlockFlatten u) 2) := by
  simp only [structuredAssignmentInterpolants, eval_structuredInterpolation]
  have hrepr := repr_structuredBinaryBlockEmbedding_apply (m := 1) b hh4
    (assignmentTable j (structuredBlockFlatten u)) 0 (2 : Fin 4)
  have hrepr' := congrArg (algebraMap (ZMod 2) F) hrepr
  convert hrepr' using 1 <;> rfl

/-- A legal assignment table makes the local constraint built from the interpolants vanish at every
point of `H^m`. -/
theorem eval_structuredASConstraintValue_eq_zero_of_legal
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F) (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal hm hhh hl rule gateTable assignmentTable) :
    ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue b hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding b hh4 (m := 1) v 0)
            rule)
          (structuredGateInterpolants b hhf gateNodes gateTable)
          (structuredAssignmentInterpolants b hh4 hhf assignmentTable)
          i (fun q => structuredBinaryBlockNode b hhf (u q)) = (0, 0) := by
  intro i u
  have hlocal := eval_structuredASConstraintValue_on_binary_grid b hh4 hhf hm hhh hl
    gateNodes hgate rule gateTable assignmentTable i u
  change structuredASConstraintValue b hh4 hhf hm hhh hl
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding b hh4 (m := 1) v 0) rule)
      (fun j => structuredInterpolation b hhf
        (fun w => gateNodes (gateTable j (structuredBlockFlatten w))))
      (fun j => structuredInterpolation b hhf (fun w =>
        structuredBinaryBlockEmbedding b hh4 (m := 1)
          (assignmentTable j (structuredBlockFlatten w)) 0))
      i (fun q => structuredBinaryBlockNode b hhf (u q)) = (0, 0)
  rw [hlocal]
  have hzero :
      rule (gateTable i (structuredBlockFlatten u))
          (assignmentTable i (structuredBlockFlatten u))
          (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
            (structuredBlockFlatten u))
          (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
            (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1
              (structuredBlockFlatten u))) = 0 := by
    simpa [structuredCktSatLegal] using (hlegal i (structuredBlockFlatten u))
  rw [hzero]

/-- An assignment table is legal if and only if the local constraint built from the interpolants
vanishes at every point of `H^m`. Every binary block is the image of a point of `H^m`, so the
vanishing recovers legality pointwise. -/
theorem structuredCktSatLegal_iff_eval_structuredASConstraintValue_eq_zero
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F) (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2)) :
    structuredCktSatLegal hm hhh hl rule gateTable assignmentTable ↔
      ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
        structuredASConstraintValue b hh4 hhf hm hhh hl
            (gateRuleInterpolate gateNodes
              (fun v : Fin 4 → ZMod 2 =>
                structuredBinaryBlockEmbedding b hh4 (m := 1) v 0) rule)
            (structuredGateInterpolants b hhf gateNodes gateTable)
            (structuredAssignmentInterpolants b hh4 hhf assignmentTable)
            i (fun q => structuredBinaryBlockNode b hhf (u q)) = (0, 0) := by
  constructor
  · exact eval_structuredASConstraintValue_eq_zero_of_legal b hh4 hhf hm hhh hl
      gateNodes hgate rule gateTable assignmentTable
  · intro hzero i v
    let u : Fin m → Fin h → ZMod 2 := fun q k => v (finProdFinEquiv (q, k))
    have hflatten : structuredBlockFlatten u = v := by
      funext k
      change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
      exact congrArg v (finProdFinEquiv.apply_symm_apply k)
    have hgrid := eval_structuredASConstraintValue_on_binary_grid b hh4 hhf hm hhh hl
      gateNodes hgate rule gateTable assignmentTable i u
    have hpair :
        ((0 : F),
          rule (gateTable i (structuredBlockFlatten u))
            (assignmentTable i (structuredBlockFlatten u))
            (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
              (structuredBlockFlatten u))
            (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
              (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1
                (structuredBlockFlatten u)))) = (0, 0) := by
      exact hgrid.symm.trans (hzero i u)
    have hrule :
        rule (gateTable i (structuredBlockFlatten u))
            (assignmentTable i (structuredBlockFlatten u))
            (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
              (structuredBlockFlatten u))
            (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
              (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1
                (structuredBlockFlatten u))) = 0 := by
      exact congrArg Prod.snd hpair
    rw [← hflatten]
    exact hrule

end

end
end PCP.BGHSV04
