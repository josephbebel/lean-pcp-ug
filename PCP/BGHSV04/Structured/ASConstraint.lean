import PCP.BGHSV04.Routing.DeBruijn.Wrapped
import PCP.BGHSV04.Structured.PairedConstraint

/-!
# §6.2: the local AS-CktSAT constraint

This file defines the local constraint of Definition 6.9 at layer `i` and point `x ∈ F^m`
(`structuredASConstraintValue`) and evaluates it at the binary nodes of `H^m`
(`eval_structuredASConstraintValue_on_binary_grid`). When the gate and assignment polynomials
interpolate layer tables over `H^m`, the value at the node of a binary block `u` is `(0, r)`,
where `r` is the gate rule applied to the gate, the assignment at `(i, u)`, and the assignments at
the two wrapped de Bruijn successors of `u` in layer `i + 1`. The proof transports the de Bruijn
flip through the affine neighbor map `structuredNeighborOneAt` and evaluates `ψ'` on the finite
grid.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The local constraint of Definition 6.9 at layer `i` and point `x ∈ F^m`: the paired constraint
`ψ'` (with `ψ₀` the assignment-range polynomial `structuredAssignmentPolynomial` and `ψ₁ = psi1`)
applied to the four values `C_i(x)`, `A_i(x)`, `A_{i+1}(x)` and `A_{i+1}(Γ_i(x))`, where `C` are
the gate polynomials, `A` the assignment polynomials, `i + 1` is taken cyclically and `Γ_i` is the
affine neighbor map `structuredNeighborOneAt`. -/
def structuredASConstraintValue
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial assignmentPolynomial : Fin l → MvPolynomial (Fin m) F)
    (i : Fin l) (x : Fin m → F) : F × F :=
  structuredPsiPrime (structuredAssignmentPolynomial b hh4) psi1 (fun q =>
    if q = 0 then MvPolynomial.aeval x (gatePolynomial i)
    else if q = 1 then MvPolynomial.aeval x (assignmentPolynomial i)
    else if q = 2 then
      MvPolynomial.aeval x (assignmentPolynomial (wrappedDeBruijnLayerSuccessor hl i))
    else
      MvPolynomial.aeval
        (structuredNeighborOneAt b hhf hm hhh i.1 x)
        (assignmentPolynomial (wrappedDeBruijnLayerSuccessor hl i)))

/-- The `(m * h)`-bit word obtained by concatenating the `m` blocks of `h` bits of `u`. -/
def structuredBlockFlatten {m h : ℕ} (u : Fin m → Fin h → ZMod 2) :
    Fin (m * h) → ZMod 2 := fun k =>
  u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- At the node of a binary block `u`, the constraint built from interpolated gate and assignment
tables equals `(0, rule g a a₀ a₁)`, where `g` and `a` are the gate and assignment at `(i, u)` and
`a₀`, `a₁` are the assignments at the two de Bruijn successors of `u` in the next layer. -/
theorem eval_structuredASConstraintValue_on_binary_grid
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F) (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (i : Fin l) (u : Fin m → Fin h → ZMod 2) :
    structuredASConstraintValue b hh4 hhf hm hhh hl
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding b hh4 (m := 1) v 0)
          rule)
        (fun j => structuredInterpolation b hhf (fun w =>
          gateNodes (gateTable j (structuredBlockFlatten w))))
        (fun j => structuredInterpolation b hhf (fun w =>
          structuredBinaryBlockEmbedding b hh4 (m := 1)
            (assignmentTable j (structuredBlockFlatten w)) 0))
        i (fun q => structuredBinaryBlockNode b hhf (u q)) =
      (0,
        rule (gateTable i (structuredBlockFlatten u))
          (assignmentTable i (structuredBlockFlatten u))
          (assignmentTable (wrappedDeBruijnLayerSuccessor hl i) (structuredBlockFlatten u))
          (assignmentTable (wrappedDeBruijnLayerSuccessor hl i)
            (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1
              (structuredBlockFlatten u)))) := by
  classical
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding b hh4 (m := 1) v 0
  have hassign : Set.InjOn assignmentNodes
      (Set.univ : Set (Fin 4 → ZMod 2)) := by
    intro a ha a' ha' haa'
    apply structuredBinaryBlockEmbedding_injective (m := 1) b hh4
    funext q
    have hq : q = (0 : Fin 1) := Fin.eq_zero q
    subst q
    exact haa'
  let next : Fin l := wrappedDeBruijnLayerSuccessor hl i
  have hnormal (j : Fin l) :
      MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q))
          (structuredInterpolation b hhf
            (fun w => gateNodes (gateTable j (structuredBlockFlatten w)))) =
        gateNodes (gateTable j (structuredBlockFlatten u)) := by
    simpa using
      (eval_structuredInterpolation b hhf
        (fun w => gateNodes (gateTable j (structuredBlockFlatten w))) u)
  have hassignment (j : Fin l) :
      MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q))
          (structuredInterpolation b hhf
            (fun w => assignmentNodes (assignmentTable j (structuredBlockFlatten w)))) =
        assignmentNodes (assignmentTable j (structuredBlockFlatten u)) := by
    simpa [assignmentNodes] using
      (eval_structuredInterpolation b hhf
        (fun w => assignmentNodes (assignmentTable j (structuredBlockFlatten w))) u)
  have hneighbor :
        structuredNeighborOneAt b hhf hm hhh i.1
          (fun q => structuredBinaryBlockNode b hhf (u q)) =
        structuredBinaryBlockEmbedding b hhf
          (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1
            (structuredBlockFlatten u)) := by
    rw [← structuredBinaryBlockEmbedding_blocked b hhf u]
    exact structuredNeighborOneAt_wrappedDeBruijn b hhf hm hhh i.1
      (structuredBlockFlatten u)
  let v' : Fin (m * h) → ZMod 2 :=
    wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1 (structuredBlockFlatten u)
  let u' : Fin m → Fin h → ZMod 2 := fun q k => v' (finProdFinEquiv (q, k))
  have hflatten : structuredBlockFlatten u' = v' := by
    funext k
    change v' (finProdFinEquiv (finProdFinEquiv.symm k)) = v' k
    exact congrArg v' (finProdFinEquiv.apply_symm_apply k)
  have hneighborBlocked :
      structuredBinaryBlockEmbedding b hhf v' =
        (fun q => structuredBinaryBlockNode b hhf (u' q)) := by
    rw [← hflatten]
    exact structuredBinaryBlockEmbedding_blocked b hhf u'
  have hassignmentNeighbor :
      MvPolynomial.aeval
          (structuredNeighborOneAt b hhf hm hhh i.1
            (fun q => structuredBinaryBlockNode b hhf (u q)))
          (structuredInterpolation b hhf
            (fun w => assignmentNodes (assignmentTable next (structuredBlockFlatten w)))) =
        assignmentNodes (assignmentTable next v') := by
    rw [hneighbor, hneighborBlocked]
    have hEval := eval_structuredInterpolation b hhf
      (fun w => assignmentNodes (assignmentTable next (structuredBlockFlatten w))) u'
    rw [hflatten] at hEval
    exact hEval
  have hgrid :
      (fun q =>
        if q = 0 then
          MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q))
            (structuredInterpolation b hhf
              (fun w => gateNodes (gateTable i (structuredBlockFlatten w))))
        else if q = 1 then
          MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q))
            (structuredInterpolation b hhf
              (fun w => assignmentNodes (assignmentTable i (structuredBlockFlatten w))))
        else if q = 2 then
          MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q))
            (structuredInterpolation b hhf
              (fun w => assignmentNodes (assignmentTable next (structuredBlockFlatten w))))
        else
          MvPolynomial.aeval
            (structuredNeighborOneAt b hhf hm hhh i.1
              (fun q => structuredBinaryBlockNode b hhf (u q)))
            (structuredInterpolation b hhf
              (fun w => assignmentNodes (assignmentTable next (structuredBlockFlatten w))))) =
        gateRulePoint gateNodes assignmentNodes
          (gateTable i (structuredBlockFlatten u))
          (assignmentTable i (structuredBlockFlatten u))
          (assignmentTable next (structuredBlockFlatten u))
          (assignmentTable next v') := by
    funext q
    fin_cases q
    · simpa [gateRulePoint] using hnormal i
    · simpa [gateRulePoint] using hassignment i
    · simpa [gateRulePoint] using hassignment next
    · simpa [gateRulePoint] using hassignmentNeighbor
  rw [structuredASConstraintValue, hgrid]
  simpa [assignmentNodes] using
    (eval_structuredPsiPrime_on_gateRuleGrid b hh4 gateNodes hgate rule
      (gateTable i (structuredBlockFlatten u))
      (assignmentTable i (structuredBlockFlatten u))
      (assignmentTable next (structuredBlockFlatten u))
      (assignmentTable next v'))

end

end
end PCP.BGHSV04
