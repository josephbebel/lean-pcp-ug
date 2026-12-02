import PCP.BGHSV04.Common.AllGood.CorrectedCktSAT
import PCP.BGHSV04.Structured.ASCktSAT

/-!
# AS-CktSAT polynomial identities give a legal Structured-CktSAT table

In the case of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*,
where no test alternative holds, the polynomials `A`, `P₀`, `P₁` satisfy the terminal,
zero-propagation and edge identities exactly. This file shows that such polynomials yield a
binary assignment table that is legal for the Structured-CktSAT constraints and to which `A`
evaluates on the binary block points
(`correctedPolynomialTables_imply_structuredCktSatLegal_with_eval`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04

noncomputable section

set_option maxHeartbeats 2400000 in
/-- If `P₀` and `P₁` vanish at the last index, satisfy the zero-propagation recurrence, and agree
at index `0` with the AS-CktSAT constraint value of `A`, then there is an assignment table that is
legal for the Structured-CktSAT constraints given by `rule` and `gateTable`, and each `A i`
evaluated at the binary block point of `v` is the embedding of `assignmentTable i v`.

The terminal and zero-propagation identities make `P₀` and `P₁` vanish on the binary points, so
the constraint value of `A` vanishes there and
`structuredASWitness_implies_exists_structuredCktSatLegal_with_eval` applies. -/
theorem correctedPolynomialTables_imply_structuredCktSatLegal_with_eval
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (A : Fin l → MvPolynomial (Fin m) F)
    (P₀ P₁ : Fin l → Fin (m + 1) → MvPolynomial (Fin m) F)
    (hterminal₀ : ∀ i : Fin l, ∀ x : Fin m → F,
      MvPolynomial.eval x (P₀ i (Fin.last m)) = 0)
    (hterminal₁ : ∀ i : Fin l, ∀ x : Fin m → F,
      MvPolynomial.eval x (P₁ i (Fin.last m)) = 0)
    (hprop₀ : ∀ (i : Fin l) (j : Fin m) (x : Fin m → F),
      MvPolynomial.eval x (P₀ i j.succ) =
        zeroPropagationNext (structuredHNodes basis hhf) j
          (fun y => MvPolynomial.eval y (P₀ i j.castSucc)) x)
    (hprop₁ : ∀ (i : Fin l) (j : Fin m) (x : Fin m → F),
      MvPolynomial.eval x (P₁ i j.succ) =
        zeroPropagationNext (structuredHNodes basis hhf) j
          (fun y => MvPolynomial.eval y (P₁ i j.castSucc)) x)
    (hedge : ∀ (i : Fin l) (x : Fin m → F),
      (MvPolynomial.eval x (P₀ i (0 : Fin (m + 1))),
        MvPolynomial.eval x (P₁ i (0 : Fin (m + 1)))) =
        structuredASConstraintValue basis hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants basis hhf gateNodes gateTable) (fun j => A j) i x) :
    ∃ assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2),
      (∀ (i : Fin l) (v : Fin (m * h) → ZMod 2),
        MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (fun k => v (finProdFinEquiv (q, k)))) (A i) =
          structuredBinaryBlockEmbedding basis hh4 (m := 1)
            (assignmentTable i v) 0) ∧
      structuredCktSatLegal hm hhh hl rule gateTable assignmentTable := by
  have hzero₀ := correctedPolynomialBase_zero_on_structuredCarrier basis hhf
    P₀ hterminal₀ hprop₀
  have hzero₁ := correctedPolynomialBase_zero_on_structuredCarrier basis hhf
    P₁ hterminal₁ hprop₁
  have hzero : ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue basis hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants basis hhf gateNodes gateTable) A i
          (fun q => structuredBinaryBlockNode basis hhf (u q)) = (0, 0) := by
    intro i u
    have hpair := hedge i (fun q => structuredBinaryBlockNode basis hhf (u q))
    have hpair' :
        ((0 : F), 0) =
          structuredASConstraintValue basis hh4 hhf hm hhh hl
            (gateRuleInterpolate gateNodes
              (fun v : Fin 4 → ZMod 2 =>
                structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
            (structuredGateInterpolants basis hhf gateNodes gateTable) A i
            (fun q => structuredBinaryBlockNode basis hhf (u q)) := by
      simpa [hzero₀ i u, hzero₁ i u] using hpair
    exact hpair'.symm
  exact structuredASWitness_implies_exists_structuredCktSatLegal_with_eval
    basis hh4 hhf hm hhh hl gateNodes hgate rule gateTable A hzero

end

end
end PCP.BGHSV04
