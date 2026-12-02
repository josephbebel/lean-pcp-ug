import PCP.BGHSV04.Common.AllGood.LegalTableAssembly
import PCP.BGHSV04.Common.AllGood.ClosestPolynomial

/-!
# Lemma 8.8, all tests consistent: a legal Structured-CktSAT table

This file treats the case of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs
of Proximity*, in which the assignment and constraint tables are `ε`-close to low-degree
polynomials `A` and `P` and none of the terminal, zero-propagation and edge alternatives holds.
The negated alternatives give the exact terminal, zero-propagation and edge identities for `P`,
and from these the file obtains an assignment table that is legal for the Structured-CktSAT
constraints and to which `A` evaluates on the binary block points
(`correctedAlternatives_imply_structuredCktSatLegal_with_eval`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04
open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 2400000 in
/-- If the tables are `ε`-close to `A` and `P` and none of the terminal-identity,
zero-propagation and edge alternatives of Lemma 8.8 holds, then there is an assignment table that
is legal for the Structured-CktSAT constraints given by `rule` and `gateTable`, and each `A i`
evaluated at the binary block point of `v` is the embedding of `assignmentTable i v`. -/
theorem correctedAlternatives_imply_structuredCktSatLegal_with_eval
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (actualAssignment : Fin l → (Fin m → F) → F)
    (actualConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (A : Fin l → MvPolynomial (Fin m) F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F)
    {ε : ℝ}
    (hcloseA : ∀ i,
      relativeDistance (actualAssignment i)
          (fun x => MvPolynomial.eval x (A i)) < ε)
    (hcloseP : ∀ i j b,
      relativeDistance (actualConstraint i j b)
          (fun x => MvPolynomial.eval x (P i j b)) < ε)
    (hnotIdentity : ¬ ∃ i b,
      relativeDistance (actualConstraint i (Fin.last m) b)
          (fun x => MvPolynomial.eval x (P i (Fin.last m) b)) ≤ ε ∧
        ∃ x, MvPolynomial.eval x (P i (Fin.last m) b) ≠ 0)
    (hnotZero : ¬ ∃ i j b,
      relativeDistance (actualConstraint i j.succ b)
          (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ ε ∧
        relativeDistance (actualConstraint i j.castSucc b)
          (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ ε ∧
        ¬ zeroPropagationEquation (structuredHNodes basis hhf) j
          (fun x => MvPolynomial.eval x (P i j.castSucc b))
          (fun x => MvPolynomial.eval x (P i j.succ b)))
    (hnotEdge : ¬ ∃ i,
      relativeDistance (actualConstraint i 0 0)
          (fun x => MvPolynomial.eval x (P i 0 0)) ≤ ε ∧
        relativeDistance (actualConstraint i 0 1)
          (fun x => MvPolynomial.eval x (P i 0 1)) ≤ ε ∧
        relativeDistance (actualAssignment i)
          (fun x => MvPolynomial.eval x (A i)) ≤ ε ∧
        relativeDistance (actualAssignment (wrappedDeBruijnLayerSuccessor hl i))
          (fun x => MvPolynomial.eval x
            (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ ε ∧
        ¬ ∀ x,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            structuredASConstraintValue basis hh4 hhf hm hhh hl
              (gateRuleInterpolate gateNodes
                (fun v : Fin 4 → ZMod 2 =>
                  structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
              (structuredGateInterpolants basis hhf gateNodes gateTable)
              (fun j => A j) i x) :
    ∃ assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2),
      (∀ (i : Fin l) (v : Fin (m * h) → ZMod 2),
        MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (fun k => v (finProdFinEquiv (q, k)))) (A i) =
          structuredBinaryBlockEmbedding basis hh4 (m := 1)
            (assignmentTable i v) 0) ∧
      structuredCktSatLegal hm hhh hl rule gateTable assignmentTable := by
  have hterminal : ∀ i b x,
      MvPolynomial.eval x (P i (Fin.last m) b) = 0 := by
    apply terminalPolynomial_eval_eq_zero_of_not_identityAlternative
      (fun i b => actualConstraint i (Fin.last m) b)
      (fun i b => P i (Fin.last m) b)
    · intro i b
      exact hcloseP i (Fin.last m) b
    · exact hnotIdentity
  have hprop : ∀ i j b, zeroPropagationEquation (structuredHNodes basis hhf) j
      (fun x => MvPolynomial.eval x (P i j.castSucc b))
      (fun x => MvPolynomial.eval x (P i j.succ b)) := by
    apply zeroPropagationEquation_of_not_zeroAlternative
      (structuredHNodes basis hhf) actualConstraint P hcloseP
    exact hnotZero
  have hedge : ∀ (i : Fin l) (x : Fin m → F),
      (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
        structuredASConstraintValue basis hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants basis hhf gateNodes gateTable)
          (fun j => A j) i x := by
    apply edgeIdentity_of_not_edgeAlternative
      (fun i b => actualConstraint i 0 b) actualAssignment
      (fun i b => P i 0 b) A (wrappedDeBruijnLayerSuccessor hl)
      (fun i x => structuredASConstraintValue basis hh4 hhf hm hhh hl
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable)
        (fun j => A j) i x)
    · intro i b
      exact hcloseP i 0 b
    · exact hcloseA
    · exact hnotEdge
  exact correctedPolynomialTables_imply_structuredCktSatLegal_with_eval
    basis hh4 hhf hm hhh hl gateNodes hgate rule gateTable A
      (fun i j => P i j 0) (fun i j => P i j 1)
      (fun i x => hterminal i 0 x) (fun i x => hterminal i 1 x)
      (fun i j x => hprop i j 0 x) (fun i j x => hprop i j 1 x) hedge

end

end
end PCP.BGHSV04
