import PCP.BGHSV04.Common.AllGood.ClosestPolynomial

/-!
# The all-good case of Lemma 8.8: the corrected tables satisfy AS-CktSAT

In the case of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*, where none of the identity, zero-propagation
or edge tests detects a violation, every table is close to a low-degree polynomial and the
corrected polynomials satisfy the terminal, zero-propagation and edge identities. This file
combines the three negated alternatives, with the edge constraint of the structured construction,
into the yes condition of the structured algebraic circuit-satisfiability problem AS-CktSAT
(Definition 6.9) (`correctedAlternatives_imply_structuredASCktSatYes`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04
open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 1200000 in
/-- **All-good case of Lemma 8.8.** Suppose the assignment tables are `ε`-close to the
polynomials `A i` of degree `≤ m · 2^h`, the constraint tables are `ε`-close to the polynomials
`P i j b`, and none of the three alternatives holds: no last-layer `P i (last) b` is nonzero while
`ε`-close to its table (identity test), no consecutive pair `P i j.castSucc b`, `P i j.succ b`
violates the zero-propagation equation while both are `ε`-close (zero-propagation test), and no
`i` has its edge constraint violated while the relevant tables are `ε`-close (edge test). Then the
polynomials `A` witness the yes condition `structuredASCktSatYes` of Definition 6.9. -/
theorem correctedAlternatives_imply_structuredASCktSatYes
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (actualAssignment : Fin l → (Fin m → F) → F)
    (actualConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (A : Fin l → MvPolynomial (Fin m) F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F)
    (hdegree : ∀ i, (A i).totalDegree ≤ m * Fintype.card (Fin h → ZMod 2))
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
    structuredASCktSatYes basis hh4 hhf hm hhh hl
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
      (structuredGateInterpolants basis hhf gateNodes gateTable)
      (m * Fintype.card (Fin h → ZMod 2)) := by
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
  have hedge : ∀ i x,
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
  refine correctedPolynomialTables_imply_structuredASCktSatYes
    basis hh4 hhf hm hhh hl gateNodes rule gateTable A
      (fun i j => P i j 0) (fun i j => P i j 1) hdegree ?_ ?_ ?_ ?_ hedge
  · intro i x
    exact hterminal i 0 x
  · intro i x
    exact hterminal i 1 x
  · intro i j x
    simpa [zeroPropagationEquation, zeroPropagationNext] using (hprop i j 0 x)
  · intro i j x
    simpa [zeroPropagationEquation, zeroPropagationNext] using (hprop i j 1 x)

end

end
end PCP.BGHSV04
