import PCP.BGHSV04.Structured.IdentityCompleteness

/-!
# The all-good case of Lemma 8.8: from corrected polynomials to AS-CktSAT

In the all-good case of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*, the negated identity and zero-propagation
alternatives say that the corrected polynomials `P i j` vanish at the last layer `j = m` and each
is obtained from the previous one by the zero-propagation step. Running the propagation backwards
shows that `P i 0` vanishes on the binary grid `H^m`
(`correctedPolynomialBase_zero_on_structuredCarrier`). The negated edge alternative identifies the
pair `(P₀ i 0, P₁ i 0)` with the AS-CktSAT constraint value, so that value is `(0, 0)` on `H^m`
and the assignment polynomials satisfy the yes condition of Definition 6.9
(`correctedPolynomialTables_imply_structuredASCktSatYes`). The reduction from AS-CktSAT to
Structured-CktSAT is `structuredASCktSatYes_implies_exists_structuredCktSatLegal`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04

noncomputable section

set_option maxHeartbeats 1200000 in
/-- If `P i (last) = 0` and `P i j.succ` is obtained from `P i j.castSucc` by the zero-propagation
step `zeroPropagationNext` for every `j`, then `P i 0` vanishes at every point of the binary grid
`H^m`, i.e. at every `(structuredBinaryBlockNode (u q))_q`. -/
theorem correctedPolynomialBase_zero_on_structuredCarrier
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f)
    (P : Fin l → Fin (m + 1) → MvPolynomial (Fin m) F)
    (hterminal : ∀ i : Fin l, ∀ x : Fin m → F,
      MvPolynomial.eval x (P i (Fin.last m)) = 0)
    (hprop : ∀ (i : Fin l) (j : Fin m) (x : Fin m → F),
      MvPolynomial.eval x (P i j.succ) =
        zeroPropagationNext (structuredHNodes basis hhf) j
          (fun y => MvPolynomial.eval y (P i j.castSucc)) x) :
    ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      MvPolynomial.eval
          (fun q => structuredBinaryBlockNode basis hhf (u q))
          (P i (0 : Fin (m + 1))) = 0 := by
  have hcard : Fintype.card (Fin h → ZMod 2) ≤ Fintype.card F := by
    exact Fintype.card_le_of_injective (structuredBinaryBlockNode basis hhf)
      (structuredBinaryBlockNode_injective basis hhf)
  have hfamily : ∀ (i : Fin l) (s : ℕ) (hs : s ≤ m)
      (x : Fin m → F),
      MvPolynomial.eval x (P i ⟨s, Nat.lt_succ_of_le hs⟩) =
        zeroPropagationFamily (structuredHNodes basis hhf)
          (fun y => MvPolynomial.eval y (P i (0 : Fin (m + 1)))) s x := by
    intro i s
    induction s with
    | zero =>
        intro hs x
        rfl
    | succ s ih =>
        intro hs x
        have hslt : s < m := by omega
        have hindex :
            (⟨s, hslt⟩ : Fin m).succ =
              ⟨s + 1, Nat.lt_succ_of_le hs⟩ := by
          rfl
        rw [← hindex]
        rw [hprop i ⟨s, hslt⟩ x]
        simp only [zeroPropagationFamily, dite_eq_left hslt]
        unfold zeroPropagationNext
        apply Finset.sum_congr rfl
        intro k hk
        have hprev :
            (⟨s, hslt⟩ : Fin m).castSucc =
              (⟨s, Nat.lt_succ_of_le (by omega)⟩ : Fin (m + 1)) := by
          rfl
        rw [hprev]
        have hi := ih (by omega) (Function.update x ⟨s, hslt⟩
          ((structuredHNodes basis hhf) k))
        exact congrArg (fun z : F => z * x ⟨s, hslt⟩ ^ (k : ℕ)) hi
  have hstage : ∀ i : Fin l,
      zeroPropagationStage (structuredHNodes basis hhf) 0
        (fun x => MvPolynomial.eval x (P i (0 : Fin (m + 1)))) := by
    intro i
    apply (zeroPropagationFamily_zero_iff_m (structuredHNodes basis hhf) hcard
      (fun x => MvPolynomial.eval x (P i (0 : Fin (m + 1))))).mpr
    intro x hx
    rw [← hfamily i m (le_refl m) x]
    exact hterminal i x
  intro i u
  apply hstage i
  intro q hq
  refine ⟨(Fintype.equivFin (Fin h → ZMod 2)) (u q), ?_⟩
  simp [structuredHNodes]

set_option maxHeartbeats 1200000 in
/-- If the two families of corrected polynomials `P₀`, `P₁` both vanish at the last layer and
satisfy the zero-propagation steps, and `(P₀ i 0, P₁ i 0)` equals the AS-CktSAT constraint value
of the assignment polynomials `A` everywhere, then `A` (of degree `≤ m · 2^h`) witnesses the yes
condition `structuredASCktSatYes` of Definition 6.9. -/
theorem correctedPolynomialTables_imply_structuredASCktSatYes
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (A : Fin l → MvPolynomial (Fin m) F)
    (P₀ P₁ : Fin l → Fin (m + 1) → MvPolynomial (Fin m) F)
    (hdegree : ∀ i, (A i).totalDegree ≤ m * Fintype.card (Fin h → ZMod 2))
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
    structuredASCktSatYes basis hh4 hhf hm hhh hl
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
      (structuredGateInterpolants basis hhf gateNodes gateTable)
      (m * Fintype.card (Fin h → ZMod 2)) := by
  refine ⟨A, hdegree, ?_⟩
  intro i u
  have hzero₀ := correctedPolynomialBase_zero_on_structuredCarrier basis hhf
    P₀ hterminal₀ hprop₀ i u
  have hzero₁ := correctedPolynomialBase_zero_on_structuredCarrier basis hhf
    P₁ hterminal₁ hprop₁ i u
  have hpair := hedge i (fun q => structuredBinaryBlockNode basis hhf (u q))
  have hpair' :
      ((0 : F), 0) =
        structuredASConstraintValue basis hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants basis hhf gateNodes gateTable) (fun j => A j) i
          (fun q => structuredBinaryBlockNode basis hhf (u q)) := by
    simpa [hzero₀, hzero₁] using hpair
  exact hpair'.symm

end

end
end PCP.BGHSV04
