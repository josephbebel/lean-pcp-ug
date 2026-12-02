import PCP.BGHSV04.Common.AllGood.LegalTable
import PCP.BGHSV04.Common.AllGood.InputFarness

/-!
# Lemma 8.8, all tests consistent: the input case

This file proves the case of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs
of Proximity*, for the common two-index verifier in which the decoded assignment and constraint
tables are close to low-degree polynomials `A` and `P` and none of the terminal, zero-propagation
and edge alternatives holds. Then `A` evaluates to an assignment table that is legal for the
circuit constraints, so the implicit input cannot be both far from the circuit-value language and
close to the input encoded by `A` (`commonTwoIndex_correctedTables_allGood_input_impossible`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 5000000 in
/-- If the input `(X, W)` is `δ`-far from the circuit-value language, the assignment and
constraint tables are `8ε`-close to the low-degree polynomials `A` and `P`, none of the
terminal-identity, zero-propagation and edge alternatives of Lemma 8.8 holds, and `W` is `δ`-close
to the input bits read off from `A` at the input grid, then we reach a contradiction. -/
theorem commonTwoIndex_correctedTables_allGood_input_impossible
    {n B f : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (assignment : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin 2 → Fin 2 →
      (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → Fin (1 + 1) → Fin 2 →
      MvPolynomial (Fin 1) F)
    (hcloseA : ∀ i,
      relativeDistance (assignment i)
          (fun x => MvPolynomial.eval x (A i)) < 8 * ε)
    (hcloseP : ∀ i j b,
      relativeDistance (constraint i j b)
          (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε)
    (hnotIdentity : ¬ ∃ i b,
      relativeDistance (constraint i (Fin.last 1) b)
          (fun x => MvPolynomial.eval x (P i (Fin.last 1) b)) ≤ 8 * ε ∧
        ∃ x, MvPolynomial.eval x (P i (Fin.last 1) b) ≠ 0)
    (hnotZero : ¬ ∃ i j b,
      relativeDistance (constraint i j.succ b)
          (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ 8 * ε ∧
        relativeDistance (constraint i j.castSucc b)
          (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ 8 * ε ∧
        ¬ zeroPropagationEquation
          (structuredHNodes basis
            ((commonTwoIndexRouteDimension_le X hB).trans hBf)) j
          (fun x => MvPolynomial.eval x (P i j.castSucc b))
          (fun x => MvPolynomial.eval x (P i j.succ b)))
    (hnotEdge : ¬ ∃ i,
      relativeDistance (constraint i 0 0)
          (fun x => MvPolynomial.eval x (P i 0 0)) ≤ 8 * ε ∧
        relativeDistance (constraint i 0 1)
          (fun x => MvPolynomial.eval x (P i 0 1)) ≤ 8 * ε ∧
        relativeDistance (assignment i)
          (fun x => MvPolynomial.eval x (A i)) ≤ 8 * ε ∧
        relativeDistance (assignment (wrappedDeBruijnLayerSuccessor
            (commonTwoIndexLayerPos X) i))
          (fun x => MvPolynomial.eval x
            (A (wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) i))) ≤ 8 * ε ∧
        ¬ ∀ x,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            structuredASConstraintValue basis hh4
              ((commonTwoIndexRouteDimension_le X hB).trans hBf)
              (by decide)
              (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
              (commonTwoIndexLayerPos X)
              (commonTwoIndexGateRulePolynomial basis hh4 hGateCardCommon)
              (commonTwoIndexGateInterpolants basis X
                ((commonTwoIndexRouteDimension_le X hB).trans hBf)
                hGateCardCommon)
              (fun j => A j) i x)
    (hinput : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (basis.repr
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode basis
                ((commonTwoIndexRouteDimension_le X hB).trans hBf)
                (twoIndexInputGrid
                  (inputPaddedTranslatedCircuit X.2.1 X.1.2)
                  (commonTwoIndexOneInputNodePerVar X) i q))
              (A ⟨0, by
                have hDpos := inputPaddedTranslatedCircuit_routeDimension_pos
                  X.2.1 X.1.2
                omega⟩))
            ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
      then 1 else 0) < δ) :
    False := by
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  have hDpos : 0 < RouteDimension D := by
    simpa [D] using inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
  have hXf : RouteDimension D ≤ f := by
    simpa [D] using (commonTwoIndexRouteDimension_le X hB).trans hBf
  have hL : 0 < 5 * RouteDimension D := Nat.mul_pos (by decide) hDpos
  have hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  rcases correctedAlternatives_imply_structuredCktSatLegal_with_eval
      (h := RouteDimension D) (m := 1) (l := 5 * RouteDimension D)
      basis hh4 hXf (by decide) hDpos hL
      (canonicalConstantGateNodesOf hGateCard)
      (canonicalConstantGateNodesOf_injective hGateCard)
      (constantGateRule (F := F))
      (canonicalConstantGateTable D (commonTwoIndexRouteDimension_ge_five X))
      assignment constraint A P (ε := 8 * ε) hcloseA hcloseP hnotIdentity hnotZero hnotEdge with
    ⟨assignmentTable, hEval, hlegal⟩
  have hlegalPadded : structuredCktSatLegal (m := 1)
      (h := RouteDimension D) (l := 5 * RouteDimension D) (by decide)
      (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
      (Nat.mul_pos (by decide)
        (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
      (paddedFourGateRule (F := F)) (canonicalFullGateTable D
        (commonTwoIndexRouteDimension_ge_five X)) assignmentTable := by
    intro i v
    have h := hlegal i v
    change constantGateRule (F := F)
        (paddedGateToConstantType D
          (canonicalFullGateTable D (commonTwoIndexRouteDimension_ge_five X) i v))
        (assignmentTable i v)
        (assignmentTable (wrappedDeBruijnLayerSuccessor
          (Nat.mul_pos (by decide)
            (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i) v)
        (assignmentTable (wrappedDeBruijnLayerSuccessor
          (Nat.mul_pos (by decide)
            (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i)
          (wrappedDeBruijnNeighborOne
            (Nat.mul_pos (by decide)
              (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
            i.1 v)) = 0 at h
    apply (paddedFourGateRule_eq_zero_iff (F := F)
      (canonicalFullGateTable D (commonTwoIndexRouteDimension_ge_five X) i v)
      (assignmentTable i v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i) v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i)
        (wrappedDeBruijnNeighborOne
          (Nat.mul_pos (by decide)
            (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
          i.1 v))).2
    apply (constantGateLegal_paddedGateToConstantType_iff D
      (canonicalFullGateTable D (commonTwoIndexRouteDimension_ge_five X) i v)
      (assignmentTable i v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i) v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i)
        (wrappedDeBruijnNeighborOne
          (Nat.mul_pos (by decide)
            (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
          i.1 v))).mp
    exact (constantGateRule_eq_zero_iff (F := F)
      (paddedGateToConstantType D
        (canonicalFullGateTable D (commonTwoIndexRouteDimension_ge_five X) i v))
      (assignmentTable i v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i) v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) i)
        (wrappedDeBruijnNeighborOne
          (Nat.mul_pos (by decide)
            (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
          i.1 v))).mp h
  exact structuredLegalTables_input_close_impossible_of_isFar
    basis hh4 X hXf W δ hn hfar assignmentTable A hEval hlegalPadded hinput

end

end
end PCP.BGHSV04
