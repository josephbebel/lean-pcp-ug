import PCP.BGHSV04.Common.AllGood.LegalTableAssembly
import PCP.BGHSV04.Common.AllGood.InputDistance
import PCP.BGHSV04.Fanout.InputReadback

/-!
# Lemma 8.8, all tests consistent: input farness from legal tables

This file proves the input case of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, for the common two-index verifier. If an assignment table is legal for
the AS-CktSAT constraints of the padded circuit and the first assignment polynomial `A 0`
evaluates to it, then basis coordinate 2 of `A 0` at the input points reads off a satisfying
input (`correctedAssignment_eval_input_coordinate_two`), so an input far from the circuit-value
language cannot be close to it (`structuredLegalTables_input_close_impossible_of_isFar`). The same
conclusion follows directly from the three polynomial identities (terminal, zero-propagation and
edge) that define the AS-CktSAT tables
(`correctedPolynomialTables_input_close_impossible_of_isFar`).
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

/-- Basis coordinate 2 of the first corrected assignment polynomial at the input point of
variable `i` equals coordinate 2 of the first assignment table at the input block of `i`. -/
theorem correctedAssignment_eval_input_coordinate_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {nNodes nVars f l : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (assignmentTable : Fin l → (Fin (1 * RouteDimension C) → ZMod 2) →
      (Fin 4 → ZMod 2))
    (A : Fin l → MvPolynomial (Fin 1) F)
    (hl : 0 < l)
    (hEval : ∀ (i : Fin l) (v : Fin (1 * RouteDimension C) → ZMod 2),
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hh
            (fun k => v (finProdFinEquiv (q, k)))) (A i) =
        structuredBinaryBlockEmbedding basis hh4 (m := 1) (assignmentTable i v) 0)
    (i : Fin nVars) :
    basis.repr
        (MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hh
            (twoIndexInputGrid C hNF i q)) (A ⟨0, hl⟩))
        ⟨2, lt_of_lt_of_le (by decide) hh4⟩ =
      assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i) 2 := by
  have htwo : 2 < 4 := by decide
  have hgrid := twoIndexInputGrid_flatten C hNF i
  have hflat :
      (fun k : Fin (1 * RouteDimension C) =>
        twoIndexInputGrid C hNF i (finProdFinEquiv.symm k).1
          (finProdFinEquiv.symm k).2) =
      twoIndexInputBlock C hNF i := by
    exact hgrid
  have hEval' := hEval ⟨0, hl⟩ (twoIndexInputBlock C hNF i)
  have hpoint :
      (fun q : Fin 1 =>
        structuredBinaryBlockNode basis hh
          (twoIndexInputGrid C hNF i q)) =
      (fun q : Fin 1 =>
        structuredBinaryBlockNode basis hh
          (fun k => (twoIndexInputBlock C hNF i) (finProdFinEquiv (q, k)))) := by
    funext q
    congr 1
    funext k
    have hk :
        finProdFinEquiv.symm (finProdFinEquiv (q, k)) = (q, k) := by
      exact finProdFinEquiv.symm_apply_apply (q, k)
    simpa [hk] using congrFun hflat (finProdFinEquiv (q, k))
  have hEvalGrid :
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hh
            (twoIndexInputGrid C hNF i q)) (A ⟨0, hl⟩) =
        structuredBinaryBlockEmbedding basis hh4 (m := 1)
          (assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i)) 0 := by
    rw [hpoint]
    exact hEval'
  calc
    basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hh
              (twoIndexInputGrid C hNF i q)) (A ⟨0, hl⟩))
        ⟨2, lt_of_lt_of_le (by decide) hh4⟩ =
      basis.repr
          (structuredBinaryBlockEmbedding basis hh4 (m := 1)
            (assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i)) 0)
        ⟨2, Nat.lt_of_lt_of_le htwo hh4⟩ := by
      exact congrArg (fun z : F =>
        basis.repr z ⟨2, Nat.lt_of_lt_of_le htwo hh4⟩) hEvalGrid
    _ = assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i)
          (finProdFinEquiv (m := 1) (n := 4) (0, ⟨2, htwo⟩)) :=
      repr_structuredBinaryBlockEmbedding_apply basis hh4
        (h := 4) (m := 1)
        (assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i)) 0 ⟨2, htwo⟩
    _ = assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i) 2 := by
      apply congrArg (assignmentTable ⟨0, hl⟩ (twoIndexInputBlock C hNF i))
      apply Fin.ext
      rfl

set_option maxHeartbeats 2400000 in
/-- If `(X, W)` is `δ`-far from the circuit-value language, `assignmentTable` is legal for the
AS-CktSAT constraints of the padded circuit with the canonical gate table, and the polynomials `A`
evaluate to `assignmentTable`, then `W` is not `δ`-close to the input bits read off from
coordinate 2 of `A 0` at the input grid. -/
theorem structuredLegalTables_input_close_impossible_of_isFar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {n f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (hXf : RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (assignmentTable : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin (1 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) →
      (Fin 4 → ZMod 2))
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (hEval : ∀ (i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)))
        (v : Fin (1 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2),
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hXf
            (fun k => v (finProdFinEquiv (q, k)))) (A i) =
        structuredBinaryBlockEmbedding basis hh4 (m := 1) (assignmentTable i v) 0)
    (hlegal : structuredCktSatLegal (m := 1)
        (h := RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2))
        (l := 5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2))
        (by decide)
        (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
        (Nat.mul_pos (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
        (paddedFourGateRule (F := F))
        (canonicalFullGateTable
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)
          (commonTwoIndexRouteDimension_ge_five X)) assignmentTable)
    (hinput : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (basis.repr
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode basis hXf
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
  let hN : 5 ≤ RouteDimension D := commonTwoIndexRouteDimension_ge_five X
  let hNF : OneInputNodePerVar D := commonTwoIndexOneInputNodePerVar X
  have hDpos : 0 < RouteDimension D := by
    simpa [D] using inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2
  have hL : 0 < 5 * RouteDimension D := Nat.mul_pos (by decide) hDpos
  have hinputN : 0 < 1 * RouteDimension D := Nat.mul_pos (by decide) hDpos
  have htwoF : 2 < f := lt_of_lt_of_le (by decide) hh4
  let zeroLayer : Fin (5 * RouteDimension D) := ⟨0, hL⟩
  have hlegalZ : structuredCktSatLegal (m := 1) (h := RouteDimension D)
      (l := 5 * RouteDimension D) (by decide)
      (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
      (Nat.mul_pos (by decide)
        (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
      (paddedFourGateRule (F := ZMod 2))
      (canonicalFullGateTable D hN) assignmentTable := by
    intro i v
    have h := hlegal i v
    change paddedFourGateRule (F := F)
        (canonicalFullGateTable D hN i v)
        (assignmentTable i v)
        (assignmentTable (wrappedDeBruijnLayerSuccessor hL i) v)
        (assignmentTable (wrappedDeBruijnLayerSuccessor hL i)
          (wrappedDeBruijnNeighborOne hinputN i.1 v)) = 0 at h
    change paddedFourGateRule (F := ZMod 2)
        (canonicalFullGateTable D hN i v)
        (assignmentTable i v)
        (assignmentTable (wrappedDeBruijnLayerSuccessor hL i) v)
        (assignmentTable (wrappedDeBruijnLayerSuccessor hL i)
          (wrappedDeBruijnNeighborOne hinputN i.1 v)) = 0
    apply (paddedFourGateRule_eq_zero_iff (F := ZMod 2)
      (canonicalFullGateTable D hN i v) (assignmentTable i v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor hL i) v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor hL i)
        (wrappedDeBruijnNeighborOne hinputN i.1 v))).2
    exact (paddedFourGateRule_eq_zero_iff (F := F)
      (canonicalFullGateTable D hN i v) (assignmentTable i v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor hL i) v)
      (assignmentTable (wrappedDeBruijnLayerSuccessor hL i)
        (wrappedDeBruijnNeighborOne hinputN i.1 v))).mp h
  rcases canonicalFullGateTable_reverse_witness (C := D) hNF hN
      assignmentTable hlegalZ with ⟨σ, hσ, hread⟩
  have hcoord : ∀ i : Fin n,
      basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hXf
              (twoIndexInputGrid D hNF i q)) (A zeroLayer))
          ⟨2, htwoF⟩ =
        assignmentTable zeroLayer (twoIndexInputBlock D hNF i) 2 := by
    intro i
    exact correctedAssignment_eval_input_coordinate_two
      D basis hh4 hXf hNF assignmentTable A hL hEval i
  have hinput' : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (assignmentTable zeroLayer (twoIndexInputBlock D hNF i) 2)
      then 1 else 0) < δ := by
    have hword :
        (fun i : Fin n =>
          if zmodTwoToBool
              (basis.repr
                (MvPolynomial.aeval
                    (fun q => structuredBinaryBlockNode basis hXf
                    (twoIndexInputGrid D hNF i q)) (A zeroLayer))
                ⟨2, htwoF⟩)
          then (1 : Fin 2) else 0) =
        (fun i : Fin n =>
          if zmodTwoToBool
              (assignmentTable zeroLayer (twoIndexInputBlock D hNF i) 2)
          then (1 : Fin 2) else 0) := by
      funext i
      rw [hcoord i]
    have hinput'' : relativeDistance W (fun i : Fin n =>
        if zmodTwoToBool
            (basis.repr
              (MvPolynomial.aeval
                (fun q => structuredBinaryBlockNode basis hXf
                  (twoIndexInputGrid D hNF i q)) (A zeroLayer))
              ⟨2, htwoF⟩)
        then 1 else 0) < δ := by
      simpa [D, hNF, zeroLayer] using hinput
    have hdist := congrArg
      (fun w : Fin n → Fin 2 => relativeDistance W w < δ) hword
    exact hdist.mp hinput''
  have hσword : (fun i : Fin n => if σ i then (1 : Fin 2) else 0) =
      (fun i : Fin n =>
        if zmodTwoToBool
            (assignmentTable zeroLayer (twoIndexInputBlock D hNF i) 2)
        then (1 : Fin 2) else 0) := by
    funext i
    rw [hread i]
    simp [twoIndexInputBlock, twoIndexInputNode]
    rfl
  apply not_isFarFrom_circuitValue_of_padded_eval_close
    (padCount := PCP.BGHSV04.TwoIndex.StraightLineBridge.routePadCount X.2.1 X.1.2) hn X W δ σ hfar
  · exact hσ
  · have hclose := congrArg
      (fun w : Fin n → Fin 2 => relativeDistance W w < δ) hσword
    exact hclose.mpr hinput'

set_option maxHeartbeats 2400000 in
/-- If `(X, W)` is `δ`-far from the circuit-value language and the polynomials `A`, `P₀`, `P₁`
satisfy the terminal, zero-propagation and edge identities of the AS-CktSAT constraints of the
padded circuit, then `W` is not `δ`-close to the input bits read off from coordinate 2 of `A 0`
at the input grid. The legal table is obtained from the identities by
`correctedPolynomialTables_imply_structuredCktSatLegal_with_eval`. -/
theorem correctedPolynomialTables_input_close_impossible_of_isFar
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {n f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (hXf : RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (hGateCard : Fintype.card (PaddedGateOf
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) ≤ Fintype.card F)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (A : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (P₀ P₁ : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → MvPolynomial (Fin 1) F)
    (hterminal₀ : ∀ i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)), ∀ x : Fin 1 → F,
      MvPolynomial.eval x (P₀ i (Fin.last 1)) = 0)
    (hterminal₁ : ∀ i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)), ∀ x : Fin 1 → F,
      MvPolynomial.eval x (P₁ i (Fin.last 1)) = 0)
    (hprop₀ : ∀ (i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin 1) (x : Fin 1 → F),
      MvPolynomial.eval x (P₀ i j.succ) =
        zeroPropagationNext
          (structuredHNodes basis hXf) j
          (fun y => MvPolynomial.eval y (P₀ i j.castSucc)) x)
    (hprop₁ : ∀ (i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin 1) (x : Fin 1 → F),
      MvPolynomial.eval x (P₁ i j.succ) =
        zeroPropagationNext
          (structuredHNodes basis hXf) j
          (fun y => MvPolynomial.eval y (P₁ i j.castSucc)) x)
    (hedge : ∀ (i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (x : Fin 1 → F),
      (MvPolynomial.eval x (P₀ i (0 : Fin (1 + 1))),
        MvPolynomial.eval x (P₁ i (0 : Fin (1 + 1)))) =
        structuredASConstraintValue basis hh4 hXf (by decide)
          (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
          (Nat.mul_pos (by decide)
            (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
          (gateRuleInterpolate (canonicalGateNodes (F := F) X hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (paddedFourGateRule (F := F)))
          (structuredGateInterpolants basis hXf
            (canonicalGateNodes (F := F) X hGateCard)
            (canonicalFullGateTable
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)
              (commonTwoIndexRouteDimension_ge_five X)))
          (fun j => A j) i x)
    (hinput : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (basis.repr
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode basis hXf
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
  have hL : 0 < 5 * RouteDimension D := Nat.mul_pos (by decide) hDpos
  rcases correctedPolynomialTables_imply_structuredCktSatLegal_with_eval
      (h := RouteDimension D) (m := 1) (l := 5 * RouteDimension D)
      basis hh4 hXf (by decide) hDpos hL
      (canonicalGateNodes (F := F) X hGateCard)
      (canonicalGateNodes_injective (F := F) X hGateCard)
      (paddedFourGateRule (F := F))
      (canonicalFullGateTable D (commonTwoIndexRouteDimension_ge_five X)) A P₀ P₁
      hterminal₀ hterminal₁ hprop₀ hprop₁ hedge with
    ⟨assignmentTable, hEval, hlegal⟩
  exact structuredLegalTables_input_close_impossible_of_isFar
    basis hh4 X hXf W δ hn hfar assignmentTable A hEval hlegal hinput

end
end
end PCP.BGHSV04
