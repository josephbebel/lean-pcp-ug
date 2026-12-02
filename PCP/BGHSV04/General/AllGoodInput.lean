import PCP.BGHSV04.Common.AllGood.LegalTable
import PCP.BGHSV04.Common.AllGood.InputFarness
import PCP.BGHSV04.General.CanonicalCompleteness
import PCP.BGHSV04.General.LowDegree.BundlingShift
import PCP.BGHSV04.General.Edge.Readback
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# The all-good input contradiction at general ambient dimension

Part of the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (BGHSV), *Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*.

`commonTwoIndex_correctedTables_allGood_input_impossible` proves the all-good case of Lemma 8.8 at
ambient dimension one: if the corrected polynomial tables violate none of the terminal,
Zero-Propagation and Edge alternatives, they assemble into a legal Structured-CktSAT table whose
zero-layer input readback is a satisfying assignment of the padded circuit, contradicting the
input's farness from the Circuit Value language.

This file proves the same statement for general `m`
(`blockedGeneral_correctedTables_allGood_input_impossible`).  It runs the Zero-Propagation ladder
(Lemma 6.15) on the layer-conjugated corrected stages of Equations (5)--(7), then combines the
resulting vanishing of the raw stage-zero polynomial with the Edge identity.  The ingredients
specific to `m = 1` are

* `canonicalFullGateTable_reverse_witness`, stated for node names of `1 * RouteDimension C` bits
  in a single block, and
* `correctedAssignment_eval_input_coordinate_two`, the coordinate-`2` input readback of the
  corrected assignment polynomial.

Both are recovered here for node names split into `m` blocks of `h` bits, the layout of
`PCP.BGHSV04.Fanout.BlockRegrouping`: the reverse witness by the regrouping freedom of §6.2
(`structuredCktSatLegal_regroup`: legality only depends on the *total* number of node-name bits),
and the readback because `twoIndexInputGridBlocked` is by definition the `finProdFinEquiv` grid of
`twoIndexInputBlockBlocked`, which is the shape the general-`m` evaluation law produces.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open FanoutPadding
open FanoutRoute

noncomputable section


variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-! ## The blocked padded gate table -/

/-- The `(m, h)`-blocked padded gate table of the canonical TwoIndex fanout circuit.  Its
`paddedGateToConstantType` projection is `canonicalConstantGateTableBlocked`. -/
def canonicalFullGateTableBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hN : 5 ≤ RouteDimension C) :
    Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → PaddedGateOf C :=
  fun i v => canonicalFullGateTable C hN i (fullWordToBlock C (routeBlockToWord C hmh v))

lemma paddedGateToConstantType_canonicalFullGateTableBlocked
    {m h : ℕ} (hmh : m * h = RouteDimension C) (hN : 5 ≤ RouteDimension C)
    (i : Fin (5 * RouteDimension C)) (v : Fin (m * h) → ZMod 2) :
    paddedGateToConstantType C (canonicalFullGateTableBlocked C hmh hN i v) =
      canonicalConstantGateTableBlocked C hmh hN i v := rfl

/-! ## Two rule-level legality upgrades

Both hold at every ambient dimension; for `m = 1` the same steps appear inside the proofs of
`commonTwoIndex_correctedTables_allGood_input_impossible` and
`structuredLegalTables_input_close_impossible_of_isFar`. -/

/-- Legality against `constantGateRule` at the `ConstantGateType` projection of a padded gate
table is legality against `paddedFourGateRule` at that table. -/
theorem structuredCktSatLegal_paddedFourGateRule_of_constantGateRule
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {m h l : ℕ} (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → PaddedGateOf C)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal hm hhh hl (constantGateRule (F := F))
      (fun i v => paddedGateToConstantType C (gateTable i v)) assignmentTable) :
    structuredCktSatLegal hm hhh hl (paddedFourGateRule (F := F)) gateTable
      assignmentTable := by
  intro i v
  exact (paddedFourGateRule_eq_zero_iff (F := F) _ _ _ _).2
    ((constantGateLegal_paddedGateToConstantType_iff C _ _ _ _).mp
      ((constantGateRule_eq_zero_iff (F := F) _ _ _ _).mp (hlegal i v)))

/-- `paddedFourGateRule` legality does not depend on the ambient field: it is equivalent to the
combinatorial predicate `paddedFourGateLegal`. -/
theorem structuredCktSatLegal_paddedFourGateRule_zmodTwo
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {m h l : ℕ} (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → PaddedGateOf C)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal hm hhh hl (paddedFourGateRule (F := F)) gateTable
      assignmentTable) :
    structuredCktSatLegal hm hhh hl (paddedFourGateRule (F := ZMod 2)) gateTable
      assignmentTable := by
  intro i v
  exact (paddedFourGateRule_eq_zero_iff (F := ZMod 2) _ _ _ _).2
    ((paddedFourGateRule_eq_zero_iff (F := F) _ _ _ _).mp (hlegal i v))

/-! ## The reverse witness in the blocked layout -/

/-- **The general-`m` reverse witness.**

The analogue of `canonicalFullGateTable_reverse_witness` for node names in `m` blocks of `h` bits.
Legality of a Structured-CktSAT table only depends on the total number of node-name bits
(`structuredCktSatLegal_regroup`), so the single-block reverse witness applies after regrouping;
the readback is stated at the blocked input node name `twoIndexInputBlockBlocked`. -/
theorem canonicalFullGateTableBlocked_reverse_witness
    {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (hN : 5 ≤ RouteDimension C)
    (assignmentTable : Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal hm hh (show 0 < 5 * RouteDimension C by omega)
      (paddedFourGateRule (F := ZMod 2)) (canonicalFullGateTableBlocked C hmh hN)
      assignmentTable) :
    ∃ σ : Fin nVars → Bool, C.eval σ C.output = true ∧
      ∀ i : Fin nVars,
        σ i = zmodTwoToBool
          (assignmentTable ⟨0, by omega⟩ (twoIndexInputBlockBlocked C hmh hNF i) 2) := by
  have hsize : 1 * RouteDimension C = m * h := by omega
  have hregroup :=
    structuredCktSatLegal_regroup (m := m) (h := h) (m' := 1) (h' := RouteDimension C)
      hm hh Nat.one_pos (by omega) (show 0 < 5 * RouteDimension C by omega) hsize
      (paddedFourGateRule (F := ZMod 2)) (canonicalFullGateTableBlocked C hmh hN)
      assignmentTable hlegal
  have hflat : structuredCktSatLegal (m := 1) (h := RouteDimension C)
      (l := 5 * RouteDimension C) Nat.one_pos (by omega)
      (show 0 < 5 * RouteDimension C by omega)
      (paddedFourGateRule (F := ZMod 2)) (canonicalFullGateTable C hN)
      (fun i v => assignmentTable i (fun q => v (Fin.cast hsize.symm q))) := hregroup
  rcases canonicalFullGateTable_reverse_witness C hNF hN _ hflat with ⟨σ, hσ, hread⟩
  refine ⟨σ, hσ, ?_⟩
  intro i
  exact hread i

/-! ## The coordinate-`2` input readback at general `m` -/

/-- **The general-`m` input-node coordinate readback.**

The analogue of `correctedAssignment_eval_input_coordinate_two`: the corrected assignment
polynomial, evaluated at the `m`-block grid point of the input node of variable `i`, has basis
coordinate `2` equal to the third bit of the assignment table there. -/
theorem correctedAssignmentBlocked_eval_input_coordinate_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f m h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (A : Fin l → MvPolynomial (Fin m) F)
    (hl : 0 < l)
    (hEval : ∀ (i : Fin l) (v : Fin (m * h) → ZMod 2),
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hhf
            (fun k => v (finProdFinEquiv (q, k)))) (A i) =
        structuredBinaryBlockEmbedding basis hh4 (m := 1) (assignmentTable i v) 0)
    (i : Fin nVars) :
    basis.repr
        (MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hhf
            (twoIndexInputGridBlocked C hmh hNF i q)) (A ⟨0, hl⟩))
        ⟨2, lt_of_lt_of_le (by decide) hh4⟩ =
      assignmentTable ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i) 2 := by
  have htwo : 2 < 4 := by decide
  have hEval' := hEval ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i)
  have hgrid :
      (fun q : Fin m => structuredBinaryBlockNode basis hhf
          (twoIndexInputGridBlocked C hmh hNF i q)) =
        (fun q : Fin m => structuredBinaryBlockNode basis hhf
          (fun k => twoIndexInputBlockBlocked C hmh hNF i (finProdFinEquiv (q, k)))) := rfl
  calc
    basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (twoIndexInputGridBlocked C hmh hNF i q)) (A ⟨0, hl⟩))
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩ =
        basis.repr
          (structuredBinaryBlockEmbedding basis hh4 (m := 1)
            (assignmentTable ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i)) 0)
          ⟨2, Nat.lt_of_lt_of_le htwo hh4⟩ := by
      exact congrArg (fun z : F => basis.repr z ⟨2, Nat.lt_of_lt_of_le htwo hh4⟩)
        (by rw [hgrid]; exact hEval')
    _ = assignmentTable ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i)
          (finProdFinEquiv (m := 1) (n := 4) (0, ⟨2, htwo⟩)) :=
      repr_structuredBinaryBlockEmbedding_apply basis hh4
        (h := 4) (m := 1)
        (assignmentTable ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i)) 0 ⟨2, htwo⟩
    _ = assignmentTable ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i) 2 := by
      apply congrArg (assignmentTable ⟨0, hl⟩ (twoIndexInputBlockBlocked C hmh hNF i))
      apply Fin.ext
      rfl

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex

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

variable {padCount : ℕ} [Fact (17 ≤ padCount)]

/-! ## The layer conjugation used in the Zero-Propagation test -/

/-- The corrected stage polynomial `P` with its variables cyclically shifted by
`⌊i/shiftHeight⌋ + 1` positions (the common layer shift of Equations (6)--(7)).  The verifier of
this formalization reads the globally relabeled table `Π ∘ S`, so the paper's exponent `⌊i/h⌋`
becomes `⌊i/h⌋ + 1`. -/
def layerConjugatedPolynomial
    {F : Type*} [CommSemiring F] {m l : ℕ} (shiftHeight : ℕ) (i : Fin l)
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.rename (⇑(cyclicShiftPerm m (i.1 / shiftHeight + 1))) P

theorem eval_layerConjugatedPolynomial
    {F : Type*} [CommSemiring F] {m l : ℕ} (shiftHeight : ℕ) (i : Fin l)
    (P : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (layerConjugatedPolynomial shiftHeight i P) =
      MvPolynomial.eval (rightCyclicShiftIterate (i.1 / shiftHeight + 1) x) P := by
  rw [layerConjugatedPolynomial, MvPolynomial.eval_rename,
    rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]

/-- Lemma 6.15 for a layer-conjugated corrected stage family.  If the conjugated stages obey
Equation (4) and the raw terminal stage vanishes everywhere, then the raw stage-zero polynomial
vanishes at every point of `H^m` (every blocked binary node name).  The final step uses that
cyclic coordinate shifts preserve `H^m`. -/
theorem correctedConjugatedPolynomialBase_zero_on_structuredCarrier
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (shiftHeight : ℕ)
    (P : Fin l → Fin (m + 1) → MvPolynomial (Fin m) F)
    (hterminal : ∀ i : Fin l, ∀ x : Fin m → F,
      MvPolynomial.eval x (P i (Fin.last m)) = 0)
    (hprop : ∀ (i : Fin l) (j : Fin m) (x : Fin m → F),
      MvPolynomial.eval x (layerConjugatedPolynomial shiftHeight i (P i j.succ)) =
        zeroPropagationNext (structuredHNodes basis hhf) j
          (fun y => MvPolynomial.eval y
            (layerConjugatedPolynomial shiftHeight i (P i j.castSucc))) x) :
    ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      MvPolynomial.eval
          (fun q => structuredBinaryBlockNode basis hhf (u q))
          (P i (0 : Fin (m + 1))) = 0 := by
  let Q : Fin l → Fin (m + 1) → MvPolynomial (Fin m) F :=
    fun i j => layerConjugatedPolynomial shiftHeight i (P i j)
  have hterminalQ : ∀ i : Fin l, ∀ x : Fin m → F,
      MvPolynomial.eval x (Q i (Fin.last m)) = 0 := by
    intro i x
    change MvPolynomial.eval x
      (layerConjugatedPolynomial shiftHeight i (P i (Fin.last m))) = 0
    rw [eval_layerConjugatedPolynomial]
    exact hterminal i _
  have hzeroQ := correctedPolynomialBase_zero_on_structuredCarrier basis hhf Q hterminalQ hprop
  intro i u
  let k := i.1 / shiftHeight + 1
  let u' : Fin m → Fin h → ZMod 2 := fun q => u (((finRotate m)^[k]) q)
  have hshift : leftCyclicShiftIterate k
        (fun q => structuredBinaryBlockNode basis hhf (u q)) =
      (fun q => structuredBinaryBlockNode basis hhf (u' q)) := by
    rw [leftCyclicShiftIterate_eq_comp]
    rfl
  have hz := hzeroQ i u'
  change MvPolynomial.eval
      (fun q => structuredBinaryBlockNode basis hhf (u' q))
      (layerConjugatedPolynomial shiftHeight i (P i (0 : Fin (m + 1)))) = 0 at hz
  rw [← hshift, eval_layerConjugatedPolynomial,
    rightCyclicShiftIterate_leftCyclicShiftIterate] at hz
  exact hz

set_option maxHeartbeats 2400000 in
/-- **The general-`m` legal-table input contradiction.**

The analogue of `structuredLegalTables_input_close_impossible_of_isFar` for node names in `m`
blocks of `h` bits.  A legal Structured-CktSAT table in this layout whose zero-layer
coordinate-`2` readback is `δ`-close to the implicit input contradicts the input's `δ`-farness from
the Circuit Value language. -/
theorem structuredLegalTablesBlocked_input_close_impossible_of_isFar
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {n f m h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hh : 0 < h)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (assignmentTable : Fin (5 * RouteDimension
        (padTranslatedCircuitOf X padCount)) →
      (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (A : Fin (5 * RouteDimension
        (padTranslatedCircuitOf X padCount)) →
      MvPolynomial (Fin m) F)
    (hEval : ∀ (i : Fin (5 * RouteDimension
        (padTranslatedCircuitOf X padCount)))
        (v : Fin (m * h) → ZMod 2),
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode basis hhf
            (fun k => v (finProdFinEquiv (q, k)))) (A i) =
        structuredBinaryBlockEmbedding basis hh4 (m := 1) (assignmentTable i v) 0)
    (hlegal : structuredCktSatLegal hm hh
        (show 0 < 5 * RouteDimension (padTranslatedCircuitOf X padCount) by
          have := padTranslatedCircuitOf_routeDimension_pos X padCount
          omega)
        (paddedFourGateRule (F := F))
        (canonicalFullGateTableBlocked (padTranslatedCircuitOf X padCount) hmh
          (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
        assignmentTable)
    (hinput : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (basis.repr
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode basis hhf
                (twoIndexInputGridBlocked
                  (padTranslatedCircuitOf X padCount) hmh
                  (padTranslatedCircuitOf_oneInputNodePerVar X padCount) i q))
                (A ⟨0, by
                  have hDpos := padTranslatedCircuitOf_routeDimension_pos X padCount
                  omega⟩))
            ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
      then 1 else 0) < δ) :
    False := by
  let D := padTranslatedCircuitOf X padCount
  let hN : 5 ≤ RouteDimension D := padTranslatedCircuitOf_routeDimension_ge_five X padCount
  let hNF : OneInputNodePerVar D := padTranslatedCircuitOf_oneInputNodePerVar X padCount
  have hDpos : 0 < RouteDimension D := by
    simpa [D] using padTranslatedCircuitOf_routeDimension_pos X padCount
  have hL : 0 < 5 * RouteDimension D := Nat.mul_pos (by decide) hDpos
  have htwoF : 2 < f := lt_of_lt_of_le (by decide) hh4
  let zeroLayer : Fin (5 * RouteDimension D) := ⟨0, hL⟩
  have hlegalZ : structuredCktSatLegal hm hh hL (paddedFourGateRule (F := ZMod 2))
      (canonicalFullGateTableBlocked D hmh hN) assignmentTable :=
    structuredCktSatLegal_paddedFourGateRule_zmodTwo (F := F) D hm hh hL _ _ hlegal
  rcases canonicalFullGateTableBlocked_reverse_witness D hm hh hmh hNF hN
      assignmentTable hlegalZ with ⟨σ, hσ, hread⟩
  have hcoord : ∀ i : Fin n,
      basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (twoIndexInputGridBlocked D hmh hNF i q)) (A zeroLayer))
          ⟨2, htwoF⟩ =
        assignmentTable zeroLayer (twoIndexInputBlockBlocked D hmh hNF i) 2 := by
    intro i
    exact correctedAssignmentBlocked_eval_input_coordinate_two D basis hh4 hhf hmh hNF
      assignmentTable A hL hEval i
  have hinput' : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (assignmentTable zeroLayer (twoIndexInputBlockBlocked D hmh hNF i) 2)
      then 1 else 0) < δ := by
    have hword :
        (fun i : Fin n =>
          if zmodTwoToBool
              (basis.repr
                (MvPolynomial.aeval
                    (fun q => structuredBinaryBlockNode basis hhf
                    (twoIndexInputGridBlocked D hmh hNF i q)) (A zeroLayer))
                ⟨2, htwoF⟩)
          then (1 : Fin 2) else 0) =
        (fun i : Fin n =>
          if zmodTwoToBool
              (assignmentTable zeroLayer (twoIndexInputBlockBlocked D hmh hNF i) 2)
          then (1 : Fin 2) else 0) := by
      funext i
      rw [hcoord i]
    have hinput'' : relativeDistance W (fun i : Fin n =>
        if zmodTwoToBool
            (basis.repr
              (MvPolynomial.aeval
                (fun q => structuredBinaryBlockNode basis hhf
                  (twoIndexInputGridBlocked D hmh hNF i q)) (A zeroLayer))
              ⟨2, htwoF⟩)
        then 1 else 0) < δ := by
      simpa [D, hNF, zeroLayer] using hinput
    have hdist := congrArg
      (fun w : Fin n → Fin 2 => relativeDistance W w < δ) hword
    exact hdist.mp hinput''
  have hσword : (fun i : Fin n => if σ i then (1 : Fin 2) else 0) =
      (fun i : Fin n =>
        if zmodTwoToBool
            (assignmentTable zeroLayer (twoIndexInputBlockBlocked D hmh hNF i) 2)
        then (1 : Fin 2) else 0) := by
    funext i
    rw [hread i]
  apply not_isFarFrom_circuitValue_of_padded_eval_close (padCount := padCount) hn X W δ σ hfar
  · exact hσ
  · have hclose := congrArg
      (fun w : Fin n → Fin 2 => relativeDistance W w < δ) hσword
    exact hclose.mpr hinput'

set_option maxHeartbeats 5000000 in
/-- **The all-good case of Lemma 8.8 at general ambient dimension.**

The analogue of `commonTwoIndex_correctedTables_allGood_input_impossible`.  If the corrected
polynomial tables `A`, `P` are `ε`-close to the given tables and violate *none* of the terminal,
conjugated Zero-Propagation and Edge alternatives, then the conjugated Lemma-6.15 ladder and the
raw stage-zero Edge identity assemble a legal Structured-CktSAT table for node names in `m` blocks
of `h` bits.  Its zero-layer input readback is a satisfying assignment of the padded circuit,
contradicting `δ`-farness of the implicit input. -/
theorem blockedGeneral_correctedTables_allGood_input_impossible
    {n f m h : ℕ} {ε : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hh : 0 < h)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (W : ImplicitInput n 1) (δ : ℝ)
    (hn : 0 < n)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (assignment : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → (Fin m → F) → F)
    (constraint : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → Fin (m + 1) → Fin 2 →
      (Fin m → F) → F)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F)
    (P : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → Fin (m + 1) → Fin 2 →
      MvPolynomial (Fin m) F)
    (hcloseA : ∀ i,
      relativeDistance (assignment i)
          (fun x => MvPolynomial.eval x (A i)) < ε)
    (hcloseP : ∀ i j b,
      relativeDistance (constraint i j b)
          (fun x => MvPolynomial.eval x (P i j b)) < ε)
    (hnotIdentity : ¬ ∃ i b,
      relativeDistance (constraint i (Fin.last m) b)
          (fun x => MvPolynomial.eval x (P i (Fin.last m) b)) ≤ ε ∧
        ∃ x, MvPolynomial.eval x (P i (Fin.last m) b) ≠ 0)
    (hnotZero : ¬ ∃ i j b,
      relativeDistance (constraint i j.succ b)
          (fun x => MvPolynomial.eval x (P i j.succ b)) ≤ ε ∧
        relativeDistance (constraint i j.castSucc b)
          (fun x => MvPolynomial.eval x (P i j.castSucc b)) ≤ ε ∧
        ¬ zeroPropagationEquation (structuredHNodes basis hhf) j
          (fun x => MvPolynomial.eval x
            (layerConjugatedPolynomial h i (P i j.castSucc b)))
          (fun x => MvPolynomial.eval x
            (layerConjugatedPolynomial h i (P i j.succ b))))
    (hnotEdge : ¬ ∃ i,
      relativeDistance (constraint i 0 0)
          (fun x => MvPolynomial.eval x (P i 0 0)) ≤ ε ∧
        relativeDistance (constraint i 0 1)
          (fun x => MvPolynomial.eval x (P i 0 1)) ≤ ε ∧
        relativeDistance (assignment i)
          (fun x => MvPolynomial.eval x (A i)) ≤ ε ∧
        relativeDistance (assignment (wrappedDeBruijnLayerSuccessor
            (padTranslatedCircuitOf_layerPos X padCount) i))
          (fun x => MvPolynomial.eval x
            (A (wrappedDeBruijnLayerSuccessor (padTranslatedCircuitOf_layerPos X padCount) i))) ≤ ε ∧
        ¬ ∀ x,
          (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
            structuredASConstraintValue basis hh4 hhf hm hh
              (padTranslatedCircuitOf_layerPos X padCount)
              (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
                (fun v : Fin 4 → ZMod 2 =>
                  structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
                (constantGateRule (F := F)))
              (structuredGateInterpolants basis hhf
                (canonicalConstantGateNodesOf hGateCard)
                (canonicalConstantGateTableBlocked
                  (padTranslatedCircuitOf X padCount) hmh
                  (padTranslatedCircuitOf_routeDimension_ge_five X padCount)))
              (fun j => A j) i x)
    (hinput : relativeDistance W (fun i : Fin n =>
      if zmodTwoToBool
          (basis.repr
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode basis hhf
                (twoIndexInputGridBlocked
                  (padTranslatedCircuitOf X padCount) hmh
                  (padTranslatedCircuitOf_oneInputNodePerVar X padCount) i q))
                (A ⟨0, by
                  have hDpos := padTranslatedCircuitOf_routeDimension_pos X padCount
                  omega⟩))
            ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
      then 1 else 0) < δ) :
    False := by
  let D := padTranslatedCircuitOf X padCount
  have hDpos : 0 < RouteDimension D := by
    simpa [D] using padTranslatedCircuitOf_routeDimension_pos X padCount
  have hL : 0 < 5 * RouteDimension D := Nat.mul_pos (by decide) hDpos
  have hterminal : ∀ i b x,
      MvPolynomial.eval x (P i (Fin.last m) b) = 0 := by
    apply terminalPolynomial_eval_eq_zero_of_not_identityAlternative
      (fun i b => constraint i (Fin.last m) b)
      (fun i b => P i (Fin.last m) b)
    · intro i b
      exact hcloseP i (Fin.last m) b
    · exact hnotIdentity
  have hprop : ∀ i j b, zeroPropagationEquation (structuredHNodes basis hhf) j
      (fun x => MvPolynomial.eval x
        (layerConjugatedPolynomial h i (P i j.castSucc b)))
      (fun x => MvPolynomial.eval x
        (layerConjugatedPolynomial h i (P i j.succ b))) := by
    intro i j b
    by_contra hfail
    apply hnotZero
    exact ⟨i, j, b, le_of_lt (hcloseP i j.succ b),
      le_of_lt (hcloseP i j.castSucc b), hfail⟩
  have hedge : ∀ (i : Fin (5 * RouteDimension D)) (x : Fin m → F),
      (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
        structuredASConstraintValue basis hh4 hhf hm hh hL
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked D hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount)))
          (fun j => A j) i x := by
    apply edgeIdentity_of_not_edgeAlternative
      (fun i b => constraint i 0 b) assignment
      (fun i b => P i 0 b) A (wrappedDeBruijnLayerSuccessor hL)
      (fun i x => structuredASConstraintValue basis hh4 hhf hm hh hL
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf
          (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked D hmh
            (padTranslatedCircuitOf_routeDimension_ge_five X padCount)))
        (fun j => A j) i x)
    · intro i b
      exact hcloseP i 0 b
    · exact hcloseA
    · simpa [D, hL] using hnotEdge
  have hzero₀ := correctedConjugatedPolynomialBase_zero_on_structuredCarrier
    basis hhf h (fun i j => P i j 0) (fun i x => hterminal i 0 x)
      (fun i j x => by
        simpa [zeroPropagationEquation, zeroPropagationNext] using hprop i j 0 x)
  have hzero₁ := correctedConjugatedPolynomialBase_zero_on_structuredCarrier
    basis hhf h (fun i j => P i j 1) (fun i x => hterminal i 1 x)
      (fun i j x => by
        simpa [zeroPropagationEquation, zeroPropagationNext] using hprop i j 1 x)
  have hzero : ∀ (i : Fin (5 * RouteDimension D)) (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue basis hh4 hhf hm hh hL
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked D hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount))) A i
          (fun q => structuredBinaryBlockNode basis hhf (u q)) = (0, 0) := by
    intro i u
    have hpair := hedge i (fun q => structuredBinaryBlockNode basis hhf (u q))
    have hpair' : ((0 : F), 0) =
        structuredASConstraintValue basis hh4 hhf hm hh hL
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked D hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount))) A i
          (fun q => structuredBinaryBlockNode basis hhf (u q)) := by
      simpa [hzero₀ i u, hzero₁ i u] using hpair
    exact hpair'.symm
  rcases structuredASWitness_implies_exists_structuredCktSatLegal_with_eval
      basis hh4 hhf hm hh hL
      (canonicalConstantGateNodesOf hGateCard)
      (canonicalConstantGateNodesOf_injective hGateCard)
      (constantGateRule (F := F))
      (canonicalConstantGateTableBlocked D hmh (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
      A hzero with ⟨assignmentTable, hEval, hlegal⟩
  have hlegalPadded : structuredCktSatLegal hm hh hL (paddedFourGateRule (F := F))
      (canonicalFullGateTableBlocked D hmh (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
      assignmentTable :=
    structuredCktSatLegal_paddedFourGateRule_of_constantGateRule (F := F) D hm hh hL _ _ hlegal
  exact structuredLegalTablesBlocked_input_close_impossible_of_isFar
    basis hh4 hhf hm hh X hmh W δ hn hfar assignmentTable A hEval hlegalPadded hinput

end

end
end PCP.BGHSV04
