import PCP.BGHSV04.Fanout.PaddedStructured
import PCP.BGHSV04.Fanout.Completeness

/-!
# Circuit Value completeness for the padded two-index verifier

This file specializes the `m = 1` completeness theorem for the two-index short-query test verifier
to Circuit Value instances (`exists_circuitValue_twoIndex_shortQueryTestVerifier_completeness`).
An input `y` in the Circuit Value language is converted into a satisfying assignment of the lifted,
normalized and constant-padded circuit `inputPaddedTranslatedCircuit`. The field, degree and
randomness parameters are hypotheses of the statement.
-/

namespace PCP.BGHSV04.TwoIndex

open PCP
open PCP.MRLowDegree
open PCP.BGHSV04

namespace StraightLineBridge

open CircuitNormalization
open CircuitPadding
open FanoutCircuit
open FanoutRoute

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Completeness for Circuit Value instances: under the field-size and degree hypotheses, if `y` is
in the Circuit Value language for `X`, there are injective gate nodes, a gate table and a proof
whose input part is `y` such that the two-index short-query test verifier for
`inputPaddedTranslatedCircuit X`, with edge rules interpolated from these gate nodes and gate
table, accepts the proof on every random string `r`. -/
theorem exists_circuitValue_twoIndex_shortQueryTestVerifier_completeness
    {n : ℕ} (X : CircuitValueInput n)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hh : RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (hGateCard : Fintype.card (PaddedGateOf
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        else
          ((Fintype.card (PaddedGateOf
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)) - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) - 1) ≤ constraintDegree)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y) :
    ∃ gateNodes : PaddedGateOf (inputPaddedTranslatedCircuit X.2.1 X.1.2) → F,
      Set.InjOn gateNodes
        (Set.univ : Set (PaddedGateOf (inputPaddedTranslatedCircuit X.2.1 X.1.2))) ∧
      ∃ gateTable : Fin (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
          (Fin (1 * RouteDimension
            (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) →
            PaddedGateOf (inputPaddedTranslatedCircuit X.2.1 X.1.2),
        ∃ proof : Fin (n + proofOracleLength F
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) →
            Fin (2 ^ answerBits),
          (∀ i : Fin n,
            proof (Fin.castAdd (proofOracleLength F
              (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) i) =
              Fin.castLE hbits (y i)) ∧
          (∀ r, (shortQueryTestVerifier
            (by
              exact Nat.mul_pos (by decide)
                (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2))
            basis hh4
            (twoIndexInputLocation
              (inputPaddedTranslatedCircuit X.2.1 X.1.2) basis hh
              (inputPaddedTranslatedCircuit_oneInputNodePerVar X.2.1 X.1.2))
            (twoIndexInputLocation_injective
              (inputPaddedTranslatedCircuit X.2.1 X.1.2) basis hh
              (inputPaddedTranslatedCircuit_oneInputNodePerVar X.2.1 X.1.2))
            hbits assignmentDegree constraintDegree degreeBound direction pivot
            (structuredHNodes basis hh)
            (fun j => wrappedDeBruijnLayerSuccessor
              (by
                exact Nat.mul_pos (by decide)
                  (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)) j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0)
              (inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2) j.1 x)
            (structuredEdgeRule₀ basis hh4)
            (structuredEdgeRule₁
              (gateRuleInterpolate gateNodes
                (fun v : Fin 4 → ZMod 2 =>
                  structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
                (paddedFourGateRule (F := F)))
              (structuredGateInterpolants basis hh gateNodes gateTable))).accepts () proof r) := by
  let D : Circuit (n + (X.2.1.numVars + 2) + routePadCount X.2.1 X.1.2) n :=
    inputPaddedTranslatedCircuit X.2.1 X.1.2
  let σ : Fin n → Bool := fun i => decide (y i = 1)
  change X.2.1.satByInput
    (fun i => decide (y (Fin.castLE X.1.2 i) = 1)) at hy
  have hD : D.eval σ D.output = true := by
    calc
      D.eval σ D.output = X.2.1.value
          (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
        simpa [D] using
          (inputPaddedTranslatedCircuit_eval_of_input X.2.1 X.1.2 σ)
      _ = true := by
        simpa [σ, PCP.Circuit.satByInput] using hy
  have hNF : OneInputNodePerVar D :=
    inputPaddedTranslatedCircuit_oneInputNodePerVar X.2.1 X.1.2
  have hN : 5 ≤ RouteDimension D :=
    inputPaddedTranslatedCircuit_routeDimension_ge_five X.2.1 X.1.2
  rcases twoIndex_shortQueryTestVerifier_completeness_of_assignment
      (C := D) basis hh4 hh hNF hN σ hD hGateCard hbits direction pivot hcard hassignment
      hdegree hconstraint with
    ⟨gateNodes, hgate, gateTable, proof, hproof, haccept⟩
  refine ⟨gateNodes, hgate, gateTable, proof, ?_, ?_⟩
  · intro i
    calc
      proof (Fin.castAdd (proofOracleLength F (5 * RouteDimension D) 1) i) =
          binarySymbolEncode hbits (if σ i then 1 else 0) := hproof i
      _ = Fin.castLE hbits (y i) := by
        have hyval : (y i).val = 0 ∨ (y i).val = 1 := by omega
        rcases hyval with hzero | hone
        · have hzero' : y i = 0 := Fin.ext hzero
          simp [binarySymbolEncode, σ, hzero']
        · have hone' : y i = 1 := Fin.ext hone
          simp [binarySymbolEncode, σ, hone']
  · intro r
    simpa [D] using haccept r

end

end StraightLineBridge

end PCP.BGHSV04.TwoIndex
