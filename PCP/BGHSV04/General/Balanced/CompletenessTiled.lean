import PCP.BGHSV04.General.Balanced.CarrierTiled
import PCP.BGHSV04.General.Tiled.BlockedCompleteness
import PCP.BGHSV04.General.Balanced.Completeness

/-!
# Completeness of the fixed-width balanced general-`m` symbol verifier

The analogue of `PCP.BGHSV04.General.Balanced.Completeness` for the fixed-width slot type
`bundledPhysicalGeneralFullQuerySlotTiled`.  `accepts_of_slotPullback_surjective` applies
unchanged: the factorial-arity and balanced verifiers are slot pullbacks of the same slots at the
same accepting predicate, and the factorial-arity slot map is surjective.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section


/-! ### 1. The factorial-arity slot map is surjective -/

/-- Every fixed-width slot is read at least once by the factorial-arity verifier: the repetition
count `t = M !/N` is positive. -/
theorem bundledPhysicalGeneralFullFactorialSlotTiled_surjective (w : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) :
    Function.Surjective
      (bundledPhysicalGeneralFullFactorialSlotTiled w F h) := by
  classical
  have hspec := bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  have ht : 0 < factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountTiled w F h)
      (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) := by
    rcases Nat.eq_zero_or_pos (factorialQueryRepeat
      (bundledPhysicalGeneralFullQueryCountTiled w F h)
      (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)))
      with hz | hp
    · rw [hz, Nat.mul_zero] at hspec
      have hfac : 0 < factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) :=
        Nat.factorial_pos _
      omega
    · exact hp
  intro s
  refine ⟨Fin.cast hspec (finProdFinEquiv
    ((bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h) s,
      ⟨0, ht⟩)), ?_⟩
  simp [bundledPhysicalGeneralFullFactorialSlotTiled]

/-! ### 2. Completeness of the balanced general-`m` symbol verifier -/

set_option maxHeartbeats 1600000 in
/-- **Perfect completeness of the fixed-width balanced general-`m` symbol verifier.**

The balanced analogue of `blockedCanonical_bundledPhysicalGeneral_canonical_completenessTiled`,
obtained from it by `accepts_of_slotPullback_surjective`: both verifiers are slot pullbacks of the
same slots at the same accepting predicate, so the canonical proof accepted by one at every random
string is accepted by the other. -/
theorem blockedCanonical_bundledPhysicalGeneralBalanced_canonical_completenessTiled (w L : ℕ)
    {inputN f n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hh : 0 < h) (hn : 0 < inputN)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h = RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (σ : Fin inputN → Bool)
    (houtput : (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).eval σ
      (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).output = true)
    (hN : 5 ≤ RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree)
    (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
    (R : GeneralTestRandom F Y
      (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) n
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (commonTwoIndexLayerPos X)
      hn (blockedGeneralRawInputPoint basis hhf X hmh) hcard hbits h
      (structuredHNodes basis hhf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j))
      (bundledPhysicalEdgeBasisNudge
        (l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked
            (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh hN)))
      (blockedCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
      (blockedCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN)).accepts
      () σ
      (fun q => symbolBits (bundledPhysicalBinaryProof hcard h
        (blockedCanonicalRawAssignment basis hh4 hhf X hmh σ hN)
        (blockedCanonicalRawConstraint basis hh4 hhf hh X hmh hGateCard σ hN) q)) R := by
  classical
  have hfac := blockedCanonical_bundledPhysicalGeneral_canonical_completenessTiled w basis hh4
    hhf hh hn X hmh σ houtput hN hGateCard hcard hbits direction pivot hassignment hconstraint
    hdegree R
  rw [bundledPhysicalGeneralSymbolQueryVerifierTiled, symbolQueryLift_accepts_iff] at hfac
  rw [bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled, symbolQueryLift_accepts_iff]
  exact accepts_of_slotPullback_surjective _ _
    (bundledPhysicalGeneralFullQueryPositionTiled w hn direction pivot
      (structuredHNodes basis hhf) (blockedGeneralRawInputPoint basis hhf X hmh) R)
    (bundledPhysicalGeneralFullAcceptsTiled w basis hh4 (commonTwoIndexLayerPos X) hn
      (blockedGeneralRawInputPoint basis hhf X hmh) hbits h assignmentDegree constraintDegree
      degreeBound (structuredHNodes basis hhf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j)
      (bundledPhysicalEdgeLineFlag h
        (fun j => wrappedDeBruijnLayerSuccessor (commonTwoIndexLayerPos X) j))
      (bundledPhysicalEdgeBasisNudge
        (l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) basis hhf hh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTableBlocked
            (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh hN))) R)
    (bundledPhysicalGeneralFullFactorialSlotTiled w F (Fintype.card (Fin h → ZMod 2)))
    (bundledPhysicalGeneralFullBalancedSlotTiled w L F (Fintype.card (Fin h → ZMod 2)))
    R (fun _ => rfl) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    (bundledPhysicalGeneralFullFactorialSlotTiled_surjective w F
      (Fintype.card (Fin h → ZMod 2))) _ hfac

end

end
end PCP.BGHSV04
