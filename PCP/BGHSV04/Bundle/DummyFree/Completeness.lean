import PCP.BGHSV04.Bundle.PCPP.CompletenessRep
import PCP.BGHSV04.Bundle.DummyFree.Threshold

/-!
# The bundled §8.2/§8.3 PCP of proximity, without the dummy-padded weighting

`exists_bundledPhysicalShort_baseBinaryPCPPVerifier` is the dummy-free counterpart of the PCPP
of `PCP.BGHSV04.Bundle.PCPP.CompletenessRep`.
The binary verifier is the binary ECC lift of the bundled symbol verifier, with no
`exactWeightedMixedQueryVerifier` repeat layer, so its local view has no unconstrained dummy
positions and its two oracle masses are complementary (`bundledPhysicalShort_baseOracleShares`).
The §8.3 weighting is done by the base-slot parameter `rep`, which repeats only the Proximity
Test's own input queries, as in the paper's Remark 7.3.

Completeness is the one proved for the weighted verifier
(`bundledPhysicalShort_canonical_completenessRep`, with the canonical proof
`bundledPhysicalShortCanonicalBits`); the soundness threshold is
`bundledPhysicalShortBaseRobustThreshold`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The dummy-free binary query verifier: the bundled symbol verifier's binary ECC lift, with the
canonical augmented-proof relation.  Compare
`bundledPhysicalShortWeightedBinaryQueryVerifierRep`, which first inserts the `inputRepeat`/
`proofRepeat` blocks (and hence the dummy positions). -/
noncomputable def bundledPhysicalShortBaseBinaryQueryVerifier (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    QueryPCPVerifier Unit
      (K + binaryProofLength bundleBits (bundledProofLength F 1)) 1
      (binaryQueryCount bundleBits
        (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h)))
      (AlgebraicTestRandom F Y l 0 h pivot) := by
  let M := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let B := binaryProofQueryVerifier M hA
  exact
    { query := B.query
      acceptLocal := B.acceptLocal
      validProof := fun _ proof =>
        ∃ y : Fin K → Bool,
          ∃ π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool,
            proof = binaryAugmentedOracle y π }

/-- The dummy-free binary verifier accepts the augmented binary oracle of `(y, π)` at `r` exactly
when the bundled symbol verifier accepts `(y, π)` at `r`. -/
theorem bundledPhysicalShortBaseBinaryQueryVerifier_accepts_augmented_iff (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (bundledPhysicalShortBaseBinaryQueryVerifier (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hA
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).accepts () (binaryAugmentedOracle y π) r ↔
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint).accepts () y π r := by
  let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes direction
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let B := binaryProofQueryVerifier V hA
  change B.accepts () (binaryAugmentedOracle y π) r ↔ V.accepts () y π r
  exact binaryProofQueryVerifier_accepts_augmented_iff V hA () y π r

set_option maxHeartbeats 40000000 in
/-- **Dummy-free soundness bound.** Let `W` be `inputFarDelta`-far from the Circuit Value
language at `X`, and let `z` be a binary oracle whose input part is `W`. Under the parameter
conditions of the common case (field size, small-bias direction set, degree bounds,
`hparam`, `hproof_param`), the expected binary local distance to acceptance of the dummy-free
verifier is at least `bundledPhysicalShortBaseRobustThreshold`. -/
theorem bundledPhysicalShort_baseValidBinaryDistance_avg_ge_of_common (rep : ℕ) (hrep : 0 < rep)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta)
    (hn : 0 < n)
    (z : Fin (n + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    -- Hypotheses needed by `bundledPhysicalShort_baseBinaryDistance_avg_ge_of_fiveWay` beyond the
    -- common-case hypotheses above: the decoded tables `assignment` and `constraint` defining the
    -- query verifier, the bundle-alphabet size (`hcard`, `hcardEq`), `0 < bundleBits`, and the
    -- root/degree bound `constraintDegree / |F| ≤ ε`.
    (assignment : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hcardEq : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) = 2 ^ bundleBits) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let V := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
      (commonTwoIndexInputPoint_injective basis hBf hB X) hcard
      (by
        have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
        simpa using h1)
      (structuredHNodes basis hXf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
      (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
    bundledPhysicalShortBaseRobustThreshold rep n (Fintype.card (Fin hX → ZMod 2)) bundleBits F
        ε samplingDelta inputFarDelta ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        binaryLocalDistToAccept V hA () z r) := by
  classical
  dsimp only
  let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  have hbits : 2 ≤ 2 ^ bundleBits := by
    have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
    simpa using h1
  exact bundledPhysicalShort_baseBinaryDistance_avg_ge_of_fiveWay (rep := rep) (hrep := hrep)
    basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hcardEq hbits hn hA
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon)
    assignment constraint z hdir hsamplingDelta hinput_lt hroot
    (fun r => bundledPhysicalAlgebraicVerifier_acceptLocal_nonempty hcard direction pivot
      assignmentDegree constraintDegree (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
      (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint r)
    (fun assignment' constraint' =>
      bundledPhysicalShort_sixWayCase_of_common basis hh4 hBf hB hGateCardCommon X W hfar hn
        z hinputZ direction pivot hdir hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one
        hdegree_param hcardRepair hassignRepair hparam hproof_param hresDegree₀ hresDegree₁
        assignment' constraint')

set_option maxHeartbeats 60000000 in
/-- **The dummy-free bundled PCPP.** For every `rho` at most
`bundledPhysicalShortBaseRobustThreshold`, under the parameter conditions of the common case and
the degree conditions of the canonical proof, there is a PCPP verifier for the Circuit Value
language at `X` with proximity `inputFarDelta` and soundness error `1 - rho`, which has expected
robustness `rho` (`RobustSoundness rho`) and a nonempty accepting set at every random string. -/
theorem exists_bundledPhysicalShort_baseBinaryPCPPVerifier (rep : ℕ) (hrep : 0 < rep)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (hn : 0 < n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) = 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree : 1 * Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hrepairDegree : 1 * Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        (j : ℕ) * (Fintype.card
          (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) - 1) ≤
        constraintDegree)
    (hthreshold : rho ≤ bundledPhysicalShortBaseRobustThreshold rep n
      (Fintype.card (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      bundleBits F ε samplingDelta inputFarDelta) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F
            (Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)))))
        (AlgebraicTestRandom F Y
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
          (Fintype.card
            (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho ∧
        ∀ (R : AlgebraicTestRandom F Y
            (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
            (Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)) pivot),
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal () R w} := by
  classical
  set D := inputPaddedTranslatedCircuit X.2.1 X.1.2 with hD
  set hX := RouteDimension D with hXdef
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  have hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  have hN : 5 ≤ hX := commonTwoIndexRouteDimension_ge_five X
  have hNF : OneInputNodePerVar D := commonTwoIndexOneInputNodePerVar X
  have hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  have hbits : 2 ≤ 2 ^ bundleBits := by
    have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
    simpa using h1
  have : Nonempty (AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot) :=
    algebraicTestRandom_zero_nonempty pivot hlX
  let MV := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  let WV := MV
  let Q := bundledPhysicalShortBaseBinaryQueryVerifier (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  -- The expected-robustness bound, shared by `soundness` and `RobustSoundness`.
  have hdist : ∀ (W : ImplicitInput n 1),
      IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta →
      ∀ π : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin (2 ^ 1),
      rho ≤ Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        binaryLocalDistToAccept WV hA () (combineProof W π) r) := by
    intro W hfar π
    have hinputZ : ∀ i : Fin n,
        eccBoolToFinTwo (binaryExtractInput (combineProof W π) i) = W i := by
      intro i
      unfold binaryExtractInput combineProof
      rw [Fin.append_left]
      simp
    have hbound := bundledPhysicalShort_baseValidBinaryDistance_avg_ge_of_common (rep := rep) (hrep := hrep)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) (repairDegree := repairDegree)
      basis hh4 hBf hB hGateCardCommon X W hfar hn (combineProof W π) hinputZ direction pivot
      hdir hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair
      hassignRepair hparam hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hA
      hroot hcardEq
    exact le_trans hthreshold (by simpa [MV, WV] using hbound)
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_, ?_⟩
  · intro _ W hW
    have hσ : ∀ i : Fin n, eccBoolToFinTwo (eccFinTwoToBool (W i)) = W i := by
      intro i
      simp
    have hdec : ∀ j : Fin (2 ^ 1), eccFinTwoToBool j = decide (j = 1) := by decide
    have hsat : X.2.1.satByInput
        (fun i => (fun j => eccFinTwoToBool (W j)) (Fin.castLE X.1.2 i)) := by
      refine cast (congrArg _ ?_) hW
      funext i
      exact (hdec (W (Fin.castLE X.1.2 i))).symm
    have hDval : D.eval (fun j => eccFinTwoToBool (W j)) D.output = true := by
      calc
        D.eval (fun j => eccFinTwoToBool (W j)) D.output =
            X.2.1.value
              (fun i => (fun j => eccFinTwoToBool (W j)) (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa [hD] using
            (inputPaddedTranslatedCircuit_eval_of_input X.2.1 X.1.2
              (fun j => eccFinTwoToBool (W j)))
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit D).eval (fun j => eccFinTwoToBool (W j))
        (fanoutCircuit D).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F 1)
      (bundledPhysicalShortCanonicalBits hcard
        (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
        (bundledCanonicalConstraint D basis hh4 hXf hGateCard
          (fun j => eccFinTwoToBool (W j)) hN)), ?_⟩
    intro R
    have hsymbol := bundledPhysicalShort_canonical_completenessRep (rep := rep) (hrep := hrep) D basis hh4 hXf hNF hN
      (fun j => eccFinTwoToBool (W j)) houtput hGateCard hcard hbits direction pivot
      hassignmentDegree hrepairDegree hconstraintDegree assignment constraint R
    have hacc :=
      (bundledPhysicalShortBaseBinaryQueryVerifier_accepts_augmented_iff (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA
        (structuredHNodes basis hXf) direction pivot
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
        (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
        (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
        (fun j => eccFinTwoToBool (W j))
        (bundledPhysicalShortCanonicalBits hcard
          (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
          (bundledCanonicalConstraint D basis hh4 hXf hGateCard
            (fun j => eccFinTwoToBool (W j)) hN)) R).2 hsymbol
    have horacle : binaryAugmentedOracle (fun j => eccFinTwoToBool (W j))
          (bundledPhysicalShortCanonicalBits hcard
            (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
            (bundledCanonicalConstraint D basis hh4 hXf hGateCard
              (fun j => eccFinTwoToBool (W j)) hN)) =
        combineProof W (augmentedBinaryProof bundleBits (bundledProofLength F 1)
          (bundledPhysicalShortCanonicalBits hcard
            (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
            (bundledCanonicalConstraint D basis hh4 hXf hGateCard
              (fun j => eccFinTwoToBool (W j)) hN))) := by
      funext q
      induction q using Fin.addCases with
      | left i => simp [binaryAugmentedOracle, combineProof]
      | right j => simp [binaryAugmentedOracle, combineProof]
    rw [horacle] at hacc
    exact hacc
  · rintro ⟨⟩ W hfar π
    exact binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
      (V := WV) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π
  · -- Every local accepting set is nonempty: the algebraic verifier accepts some local view, hence
    -- so does the bundled symbol verifier, hence so does its binary ECC lift.
    intro R
    refine binaryAcceptLocal_nonempty_of_mixed_nonempty MV hA () R ?_
    obtain ⟨cand, hcand⟩ :=
      bundledPhysicalShort_exactWeightedAcceptingBaseCandidates_nonempty_of_physicalRep
        (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits
        (structuredHNodes basis hXf) direction pivot
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
        (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
        (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
        (fun r => bundledPhysicalAlgebraicVerifier_acceptLocal_nonempty hcard direction pivot
          assignmentDegree constraintDegree (structuredHNodes basis hXf)
          (fun j => wrappedDeBruijnLayerSuccessor hlX j)
          (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
          (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
          (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
          (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint r) R
    exact ⟨cand, by simpa [exactWeightedAcceptingBaseCandidates, MV] using hcand⟩

end

end
end PCP.BGHSV04
