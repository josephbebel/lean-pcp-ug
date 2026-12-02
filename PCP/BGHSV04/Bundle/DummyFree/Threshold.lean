import PCP.BGHSV04.Bundle.DummyFree.Branch

/-!
# The robustness threshold of the bundled verifier without dummy padding

This file defines `bundledPhysicalShortBaseRobustThreshold` and proves that it lower-bounds the
expected binary distance to acceptance of the bundled verifier
`bundledPhysicalShortSymbolQueryVerifierRep` (§8.2–8.3 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*).

The threshold is the counterpart of `bundledPhysicalShortWeightedRobustThresholdValidRep` for the
local view without dummy-padded repetition blocks. Its branches are the §8.2 case alternatives,
each scaled by the share of the local view that its oracle occupies:

```
proof share = (Aalg + |F|)/N,   input share = rep·K/N,   N = Aalg + |F| + rep·K.
```

The two shares are complementary. The input branch contains the arm
`rep·K/N · (δ - samplingDelta/324)`, which tends to `δ - samplingDelta/324` as `rep` grows, while
the proof branches only lose the factor `(Aalg + |F|)/N = 1 - rep·K/N`: one parameter and one
factor of `γ`, as in the paper's Remark 7.3. By contrast,
`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta` shows that the
dummy-padded weighting loses a factor `γ²`.

## Main results

* `bundledPhysicalShort_baseValidGlobal_binaryDistance_avg_ge_of_case`: the bound for a binary
  proof that decodes to a valid bundled proof table.
* `bundledPhysicalShort_baseBinaryDistance_avg_ge_of_fiveWay`: the bound for every binary proof,
  when the bundle alphabet has exactly `2 ^ bundleBits` symbols.
-/

namespace PCP.BGHSV04
section

open PCP
open MixedQueryPCPVerifier
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-- The number of proof-side positions in the bundled base local view, as a real number: the
algebraic query slots plus the `|F|` points of the low-degree line. -/
abbrev baseProofCardDen (h : ℕ) (F : Type) [Field F] [Fintype F] : ℝ :=
  ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)

/-- The total number of positions in the bundled base local view, as a real number: the
proof-side positions plus the `rep`-fold repeated Proximity input slot of size `K`. At ambient
dimension one this is the exact size of the local view (`bundledPhysicalShort_baseOracleShares`). -/
abbrev baseQueryCardDen (rep K h : ℕ) (F : Type) [Field F] [Fintype F] : ℝ :=
  ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * K : ℕ) : ℝ)

/-- **The five-way robustness threshold without dummy padding.** It is the minimum of five
terms. The four algebraic branches are `spielmanRobustFactor bundleBits · |F| · κ / N` for the §8.2
branch masses `κ = 8ε`, `1 - 9ε`, `(1 - 19ε)/2` (zero propagation, written over the
zero-propagation query index) and `(1 - 41ε)/5`, where `N = baseQueryCardDen rep K h F`. The
Claim-8.5 input branch is the minimum of a proof arm (the low-degree line's mass `1/2`, scaled by
the proof share and `spielmanRobustFactor bundleBits`) and the input arm
`rep·K/N · (inputFarDelta - samplingDelta/324) · (1 - samplingDelta/3)`; the input arm pays no
error-correcting-code factor. -/
def bundledPhysicalShortBaseRobustThreshold (rep K h bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  min
    (spielmanRobustFactor bundleBits *
      (((Fintype.card F : ℝ) * (8 * ε)) / baseQueryCardDen rep K h F))
    (min
      (spielmanRobustFactor bundleBits *
        (((Fintype.card F : ℝ) * (1 - 9 * ε)) / baseQueryCardDen rep K h F))
      (min
        (spielmanRobustFactor bundleBits *
          (((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
            (((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
                ((1 - 19 * ε) / 2))) / baseQueryCardDen rep K h F))
        (min
          (spielmanRobustFactor bundleBits *
            (((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)) / baseQueryCardDen rep K h F))
          (min
            (spielmanRobustFactor bundleBits *
              (baseProofCardDen h F / baseQueryCardDen rep K h F *
                ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))))
            (((rep * K : ℕ) : ℝ) / baseQueryCardDen rep K h F *
              (inputFarDelta - samplingDelta / 324)) *
            (1 - samplingDelta / 3)))))

set_option maxHeartbeats 40000000 in
/-- **The five-way bound, for a binary proof that decodes to a valid bundled proof table.**

If the binary proof `z` decodes at every point to the symbol of the bundled field oracle of
`assignment` and `constraint`, every algebraic local test has an accepting view, and the §8.2 case
hypothesis `bundledPhysicalShortSixWayCaseRep` holds, then
`bundledPhysicalShortBaseRobustThreshold` is at most the expected binary distance to acceptance of
`bundledPhysicalShortSymbolQueryVerifierRep` on `z`. This is the counterpart of
`bundledPhysicalShort_validGlobal_weightedBinaryDistance_avg_ge_of_sixWayRep` for the verifier
without dummy padding: the case analysis is the same, and only the transfers from oracle distance
to local-view distance use the shares of `bundledPhysicalShort_baseOracleShares`. -/
theorem bundledPhysicalShort_baseValidGlobal_binaryDistance_avg_ge_of_case (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle 1 assignment constraint x = decodedAt x)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (hcase : bundledPhysicalShortSixWayCaseRep
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (bundleBits := bundleBits) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hl assignmentPoint nodes direction pivot nextLayer edgeNudge
      edgeRule₀ edgeRule₁ assignment constraint decodedAt z) :
    bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta inputFarDelta ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r) := by
  classical
  have hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).Nonempty :=
    fun r => bundledPhysicalShort_exactWeightedAcceptingBaseCandidates_nonempty_of_physicalRep
      (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      hCphysical r
  have hthLow : bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta
      inputFarDelta ≤ spielmanRobustFactor bundleBits *
        (((Fintype.card F : ℝ) * (8 * ε)) / baseQueryCardDen rep K h F) := min_le_left _ _
  have hthTerminal : bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta
      inputFarDelta ≤ spielmanRobustFactor bundleBits *
        (((Fintype.card F : ℝ) * (1 - 9 * ε)) / baseQueryCardDen rep K h F) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hthZero : bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta
      inputFarDelta ≤ spielmanRobustFactor bundleBits *
        (((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 *
          (((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
              ((1 - 19 * ε) / 2))) / baseQueryCardDen rep K h F) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hthEdge : bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta
      inputFarDelta ≤ spielmanRobustFactor bundleBits *
        (((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)) / baseQueryCardDen rep K h F) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hthInput : bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta
      inputFarDelta ≤
      min
        (spielmanRobustFactor bundleBits *
          (baseProofCardDen h F / baseQueryCardDen rep K h F *
            ((Fintype.card F : ℝ) / baseProofCardDen h F * (1 / 2 : ℝ))))
        (((rep * K : ℕ) : ℝ) / baseQueryCardDen rep K h F *
          (inputFarDelta - samplingDelta / 324)) *
        (1 - samplingDelta / 3) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hfieldMass : ∀ (i : Fin l) (b : Fin 2) (r : AlgebraicTestRandom F Y l 0 h pivot),
      let dLow : ℝ := distanceToCode
        (bundledLowDegreeCode (F := F) (l := l) (m := 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
        (fun t : F => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))
      let dEdge : ℝ := distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))
      let dZero : ℝ := distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes w}
        (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
      let dIdentity : ℝ := distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b))
      let branchMass : ℝ :=
        (Fintype.card F : ℝ) * dLow +
          (Fintype.card F : ℝ) * dEdge +
          (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero +
          (Fintype.card F : ℝ) * dIdentity
      branchMass ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)) := by
    intro i b r
    have hCfield :
        (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty := by
      rcases hCphysical r with ⟨w, hw⟩
      change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
        nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r (fun q => w (Fintype.equivFin _ q)) at hw
      rcases hw with ⟨bundleView, hdecode, hfield⟩
      exact ⟨bundleView, hfield⟩
    exact bundledPhysicalAlgebraicFieldDistance_ge_componentBranch_sum
      pivot assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ r i b hCfield
      (fun q => decodedAt
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
  rcases hcase with hphysCase | hinputCase
  · obtain ⟨A, P, hdegree, hbranch⟩ := hphysCase
    obtain ⟨i, b, hselector⟩ :=
      bundledPhysicalAlgebraicVerifier_componentBranchMass_avg_ge_of_corrected_alternatives
        (F := F) (Y := Y) (l := l) (h := h) (d := constraintDegree) (ε := ε)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        hl direction pivot hdir assignment constraint nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ A P hdegree hbranch hroot decodedAt hphysical
    let dLow : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        (bundledLowDegreeCode (F := F) (l := l) (m := 1)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
        (fun t : F => decodedAt
          (bundledPhysicalAlgebraicPoint direction pivot nodes r
            (Sum.inl t)))
    let dEdge : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inl
                (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1))
    let dZero : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode
        {w : zeroPropagationQueryIndex F h → F |
          algebraicZeroPropagationAccepts constraintDegree nodes w}
        (bundledPhysicalAlgebraicZeroComponentProjection pivot r i b
          (fun q => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inl q))))))
    let dIdentity : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => decodedAt
            (bundledPhysicalAlgebraicPoint direction pivot nodes r
              (Sum.inr (Sum.inr (Sum.inr t))))
          (constraintSlot i (Fin.last 1) b))
    let branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r =>
      (Fintype.card F : ℝ) * dLow r +
        (Fintype.card F : ℝ) * dEdge r +
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2 * dZero r +
        (Fintype.card F : ℝ) * dIdentity r
    have hbranchMass :
        ((Fintype.card F : ℝ) * (8 * ε) ≤ Probability.avg branchMass ∨
          (Fintype.card F : ℝ) *
              (1 - 9 * ε) ≤
            Probability.avg branchMass ∨
          ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
              (((Fintype.card (Fin 2 × F) : ℝ) /
                  (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
                ((1 - 19 * ε) / 2)) ≤ Probability.avg branchMass ∨
          (Fintype.card F : ℝ) *
              ((1 - 41 * ε) / 5) ≤
            Probability.avg branchMass) := by
      simpa [branchMass, dLow, dEdge, dZero, dIdentity] using hselector
    have hproof := bundledPhysicalShort_baseProofDistance_avg_ge_of_branchMass (rep := rep)
      (hrep := hrep) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hl assignmentPoint hinj hcard hbits hA nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z hdir decodedAt hdecodeAt
      branchMass (hfieldMass i b) hC
      (lowLower := (Fintype.card F : ℝ) * (8 * ε))
      (terminalLower := (Fintype.card F : ℝ) * (1 - 9 * ε))
      (zeroLower := ((Fintype.card (zeroPropagationQueryIndex F h) : ℝ) / 2) *
        (((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
          ((1 - 19 * ε) / 2)))
      (edgeLower := (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)) hbranchMass
    rcases hproof with hlow | hproof
    · exact hthLow.trans hlow
    · rcases hproof with hterminal | hproof
      · exact hthTerminal.trans hterminal
      · rcases hproof with hzero | hedge
        · exact hthZero.trans hzero
        · exact hthEdge.trans hedge
  · obtain ⟨correctedWord, _hfar, _hhalf, good, hgood, _hdensity, p₀, hcorrected, hrepair⟩ :=
      hinputCase
    refine hthInput.trans ?_
    exact bundledPhysicalShort_baseGoodLine_distance_avg_ge (rep := rep) (hrep := hrep)
      (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hK hA nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z
      correctedWord hdir hsamplingDelta hinput_lt good hgood decodedAt hdecodeAt p₀
      hcorrected hrepair hC

set_option maxHeartbeats 40000000 in
/-- **The five-way robustness bound.** When the bundle alphabet has exactly `2 ^ bundleBits`
symbols (`hcardEq`), the case hypothesis `bundledPhysicalShortSixWayCaseRep` for every decoded
assignment and constraint table implies that `bundledPhysicalShortBaseRobustThreshold` is at most
the expected binary distance to acceptance of `bundledPhysicalShortSymbolQueryVerifierRep` on
every binary proof `z`.

This is the counterpart of `bundledPhysicalShort_weightedBinaryDistance_avg_ge_of_fiveWayRep`.
Since the alphabet fills all of `Fin (2 ^ bundleBits)`, the binary proof table always decodes to a
valid bundle symbol (`bundledProof_no_invalid_symbol_of_card_eq`), so the malformed-symbol branch of
the six-way threshold `bundledPhysicalShortWeightedRobustThresholdValidRep` does not occur. -/
theorem bundledPhysicalShort_baseBinaryDistance_avg_ge_of_fiveWay (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card (bundledProofAlphabet F l 1) = 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K)
    (hA : 0 < bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hCphysical : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).acceptLocal () r w}).Nonempty)
    (hcase : ∀ (assignment' : Fin l → (Fin 1 → F) → F)
      (constraint' : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F),
      bundledPhysicalShortSixWayCaseRep
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (bundleBits := bundleBits) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hl assignmentPoint nodes direction pivot nextLayer edgeNudge
        edgeRule₀ edgeRule₁ assignment' constraint'
        (fun x => bundledPhysicalFieldOracle 1 assignment' constraint' x) z) :
    bundledPhysicalShortBaseRobustThreshold rep K h bundleBits F ε samplingDelta inputFarDelta ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r) := by
  classical
  let rawProof : Fin (bundledProofLength F 1) → Fin (2 ^ bundleBits) := fun p =>
    Fin.ofBits (binaryDecodedProofNearest
      (zeroInputBinaryProof (fun q => z (Fin.natAdd K q))) p)
  rcases bundledPhysicalProof_unbundle_or_invalid hcard 1 rawProof with hbad | hvalid
  · exact absurd hbad (bundledProof_no_invalid_symbol_of_card_eq hcardEq rawProof)
  · rcases hvalid with ⟨assignment', constraint', hdecode, _hencode⟩
    have hdecodeAt : ∀ x,
        fieldSymbolDecode (F := bundledProofAlphabet F l 1)
          (Fin.ofBits (binaryDecodedProofNearest
            (zeroInputBinaryProof (fun q => z (Fin.natAdd K q)))
            (bundledProofPosition x))) =
          some (bundledPhysicalFieldOracle 1 assignment' constraint' x) := by
      intro x
      simpa [rawProof] using hdecode x
    have hCphysical' : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
        ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment' constraint').acceptLocal () r w}).Nonempty := by
      intro r
      simpa [bundledPhysicalAlgebraicVerifier] using hCphysical r
    have hvalidBound := bundledPhysicalShort_baseValidGlobal_binaryDistance_avg_ge_of_case
      (rep := rep) (hrep := hrep) (ε := ε) (samplingDelta := samplingDelta)
      (inputFarDelta := inputFarDelta) (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hl assignmentPoint hinj hcard hbits hK hA nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment' constraint' z hdir hsamplingDelta
      hinput_lt hroot (fun x => bundledPhysicalFieldOracle 1 assignment' constraint' x)
      hdecodeAt (fun _ => rfl) hCphysical' (hcase assignment' constraint')
    have hVeq :
        bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment'
            constraint' =
          bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint := rfl
    rw [hVeq] at hvalidBound
    exact hvalidBound

end

end
end PCP.BGHSV04
