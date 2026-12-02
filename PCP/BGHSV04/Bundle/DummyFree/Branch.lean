import PCP.BGHSV04.Bundle.DummyFree.Share

/-!
# Dummy-free §8.3 case bounds for the bundled verifier

This file proves the case bounds of `PCP.BGHSV04.Bundle.PCPP.WeightedRep` for the bundled
verifier without repeat blocks, and hence without dummy positions
(`bundledPhysicalShortSymbolQueryVerifierRep`, whose input slots are repeated `rep` times).
Write `Aalg = |bundledPhysicalAlgebraicQuerySlot F h|` for the number of algebraic-test slots and
`N = Aalg + |F| + rep·K` for the query count of the unrepeated local view.

The §8.2 bounds carry over unchanged: `weightedProofRelativeDistance` and
`weightedInputRelativeDistance` do not depend on `(inputRepeat, proofRepeat)`, so the pointwise
case theorems of `PCP.BGHSV04.Bundle.PCPP.WeightedRep` apply at `inputRepeat = proofRepeat = 1`,
where the active positions are exactly the proof/input base positions. What differs is the
*share* by which each relative distance is multiplied when it is transferred to the whole local
view: `(Aalg + |F|)/N` and `rep·K/N`, which sum to `1`
(`bundledPhysicalShort_baseOracleShares`), instead of `(1-A)(1-B)` and `A·B`.

## Main results

* `bundledPhysicalShort_baseProofDistance_avg_ge_of_fieldMass`: the proof case;
* `bundledPhysicalShort_baseProofDistance_avg_ge_of_branchMass`: the four algebraic
  alternatives of §8.2;
* `bundledPhysicalShort_baseGoodLine_distance_avg_ge`: the input case (Claim 8.5).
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

set_option maxHeartbeats 8000000 in
/-- **The dummy-free proof case.**  If, at every random string `r`, `branchMass r` is at most
`Aalg` times the distance of the decoded algebraic view to the algebraic accepting code, then
`spielmanRobustFactor bundleBits · E_r[branchMass r / N]` is at most the expected binary local
distance to acceptance, with `N = Aalg + |F| + rep·K`. In other words the proof-oracle bound
`branchMass / (Aalg + |F|)` is multiplied by the proof share `(Aalg + |F|)/N` and one
`spielmanRobustFactor`. -/
theorem bundledPhysicalShort_baseProofDistance_avg_ge_of_fieldMass (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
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
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ)
    (hfieldMass : ∀ r,
      branchMass r ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)))
    (hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).Nonempty) :
    spielmanRobustFactor bundleBits *
        Probability.avg (fun r =>
          branchMass r /
            ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
              rep * K : ℕ) : ℝ)) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r) := by
  classical
  set Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVsym
  set cardDen : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)
    with hcardDen
  set fullDen : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * K : ℕ) : ℝ)
    with hfullDen
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) :=
    Nat.factorial_pos _
  have hden : 0 < cardDen := by
    rw [hcardDen]
    have : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast this
  have hdecode : ∀ (r : AlgebraicTestRandom F Y l 0 h pivot)
      (q : bundledPhysicalAlgebraicQuerySlot F h),
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        ((Fin.append
          (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
          (bundledPhysicalShortQueryPositionRep (rep := rep) direction pivot nodes
            assignmentPoint r (Sum.inl q))) =
        some (decodedAt
          (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)) := by
    intro r q
    have hq := hdecodeAt (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)
    simpa [bundledPhysicalShortQueryPositionRep, bundledPhysicalAlgebraicQueryPosition,
      zeroInputBinaryProof, binaryDecodedProofNearest] using hq
  have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      spielmanRobustFactor bundleBits * (branchMass r / fullDen) ≤
        binaryLocalDistToAccept Vsym hA () z r := by
    intro r
    have hshares := bundledPhysicalShort_baseOracleShares (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (K := K) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
      (hdir r.lowLine)
    have hPcard : (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () r).card =
        1 * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
          (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
            assignmentPoint r)) *
          (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F) :=
      bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
        (inputRepeat := 1) (proofRepeat := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
    have ht : 0 < factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
        (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
          assignmentPoint r)) := by
      have hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep)
        direction pivot assignmentPoint r hinj
      have hprod : 0 < Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
          assignmentPoint r) *
          factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
            (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
              assignmentPoint r)) := by
        rw [hRepeat]; exact hQ
      exact Nat.pos_of_mul_pos_left hprod
    have hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () r).card := by
      rw [hPcard, one_mul]
      refine Nat.mul_pos ht ?_
      have := Fintype.card_pos (α := F)
      omega
    have hCr : Set.Nonempty {c | Vsym.acceptLocal () r c ∧ Vsym.queryCompatible () r c} := by
      rcases hC r with ⟨c, hc⟩
      exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates, hVsym] using hc⟩
    have hbase : ∀ c, Vsym.acceptLocal () r c → Vsym.queryCompatible () r c →
        branchMass r / cardDen ≤
          weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) Vsym () r
            (binaryDecodedLocalViewNearest Vsym hA () z r) c := by
      intro c hacc hcompat
      have hc : c ∈ exactWeightedAcceptingBaseCandidates Vsym () r := by
        simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hacc, hcompat⟩
      have hfixed := bundledPhysicalShort_weightedProofRelativeDistance_ge_of_fieldDistanceRep
        (rep := rep) (inputRepeat := 1) (proofRepeat := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits Nat.one_pos
        nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint z c r hc
        (fun q => decodedAt
          (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q))
        (branchMass r) (hfieldMass r) (hdecode r)
      rw [binaryDecodedLocalViewNearest_eq_localView_extracted Vsym hA () z r]
      refine (div_le_iff₀ hden).2 ?_
      refine le_trans hfixed (le_of_eq ?_)
      rw [hcardDen]
      ring
    have hmain := binaryLocalDistToAccept_ge_proofShare Vsym hA hQ () z r hP hCr hbase
    have hne : ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)
        ≠ 0 := by
      rw [← hcardDen]; exact ne_of_gt hden
    refine le_trans (le_of_eq ?_) hmain
    rw [hshares.1, hcardDen, hfullDen]
    field_simp
  calc
    spielmanRobustFactor bundleBits *
        Probability.avg (fun r => branchMass r / fullDen) =
        Probability.avg (fun r => spielmanRobustFactor bundleBits * (branchMass r / fullDen)) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun r => binaryLocalDistToAccept Vsym hA () z r) := Probability.avg_le_avg hpoint

set_option maxHeartbeats 8000000 in
/-- The four §8.2 algebraic alternatives, transferred to the unrepeated local view: if one of
`lowLower`, `terminalLower`, `zeroLower`, `edgeLower` bounds `E[branchMass]` from below, then
`spielmanRobustFactor bundleBits · (that bound / N)` bounds the expected binary local distance to
acceptance, with `N = Aalg + |F| + rep·K`. This is the dummy-free counterpart of
`bundledPhysicalShort_validGlobal_weightedProofDistance_avg_ge_of_branchMassRep`, without the
`proofRepeat/(inputRepeat+proofRepeat)` factor. -/
theorem bundledPhysicalShort_baseProofDistance_avg_ge_of_branchMass (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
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
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (branchMass : AlgebraicTestRandom F Y l 0 h pivot → ℝ)
    (hfieldMass : ∀ r,
      branchMass r ≤
        (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicFieldAcceptingCode pivot assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
            (fun q => decodedAt
              (bundledPhysicalAlgebraicPoint (n := 0) direction pivot nodes r q)))
    (hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).Nonempty)
    {lowLower terminalLower zeroLower edgeLower : ℝ}
    (hbranch :
      lowLower ≤ Probability.avg branchMass ∨
      terminalLower ≤ Probability.avg branchMass ∨
      zeroLower ≤ Probability.avg branchMass ∨
      edgeLower ≤ Probability.avg branchMass) :
    (spielmanRobustFactor bundleBits *
        (lowLower /
          ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
            rep * K : ℕ) : ℝ)) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r)) ∨
    (spielmanRobustFactor bundleBits *
        (terminalLower /
          ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
            rep * K : ℕ) : ℝ)) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r)) ∨
    (spielmanRobustFactor bundleBits *
        (zeroLower /
          ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
            rep * K : ℕ) : ℝ)) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r)) ∨
    (spielmanRobustFactor bundleBits *
        (edgeLower /
          ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
            rep * K : ℕ) : ℝ)) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r)) := by
  classical
  set fullDen : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * K : ℕ) : ℝ)
    with hfullDen
  set binaryDistance : ℝ := Probability.avg (fun r =>
    binaryLocalDistToAccept
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      hA () z r) with hbinaryDistance
  have hfull : 0 < fullDen := by
    rw [hfullDen]
    have hpos : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
        rep * K := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hmain := bundledPhysicalShort_baseProofDistance_avg_ge_of_fieldMass (rep := rep)
    (hrep := hrep) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits hA nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z
    hdir decodedAt hdecodeAt branchMass hfieldMass hC
  have havg : Probability.avg (fun r => branchMass r / fullDen) =
      (1 / fullDen) * Probability.avg branchMass := by
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext r
    ring
  rw [havg] at hmain
  have hscale : 0 ≤ spielmanRobustFactor bundleBits * (1 / fullDen) :=
    mul_nonneg spielmanRobustFactor_nonneg (by positivity)
  have hstep : ∀ bound : ℝ, bound ≤ Probability.avg branchMass →
      spielmanRobustFactor bundleBits * (bound / fullDen) ≤ binaryDistance := by
    intro bound hbound
    have h1 : spielmanRobustFactor bundleBits * (1 / fullDen) * bound ≤
        spielmanRobustFactor bundleBits * (1 / fullDen) * Probability.avg branchMass :=
      mul_le_mul_of_nonneg_left hbound hscale
    calc
      spielmanRobustFactor bundleBits * (bound / fullDen) =
          spielmanRobustFactor bundleBits * (1 / fullDen) * bound := by ring
      _ ≤ spielmanRobustFactor bundleBits * (1 / fullDen) * Probability.avg branchMass := h1
      _ = spielmanRobustFactor bundleBits * ((1 / fullDen) * Probability.avg branchMass) := by ring
      _ ≤ binaryDistance := hmain
  rcases hbranch with hlow | hbranch
  · exact Or.inl (hstep _ hlow)
  · rcases hbranch with hterminal | hbranch
    · exact Or.inr (Or.inl (hstep _ hterminal))
    · rcases hbranch with hzero | hedge
      · exact Or.inr (Or.inr (Or.inl (hstep _ hzero)))
      · exact Or.inr (Or.inr (Or.inr (hstep _ hedge)))

set_option maxHeartbeats 24000000 in
/-- **The dummy-free input case (Claim 8.5 / Remark 7.3).**  Suppose the good random strings
have probability at least `1 - samplingDelta/3`, with `0 < samplingDelta < inputFarDelta`, and on
each good string the corrected input word and the Claim 8.5 local repair event hold. Then the
expected binary local distance to acceptance is at least

`min (spielmanRobustFactor bundleBits · (Aalg+|F|)/N · |F|/(Aalg+|F|) · 1/2)
     (rep·K/N · (inputFarDelta - samplingDelta/324)) · (1 - samplingDelta/3)`,

with `N = Aalg + |F| + rep·K`. On each good string the Claim 8.5 case split gives either a
proof-oracle relative distance of at least `|F|/(Aalg + |F|) · 1/2` or an input-oracle relative
distance of at least `inputFarDelta - samplingDelta/324`, and the two are weighted by the two
complementary shares. The input alternative has no `spielmanRobustFactor` and no repeat-block
dilution, so its term tends to `inputFarDelta - samplingDelta/324` as `rep` grows. -/
theorem bundledPhysicalShort_baseGoodLine_distance_avg_ge (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {samplingDelta inputFarDelta : ℝ}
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
    (correctedWord : Fin K → Fin 2)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (good : AlgebraicTestRandom F Y l 0 h pivot → Prop)
    (hgood : 1 - samplingDelta / 3 ≤ Probability.eventProb good)
    (decodedAt : (Fin 1 → F) → bundledProofAlphabet F l 1)
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l 1)
        (Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof (fun p => z (Fin.natAdd K p)))
          (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : AlgebraicTestRandom F Y l 0 h pivot → Polynomial F)
    (hcorrected : ∀ r, good r →
      ∀ i : proximityInputSlot direction pivot r.lowLine assignmentPoint,
        ∀ t : F,
          assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((p₀ r).eval t) ⟨2, by omega⟩)
              then 1 else 0)
    (hrepair : ∀ r, good r → claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot r.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀ r)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent assignmentPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent assignmentPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound (inputFarDelta - samplingDelta / 324) r.lowLine)
    (hC : ∀ r, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () r).Nonempty) :
    min
        (spielmanRobustFactor bundleBits *
          (((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) /
              ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
                rep * K : ℕ) : ℝ) *
            ((Fintype.card F : ℝ) /
                ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
              (1 / 2 : ℝ))))
        (((rep * K : ℕ) : ℝ) /
            ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
              rep * K : ℕ) : ℝ) *
          (inputFarDelta - samplingDelta / 324)) *
        (1 - samplingDelta / 3) ≤
      Probability.avg (fun r =>
        binaryLocalDistToAccept
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          hA () z r) := by
  classical
  set Vsym := bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVsym
  set cardDen : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ)
    with hcardDen
  set fullDen : ℝ :=
    ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * K : ℕ) : ℝ)
    with hfullDen
  set inputLower : ℝ := inputFarDelta - samplingDelta / 324 with hinputLowerDef
  set proofArm : ℝ := cardDen / fullDen * ((Fintype.card F : ℝ) / cardDen * (1 / 2 : ℝ))
    with hproofArm
  set inputArm : ℝ := ((rep * K : ℕ) : ℝ) / fullDen * inputLower with hinputArm
  set uniform : ℝ := min (spielmanRobustFactor bundleBits * proofArm) inputArm with huniformDef
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) :=
    Nat.factorial_pos _
  have hAalgF : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    have := Fintype.card_pos (α := F)
    omega
  have hden : 0 < cardDen := by
    rw [hcardDen]; exact_mod_cast hAalgF
  have hfull : 0 < fullDen := by
    rw [hfullDen]
    have : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
        rep * K := by omega
    exact_mod_cast this
  have hinputLowerNonneg : 0 ≤ inputLower := by
    rw [hinputLowerDef]; linarith
  have hproofArmNonneg : 0 ≤ proofArm := by
    rw [hproofArm]
    have hFr : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
    exact mul_nonneg (div_nonneg hden.le hfull.le)
      (mul_nonneg (div_nonneg hFr hden.le) (by norm_num))
  have hinputArmNonneg : 0 ≤ inputArm := by
    rw [hinputArm]
    exact mul_nonneg (div_nonneg (by positivity) hfull.le) hinputLowerNonneg
  have huniformNonneg : 0 ≤ uniform := by
    rw [huniformDef]
    exact le_min (mul_nonneg spielmanRobustFactor_nonneg hproofArmNonneg) hinputArmNonneg
  -- On every good random string the local distance is at least `uniform`, by the two
  -- dummy-free shares.
  have hpoint_good : ∀ r, good r → uniform ≤ binaryLocalDistToAccept Vsym hA () z r := by
    intro r hr
    have hshares := bundledPhysicalShort_baseOracleShares (rep := rep)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (K := K) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
      (hdir r.lowLine)
    have ht : 0 < factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
        (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
          assignmentPoint r)) := by
      have hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep)
        direction pivot assignmentPoint r hinj
      have hprod : 0 < Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
          assignmentPoint r) *
          factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
            (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
              assignmentPoint r)) := by
        rw [hRepeat]; exact hQ
      exact Nat.pos_of_mul_pos_left hprod
    have hIfull : Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine
        assignmentPoint) = rep * K :=
      proximityInputSlotRep_card_dim_one rep r.lowLine (hdir r.lowLine) assignmentPoint
    have hI₀pos : 0 < Nat.card (proximityInputSlot direction pivot r.lowLine assignmentPoint) := by
      rw [proximityInputSlot_card_dim_one r.lowLine (hdir r.lowLine) assignmentPoint]
      exact hK
    have hPcard : (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () r).card =
        1 * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
          (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
            assignmentPoint r)) *
          (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F) :=
      bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
        (inputRepeat := 1) (proofRepeat := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
    have hIcard : (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () r).card =
        1 * factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
          (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
            assignmentPoint r)) *
          Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine
            assignmentPoint) :=
      bundledPhysicalShort_weightedInputCarrier_cardRep (rep := rep)
        (inputRepeat := 1) (proofRepeat := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
    have hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () r).card := by
      rw [hPcard, one_mul]
      exact Nat.mul_pos ht hAalgF
    have hI : 0 < (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () r).card := by
      rw [hIcard, one_mul, hIfull]
      exact Nat.mul_pos ht (Nat.mul_pos hrep hK)
    have hCr : Set.Nonempty {c | Vsym.acceptLocal () r c ∧ Vsym.queryCompatible () r c} := by
      rcases hC r with ⟨c, hc⟩
      exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates, hVsym] using hc⟩
    have hbranch : ∀ c, Vsym.acceptLocal () r c → Vsym.queryCompatible () r c →
        proofArm ≤ baseProofContribution Vsym () r
            (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c ∨
          inputArm ≤ baseInputContribution Vsym () r
            (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c := by
      intro c hacc hcompat
      have hc : c ∈ exactWeightedAcceptingBaseCandidates Vsym () r := by
        simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hacc, hcompat⟩
      have hcat := bundledPhysicalShort_goodLine_weightedCategorySplitRep (rep := rep) (hrep := hrep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := 1) (proofRepeat := 1)
        basis hh4 hl assignmentPoint hinj hcard hbits Nat.one_pos Nat.one_pos
        nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint z r (hdir r.lowLine) decodedAt hdecodeAt (p₀ r) correctedWord
        (hcorrected r hr) (hrepair r hr) c hc hI₀pos
      have hPeq := baseProofContribution_eq_share_mul_relativeDistance Vsym () r
        (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c hP
      have hIeq := baseInputContribution_eq_share_mul_relativeDistance Vsym () r
        (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) r) c hI
      rcases hcat with hin | hp
      · right
        rw [hIeq, hshares.2, hinputArm, hinputLowerDef]
        exact mul_le_mul_of_nonneg_left hin (by positivity)
      · left
        rw [hPeq, hshares.1, hproofArm, hcardDen]
        exact mul_le_mul_of_nonneg_left hp (by positivity)
    have hmain := binaryLocalDistToAccept_ge_of_separate_shares Vsym hA hQ () z r hCr hbranch
    exact le_trans (le_of_eq huniformDef) hmain
  have hpoint : ∀ r, (if good r then uniform else 0) ≤
      binaryLocalDistToAccept Vsym hA () z r := by
    intro r
    by_cases hr : good r
    · simp only [ite_eq_left hr]
      exact hpoint_good r hr
    · have hzero : (if good r then uniform else 0) = 0 := by simp [hr]
      rw [hzero]
      exact RobustLTC.distanceToCode_nonneg _ _
  have hindicator : Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      if good r then (1 : ℝ) else 0) = Probability.eventProb good := rfl
  have havg : Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
      if good r then uniform else 0) = uniform * Probability.eventProb good := by
    calc
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot => if good r then uniform else 0) =
          Probability.avg (fun r => uniform * (if good r then (1 : ℝ) else 0)) := by
        apply congrArg Probability.avg
        funext r
        by_cases hr : good r <;> simp [hr]
      _ = uniform * Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
            if good r then (1 : ℝ) else 0) := by rw [Probability.avg_mul_left]
      _ = uniform * Probability.eventProb good := by rw [hindicator]
  calc
    uniform * (1 - samplingDelta / 3) ≤ uniform * Probability.eventProb good :=
      mul_le_mul_of_nonneg_left hgood huniformNonneg
    _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        if good r then uniform else 0) := havg.symm
    _ ≤ Probability.avg (fun r => binaryLocalDistToAccept Vsym hA () z r) := Probability.avg_le_avg hpoint

end

end
end PCP.BGHSV04
