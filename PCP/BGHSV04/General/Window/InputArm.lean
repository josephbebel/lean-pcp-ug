import PCP.BGHSV04.General.FullCarrier.SamplingLemma
import PCP.BGHSV04.General.FullCarrier.InputSlotShares
import PCP.BGHSV04.General.Window.Threshold

/-!
# The Claim 8.5 input term against the Sampling window

The modules `PCP.BGHSV04.General.FullCarrier.GoodLineDistance`,
`PCP.BGHSV04.General.FullCarrier.GoodLineAverage` and
`PCP.BGHSV04.General.FullCarrier.SamplingLemma` bound the input term of the local distance
(the Proximity input test of Claim 8.5) after normalising by the line-independent bound
`M = bundledPhysicalGeneralFullQueryCountRep rep F h` on the number of query positions, which counts
each repeated input query as a whole line. `PCP.BGHSV04.General.ThresholdReach` shows that this
normalisation is too coarse to reach Theorem 3.1's robustness.

This file proves the same three steps against any bound `W` on the size of the local view that
holds on the good event, and then takes `W` to be the Sampling window

```
W = (6|F| + h) + |F| + rep · ⌊(1 + samplingDelta/648) · K/|F|^{m-1}⌋.
```

The input term loses only probability: the good event now also requires the Sampling upper tail,
so its exceptional probability grows from `samplingDelta/3` to `5·samplingDelta/12`. No mass is
lost, unlike the four algebraic alternatives (`PCP.BGHSV04.General.Window.PhysicalArm`).

The proofs are those of the line-independent versions; only the bound passed to
`weightedCarrier_proofTerm_lower_of_carrierBound` and
`weightedCarrier_inputTerm_lower_of_carrierBound` differs.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-- The size of the repeated local view `bundledPhysicalGeneralFullQuerySlotRep` is at most
`bundledPhysicalGeneralQueryCount F h + |F| + rep · slotUpper` (the proof-side positions, the
Proximity line, and `rep` copies of the line's input slot) whenever the input slot has at most
`slotUpper` elements. -/
theorem bundledPhysicalGeneralFullQuerySlot_card_le_window (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (slotUpper : ℕ)
    (hslot : Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤ slotUpper) :
    Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤
      bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * slotUpper := by
  classical
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep
    infer_instance
  have hinput :
      Nat.card (proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint) ≤
        rep * slotUpper := by
    rw [proximityInputSlotRep_card]
    exact Nat.mul_le_mul_left rep hslot
  change Nat.card (bundledPhysicalGeneralQuerySlot F h ⊕
      (F ⊕ proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint)) ≤ _
  rw [Nat.card_sum]
  simp only [Nat.card_eq_fintype_card] at hinput ⊢
  simp only [Fintype.card_sum]
  omega

set_option maxHeartbeats 24000000 in
/-- On a good line whose local view has at most `W` positions, the binary local distance is at least
either the proof share or the line's repeated input share, normalised by `W`, as given by the
Claim 8.5 repair event `hrepair`. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_window_geRep (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hK : 0 < K) (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (R : GeneralTestRandom F Y l n h pivot)
    (W : ℕ)
    (hNW : Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤ W)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (hcorrected : ∀ i : proximityInputSlot direction pivot R.1.lowLine inputPoint,
      ∀ t : F,
        inputPoint i.1 = canonicalLinePoint direction pivot R.1.lowLine t →
          correctedWord i.1 =
            if zmodTwoToBool (basis.repr (p₀.eval t) ⟨2, by omega⟩)
            then 1 else 0)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hrepair : claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot R.1.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound τ R.1.lowLine)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint))
    (hC : (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R).Nonempty) :
    let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let lineSlots := Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint)
    let lineRatio : ℝ := ((rep * lineSlots : ℕ) : ℝ) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * lineRatio * τ)
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    min (spielmanRobustFactor bundleBits * proofLower) inputLower ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R := by
  classical
  dsimp only
  let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := bundledPhysicalGeneralFullQueryCountRep rep F h
  let I₀ := proximityInputSlot direction pivot R.1.lowLine inputPoint
  let I := proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint
  let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
  let N := Nat.card S
  let t := factorialQueryRepeat M N
  let lineSlots := Nat.card I₀
  let lineRatio : ℝ := ((rep * lineSlots : ℕ) : ℝ) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * lineRatio * τ)
  let hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  let : Finite I₀ := proximityInputSlot_finite direction pivot R.1.lowLine inputPoint
  let : Fintype I₀ := Fintype.ofFinite _
  let : Fintype I := by
    unfold I proximityInputSlotRep
    infer_instance
  have hRepeat : N * t = factorialQueryCount M := by
    simpa [N, t, M] using
      bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj
  have hQ : 0 < factorialQueryCount M := Nat.factorial_pos _
  have hNpos : 0 < N := by
    apply Nat.pos_of_mul_pos_right
    rw [hRepeat]
    exact hQ
  have ht : 0 < t := by
    apply Nat.pos_of_mul_pos_left
    rw [hRepeat]
    exact hQ
  have hNbound : N ≤ W := hNW
  have hIcard : Nat.card I = rep * lineSlots := by
    simpa [I, I₀, lineSlots] using
      (proximityInputSlotRep_card (rep := rep) (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
  have hIRepPos : 0 < Nat.card I := by
    rw [hIcard]
    exact Nat.mul_pos hrep (by simpa [lineSlots, I₀] using hIpos)
  have hcards := bundledPhysicalGeneral_weightedCarrier_cardsRep
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) rep basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
  have hPcard :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card =
        proofRepeat * t *
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) := by
    simpa [V, t, N, S, M, Nat.mul_assoc] using hcards.1
  have hICard :
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card =
        inputRepeat * t * Nat.card I := by
    simpa [V, t, N, S, M, I, Nat.mul_assoc] using hcards.2
  have hPpos : 0 <
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card := by
    rw [hPcard]
    exact Nat.mul_pos (Nat.mul_pos hProof ht) (by positivity)
  have hICarrierPos : 0 <
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card := by
    rw [hICard]
    exact Nat.mul_pos (Nat.mul_pos hInput ht) hIRepPos
  have hFNat : 0 < Fintype.card F := Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast hFNat
  have hlineRatio : 0 ≤ lineRatio := by
    dsimp [lineRatio]
    positivity
  have hslot : (Fintype.card F : ℝ) * lineRatio ≤ (Nat.card I : ℝ) := by
    rw [hIcard]
    dsimp [lineRatio, lineSlots]
    push_cast
    rw [mul_div_cancel₀ _ (ne_of_gt hF)]
  have hproofSplit := weightedCarrier_proofTerm_lower_of_carrierBound
    (fieldCard := Fintype.card F)
    (algebraicCard := Fintype.card (bundledPhysicalGeneralQuerySlot F h))
    (carrierBound := W) (queryCard := N) (queryCount := factorialQueryCount M)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) (repeatCount := t)
    (proofCard := (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V () R).card)
    hFNat hNpos hNbound (by omega) hQ hRepeat (by simpa using hPcard)
  have hinputSplit := weightedCarrier_inputTerm_lower_of_carrierBound
    (fieldCard := Fintype.card F)
    (carrierBound := W) (queryCard := N) (queryCount := factorialQueryCount M)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) (repeatCount := t)
    (inputCard := (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V () R).card)
    (inputSlotCard := Nat.card I) (m := lineRatio) (inputLower := τ)
    hFNat hNpos hNbound (by omega) hQ hRepeat (by simpa using hICard)
      hτ hlineRatio hslot
  let u₀ := V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R
  have hC' : Set.Nonempty {c | V.acceptLocal () R c ∧ V.queryCompatible () R c} := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simpa [V, exactWeightedAcceptingBaseCandidates] using hc⟩
  have hbranch : ∀ c, V.acceptLocal () R c → V.queryCompatible () R c →
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card : ℝ) /
          weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat *
            ((Fintype.card F : ℝ) /
              (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) *
                (1 / 2 : ℝ)) ≤
        weightedProofContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () R u₀ c ∨
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card : ℝ) /
          weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat * τ ≤
        weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () R u₀ c := by
    intro c hacc hcompat
    have hc : c ∈ exactWeightedAcceptingBaseCandidates V () R := by
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hacc, hcompat⟩
    have hcat := bundledPhysicalGeneral_goodLine_weightedCategorySplitRep rep hrep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof
      shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
      hdir decodedAt hdecodeAt p₀ correctedWord hcorrected hrepair c
      (by simpa [V] using hc) hIpos
    have hweightP : 0 ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () R).card : ℝ) /
          weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat := by positivity
    have hweightI : 0 ≤
        ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () R).card : ℝ) /
          weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat := by positivity
    rcases hcat with hin | hp
    · right
      have hcontrib := weightedInputContribution_eq_weight_mul_relativeDistance
        V hQ hInput hProof () R u₀ c hICarrierPos
      rw [hcontrib]
      exact mul_le_mul_of_nonneg_left hin hweightI
    · left
      have hcontrib := weightedProofContribution_eq_weight_mul_relativeDistance
        V hQ hInput hProof () R u₀ c hPpos
      rw [hcontrib]
      exact mul_le_mul_of_nonneg_left hp hweightP
  have hdist := exactWeightedBinaryLocalDistToAccept_ge_of_separate_contributions
    V hQ hK hProofLen hInput hProof hA () z R hC' hbranch
  norm_num at hproofSplit hinputSplit
  have hfixed :
      min (spielmanRobustFactor bundleBits * proofLower) inputLower ≤
        min (spielmanRobustFactor bundleBits *
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V () R).card : ℝ) /
            weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat *
              ((Fintype.card F : ℝ) /
                (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) *
                  (1 / 2 : ℝ))))
          (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V () R).card : ℝ) /
            weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat * τ) := by
    refine min_le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_left
        (by simpa [proofLower] using hproofSplit) spielmanRobustFactor_nonneg
    · simpa [inputLower] using hinputSplit
  exact hfixed.trans hdist

set_option maxHeartbeats 24000000 in
/-- The average over the random string of the per-line bound of
`bundledPhysicalGeneral_goodLine_binaryLocalDistance_window_geRep`, restricted to a good event on
which the local view has at most `W` positions. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_window_geRep
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    {slotLower τ η : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hK : 0 < K) (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : GeneralTestRandom F Y l n h pivot → Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (W : ℕ) (hWpos : 0 < W)
    (good : GeneralTestRandom F Y l n h pivot → Prop)
    (hgoodBound : ∀ R, good R →
      Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤ W)
    (hgood : 1 - η ≤ Probability.eventProb good)
    (hslotLower : 0 < slotLower)
    (hslot : ∀ R, good R → slotLower ≤
      (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ))
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hτ : 0 ≤ τ)
    (hcorrected : ∀ R, good R →
      ∀ i : proximityInputSlot direction pivot R.1.lowLine inputPoint,
        ∀ t : F,
          inputPoint i.1 = canonicalLinePoint direction pivot R.1.lowLine t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((p₀ R).eval t) ⟨2, by omega⟩)
              then 1 else 0)
    (hrepair : ∀ R, good R → claim85LocalRepairEvent
      (fun _ t => decodedAt (canonicalLinePoint direction pivot R.1.lowLine t)
        (assignmentSlot ⟨0, hl⟩))
      (fun _ => p₀ R)
      (fun s => claim85InputRepairDistance
        (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
          (s.1, s.2.1))
        (fun s => finiteFieldLineEventDensity
          (inputMismatchEvent inputPoint
            (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
          direction (s.1, s.2.1)) s)
      degreeBound τ R.1.lowLine)
    (hC : ∀ R, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R).Nonempty) :
    let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * τ)
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    uniform * (1 - η) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z R) := by
  classical
  dsimp only
  let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * τ)
  let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
  let hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hslotRatio : 0 ≤ slotRatio := by
    dsimp [slotRatio]
    positivity
  have hproofLower : 0 ≤ proofLower := by
    dsimp [proofLower]
    positivity
  have hinputLower : 0 ≤ inputLower := by
    dsimp [inputLower]
    positivity
  have huniform : 0 ≤ uniform := by
    dsimp [uniform]
    exact le_min (mul_nonneg spielmanRobustFactor_nonneg hproofLower) hinputLower
  have hpointGood : ∀ R, good R → uniform ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R := by
    intro R hR
    let lineSlots := Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint)
    let lineRatio : ℝ := ((rep * lineSlots : ℕ) : ℝ) / Fintype.card F
    let pointInput : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * lineRatio * τ)
    have hlineSlots : slotLower ≤ (lineSlots : ℝ) := by
      simpa [lineSlots] using hslot R hR
    have hlinePos : 0 < Nat.card
        (proximityInputSlot direction pivot R.1.lowLine inputPoint) := by
      exact_mod_cast hslotLower.trans_le (hslot R hR)
    have hratio : slotRatio ≤ lineRatio := by
      dsimp [slotRatio, lineRatio]
      apply div_le_div_of_nonneg_right _ hF.le
      push_cast
      exact mul_le_mul_of_nonneg_left hlineSlots (by positivity)
    have hpointInput : inputLower ≤ pointInput := by
      dsimp [inputLower, pointInput]
      gcongr
    have hfixed := bundledPhysicalGeneral_goodLine_binaryLocalDistance_window_geRep rep hrep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof hK hA
      shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint z R W (hgoodBound R hR) (hdir R.1.lowLine) decodedAt hdecodeAt (p₀ R) correctedWord
      (hcorrected R hR) hτ (hrepair R hR) hlinePos (hC R)
    have hmin : uniform ≤
        min (spielmanRobustFactor bundleBits * proofLower) pointInput := by
      dsimp [uniform]
      exact min_le_min le_rfl hpointInput
    exact hmin.trans (by simpa [V, proofLower, pointInput, lineRatio, lineSlots] using hfixed)
  have hpoint : ∀ R, (if good R then uniform else 0) ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R := by
    intro R
    by_cases hR : good R
    · simpa [hR] using hpointGood R hR
    · simp [hR]
      exact distanceToCode_nonneg _ _
  have hmasked : Probability.avg (fun R => if good R then uniform else 0) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R) := Probability.avg_le_avg hpoint
  have havguniform : Probability.avg (fun R => if good R then uniform else 0) =
      uniform * Probability.eventProb good := by
    calc
      Probability.avg (fun R => if good R then uniform else 0) =
          Probability.avg (fun R => uniform * (if good R then 1 else 0)) := by
        apply congrArg Probability.avg
        funext R
        by_cases hR : good R <;> simp [hR]
      _ = uniform * Probability.avg (fun R => if good R then 1 else 0) := by
        rw [Probability.avg_mul_left]
      _ = uniform * Probability.eventProb good := rfl
  calc
    uniform * (1 - η) ≤ uniform * Probability.eventProb good :=
      mul_le_mul_of_nonneg_left hgood huniform
    _ = Probability.avg (fun R => if good R then uniform else 0) := havguniform.symm
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R) := hmasked


set_option maxHeartbeats 24000000 in
/-- **The general Claim 8.5 average against the Sampling window.**

The analogue of `bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_geRep` with the
line-independent bound on the local view replaced by the Sampling window. The good event also
requires the Sampling upper tail, so its exceptional probability grows from `samplingDelta/3` to
`5·samplingDelta/12`. -/
theorem bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_window_geRep
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    {lambda samplingDelta τ : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hK : 0 < K) (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (correctedPoly : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdirY) → Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (hcorrected : ∀ line,
      ∀ i : proximityInputSlot direction
        (nonzeroDirectionPivot (F := F) direction hdirY) line inputPoint,
        ∀ t : F,
          inputPoint i.1 = canonicalLinePoint direction
            (nonzeroDirectionPivot (F := F) direction hdirY) line t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((correctedPoly line).eval t) ⟨2, by omega⟩)
              then 1 else 0)
    (hrepairProbability : 1 - samplingDelta / 4 ≤
      Probability.eventProb (fun line : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdirY) =>
        claim85LocalRepairEvent
          (fun _ t => decodedAt (canonicalLinePoint direction
            (nonzeroDirectionPivot (F := F) direction hdirY) line t)
            (assignmentSlot ⟨0, hl⟩))
          (fun _ => correctedPoly line)
          (fun s => claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
              (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (inputMismatchEvent inputPoint
                (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
              direction (s.1, s.2.1)) s)
          degreeBound τ line))
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda)
    (hsampling0 : 0 < samplingDelta)
    (hsampling1 : samplingDelta ≤ 1)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
      (samplingDelta ^ 2 * ((K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤
        samplingDelta / 12)
    (hτ : 0 ≤ τ)
    (hC : ∀ R, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction (nonzeroDirectionPivot (F := F) direction hdirY) nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ assignment constraint) () R).Nonempty) :
    let pivot := nonzeroDirectionPivot (F := F) direction hdirY
    let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let W : ℕ := bundledPhysicalGeneralQueryCount F h + Fintype.card F +
      rep * generalSamplingSlotUpper K n F samplingDelta
    let slotLower : ℝ :=
      (1 - samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)
    let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * τ)
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    uniform * (1 - 5 * samplingDelta / 12) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z R) := by
  classical
  dsimp only
  let pivot := nonzeroDirectionPivot (F := F) direction hdirY
  let Line := canonicalLineCarrier (F := F) pivot
  let W : ℕ := bundledPhysicalGeneralQueryCount F h + Fintype.card F +
    rep * generalSamplingSlotUpper K n F samplingDelta
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)
  let slotUpperR : ℝ :=
    (1 + samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)
  let repairEvent : Line → Prop := fun line => claim85LocalRepairEvent
    (fun _ t => decodedAt (canonicalLinePoint direction pivot line t)
      (assignmentSlot ⟨0, hl⟩))
    (fun _ => correctedPoly line)
    (fun s => claim85InputRepairDistance
      (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
        (s.1, s.2.1))
      (fun s => finiteFieldLineEventDensity
        (inputMismatchEvent inputPoint
          (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
        direction (s.1, s.2.1)) s)
    degreeBound τ line
  let slotEvent : Line → Prop := fun line => slotLower ≤
    (Nat.card (proximityInputSlot direction pivot line inputPoint) : ℝ)
  let slotUpperEvent : Line → Prop := fun line =>
    (Nat.card (proximityInputSlot direction pivot line inputPoint) : ℝ) ≤ slotUpperR
  let lineGood : Line → Prop := fun line =>
    repairEvent line ∧ slotEvent line ∧ slotUpperEvent line
  let good : GeneralTestRandom F Y l n h pivot → Prop := fun R => lineGood R.1.lowLine
  let : Nonempty Line := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let : DecidablePred repairEvent := fun _ => Classical.propDecidable _
  let : DecidablePred slotEvent := fun _ => Classical.propDecidable _
  let : DecidablePred slotUpperEvent := fun _ => Classical.propDecidable _
  let : DecidablePred lineGood := fun _ => Classical.propDecidable _
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hWpos : 0 < W := by
    have := Fintype.card_pos (α := F)
    have hbase := bundledPhysicalGeneralQueryCount_pos F h
    dsimp [W]
    omega
  have hrepairGood : 1 - samplingDelta / 4 ≤ Probability.eventProb repairEvent := by
    simpa [repairEvent, Line, pivot] using hrepairProbability
  have hrepairBad : Probability.eventProb (fun line : Line => ¬ repairEvent line) ≤
      samplingDelta / 4 := by
    rw [Probability.eventProb_not_eq_one_sub]
    linarith
  have hslotBad : Probability.eventProb (fun line : Line => ¬ slotEvent line) ≤
      samplingDelta / 12 := by
    have hbad := eventProb_proximityInputSlot_natCard_lt_le_of_smallBias
      direction hdirY inputPoint hinj lambda samplingDelta hsmall hlambda hsampling0 hK hparam
    simpa only [Line, pivot, slotEvent, slotLower, not_le] using hbad
  have hslotUpperBad : Probability.eventProb (fun line : Line => ¬ slotUpperEvent line) ≤
      samplingDelta / 12 := by
    have hbad := eventProb_proximityInputSlot_natCard_gt_le_of_smallBias
      direction hdirY inputPoint hinj lambda samplingDelta hsmall hlambda hsampling0 hK hparam
    simpa only [Line, pivot, slotUpperEvent, slotUpperR, not_le] using hbad
  have hlineBad : Probability.eventProb (fun line : Line => ¬ lineGood line) ≤
      5 * samplingDelta / 12 := by
    have hunion := Probability.eventProb_union3_le_of_bounds
      (δA := samplingDelta / 4)
      (δB := samplingDelta / 12)
      (δC := samplingDelta / 12)
      (Bad := fun line : Line => ¬ lineGood line)
      (A := fun line : Line => ¬ repairEvent line)
      (B := fun line : Line => ¬ slotEvent line)
      (C := fun line : Line => ¬ slotUpperEvent line)
      (hBad := by
        intro line hline
        by_cases hr : repairEvent line
        · by_cases hs : slotEvent line
          · exact Or.inr (Or.inr (fun hu => hline ⟨hr, hs, hu⟩))
          · exact Or.inr (Or.inl hs)
        · exact Or.inl hr)
      hrepairBad hslotBad hslotUpperBad
    linarith
  have hlineGood : 1 - 5 * samplingDelta / 12 ≤ Probability.eventProb lineGood := by
    have hcomplement : Probability.eventProb (fun line : Line => ¬ lineGood line) =
        1 - Probability.eventProb lineGood := Probability.eventProb_not_eq_one_sub lineGood
    rw [hcomplement] at hlineBad
    linarith
  have hgood : 1 - 5 * samplingDelta / 12 ≤ Probability.eventProb good := by
    rw [show Probability.eventProb good = Probability.eventProb lineGood by
      exact generalTestRandom_eventProb_lowLine_eq hl pivot lineGood]
    exact hlineGood
  have hslotLowerPos : 0 < slotLower := by
    dsimp [slotLower]
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
    have hFreal : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hcoef : 0 < 1 - samplingDelta / 648 := by nlinarith
    positivity
  have hgoodBound : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤ W := by
    intro R hR
    have hup : (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) ≤
        slotUpperR := hR.2.2
    have hfloor : Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤
        generalSamplingSlotUpper K n F samplingDelta := by
      unfold generalSamplingSlotUpper
      exact Nat.le_floor hup
    exact bundledPhysicalGeneralFullQuerySlot_card_le_window rep direction pivot inputPoint R hinj
      _ hfloor
  have haverage := bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_window_geRep
    (slotLower := slotLower) (τ := τ) (η := 5 * samplingDelta / 12) rep hrep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof hK hA
    shiftHeight
    nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
    constraint z decodedAt hdecodeAt (fun R => correctedPoly R.1.lowLine) correctedWord
    W hWpos good hgoodBound
    hgood hslotLowerPos
    (by intro R hR; exact hR.2.1)
    (by intro line; exact nonzeroDirectionPivot_spec (F := F) direction hdirY line.1)
    hτ
    (by intro R _; exact hcorrected R.1.lowLine)
    (by intro R hR; exact hR.1)
    (by intro R; simpa [pivot] using hC R)
  simpa [pivot, slotLower, W] using haverage


end

end
end PCP.BGHSV04
