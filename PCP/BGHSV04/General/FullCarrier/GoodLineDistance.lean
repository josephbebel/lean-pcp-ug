import PCP.BGHSV04.General.FullCarrier.Shares
import PCP.BGHSV04.Binary.ExactWeightedDistance

/-!
# Pointwise binary Claim 8.5 bound on a good line

The binary-distance form of Claim 8.5 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs
of Proximity*, on one random line of the general-dimensional verifier on which the Claim 8.5
repair holds. The number of input locations on the line stays line-dependent; only the size of the
full query carrier (the index set of one local view) is replaced by its seed-independent upper
bound `bundledPhysicalGeneralFullQueryCountRep rep F h`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 24000000 in
/-- On a line where the Claim 8.5 repair holds and which meets at least one input location, the
binary local distance to acceptance of the mixed verifier is at least the minimum of the proof-side
bound (scaled by `spielmanRobustFactor bundleBits`) and the input-side bound, the latter
proportional to `rep` times the number of input locations on this line. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_geRep (rep : ℕ) (hrep : 0 < rep)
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
    let M := bundledPhysicalGeneralFullQueryCountRep rep F h
    let lineSlots := Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint)
    let lineRatio : ℝ := ((rep * lineSlots : ℕ) : ℝ) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / M /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / M /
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
  let proofLower : ℝ := (Fintype.card F : ℝ) / M /
    (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ := (Fintype.card F : ℝ) / M /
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
  have hNbound : N ≤ M := by
    exact bundledPhysicalGeneralFullQuerySlot_card_leRep rep direction pivot inputPoint R hinj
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
    (carrierBound := M) (queryCard := N) (queryCount := factorialQueryCount M)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) (repeatCount := t)
    (proofCard := (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V () R).card)
    hFNat hNpos hNbound (by omega) hQ hRepeat (by simpa using hPcard)
  have hinputSplit := weightedCarrier_inputTerm_lower_of_carrierBound
    (fieldCard := Fintype.card F)
    (carrierBound := M) (queryCard := N) (queryCount := factorialQueryCount M)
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

end

end
end PCP.BGHSV04
