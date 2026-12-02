import PCP.BGHSV04.General.Window.InputArm
import PCP.BGHSV04.Binary.DummyFreeShare

/-!
# The Claim 8.5 input alternative for the verifier without dummy padding

Part of the general-`m` soundness analysis of the Main Construct of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*
(BGHSV, Section 8). `PCP.BGHSV04.General.Window.InputArm` bounds the input alternative of
Claim 8.5 for the *dummy-padded* local view of §8.3, whose two oracle masses are
`wI · (|I|/N)` and `wP · (proofCard/N)`: a product of two independently capped shares, which forces
`δ = O(γ²ε)` (`PCP.BGHSV04.General.Window.QuadraticDelta`).

This file repeats the same three steps (pointwise split on a good line, averaging over the good
event, Claim 8.5 sampling) for the *bare* verifier, without dummy padding, where the two masses are
`|I|/N` and `proofCard/N` and therefore complementary. It is the general-`m` analogue of
`PCP.BGHSV04.Binary.DummyFreeShare`. Here `N` is the number of queries of the local view; the
Lean parameters `carrierBound` and `W` are upper bounds on it. The category split
`bundledPhysicalGeneral_goodLine_weightedCategorySplitRep` is used unchanged: it concerns the two
*relative* distances, which do not depend on the repetition counts.

## Main results

* `bundledPhysicalGeneral_goodLine_binaryLocalDistance_windowBase_geRep`: the pointwise bound on
  a good line.
* `bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_windowBase_geRep`: its average over a
  good event.
* `bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_windowBase_geRep`: the averaged
  bound with the good event supplied by the Sampling Lemma.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-! ### 1. Arithmetic of the two oracle shares -/

/-- **The proof term without dummy padding.** If the proof part has
`proofCard = repeatCount · (algebraicCard + fieldCard)` entries among
`queryCount = queryCard · repeatCount` queries and `queryCard ≤ carrierBound`, then
`fieldCard/carrierBound · 1/2` is at most
`proofCard/queryCount · (fieldCard/(algebraicCard + fieldCard) · 1/2)`.
This is `weightedCarrier_proofTerm_lower_of_carrierBound` without the outer weight. -/
theorem baseCarrier_proofTerm_lower_of_carrierBound
    {fieldCard algebraicCard carrierBound queryCard queryCount repeatCount proofCard : ℕ}
    (hfield : 0 < fieldCard) (hquery : 0 < queryCard) (hN : queryCard ≤ carrierBound)
    (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hproof : proofCard = repeatCount * (algebraicCard + fieldCard)) :
    (fieldCard : ℝ) / (carrierBound : ℝ) * (1 / 2 : ℝ) ≤
      (proofCard : ℝ) / (queryCount : ℝ) *
        ((fieldCard : ℝ) / ((algebraicCard + fieldCard : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
  have hfield' : (0 : ℝ) < (fieldCard : ℝ) := by exact_mod_cast hfield
  have hquery' : (0 : ℝ) < (queryCard : ℝ) := by exact_mod_cast hquery
  have hrepeatPos : 0 < repeatCount := by
    refine Nat.pos_of_mul_pos_left (a := queryCard) ?_
    rw [hrepeat]; exact hQ
  have hrepeat' : (0 : ℝ) < (repeatCount : ℝ) := by exact_mod_cast hrepeatPos
  have hAF : (0 : ℝ) < ((algebraicCard + fieldCard : ℕ) : ℝ) := by
    have : 0 < algebraicCard + fieldCard := by omega
    exact_mod_cast this
  have hQ' : ((queryCard : ℝ)) * (repeatCount : ℝ) = (queryCount : ℝ) := by exact_mod_cast hrepeat
  have heq : (proofCard : ℝ) / (queryCount : ℝ) *
      ((fieldCard : ℝ) / ((algebraicCard + fieldCard : ℕ) : ℝ) * (1 / 2 : ℝ)) =
      (fieldCard : ℝ) / (queryCard : ℝ) * (1 / 2 : ℝ) := by
    rw [hproof, ← hQ']
    push_cast
    field_simp
  rw [heq]
  have hcoef : (fieldCard : ℝ) / (carrierBound : ℝ) ≤ (fieldCard : ℝ) / (queryCard : ℝ) :=
    div_le_div_of_nonneg_left hfield'.le hquery' (by exact_mod_cast hN)
  linarith

/-- **The input term without dummy padding.** If the input part has
`inputCard = repeatCount · inputSlotCard` entries among `queryCount = queryCard · repeatCount`
queries, `queryCard ≤ carrierBound` and `0 ≤ m ≤ inputSlotCard`, then
`m/carrierBound · inputLower ≤ inputCard/queryCount · inputLower` for every `inputLower ≥ 0`. -/
theorem baseCarrier_inputTerm_lower_of_carrierBound
    {carrierBound queryCard queryCount repeatCount inputCard inputSlotCard : ℕ}
    {m inputLower : ℝ}
    (hquery : 0 < queryCard) (hN : queryCard ≤ carrierBound) (hQ : 0 < queryCount)
    (hrepeat : queryCard * repeatCount = queryCount)
    (hinput : inputCard = repeatCount * inputSlotCard)
    (hlow : 0 ≤ inputLower) (hm : 0 ≤ m) (hslot : m ≤ (inputSlotCard : ℝ)) :
    m / (carrierBound : ℝ) * inputLower ≤
      (inputCard : ℝ) / (queryCount : ℝ) * inputLower := by
  have hquery' : (0 : ℝ) < (queryCard : ℝ) := by exact_mod_cast hquery
  have hrepeatPos : 0 < repeatCount := by
    refine Nat.pos_of_mul_pos_left (a := queryCard) ?_
    rw [hrepeat]; exact hQ
  have hrepeat' : (0 : ℝ) < (repeatCount : ℝ) := by exact_mod_cast hrepeatPos
  have hQ' : ((queryCard : ℝ)) * (repeatCount : ℝ) = (queryCount : ℝ) := by exact_mod_cast hrepeat
  have heq : (inputCard : ℝ) / (queryCount : ℝ) = (inputSlotCard : ℝ) / (queryCard : ℝ) := by
    rw [hinput, ← hQ']
    push_cast
    field_simp
  rw [heq]
  have hcarrier : (0 : ℝ) < (carrierBound : ℝ) := by
    have : 0 < carrierBound := lt_of_lt_of_le hquery hN
    exact_mod_cast this
  have hstep : m / (carrierBound : ℝ) ≤ (inputSlotCard : ℝ) / (queryCard : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right hslot hcarrier.le) ?_
    exact div_le_div_of_nonneg_left (le_trans hm hslot) hquery' (by exact_mod_cast hN)
  exact mul_le_mul_of_nonneg_right hstep hlow

/-! ### 2. The pointwise split on a good line -/

set_option maxHeartbeats 24000000 in
/-- **The Claim 8.5 split on a good line, without dummy padding.**

For a random string `R` whose local view has at most `W` queries, on which the Claim 8.5 repair
event holds with tolerance `τ` and whose input slot is nonempty, the binary local distance to
acceptance is at least `min (spielmanRobustFactor bundleBits · |F|/(2W)) (|F|/W · lineRatio · τ)`,
where `lineRatio = rep · |I|/|F|` and `|I|` is the number of input slots on the line. This is the
analogue of `bundledPhysicalGeneral_goodLine_binaryLocalDistance_window_geRep` for the bare
verifier: the two shares are `proofCard/N` and `|I|/N` rather than `wP · proofCard/N` and
`wI · |I|/N`. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_windowBase_geRep
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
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
    let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (1 / 2 : ℝ)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (lineRatio * τ)
    min (spielmanRobustFactor bundleBits * proofLower) inputLower ≤
      binaryLocalDistToAccept V hA () z R := by
  classical
  dsimp only
  set V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVdef
  let M := bundledPhysicalGeneralFullQueryCountRep rep F h
  let I₀ := proximityInputSlot direction pivot R.1.lowLine inputPoint
  let I := proximityInputSlotRep rep direction pivot R.1.lowLine inputPoint
  let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
  let N := Nat.card S
  let t := factorialQueryRepeat M N
  let lineSlots := Nat.card I₀
  let lineRatio : ℝ := ((rep * lineSlots : ℕ) : ℝ) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (1 / 2 : ℝ)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (lineRatio * τ)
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
    (inputRepeat := 1) (proofRepeat := 1)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) rep basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
  have hPcard :
      (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card =
        t * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) := by
    simpa [hVdef, t, N, S, M, Nat.mul_assoc] using hcards.1
  have hICard :
      (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card =
        t * Nat.card I := by
    simpa [hVdef, t, N, S, M, I, Nat.mul_assoc] using hcards.2
  have hPpos : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card := by
    rw [hPcard]
    exact Nat.mul_pos ht (by positivity)
  have hICarrierPos :
      0 < (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card := by
    rw [hICard]
    exact Nat.mul_pos ht hIRepPos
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
  have hproofSplit := baseCarrier_proofTerm_lower_of_carrierBound
    (fieldCard := Fintype.card F)
    (algebraicCard := Fintype.card (bundledPhysicalGeneralQuerySlot F h))
    (carrierBound := W) (queryCard := N) (queryCount := factorialQueryCount M)
    (repeatCount := t)
    (proofCard := (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card)
    hFNat hNpos hNbound hQ hRepeat (by simpa using hPcard)
  have hinputSplit := baseCarrier_inputTerm_lower_of_carrierBound
    (carrierBound := W) (queryCard := N) (queryCount := factorialQueryCount M)
    (repeatCount := t)
    (inputCard := (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card)
    (inputSlotCard := Nat.card I) (m := (Fintype.card F : ℝ) * lineRatio) (inputLower := τ)
    hNpos hNbound hQ hRepeat (by simpa using hICard) hτ (by positivity) hslot
  let u₀ := V.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R
  have hC' : Set.Nonempty {c | V.acceptLocal () R c ∧ V.queryCompatible () R c} := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simpa [hVdef, exactWeightedAcceptingBaseCandidates] using hc⟩
  have hbranch : ∀ c, V.acceptLocal () R c → V.queryCompatible () R c →
      ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card : ℝ) /
          (factorialQueryCount M : ℝ) *
            ((Fintype.card F : ℝ) /
              ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ) *
                (1 / 2 : ℝ)) ≤
        baseProofContribution V () R u₀ c ∨
      ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card : ℝ) /
          (factorialQueryCount M : ℝ) * τ ≤
        baseInputContribution V () R u₀ c := by
    intro c hacc hcompat
    have hc : c ∈ exactWeightedAcceptingBaseCandidates V () R := by
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hacc, hcompat⟩
    have hcat := bundledPhysicalGeneral_goodLine_weightedCategorySplitRep rep hrep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits Nat.one_pos
      Nat.one_pos shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
      hdir decodedAt hdecodeAt p₀ correctedWord hcorrected hrepair c
      (by simpa [hVdef] using hc) hIpos
    have hweightP : 0 ≤
        ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card : ℝ) /
          (factorialQueryCount M : ℝ) := by positivity
    have hweightI : 0 ≤
        ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card : ℝ) /
          (factorialQueryCount M : ℝ) := by positivity
    rcases hcat with hin | hp
    · right
      rw [baseInputContribution_eq_share_mul_relativeDistance V () R u₀ c hICarrierPos]
      exact mul_le_mul_of_nonneg_left hin hweightI
    · left
      rw [baseProofContribution_eq_share_mul_relativeDistance V () R u₀ c hPpos]
      exact mul_le_mul_of_nonneg_left hp hweightP
  have hdist := binaryLocalDistToAccept_ge_of_separate_shares V hA hQ () z R hC' hbranch
  refine le_trans ?_ hdist
  refine min_le_min ?_ ?_
  · exact mul_le_mul_of_nonneg_left (by simpa [proofLower] using hproofSplit)
      spielmanRobustFactor_nonneg
  · refine le_trans (le_of_eq ?_) hinputSplit
    dsimp only [lineRatio]
    ring

/-! ### 3. Averaging on the good event -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 24000000 in
/-- Averaging `bundledPhysicalGeneral_goodLine_binaryLocalDistance_windowBase_geRep` over a good
event of probability at least `1 - η` on which the local view has at most `W` queries and at least
`slotLower` input slots: the expected binary local distance is at least the uniform lower bound
times `1 - η`. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_windowBase_geRep
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {slotLower τ η : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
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
    let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (1 / 2 : ℝ)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (slotRatio * τ)
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    uniform * (1 - η) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept V hA () z R) := by
  classical
  dsimp only
  set V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVdef
  let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (1 / 2 : ℝ)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (slotRatio * τ)
  let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hproofLower : 0 ≤ proofLower := by
    dsimp [proofLower]
    positivity
  have hinputLower : 0 ≤ inputLower := by
    dsimp [inputLower]
    positivity
  have huniform : 0 ≤ uniform := by
    dsimp [uniform]
    exact le_min (mul_nonneg spielmanRobustFactor_nonneg hproofLower) hinputLower
  have hpointGood : ∀ R, good R → uniform ≤ binaryLocalDistToAccept V hA () z R := by
    intro R hR
    let lineSlots := Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint)
    let lineRatio : ℝ := ((rep * lineSlots : ℕ) : ℝ) / Fintype.card F
    let pointInput : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (lineRatio * τ)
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
    have hfixed := bundledPhysicalGeneral_goodLine_binaryLocalDistance_windowBase_geRep rep hrep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hA
      shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint z R W (hgoodBound R hR) (hdir R.1.lowLine) decodedAt hdecodeAt (p₀ R)
      correctedWord (hcorrected R hR) hτ (hrepair R hR) hlinePos (by simpa [hVdef] using hC R)
    have hmin : uniform ≤
        min (spielmanRobustFactor bundleBits * proofLower) pointInput := by
      dsimp [uniform]
      exact min_le_min le_rfl hpointInput
    exact hmin.trans (by simpa [hVdef, proofLower, pointInput, lineRatio, lineSlots] using hfixed)
  have hpoint : ∀ R, (if good R then uniform else 0) ≤
      binaryLocalDistToAccept V hA () z R := by
    intro R
    by_cases hR : good R
    · simpa [hR] using hpointGood R hR
    · simp only [hR, ite_false]
      exact distanceToCode_nonneg _ _
  have hmasked : Probability.avg (fun R => if good R then uniform else 0) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept V hA () z R) := Probability.avg_le_avg hpoint
  have havguniform : Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
      if good R then uniform else 0) = uniform * Probability.eventProb good := by
    calc
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot => if good R then uniform else 0) =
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
    _ ≤ Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept V hA () z R) := hmasked

/-! ### 4. The good event from the Sampling Lemma -/

set_option maxHeartbeats 24000000 in
/-- **The general Claim 8.5 average with the Sampling window, without dummy padding.**

With `W = bundledPhysicalGeneralQueryCount F h + |F| + rep · generalSamplingSlotUpper K n F
samplingDelta`, the expected binary local distance is at least
`min (spielmanRobustFactor bundleBits · |F|/(2W)) (|F|/W · slotRatio · τ)` times
`1 - 5·samplingDelta/12`, provided the repair event has probability at least
`1 - samplingDelta/4`, the directions form a `lambda`-biased set and the parameter inequality
`hparam` holds. This is the analogue of
`bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_window_geRep` for the bare
verifier: the good event and its probability loss `5·samplingDelta/12` are the same; only the two
shares lose the outer weight. -/
theorem bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_windowBase_geRep
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {lambda samplingDelta τ : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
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
    let proofLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (1 / 2 : ℝ)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (W : ℝ) * (slotRatio * τ)
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    uniform * (1 - 5 * samplingDelta / 12) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept V hA () z R) := by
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
  have haverage := bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_windowBase_geRep
    (slotLower := slotLower) (τ := τ) (η := 5 * samplingDelta / 12) rep hrep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hA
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
