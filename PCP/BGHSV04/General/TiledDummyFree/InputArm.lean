import PCP.BGHSV04.General.TiledWindow.LocalDistance
import PCP.BGHSV04.General.DummyFree.InputArm

/-!
# The Claim-8.5 input alternative for the tiled dummy-free verifier

This file bounds the binary local distance to acceptance of the tiled dummy-free verifier on a
good line, from the Claim-8.5 category split (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust
PCPs of Proximity*, §8). Compare:

* `bundledPhysicalGeneral_goodLine_binaryLocalDistance_tiled_ge` (tiled, with the dummy-padded
  §8.3 weighting): the two masses are `wI · (w/M)` and `wP · (Cr/M)`, products of two separately
  capped shares;
* `bundledPhysicalGeneral_goodLine_binaryLocalDistance_windowBase_geRep` (dummy-free, with repeated
  input queries): the shares are taken against a window `W` rather than the slot count, and the
  line's own slot count `rep·|I₀(R)|` enters the input share.

Here the masses are `w/M` and `Cr/M` with `M = (7|F| + h) + w` the exact tiled slot count: they
sum to `1` and do not depend on the line. The proof applies
`baseCarrier_proofTerm_lower_of_carrierBound` and `baseCarrier_inputTerm_lower_of_carrierBound`,
which are stated for an arbitrary slot bound and repeat count, and
`bundledPhysicalGeneral_goodLine_weightedCategorySplitTiled` at `inputRepeat = proofRepeat = 1`;
the latter concerns relative distances, which do not depend on the repeat counts.

The hypotheses `hw`/`hloss` are assumed on the good line only, not on every line: `Nat.card I₀(R)`
is only bounded by `Cr` on every line, so a bound valid on all lines would make `loss`
proportional to `γ`, and `tiledInputArm_absoluteLoss_fails` shows that is too large (see
`bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_tiled_ge`).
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
/-- **The tiled dummy-free Claim-8.5 bound on a good line.**  If the line satisfies the local
repair event at threshold `τ`, its input slot is nonempty with `|I₀| ≤ w`, `|I₀|/w ≤ loss`,
`τ - loss ≥ 0`, and the verifier has an accepting candidate on `R`, then the binary local distance
to acceptance on `R` is at least
`min (spielmanRobustFactor bundleBits · |F|/M · 1/2) (w/M · (τ - loss))`, where
`M = (7|F| + h) + w` is the exact tiled slot count. Neither share carries an outer weighting
factor. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_baseTiled_ge
    {w : ℕ} {loss : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K) (hA : 0 < bundleBits) (hwpos : 0 < w)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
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
    {τ : ℝ} (hτ : 0 ≤ τ - loss)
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
    (hw : Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤ w)
    (hloss : (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) / (w : ℝ) ≤
      loss)
    (hIpos : 0 < Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint))
    (hC : (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierTiled w
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      () R).Nonempty) :
    let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let M := bundledPhysicalGeneralFullQueryCountTiled w F h
    let slotRatio : ℝ := (w : ℝ) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) * (1 / 2 : ℝ)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) * (slotRatio * (τ - loss))
    min (spielmanRobustFactor bundleBits * proofLower) inputLower ≤
      binaryLocalDistToAccept V hA () z R := by
  classical
  dsimp only
  set V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVdef
  let M := bundledPhysicalGeneralFullQueryCountTiled w F h
  let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
  let N := Nat.card S
  let t := factorialQueryRepeat M N
  let slotRatio : ℝ := (w : ℝ) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) * (1 / 2 : ℝ)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) * (slotRatio * (τ - loss))
  have hRepeat : N * t = factorialQueryCount M :=
    bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  have hQ : 0 < factorialQueryCount M := Nat.factorial_pos _
  have hNpos : 0 < N := by
    apply Nat.pos_of_mul_pos_right
    rw [hRepeat]; exact hQ
  have ht : 0 < t := by
    apply Nat.pos_of_mul_pos_left
    rw [hRepeat]; exact hQ
  have hNbound : N ≤ M := le_of_eq (bundledPhysicalGeneralFullQuerySlotTiled_card w F h)
  have hcards := bundledPhysicalGeneral_weightedCarrier_cardsTiled w
    (inputRepeat := 1) (proofRepeat := 1)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
  have hPcard :
      (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card =
        t * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) := by
    simpa [hVdef, t, N, S, M] using hcards.1
  have hICard :
      (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card = t * w := by
    simpa [hVdef, t, N, S, M] using hcards.2
  have hPpos : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card := by
    rw [hPcard]
    exact Nat.mul_pos ht (by positivity)
  have hICarrierPos :
      0 < (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card := by
    rw [hICard]
    exact Nat.mul_pos ht hwpos
  have hFNat : 0 < Fintype.card F := Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast hFNat
  have hslotRatio : 0 ≤ slotRatio := by dsimp [slotRatio]; positivity
  have hslot : (Fintype.card F : ℝ) * slotRatio ≤ (w : ℝ) := by
    dsimp [slotRatio]
    rw [mul_div_cancel₀ _ (ne_of_gt hF)]
  have hproofSplit := baseCarrier_proofTerm_lower_of_carrierBound
    (fieldCard := Fintype.card F)
    (algebraicCard := Fintype.card (bundledPhysicalGeneralQuerySlot F h))
    (carrierBound := M) (queryCard := N) (queryCount := factorialQueryCount M)
    (repeatCount := t)
    (proofCard := (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card)
    hFNat hNpos hNbound hQ hRepeat (by simpa using hPcard)
  have hinputSplit := baseCarrier_inputTerm_lower_of_carrierBound
    (carrierBound := M) (queryCard := N) (queryCount := factorialQueryCount M)
    (repeatCount := t)
    (inputCard := (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V () R).card)
    (inputSlotCard := w) (m := (Fintype.card F : ℝ) * slotRatio) (inputLower := τ - loss)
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
          (factorialQueryCount M : ℝ) * (τ - loss) ≤
        baseInputContribution V () R u₀ c := by
    intro c hacc hcompat
    have hc : c ∈ exactWeightedAcceptingBaseCandidates V () R := by
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hacc, hcompat⟩
    have hcat := bundledPhysicalGeneral_goodLine_weightedCategorySplitTiled
      (inputRepeat := 1) (proofRepeat := 1)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hinj hcard hbits Nat.one_pos
      Nat.one_pos hwpos shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
      hdir decodedAt hdecodeAt p₀ correctedWord hcorrected hrepair hw hloss c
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
  · exact mul_le_mul_of_nonneg_left hproofSplit spielmanRobustFactor_nonneg
  · refine le_trans (le_of_eq ?_) hinputSplit
    dsimp only [inputLower, slotRatio]
    ring

end

end
end PCP.BGHSV04
