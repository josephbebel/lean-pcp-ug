import PCP.BGHSV04.General.FullCarrier.GoodLineDistance

/-!
# Averaged Claim 8.5 bound at general ambient dimension

Claim 8.5 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, bounds the
local distance to acceptance of the binary verifier from below on one random line. This file
averages that pointwise bound over the random seed, restricted to a good event of probability at
least `1 - η` on which the Claim 8.5 local repair holds and the line meets at least `slotLower`
input locations (the lower bound the Sampling Lemma supplies).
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
/-- Averaged Claim 8.5 bound. Suppose a good event of probability at least `1 - η` on which the
line meets at least `slotLower > 0` input locations, the corrected input word agrees with the
repaired line polynomial `p₀ R`, and the Claim 8.5 repair event holds with threshold `τ`. Then the
average over seeds of the binary local distance to acceptance of the mixed (input- and
proof-repeated) verifier is at least `uniform * (1 - η)`, where `uniform` is the minimum of the
proof-side bound (scaled by `spielmanRobustFactor bundleBits`) and the input-side bound. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_geRep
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
    (good : GeneralTestRandom F Y l n h pivot → Prop)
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
    let M := bundledPhysicalGeneralFullQueryCountRep rep F h
    let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / M /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / M /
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
  let M := bundledPhysicalGeneralFullQueryCountRep rep F h
  let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / M /
    (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ := (Fintype.card F : ℝ) / M /
    (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * τ)
  let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
  let hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hMNat : 0 < M := by
    dsimp [M, bundledPhysicalGeneralFullQueryCountRep]
    have hbase := bundledPhysicalGeneralQueryCount_pos F h
    omega
  have hM : (0 : ℝ) < M := by exact_mod_cast hMNat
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
    let pointInput : ℝ := (Fintype.card F : ℝ) / M /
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
    have hfixed := bundledPhysicalGeneral_goodLine_binaryLocalDistance_geRep rep hrep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof hK hA
      shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint z R (hdir R.1.lowLine) decodedAt hdecodeAt (p₀ R) correctedWord
      (hcorrected R hR) hτ (hrepair R hR) hlinePos (hC R)
    have hmin : uniform ≤
        min (spielmanRobustFactor bundleBits * proofLower) pointInput := by
      dsimp [uniform]
      exact min_le_min le_rfl hpointInput
    exact hmin.trans (by simpa [V, M, proofLower, pointInput, lineRatio, lineSlots] using hfixed)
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

end

end
end PCP.BGHSV04
