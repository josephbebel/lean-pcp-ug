import PCP.BGHSV04.General.Tiled.Shares
import PCP.BGHSV04.General.Window.InputArm

/-!
# The Claim-8.5 bound for the tiled verifier on a single line

This file proves the per-line and averaged forms of the input case of Claim 8.5 (Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to
Coding*) for the tiled verifier `bundledPhysicalGeneralSymbolQueryVerifierTiled w`. They are the
tiled analogues of `bundledPhysicalGeneral_goodLine_binaryLocalDistance_window_geRep` and its
average (`PCP.BGHSV04.General.Window.InputArm`).

This is where the factor `m^{Θ(m)}` of the untiled construction disappears. The untiled statement
takes an abstract bound `W` on the number of queries, with the hypothesis
`hNW : Nat.card (…SlotRep … R) ≤ W`, because the size of the query set with repeated input positions
depends on the sampled line and no single `W` is both an upper bound and tight; the Sampling window
supplies a usable `W`, at the cost of the full charge `rep·|F|`. Here the size of the query set is
given by an equality (`bundledPhysicalGeneralFullQuerySlotTiled_card`), so the bound is taken at
that size itself: there is no `W`, no Sampling window, no deviation loss, no injectivity hypothesis
`hinj`, and no `rep`.

The tiling costs an additive `loss` in the input case instead, and
`PCP.BGHSV04.General.TiledWindow.InputBudget` shows that it must be `Θ(γ·δ)`, not `Θ(γ)`.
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
/-- **Claim 8.5 on one good line, for the tiled verifier.** If the line of the random string `R`
satisfies the Claim-8.5 repair event, has at least one and at most `w` input positions, and the
imbalance `(number of input positions)/w` is at most `loss` with `τ - loss ≥ 0`, then the binary
distance to acceptance of the §8.3 weighted mix of the verifier at `R` is at least
`min (factor·proofLower) inputLower`, the smaller of the fixed proof share and the tiled input
share. Both shares are taken against the exact tiled query count
`bundledPhysicalGeneralFullQueryCountTiled w F h = (7|F| + h) + w`, which involves neither the
sampled line nor `rep`. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_tiled_ge
    {w : ℕ} {loss : ℝ}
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
    let lineRatio : ℝ := (w : ℝ) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * lineRatio * (τ - loss))
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    min (spielmanRobustFactor bundleBits * proofLower) inputLower ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R := by
  classical
  dsimp only
  let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := bundledPhysicalGeneralFullQueryCountTiled w F h
  let S := bundledPhysicalGeneralFullQuerySlotTiled w F h
  let N := Nat.card S
  let t := factorialQueryRepeat M N
  let lineRatio : ℝ := (w : ℝ) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * lineRatio * (τ - loss))
  let hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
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
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
  have hPcard :
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card =
        proofRepeat * t *
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) := by
    simpa [V, t, N, S, M, Nat.mul_assoc] using hcards.1
  have hICard :
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card = inputRepeat * t * w := by
    simpa [V, t, N, S, M, Nat.mul_assoc] using hcards.2
  have hPpos : 0 <
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card := by
    rw [hPcard]
    exact Nat.mul_pos (Nat.mul_pos hProof ht) (by positivity)
  have hICarrierPos : 0 <
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V () R).card := by
    rw [hICard]
    exact Nat.mul_pos (Nat.mul_pos hInput ht) hwpos
  have hFNat : 0 < Fintype.card F := Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast hFNat
  have hlineRatio : 0 ≤ lineRatio := by dsimp [lineRatio]; positivity
  have hslot : (Fintype.card F : ℝ) * lineRatio ≤ (w : ℝ) := by
    dsimp [lineRatio]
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
    (inputSlotCard := w) (m := lineRatio) (inputLower := τ - loss)
    hFNat hNpos hNbound (by omega) hQ hRepeat (by simpa using hICard) hτ hlineRatio hslot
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
          weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat * (τ - loss) ≤
        weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V () R u₀ c := by
    intro c hacc hcompat
    have hc : c ∈ exactWeightedAcceptingBaseCandidates V () R := by
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hacc, hcompat⟩
    have hcat := bundledPhysicalGeneral_goodLine_weightedCategorySplitTiled
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hinj hcard hbits hInput hProof
      hwpos shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
      hdir decodedAt hdecodeAt p₀ correctedWord hcorrected hrepair hw hloss c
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
            weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat * (τ - loss)) := by
    refine min_le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_left
        (by simpa [proofLower] using hproofSplit) spielmanRobustFactor_nonneg
    · simpa [inputLower] using hinputSplit
  exact hfixed.trans hdist

set_option maxHeartbeats 24000000 in
/-- **The average of the tiled Claim-8.5 bound over a good event.** If an event `good` has
probability at least `1 - budget` and every random string in it satisfies the hypotheses of
`bundledPhysicalGeneral_goodLine_binaryLocalDistance_tiled_ge`, then the expected binary distance
to acceptance is at least `min (factor·proofLower) inputLower · (1 - budget)`. This is the tiled
analogue of `bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_window_geRep`.

Two hypotheses of the untiled statement have no counterpart here. There is no query bound `W` and
so no `hgoodBound`, since the size of the tiled query set is the same on every line; and there is
no `slotLower`, so no Sampling lower bound on the number of input positions, since the input share
`w/(C + w)` does not depend on the line. The good event only has to ensure that the line contains
some input position, so that the tiling exists.

The width and imbalance hypotheses `hw`/`hloss` are required on the good event only. On every line
`Nat.card I₀(R) ≤ C`, so a bound valid on all lines is only `C/w ≈ γ/24`, the loss proportional to
`γ` that `tiledInputArm_absoluteLoss_fails` rules out. The Sampling upper tail, which is part of
the good event, makes the imbalance proportional to `γ·δ`. -/
theorem bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_tiled_ge
    {w : ℕ} {loss budget τ : ℝ}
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
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (p₀ : GeneralTestRandom F Y l n h pivot → Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (good : GeneralTestRandom F Y l n h pivot → Prop)
    (hgood : 1 - budget ≤ Probability.eventProb good)
    (hdir : ∀ line : canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hτ : 0 ≤ τ - loss)
    (hw : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤ w)
    (hloss : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) / (w : ℝ) ≤ loss)
    (hIposGood : ∀ R, good R →
      0 < Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint))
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
    let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * (τ - loss))
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    uniform * (1 - budget) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z R) := by
  classical
  dsimp only
  let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := bundledPhysicalGeneralFullQueryCountTiled w F h
  let slotRatio : ℝ := (w : ℝ) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
    (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * (τ - loss))
  let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
  let hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hslotRatio : 0 ≤ slotRatio := by dsimp [slotRatio]; positivity
  have hproofLower : 0 ≤ proofLower := by dsimp [proofLower]; positivity
  have hinputLower : 0 ≤ inputLower := by
    dsimp [inputLower]
    have : (0 : ℝ) ≤ (inputRepeat : ℝ) * slotRatio * (τ - loss) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hslotRatio) hτ
    positivity
  have huniform : 0 ≤ uniform :=
    le_min (mul_nonneg spielmanRobustFactor_nonneg hproofLower) hinputLower
  have hpointGood : ∀ R, good R → uniform ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R := by
    intro R hR
    have hfixed := bundledPhysicalGeneral_goodLine_binaryLocalDistance_tiled_ge
      (loss := loss) (τ := τ)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof hK hA
      hwpos shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z R (hdir R.1.lowLine) decodedAt hdecodeAt (p₀ R) correctedWord
      (hcorrected R hR) hτ (hrepair R hR) (hw R hR) (hloss R hR) (hIposGood R hR) (hC R)
    exact (by simpa [V, uniform, proofLower, inputLower, slotRatio, M] using hfixed)
  have hpoint : ∀ R, (if good R then uniform else 0) ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R := by
    intro R
    by_cases hR : good R
    · simpa [hR] using hpointGood R hR
    · simp only [hR, ite_false]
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
      _ = uniform * Probability.avg (fun R => if good R then 1 else 0) := by rw [Probability.avg_mul_left]
      _ = uniform * Probability.eventProb good := rfl
  calc
    uniform * (1 - budget) ≤ uniform * Probability.eventProb good :=
      mul_le_mul_of_nonneg_left hgood huniform
    _ = Probability.avg (fun R => if good R then uniform else 0) := havguniform.symm
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA () z R) := hmasked

end

end
end PCP.BGHSV04
