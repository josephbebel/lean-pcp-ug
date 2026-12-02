import PCP.BGHSV04.Common.ValidSymbolAggregate

/-!
# Soundness bounds for proofs with valid symbols

When every queried proof symbol of the common two-index verifier decodes to a field element and
one of the terminal, zero-propagation or edge alternatives of Lemma 8.8 holds, the soundness
analysis bounds the proof distance below by `commonTwoIndexValidSymbolProofLower`. This file
proves that bound positive, and transfers lower bounds on the proof part and on the input part of
the exact weighted distance separately to the binary local distance of the binary verifier; the
minimum of the two bounds is taken only at the end
(`exactWeightedBinaryLocalDistToAccept_avg_ge_of_separate_distances`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The lower bound on the proof distance of the common verifier for proofs with valid symbols:
the minimum of the terminal bound `1 - 9ε`, the zero-propagation bound `(1 - 19ε) / 2` and the
edge bound `(1 - 41ε) / 5`, each scaled by the share of its query slots and the normalizations
of the corresponding test. -/
def commonTwoIndexValidSymbolProofLower
    {F : Type} [Field F] [Fintype F]
    (ε : ℝ) (B hX Aalg : ℕ) : ℝ :=
  min ((Fintype.card F : ℝ) / ((Aalg + Fintype.card F : ℕ) : ℝ) * (1 - 9 * ε))
    (min
      ((Fintype.card (zeroPropagationQueryIndex F
          (Fintype.card (Fin hX → ZMod 2))) : ℝ) /
        ((Aalg + Fintype.card F : ℕ) : ℝ) *
        (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
          (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          ((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ)) *
          ((1 - 19 * ε) / 2)))
      ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
        ((Aalg + Fintype.card F : ℕ) : ℝ) *
        ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5))))

/-- The proof lower bound is positive for `0 < ε < 1 / 41`, `0 < hX ≤ B` and `Aalg > 0`. -/
theorem commonTwoIndex_validSymbolProofLower_pos
    {F : Type} [Field F] [Fintype F]
    {ε : ℝ} {B hX Aalg : ℕ}
    (hε : 0 < ε) (hε41 : 41 * ε < 1)
    (hB : 0 < B) (hhX : 0 < hX) (hXle : hX ≤ B)
    (hAalg : 0 < Aalg) :
    0 < commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg := by
  classical
  have hF_nat : 0 < Fintype.card F := Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast hF_nat
  have hzero_nat :
      0 < Fintype.card (zeroPropagationQueryIndex F
        (Fintype.card (Fin hX → ZMod 2))) := by
    rw [zeroPropagationQueryIndex_card]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) hF_nat) _
  have hzero : (0 : ℝ) < Fintype.card (zeroPropagationQueryIndex F
      (Fintype.card (Fin hX → ZMod 2))) := by
    exact_mod_cast hzero_nat
  have hedge_nat : 0 < Fintype.card (edgeQuerySlot F (5 * hX)) := by
    rw [edgeQuerySlot_card]
    have h5 : 0 < 5 := by omega
    have h5hX : 0 < 5 * hX := Nat.mul_pos h5 hhX
    have h5hX5 : 0 < 5 * hX * 5 := Nat.mul_pos h5hX h5
    exact Nat.mul_pos h5hX5 hF_nat
  have hedge : (0 : ℝ) < Fintype.card (edgeQuerySlot F (5 * hX)) := by
    exact_mod_cast hedge_nat
  have h5hX : 0 < 5 * hX := Nat.mul_pos (by omega) hhX
  have h5B : 0 < 5 * B := Nat.mul_pos (by omega) hB
  have hquot : 0 < (5 * B) / (5 * hX) := by
    apply Nat.div_pos
    · exact Nat.mul_le_mul_left 5 hXle
    · exact h5hX
  have hquotR : (0 : ℝ) < ((5 * B) / (5 * hX) : ℕ) := by
    exact_mod_cast hquot
  have h5hXR : (0 : ℝ) < (5 * hX : ℕ) := by
    exact_mod_cast h5hX
  have h5BR : (0 : ℝ) < (5 * B : ℕ) := by
    exact_mod_cast h5B
  have hfin5x2_nat :
      0 < Fintype.card (Fin (5 * hX) × Fin 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos h5hX (by omega)
  have hfin5x2 : (0 : ℝ) < Fintype.card (Fin (5 * hX) × Fin 2) := by
    exact_mod_cast hfin5x2_nat
  have hfin5_nat : 0 < Fintype.card (Fin (5 * hX)) := by
    simp only [Fintype.card_fin]
    exact h5hX
  have hfin5 : (0 : ℝ) < Fintype.card (Fin (5 * hX)) := by
    exact_mod_cast hfin5_nat
  have hfin2F_nat : 0 < Fintype.card (Fin 2 × F) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (by omega) hF_nat
  have hfin2F : (0 : ℝ) < Fintype.card (Fin 2 × F) := by
    exact_mod_cast hfin2F_nat
  have hden_nat : 0 < Aalg + Fintype.card F :=
    Nat.add_pos_left hAalg _
  have hden : (0 : ℝ) < (Aalg + Fintype.card F : ℕ) := by
    exact_mod_cast hden_nat
  have hs9 : (0 : ℝ) < 1 - 9 * ε := by
    nlinarith [hε41]
  have hs19 : (0 : ℝ) < 1 - 19 * ε := by
    nlinarith [hε41]
  have hs41 : (0 : ℝ) < 1 - 41 * ε := by
    nlinarith [hε41]
  have hfirst :
      0 < (Fintype.card F : ℝ) / ((Aalg + Fintype.card F : ℕ) : ℝ) *
        (1 - 9 * ε) := by
    positivity
  have hsecond :
      0 < (Fintype.card (zeroPropagationQueryIndex F
          (Fintype.card (Fin hX → ZMod 2))) : ℝ) /
        ((Aalg + Fintype.card F : ℕ) : ℝ) *
        (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) / (5 * B : ℝ) *
          (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
          ((Fintype.card (Fin 2 × F) : ℝ) /
            (Fintype.card (zeroPropagationQueryIndex F
              (Fintype.card (Fin hX → ZMod 2))) : ℝ)) *
          ((1 - 19 * ε) / 2)) := by
    positivity
  have hthird :
      0 < (Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) /
        ((Aalg + Fintype.card F : ℕ) : ℝ) *
        ((1 / (Fintype.card (Fin (5 * hX)) : ℝ)) * ((1 - 41 * ε) / 5)) := by
    positivity
  unfold commonTwoIndexValidSymbolProofLower
  exact lt_min hfirst (lt_min hsecond hthird)

/-- The proof carrier of the weighted binary verifier holds at least a
`proofRepeat / ((Aalg + 2|F|)(inputRepeat + proofRepeat))` fraction of the weighted queries. -/
theorem commonTwoIndex_validSymbolProofCarrier_lower
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F
    let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
    let V := symbolQueryLift
      (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits
    (proofRepeat : ℝ) /
        ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
        (inputRepeat + proofRepeat : ℝ) ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let total := weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : 0 < (inputRepeat + proofRepeat : ℝ) := by
    exact_mod_cast hsum
  have htotal : (0 : ℝ) < total := by
    dsimp [total, weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQ hsum
  let proofWeight : ℝ :=
    (proofRepeat : ℝ) / ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
      (inputRepeat + proofRepeat : ℝ)
  have hcarrier : proofWeight ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V X R).card : ℝ) / total := by
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let hinj : Function.Injective inputPoint :=
      commonTwoIndexInputPoint_injective basis hBf hB X
    let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
    have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
      dsimp [N, M, inputPoint, rX]
      exact shortQuerySlot_instance_repeat_to_common hXle inputPoint hinj direction pivot rX
    have hNpos : 0 < N := by
      dsimp [N]
      exact shortQuerySlotOfRandom_card_pos inputPoint hinj direction pivot rX
    have hNbound : N ≤ Aalg + 2 * Fintype.card F := by
      dsimp [N, Aalg]
      exact shortQuerySlotOfRandom_card_le inputPoint hinj direction pivot rX
    have hrepeatPos : 0 < factorialQueryRepeat M N := by
      apply Nat.pos_of_mul_pos_left
      rw [hRepeat]
      exact hQ
    have hrepeatReal : (N : ℝ) * (factorialQueryRepeat M N : ℝ) = factorialQueryCount M := by
      exact_mod_cast hRepeat
    have hNReal : 0 < (N : ℝ) := by exact_mod_cast hNpos
    have hNboundReal : (N : ℝ) ≤
        ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) := by
      exact_mod_cast hNbound
    have hAF : 0 < ((Aalg + Fintype.card F : ℕ) : ℝ) := by positivity
    have hPcard := commonTwoIndex_weightedProofCarrier_card
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot X R
    have hPcard' :
        (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card = proofRepeat * factorialQueryRepeat M N *
            (Aalg + Fintype.card F) := by
      change (weightedProofCarrier (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R).card =
        proofRepeat * factorialQueryRepeat M N * (Aalg + Fintype.card F) at hPcard
      exact hPcard
    have hρeq :
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) =
        (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      rw [hPcard']
      dsimp [total, weightedQueryCount]
      simp only [Nat.cast_mul, Nat.cast_add]
      rw [← hrepeatReal]
      field_simp [ne_of_gt hNReal, ne_of_gt hsumReal,
        ne_of_gt hrepeatPos, ne_of_gt hAF]
    have hNlower : proofWeight ≤
        (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      dsimp [proofWeight]
      apply div_le_div_of_nonneg_right
      · apply div_le_div_of_nonneg_left
        · positivity
        · exact hNReal
        · exact hNboundReal
      · exact le_of_lt hsumReal
    have hAFone : (1 : ℝ) ≤ ((Aalg + Fintype.card F : ℕ) : ℝ) := by
      have hF : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast Fintype.card_pos
      calc
        (1 : ℝ) ≤ (Fintype.card F : ℝ) := hF
        _ ≤ (Aalg : ℝ) + (Fintype.card F : ℝ) := by
          exact le_add_of_nonneg_left (by positivity)
        _ = ((Aalg + Fintype.card F : ℕ) : ℝ) := by
          simp only [Nat.cast_add]
    have hfactor : (1 : ℝ) / ((Aalg + Fintype.card F : ℕ) : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hAF).2
      simpa only [one_mul] using hAFone
    have hcardNonneg : 0 ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total := by
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt htotal)
    calc
      proofWeight ≤ (proofRepeat : ℝ) / (N : ℝ) /
          (inputRepeat + proofRepeat : ℝ) := hNlower
      _ = ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total *
          (1 / ((Aalg + Fintype.card F : ℕ) : ℝ)) := hρeq.symm
      _ ≤ ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) / total := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor hcardNonneg
  simpa [proofWeight, V, QV, D, hX, hXle, Aalg, M, total]
    using hcarrier

/-- Transfer of a proof-part bound to the binary verifier: if the proof carrier holds at least a
`proofWeight` fraction of the weighted queries on every random string and the average exact
weighted proof distance is at least `proofLower`, then the average binary local distance is at
least the Spielman robustness factor times `proofWeight * proofLower`. The carrier ratio is used
pointwise, only to lift the proof contribution into the full distance to the code. -/

theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_proof_distance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    (proofWeight proofLower : ℝ)
    (hweight : 0 < proofWeight)
    (hcarrier : ∀ R, proofWeight ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ))
    (hC : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hproofAvg : proofLower ≤ Probability.avg (fun R =>
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
          (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R))) :
    spielmanRobustFactor a * (proofWeight * proofLower) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have htotal : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    dsimp [weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQuery hsum
  have hC' : ∀ R, (exactWeightedAcceptingBaseCandidates V x R).Nonempty := by
    intro R
    rcases hC R with ⟨c, hc⟩
    exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
  have hfixed : ∀ R,
      proofWeight * exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) ≤
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
    intro R
    have hweightDistance : 0 ≤
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) :=
      exactWeightedProofDistanceToAccept_nonneg V x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
    have hdist := exactWeightedDistanceToAccept_ge_of_proof_distance
      V hQuery hK hProofLen hInput hProof x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
      (by
        have hratio : 0 <
            ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R).card : ℝ) /
              (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) :=
          lt_of_lt_of_le hweight (hcarrier R)
        have hcardReal : 0 <
            ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R).card : ℝ) := by
          rcases (div_pos_iff.mp hratio) with hpos | hneg
          · exact hpos.1
          · exact False.elim ((not_lt_of_ge (le_of_lt htotal)) hneg.2)
        exact_mod_cast hcardReal)
      (hC' R)
    calc
      proofWeight * exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) ≤
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
            exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V x R
                (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) :=
        mul_le_mul_of_nonneg_right (hcarrier R) hweightDistance
      _ ≤ _ := by
        simpa only [weightedQueryCount] using hdist
  have hρ : proofWeight * proofLower ≤ Probability.avg (fun R =>
      proofWeight * exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
          (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
    calc
      proofWeight * proofLower ≤ proofWeight * Probability.avg (fun R =>
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R
              (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) :=
        mul_le_mul_of_nonneg_left hproofAvg (le_of_lt hweight)
      _ = Probability.avg (fun R => proofWeight *
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R
              (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
        rw [Probability.avg_mul_left]
  exact exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    V hQuery hK hProofLen hInput hProof hA x z
    (rho := fun R => proofWeight * exactWeightedProofDistanceToAccept
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R))
    (rhoLower := proofWeight * proofLower) hfixed hC hρ

/-- Transfer of an input-part bound to the binary verifier, the counterpart of
`exactWeightedBinaryLocalDistToAccept_avg_ge_of_proof_distance` for the input copies. The
carrier lower bound is required on every random string, so an empty input carrier never counts
as a positive input contribution. -/

theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_input_distance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    (inputWeight inputLower : ℝ)
    (hweight : 0 < inputWeight)
    (hcarrier : ∀ R, inputWeight ≤
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ))
    (hC : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hinputAvg : inputLower ≤ Probability.avg (fun R =>
      exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
          (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R))) :
    spielmanRobustFactor a * (inputWeight * inputLower) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have htotal : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    dsimp [weightedQueryCount]
    exact_mod_cast Nat.mul_pos hQuery hsum
  have hC' : ∀ R, (exactWeightedAcceptingBaseCandidates V x R).Nonempty := by
    intro R
    rcases hC R with ⟨c, hc⟩
    exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
  have hfixed : ∀ R,
      inputWeight * exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) ≤
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
    intro R
    have hweightDistance : 0 ≤
        exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) :=
      exactWeightedInputDistanceToAccept_nonneg V x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
    have hdist := exactWeightedDistanceToAccept_ge_of_input_distance
      V hQuery hK hProofLen hInput hProof x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
      (by
        have hratio : 0 <
            ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R).card : ℝ) /
              (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) :=
          lt_of_lt_of_le hweight (hcarrier R)
        have hcardReal : 0 <
            ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R).card : ℝ) := by
          rcases (div_pos_iff.mp hratio) with hpos | hneg
          · exact hpos.1
          · exact False.elim ((not_lt_of_ge (le_of_lt htotal)) hneg.2)
        exact_mod_cast hcardReal)
      (hC' R)
    calc
      inputWeight * exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) ≤
          ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
            exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V x R
                (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) :=
        mul_le_mul_of_nonneg_right (hcarrier R) hweightDistance
      _ ≤ _ := by
        simpa only [weightedQueryCount] using hdist
  have hρ : inputWeight * inputLower ≤ Probability.avg (fun R =>
      inputWeight * exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
          (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
    calc
      inputWeight * inputLower ≤ inputWeight * Probability.avg (fun R =>
          exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R
              (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) :=
        mul_le_mul_of_nonneg_left hinputAvg (le_of_lt hweight)
      _ = Probability.avg (fun R => inputWeight *
          exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R
              (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
        rw [Probability.avg_mul_left]
  exact exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    V hQuery hK hProofLen hInput hProof hA x z
    (rho := fun R => inputWeight * exactWeightedInputDistanceToAccept
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R))
    (rhoLower := inputWeight * inputLower) hfixed hC hρ

/-- If either the proof-part or the input-part bound holds, the average binary local distance is
at least the Spielman robustness factor times the minimum of `proofWeight * proofLower` and
`inputWeight * inputLower`. The minimum is taken after one of the two bounds is established, as
in the paper's weighted argument. -/

theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_separate_distances
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    (proofWeight inputWeight proofLower inputLower : ℝ)
    (hproofWeight : 0 < proofWeight)
    (hinputWeight : 0 < inputWeight)
    (hproofCarrier : ∀ R, proofWeight ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ))
    (hinputCarrier : ∀ R, inputWeight ≤
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ))
    (hC : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hbranch : proofLower ≤ Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) ∨
      inputLower ≤ Probability.avg (fun R =>
        exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R))) :
    spielmanRobustFactor a * min (proofWeight * proofLower) (inputWeight * inputLower) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  rcases hbranch with hproof | hinput
  · rw [mul_min_of_nonneg _ _ spielmanRobustFactor_nonneg]
    exact (min_le_left _ _).trans
      (exactWeightedBinaryLocalDistToAccept_avg_ge_of_proof_distance
        V hQuery hK hProofLen hInput hProof hA x z proofWeight proofLower hproofWeight
        hproofCarrier hC hproof)
  · rw [mul_min_of_nonneg _ _ spielmanRobustFactor_nonneg]
    exact (min_le_right _ _).trans
      (exactWeightedBinaryLocalDistToAccept_avg_ge_of_input_distance
        V hQuery hK hProofLen hInput hProof hA x z inputWeight inputLower hinputWeight
        hinputCarrier hC hinput)

/-- The binary lower bound for proofs with valid symbols: if the decoded proof of `z` encodes the
tables `(assignment, constraint)` and, for polynomials `A`, `P` of bounded degree, the terminal,
zero-propagation or edge alternative holds, then the average binary local distance of the weighted binary verifier is at least the
Spielman robustness factor times the proof-carrier share times
`commonTwoIndexValidSymbolProofLower`. -/

theorem commonTwoIndex_validSymbolProofDistance_avg_ge_of_binary
    {n B f answerBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    {ε : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (hA : 0 < answerBits)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hn : 0 < n)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (X : CircuitValueInput n)
    (z : Fin (n + binaryProofLength answerBits
      (proofOracleLength F (5 * B) 1)) → Fin 2)
    (assignment : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F)
    (P : Fin (5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegreeA : ∀ i, (A i).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ constraintDegree)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max
                (Fintype.card (Fin (RouteDimension
                    (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤ degreeBound)
    (hrootConstraint : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hvalid : commonTwoIndexTerminalAlternative ε constraint P ∨
      commonTwoIndexZeroAlternative basis
          ((commonTwoIndexRouteDimension_le X hB).trans hBf) ε constraint P ∨
      commonTwoIndexEdgeAlternative ε (commonTwoIndexLayerPos X) assignment constraint A P
        (commonTwoIndexEdgeTarget basis hh4 X
          ((commonTwoIndexRouteDimension_le X hB).trans hBf)
          hGateCardCommon (commonTwoIndexLayerPos X) A))
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        commonTwoIndexDecodedFieldProof hbits z
          (Fin.castLE
            (inputPadded_proofOracleLength_le_common X
              (commonTwoIndexRouteDimension_le X hB))
            (Fin.natAdd n (proofOraclePosition x s)))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)))
    let QV := commonTwoIndexQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
    let V := symbolQueryLift QV hbits
    let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
      rw [proofOracleLength_eq]
      have hBpos : 0 < B := by
        exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
      positivity
    let proofLower : ℝ := commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg
    spielmanRobustFactor answerBits *
        ((proofRepeat : ℝ) /
          ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * proofLower ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof) hA X z R) := by
  classical
  dsimp
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let Aalg := Fintype.card (algebraicQuerySlot F (5 * hX) 0
    (Fintype.card (Fin hX → ZMod 2)))
  let QV := commonTwoIndexQueryVerifier
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
  let V := symbolQueryLift QV hbits
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let hProofLen : 0 < proofOracleLength F (5 * B) 1 := by
    rw [proofOracleLength_eq]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hBpos : 0 < B := by
      exact lt_of_lt_of_le (Nat.clog_pos (by omega) (by omega)) hB
    positivity
  let proofWeight : ℝ :=
    (proofRepeat : ℝ) / ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
      (inputRepeat + proofRepeat : ℝ)
  let proofLower : ℝ := commonTwoIndexValidSymbolProofLower (F := F) ε B hX Aalg
  have hproofAvg : proofLower ≤ Probability.avg (fun R =>
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V X R
          (V.localView X (binaryExtractInput z) (binaryDecodedProofNearest z) R)) := by
    simpa [proofLower, commonTwoIndexValidSymbolProofLower, V, QV, D, hX, hXle, Aalg] using
      (commonTwoIndex_validSymbolProofDistance_avg_ge
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) hProof basis hh4 hBf hB
        hGateCardCommon hbits hcard direction pivot X z assignment constraint A P hdegreeA
        hdegreeP hresDegree₀ hresDegree₁ hrootConstraint hroot hvalid hencode)
  have hQ : 0 < factorialQueryCount M := by
    dsimp [M, factorialQueryCount]
    exact Nat.factorial_pos _
  have hcarrier : ∀ R,
      proofWeight ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) := by
    intro R
    have h := commonTwoIndex_validSymbolProofCarrier_lower
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      hInput hProof X R
    change
      (proofRepeat : ℝ) / ((Aalg + 2 * Fintype.card F : ℕ) : ℝ) /
          (inputRepeat + proofRepeat : ℝ) ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V X R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) at h
    exact h
  have hC : ∀ R, Set.Nonempty {c | V.acceptLocal X R c ∧ V.queryCompatible X R c} := by
    intro R
    rcases commonTwoIndex_mixedAcceptingCode_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
        hcard X R with ⟨view, hview⟩
    exact ⟨view, by simpa [V, QV, exactWeightedAcceptingBaseCandidates] using hview⟩
  have hweight : 0 < proofWeight := by
    dsimp [proofWeight]
    positivity
  have hbin := exactWeightedBinaryLocalDistToAccept_avg_ge_of_proof_distance
    V hQ hn hProofLen hInput hProof hA X (fun _ => z) proofWeight proofLower
    hweight hcarrier hC hproofAvg
  simpa [proofWeight, proofLower, V, QV, D, hX, hXle, Aalg,
    hProofLen, mul_assoc] using hbin

end

end
end PCP.BGHSV04
