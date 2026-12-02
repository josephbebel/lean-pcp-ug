import PCP.BGHSV04.Binary.ExactWeightedQuery

/-!
# Distance bounds for the weighted binary verifier

The weighted verifier `exactWeightedMixedQueryVerifier` repeats each base query in an active
block and leaves the dummy block free. This file transfers distance lower bounds through that
weighting and then through the binary alphabet reduction `binaryProofQueryVerifier`: only the
active copies are charged when a weighted view is compared with an accepting one, and the
weighted view may be any nearest-codeword decoding of a binary oracle, since such a view satisfies
active-copy agreement (`exactWeightedBinaryDecodedLocalViewNearest_activeAgreement`).

## Main results

* `exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode`: a lower bound `rhoLower` on
  the expected weighted distance to acceptance gives `spielmanRobustFactor a * rhoLower` for the
  weighted binary verifier.
* `exactWeightedBinaryLocalDistToAccept_ge_of_separate_contributions`: the same transfer with the
  factor `spielmanRobustFactor a` charged only to the proof contribution.
-/

namespace PCP.BGHSV04
section

open PCP
open MixedQueryPCPVerifier

noncomputable section

/-- If two weighted views both satisfy active-copy agreement, the weighted distance between their
base views is at most their relative distance. -/
theorem exactWeightedRelativeDistance_le_of_active_views
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w₀ w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a)
    (hactive₀ : exactWeightedActiveAgreement V hInput hProof x R w₀)
    (hactive : exactWeightedActiveAgreement V hInput hProof x R w) :
    weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R
        (exactWeightedBaseView V hInput hProof x R w₀)
        (exactWeightedBaseView V hInput hProof x R w) ≤
      RobustLTC.relativeDistance w₀ w := by
  classical
  let S : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) :=
    weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R (exactWeightedBaseView V hInput hProof x R w₀)
      (exactWeightedBaseView V hInput hProof x R w)
  let T : Finset (Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :=
    Finset.univ.filter (fun q => w₀ q ≠ w q)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn finProdFinEquiv
    · intro js hjs
      have hjs' :
          (match V.query x R js.1 with
          | Sum.inl _ => js.2.1 < inputRepeat
          | Sum.inr _ => inputRepeat ≤ js.2.1) ∧
            exactWeightedBaseView V hInput hProof x R w₀ js.1 ≠
              exactWeightedBaseView V hInput hProof x R w js.1 := by
        change js ∈ Finset.univ.filter (fun js =>
          (match V.query x R js.1 with
          | Sum.inl _ => js.2.1 < inputRepeat
          | Sum.inr _ => inputRepeat ≤ js.2.1) ∧
            exactWeightedBaseView V hInput hProof x R w₀ js.1 ≠
              exactWeightedBaseView V hInput hProof x R w js.1) at hjs
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hjs
      rcases hjs' with ⟨hactiveCopy, hneBase⟩
      cases hq : V.query x R js.1 with
      | inl k =>
          have hs : js.2.1 < inputRepeat := by simpa [hq] using hactiveCopy
          have hw₀eq := hactive₀ js.1 js.2
          have hweq := hactive js.1 js.2
          simp only [hq] at hw₀eq hweq
          have hw₀eq' := hw₀eq hs
          have hweq' := hweq hs
          have hne : w₀ (finProdFinEquiv (js.1, js.2)) ≠
              w (finProdFinEquiv (js.1, js.2)) := by
            intro hEq
            apply hneBase
            calc
              exactWeightedBaseView V hInput hProof x R w₀ js.1 =
                  w₀ (finProdFinEquiv (js.1, js.2)) := hw₀eq'.symm
              _ = w (finProdFinEquiv (js.1, js.2)) := hEq
              _ = exactWeightedBaseView V hInput hProof x R w js.1 := hweq'
          simpa [T] using hne
      | inr p =>
          have hs : inputRepeat ≤ js.2.1 := by simpa [hq] using hactiveCopy
          have hw₀eq := hactive₀ js.1 js.2
          have hweq := hactive js.1 js.2
          simp only [hq] at hw₀eq hweq
          have hw₀eq' := hw₀eq hs
          have hweq' := hweq hs
          have hne : w₀ (finProdFinEquiv (js.1, js.2)) ≠
              w (finProdFinEquiv (js.1, js.2)) := by
            intro hEq
            apply hneBase
            calc
              exactWeightedBaseView V hInput hProof x R w₀ js.1 =
                  w₀ (finProdFinEquiv (js.1, js.2)) := hw₀eq'.symm
              _ = w (finProdFinEquiv (js.1, js.2)) := hEq
              _ = exactWeightedBaseView V hInput hProof x R w js.1 := hweq'
          simpa [T] using hne
    · intro p hp q hq heq
      exact finProdFinEquiv.injective heq
  have hS : weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
        (exactWeightedBaseView V hInput hProof x R w₀)
        (exactWeightedBaseView V hInput hProof x R w) =
      (S.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    rfl
  have hT : RobustLTC.relativeDistance w₀ w =
      (T.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    simp [RobustLTC.relativeDistance, RobustLTC.hammingDistance, T,
      weightedQueryCount]
  rw [hS, hT]
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have hden : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    exact_mod_cast hprod
  apply (div_le_div_iff_of_pos_right hden).2
  exact_mod_cast hcard

theorem exactWeightedRelativeDistance_eq_of_lifts
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u c : Fin queryCount → MixedQueryAnswer a) :
    weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u c =
      RobustLTC.relativeDistance
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u)
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c) := by
  classical
  let S : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) :=
    weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u c
  let T : Finset (Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :=
    Finset.univ.filter (fun q =>
      exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u q ≠
        exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c q)
  have hcard : S.card = T.card := by
    apply Finset.card_bijective finProdFinEquiv finProdFinEquiv.bijective
    intro js
    dsimp [T]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change js ∈ S ↔
      exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u
          (finProdFinEquiv js) ≠
        exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c
          (finProdFinEquiv js)
    unfold exactWeightedLiftView
    cases hq : V.query x R js.1 with
    | inl k =>
        by_cases hs : js.2.1 < inputRepeat <;>
          simp [S, weightedMismatchSet, hq, hs]
    | inr p =>
        by_cases hs : js.2.1 < inputRepeat
        · simp [S, weightedMismatchSet, hq, hs]
        · have hs' : inputRepeat ≤ js.2.1 := Nat.le_of_not_gt hs
          simp [S, weightedMismatchSet, hq, hs, hs']
  have hS : weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c =
      (S.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    rfl
  have hT : RobustLTC.relativeDistance
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u)
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c) =
      (T.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    simp [RobustLTC.relativeDistance, RobustLTC.hammingDistance, T,
      weightedQueryCount]
  rw [hS, hT, hcard]

theorem exactWeightedBinaryDecodedLocalViewNearest_activeAgreement
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand) :
    exactWeightedActiveAgreement V hInput hProof x R
      (binaryDecodedLocalViewNearest
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x z R) := by
  intro j s
  cases hq : V.query x R j with
  | inl k =>
      intro hs
      have hsCopy : (weightedInputCopy inputRepeat proofRepeat hInput).1 < inputRepeat := by
        change 0 < inputRepeat
        exact hInput
      simp [binaryDecodedLocalViewNearest,
        weightedBaseView, binaryDecodedAnswerNearest,
        exactWeightedMixedQueryVerifier, exactWeightedQuery,
        finProdFinEquiv.symm_apply_apply, hsCopy, hq, hs, binaryQueryPosition]
  | inr p =>
      intro hs
      have hsCopy : inputRepeat ≤
          (weightedProofCopy inputRepeat proofRepeat hInput hProof).1 := by
        simp [weightedProofCopy]
      have hsnot : ¬ (↑s < inputRepeat) := Nat.not_lt_of_ge hs
      have hsCopynot : ¬ ((weightedProofCopy inputRepeat proofRepeat hInput hProof).1 <
          inputRepeat) := Nat.not_lt_of_ge hsCopy
      simp [binaryDecodedLocalViewNearest,
        weightedBaseView, binaryDecodedAnswerNearest,
        exactWeightedMixedQueryVerifier, exactWeightedQuery,
        finProdFinEquiv.symm_apply_apply, hsCopynot, hq, hsnot]

theorem exactWeightedDistanceToAccept_ge_of_base_at_active_view
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w₀ : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a)
    (hactive₀ : exactWeightedActiveAgreement V hInput hProof x R w₀)
    (rho : ℝ)
    (hbase : ∀ c, V.acceptLocal x R c →
      (∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π) →
      rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
        (exactWeightedBaseView V hInput hProof x R w₀) c)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧
      ∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π}) :
    rho ≤ RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w} w₀ := by
  have hweightedC : Set.Nonempty
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w} := by
    obtain ⟨c, hc⟩ := hC
    refine ⟨exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c, ?_⟩
    change exactWeightedAcceptLocal V hK hProofLen hInput hProof x R
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c)
    refine ⟨?_, ?_, ?_⟩
    · rw [exactWeightedBaseView_lift_eq V hInput hProof x R c]
      exact hc.1
    · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hc.2
    · exact exactWeightedActiveAgreement_lift V hInput hProof x R c
  obtain ⟨w, hwC, hmin⟩ := RobustLTC.Proximity.exists_closest_word
    (C := {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w})
      (r := w₀) hweightedC
  have hwBase : V.acceptLocal x R
      (exactWeightedBaseView V hInput hProof x R w) := hwC.1
  have hwCompat : ∀ j, match V.query x R j with
      | Sum.inl _ => ∃ b, (exactWeightedBaseView V hInput hProof x R w) j = Sum.inl b
      | Sum.inr _ => ∃ π, (exactWeightedBaseView V hInput hProof x R w) j = Sum.inr π := by
    intro j
    cases hq : V.query x R j with
    | inl k =>
        let qcopy := finProdFinEquiv
          (j, weightedInputCopy inputRepeat proofRepeat hInput)
        have hcopy := hwC.2.1 qcopy
        have hsCopy : (weightedInputCopy inputRepeat proofRepeat hInput).1 < inputRepeat := by
          change 0 < inputRepeat
          exact hInput
        have hquery : exactWeightedQuery V hK hProofLen x R qcopy = Sum.inl k := by
          simp [qcopy, exactWeightedQuery, finProdFinEquiv.symm_apply_apply,
            hsCopy, hq]
        rw [hquery] at hcopy
        simpa [exactWeightedBaseView, weightedBaseView, qcopy, hq] using hcopy
    | inr p =>
        let qcopy := finProdFinEquiv
          (j, weightedProofCopy inputRepeat proofRepeat hInput hProof)
        have hcopy := hwC.2.1 qcopy
        have hsCopy : inputRepeat ≤
            (weightedProofCopy inputRepeat proofRepeat hInput hProof).1 := by
          simp [weightedProofCopy]
        have hquery : exactWeightedQuery V hK hProofLen x R qcopy = Sum.inr p := by
          simp [qcopy, exactWeightedQuery, finProdFinEquiv.symm_apply_apply,
            hsCopy, hq]
        rw [hquery] at hcopy
        simpa [exactWeightedBaseView, weightedBaseView, qcopy, hq] using hcopy
  calc
    rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R (exactWeightedBaseView V hInput hProof x R w₀)
        (exactWeightedBaseView V hInput hProof x R w) :=
      hbase _ hwBase hwCompat
    _ ≤ RobustLTC.relativeDistance w₀ w :=
      exactWeightedRelativeDistance_le_of_active_views V hQuery hInput hProof x R w₀ w
        hactive₀ hwC.2.2
    _ = RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w} w₀ := hmin.symm

/-- A lower bound `rho` on the weighted distance from the decoded base view to every accepted
compatible base view gives the bound `spielmanRobustFactor a * rho` on the local distance of the
weighted binary verifier at `(x, R)`. -/
theorem exactWeightedBinaryLocalDistToAccept_ge_of_base_view
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    {rho : ℝ}
    (hbase : ∀ c, V.acceptLocal x R c →
      (∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π) →
      rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
        (exactWeightedBaseView V hInput hProof x R
          (binaryDecodedLocalViewNearest
            (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x z R)) c)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧
      ∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π}) :
    spielmanRobustFactor a * rho ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x z R := by
  let WV := exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof
  let w₀ := binaryDecodedLocalViewNearest WV hA x z R
  have hactive₀ : exactWeightedActiveAgreement V hInput hProof x R w₀ := by
    simpa [w₀, WV] using
      (exactWeightedBinaryDecodedLocalViewNearest_activeAgreement
        V hK hProofLen hInput hProof hA x z R)
  have hdist := exactWeightedDistanceToAccept_ge_of_base_at_active_view
    V hQuery hK hProofLen hInput hProof x R w₀ hactive₀ rho hbase hC
  have hset :
      {w | WV.acceptLocal x R w ∧ WV.queryCompatible x R w} =
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w} := by
    ext w
    change
      (exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w ∧
        exactWeightedQueryCompatible V hK hProofLen x R w) ↔
        exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, h.2.1⟩
  have hlocal : rho ≤ MixedQueryPCPVerifier.localDistToAccept WV x w₀ R := by
    rw [MixedQueryPCPVerifier.localDistToAccept, hset]
    exact hdist
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hWeightedQuery : 0 < weightedQueryCount queryCount inputRepeat proofRepeat := by
    dsimp [weightedQueryCount]
    exact Nat.mul_pos hQuery hsum
  have hbin := binaryLocalDistToAccept_ge_factor_mul_mixed WV hA hWeightedQuery x z R
  calc
    spielmanRobustFactor a * rho ≤ spielmanRobustFactor a *
        MixedQueryPCPVerifier.localDistToAccept WV x w₀ R := by
      exact mul_le_mul_of_nonneg_left hlocal spielmanRobustFactor_nonneg
    _ ≤ binaryLocalDistToAccept WV hA x z R := by
      simpa [w₀] using hbin
    _ = binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x z R := by
      rfl

theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_pointwise_base_view
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    {rho : Rand → ℝ} {rhoLower : ℝ}
    (hbase : ∀ R c, V.acceptLocal x R c →
      (∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π) →
      rho R ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
        (exactWeightedBaseView V hInput hProof x R
          (binaryDecodedLocalViewNearest
            (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x
            (z R) R)) c)
    (hC : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧
      ∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π})
    (hρ : rhoLower ≤ Probability.avg rho) :
    spielmanRobustFactor a * rhoLower ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  have hpoint : ∀ R, spielmanRobustFactor a * rho R ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R := by
    intro R
    apply exactWeightedBinaryLocalDistToAccept_ge_of_base_view
      V hQuery hK hProofLen hInput hProof hA x (z R) R
    · exact hbase R
    · exact hC R
  have havg := Probability.avg_le_avg hpoint
  have hfactor : 0 ≤ spielmanRobustFactor a := spielmanRobustFactor_nonneg
  calc
    spielmanRobustFactor a * rhoLower ≤ spielmanRobustFactor a * Probability.avg rho :=
      mul_le_mul_of_nonneg_left hρ hfactor
    _ = Probability.avg (fun R => spielmanRobustFactor a * rho R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := havg

/-- A lower bound `rho` on the distance of the lifted view of `u` to the weighted accepting set
gives the same lower bound on the weighted distance from `u` to every accepted compatible base
view `c`. -/

theorem exactWeightedBaseView_relativeDistance_ge_of_distanceToCode
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (u c : Fin queryCount → MixedQueryAnswer a)
    (rho : ℝ)
    (hfixed : rho ≤ RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u))
    (hacc : V.acceptLocal x R c)
    (hcompat : V.queryCompatible x R c) :
    rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u c := by
  have hcLift : exactWeightedAcceptLocal V hK hProofLen hInput hProof x R
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [exactWeightedBaseView_lift_eq V hInput hProof x R c]
      exact hacc
    · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hcompat
    · exact exactWeightedActiveAgreement_lift V hInput hProof x R c
  have hle := RobustLTC.distanceToCode_le (C :=
    {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w})
    (r := exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u) hcLift
  calc
    rho ≤ RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u) := hfixed
    _ ≤ RobustLTC.relativeDistance
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u)
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c) := hle
    _ = weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u c :=
      (exactWeightedRelativeDistance_eq_of_lifts V x R u c).symm

/-- Robustness transfer through the weighting and the binary alphabet reduction: if, for every
`R`, the lifted decoded view has distance at least `rho R` to the weighted accepting set, and
`rhoLower ≤ 𝔼 rho`, then the expected local distance of the weighted binary verifier is at least
`spielmanRobustFactor a * rhoLower`. -/
theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    {rho : Rand → ℝ} {rhoLower : ℝ}
    (hfixed : ∀ R, rho R ≤ RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)))
    (hC : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hρ : rhoLower ≤ Probability.avg rho) :
    spielmanRobustFactor a * rhoLower ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  apply exactWeightedBinaryLocalDistToAccept_avg_ge_of_pointwise_base_view
    V hQuery hK hProofLen hInput hProof hA x z
  · intro R c hacc hcompatShape
    have hcompat : V.queryCompatible x R c := by
      intro j
      cases hq : V.query x R j with
      | inl k => simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompatShape j
      | inr p => simpa [MixedQueryPCPVerifier.queryCompatible, hq] using hcompatShape j
    have hbase := exactWeightedBaseView_relativeDistance_ge_of_distanceToCode
      V hK hProofLen hInput hProof x R
      (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
      c (rho R) (hfixed R) hacc hcompat
    have hview : exactWeightedBaseView V hInput hProof x R
          (binaryDecodedLocalViewNearest
            (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) =
        V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R := by
      rw [show binaryDecodedLocalViewNearest
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R =
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView x
            (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R by
        simpa using binaryDecodedLocalViewNearest_eq_localView_extracted
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R]
      exact exactWeightedBaseView_localView_eq V hK hProofLen hInput hProof x
        (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R
    rw [hview]
    exact hbase
  · exact hC
  · exact hρ

/-- A variant of `exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode` that keeps the
proof carrier: a lower bound `rho R` on the weighted proof distance from the decoded base view to
every accepted compatible base view gives the lower bound `spielmanRobustFactor a` times the
expected value of `|proof carrier| / weightedQueryCount * rho R`. -/

theorem exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Rand → Fin (K + binaryProofLength a proofLen) → Fin 2)
    (rho : Rand → ℝ)
    (hC : ∀ R, (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R).card)
    (hbase : ∀ R c, c ∈ exactWeightedAcceptingBaseCandidates V x R →
      rho R ≤ weightedProofRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) c) :
    spielmanRobustFactor a * Probability.avg (fun R =>
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * rho R) ≤
      Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x (z R) R) := by
  have hproof : ∀ R, rho R ≤ exactWeightedProofDistanceToAccept
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
      (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R) := by
    intro R
    exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
      V x R (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
      (hC R) (hbase R)
  have hweight : ∀ R, 0 ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    intro R
    positivity
  have hfixed : ∀ R,
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * rho R ≤
        RobustLTC.distanceToCode
          {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
          (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
            (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)) := by
    intro R
    have hdist := exactWeightedDistanceToAccept_ge_of_proof_distance
      V hQuery hK hProofLen hInput hProof x R
        (V.localView x (binaryExtractInput (z R)) (binaryDecodedProofNearest (z R)) R)
        (hP R) (hC R)
    exact (mul_le_mul_of_nonneg_left (hproof R) (hweight R)).trans hdist
  have hC' : ∀ R, Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c} := by
    intro R
    rcases hC R with ⟨c, hc⟩
    exact ⟨c, by simpa [exactWeightedAcceptingBaseCandidates] using hc⟩
  exact exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode
    V hQuery hK hProofLen hInput hProof hA x z hfixed hC'
    (le_refl (Probability.avg fun R =>
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * rho R))

/-! ### Splitting the ECC transfer constant between the two oracles

`exactWeightedBinaryLocalDistToAccept_avg_ge_of_distanceToCode` charges
`spielmanRobustFactor a` to the whole bound.  That is right for proof slots, whose `a` bits are
an ECC block that has to be decoded, but wrong for input slots: every binary position of an input
slot carries the same input bit, so a mismatched input slot forces its whole block to change
(`binaryBlockDistance_eq_one_of_input_mixed_ne`).  This is the difference between §8.3's
`Δ_inp ≥ δ - δ'/2` and its proof-side `ρ'`, which alone is "a constant factor smaller".

The results below rebuild the transfer with the constant applied only to the proof part. -/

/-- Every *active* weighted position at which the two base views differ is a position at which the
binary-decoded weighted view differs from the accepting weighted view. -/
theorem exactWeightedBinary_weightedMismatch_ne
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (d : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) → MixedQueryAnswer a)
    (hact : exactWeightedActiveAgreement V hInput hProof x R d)
    (js : Fin queryCount × Fin (inputRepeat + proofRepeat))
    (hjs : js ∈ weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R)
      (exactWeightedBaseView V hInput hProof x R d)) :
    binaryDecodedLocalViewNearest
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x z R
        (finProdFinEquiv js) ≠ d (finProdFinEquiv js) := by
  classical
  rw [binaryDecodedLocalViewNearest_eq_localView_extracted]
  have hmem := Finset.mem_filter.mp hjs
  obtain ⟨-, hactive, hne⟩ := hmem
  revert hactive hne
  cases hq : V.query x R js.1 with
  | inl k =>
      intro hs hne
      have hs' : js.2.1 < inputRepeat := hs
      have hquery :
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).query x R
            (finProdFinEquiv js) = Sum.inl k := by
        simp [exactWeightedMixedQueryVerifier, exactWeightedQuery,
          finProdFinEquiv.symm_apply_apply, hs', hq]
      have hdval : d (finProdFinEquiv js) =
          exactWeightedBaseView V hInput hProof x R d js.1 := by
        have hactjs := hact js.1 js.2
        rw [hq] at hactjs
        simpa [exactWeightedBaseView] using hactjs hs'
      rw [hdval]
      simpa [MixedQueryPCPVerifier.localView, hquery, hq] using hne
  | inr p =>
      intro hs hne
      have hs' : inputRepeat ≤ js.2.1 := hs
      have hs'' : ¬ (js.2.1 < inputRepeat) := by omega
      have hquery :
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).query x R
            (finProdFinEquiv js) = Sum.inr p := by
        simp [exactWeightedMixedQueryVerifier, exactWeightedQuery,
          finProdFinEquiv.symm_apply_apply, hs'', hq]
      have hdval : d (finProdFinEquiv js) =
          exactWeightedBaseView V hInput hProof x R d js.1 := by
        have hactjs := hact js.1 js.2
        rw [hq] at hactjs
        simpa [exactWeightedBaseView] using hactjs hs'
      rw [hdval]
      simpa [MixedQueryPCPVerifier.localView, hquery, hq] using hne

/-- The input contribution transfers to the binary relative distance with **no** ECC factor. -/
theorem exactWeightedBinary_inputContribution_le_relativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (c' : Fin (binaryQueryCount a
      (weightedQueryCount queryCount inputRepeat proofRepeat)) → Fin 2)
    (hc' : binaryAcceptLocal
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x R c') :
    weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R
        (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R)
        (exactWeightedBaseView V hInput hProof x R
          (fun q => binaryMixedAnswer
            (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x R c' q)) ≤
      RobustLTC.relativeDistance
        ((binaryProofQueryVerifier
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA).localView x z R)
        c' := by
  classical
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hQ' : 0 < weightedQueryCount queryCount inputRepeat proofRepeat :=
    Nat.mul_pos hQuery hsum
  set V' := exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof with hV'def
  set d : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) → MixedQueryAnswer a :=
    fun q => binaryMixedAnswer V' hA x R c' q with hddef
  have hdAcc : exactWeightedAcceptLocal V hK hProofLen hInput hProof x R d := hc'.1
  set u := V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R with hudef
  set cBase := exactWeightedBaseView V hInput hProof x R d with hcBaseDef
  set S : Finset (Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :=
    (Finset.univ).filter (fun q =>
      (∃ k : Fin K, V'.query x R q = Sum.inl k) ∧
      binaryDecodedLocalViewNearest V' hA x z R q ≠ d q) with hSdef
  have hmaps : ∀ js ∈ weightedInputMismatchSet (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u cBase, finProdFinEquiv js ∈ S := by
    intro js hjs
    have hjs' := Finset.mem_filter.mp hjs
    have hne := exactWeightedBinary_weightedMismatch_ne V hK hProofLen hInput hProof hA x z R
      d hdAcc.2.2 js hjs'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hne⟩
    revert hjs'
    cases hq : V.query x R js.1 with
    | inl k =>
        intro hjs'
        have hs' : js.2.1 < inputRepeat := by
          simpa [hq] using hjs'.2
        refine ⟨k, ?_⟩
        simp [hV'def, exactWeightedMixedQueryVerifier, exactWeightedQuery,
          finProdFinEquiv.symm_apply_apply, hs', hq]
    | inr p =>
        intro hjs'
        exact absurd hjs'.2 (by simp)
  have hinjOn : Set.InjOn
      (fun js : Fin queryCount × Fin (inputRepeat + proofRepeat) => finProdFinEquiv js)
      ((weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u cBase : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat))) :
          Set (Fin queryCount × Fin (inputRepeat + proofRepeat))) := by
    intro p _ q _ hpq
    exact finProdFinEquiv.injective hpq
  have hcard := Finset.card_le_card_of_injOn (f := fun js => finProdFinEquiv js)
    hmaps hinjOn
  have hcast : ((weightedInputMismatchSet (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u cBase).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hcard
  have hden : (0 : ℝ) < (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    exact_mod_cast hQ'
  have hfinal := binaryLocalRelativeDistance_ge_inputMismatchCount V' hA hQ' x z R c' hc' S
    (fun j hj => by simpa using (Finset.mem_filter.mp hj).2)
  refine le_trans ?_ hfinal
  unfold weightedInputContribution
  exact div_le_div_of_nonneg_right hcast hden.le

/-- The proof contribution transfers to the binary relative distance with the ECC factor
`spielmanRobustFactor a`. -/
theorem exactWeightedBinary_proofContribution_le_relativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (c' : Fin (binaryQueryCount a
      (weightedQueryCount queryCount inputRepeat proofRepeat)) → Fin 2)
    (hc' : binaryAcceptLocal
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x R c') :
    spielmanRobustFactor a *
        weightedProofContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R)
          (exactWeightedBaseView V hInput hProof x R
            (fun q => binaryMixedAnswer
              (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x R c' q)) ≤
      RobustLTC.relativeDistance
        ((binaryProofQueryVerifier
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA).localView x z R)
        c' := by
  classical
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hQ' : 0 < weightedQueryCount queryCount inputRepeat proofRepeat :=
    Nat.mul_pos hQuery hsum
  set V' := exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof with hV'def
  set d : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) → MixedQueryAnswer a :=
    fun q => binaryMixedAnswer V' hA x R c' q with hddef
  have hdAcc : exactWeightedAcceptLocal V hK hProofLen hInput hProof x R d := hc'.1
  set u := V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R with hudef
  set cBase := exactWeightedBaseView V hInput hProof x R d with hcBaseDef
  set T : Finset (Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :=
    (Finset.univ).filter (fun q =>
      binaryDecodedLocalViewNearest V' hA x z R q ≠ d q) with hTdef
  have hmaps : ∀ js ∈ weightedProofMismatchSet (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u cBase, finProdFinEquiv js ∈ T := by
    intro js hjs
    have hjs' := Finset.mem_filter.mp hjs
    have hne := exactWeightedBinary_weightedMismatch_ne V hK hProofLen hInput hProof hA x z R
      d hdAcc.2.2 js hjs'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hinjOn : Set.InjOn
      (fun js : Fin queryCount × Fin (inputRepeat + proofRepeat) => finProdFinEquiv js)
      ((weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u cBase : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat))) :
          Set (Fin queryCount × Fin (inputRepeat + proofRepeat))) := by
    intro p _ q _ hpq
    exact finProdFinEquiv.injective hpq
  have hcard := Finset.card_le_card_of_injOn (f := fun js => finProdFinEquiv js)
    hmaps hinjOn
  have hcast : ((weightedProofMismatchSet (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u cBase).card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast hcard
  have hden : (0 : ℝ) < (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    exact_mod_cast hQ'
  have hmixed : RobustLTC.relativeDistance
      (binaryDecodedLocalViewNearest V' hA x z R) d =
      (T.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    unfold RobustLTC.relativeDistance RobustLTC.hammingDistance
    simp [hTdef]
  have hstep : weightedProofContribution (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u cBase ≤
      RobustLTC.relativeDistance (binaryDecodedLocalViewNearest V' hA x z R) d := by
    rw [hmixed]
    unfold weightedProofContribution
    exact div_le_div_of_nonneg_right hcast hden.le
  have hfactor := binaryLocalRelativeDistance_ge_factor_mul_mixed V' hA hQ' x z R c' hc'
  refine le_trans ?_ hfactor
  exact mul_le_mul_of_nonneg_left hstep spielmanRobustFactor_nonneg

/-- The transfer with the constant split between the two oracles: if every accepted compatible
base view is at proof contribution at least `proofLower` or at input contribution at least
`inputLower` from the decoded base view, then the binary local distance at `(x, R)` is at least
`min (spielmanRobustFactor a * proofLower) inputLower`. Only the proof part loses the factor
`spielmanRobustFactor a`. -/
theorem exactWeightedBinaryLocalDistToAccept_ge_of_separate_contributions
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < a) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    {proofLower inputLower : ℝ}
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hbranch : ∀ c, V.acceptLocal x R c → V.queryCompatible x R c →
      proofLower ≤ weightedProofContribution (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
          (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R) c ∨
        inputLower ≤ weightedInputContribution (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R
          (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R) c) :
    min (spielmanRobustFactor a * proofLower) inputLower ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x z R := by
  classical
  have hD : Set.Nonempty
      {w | (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).acceptLocal x R w ∧
        (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).queryCompatible x R w} := by
    obtain ⟨c, hc⟩ := hC
    refine ⟨exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R c,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [exactWeightedBaseView_lift_eq V hInput hProof x R c]
      exact hc.1
    · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hc.2
    · exact exactWeightedActiveAgreement_lift V hInput hProof x R c
    · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hc.2
  have hCbin : Set.Nonempty
      {c | binaryAcceptLocal (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
        hA x R c} :=
    binaryAcceptLocal_nonempty_of_mixed_nonempty _ hA x R hD
  unfold binaryLocalDistToAccept
  refine le_distanceToCode_of_forall hCbin ?_
  intro c' hc'
  have hc'' : binaryAcceptLocal
    (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x R c' := hc'
  set d : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) → MixedQueryAnswer a :=
    fun q => binaryMixedAnswer
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA x R c' q with hddef
  have hdAcc : exactWeightedAcceptLocal V hK hProofLen hInput hProof x R d := hc''.1
  set cBase := exactWeightedBaseView V hInput hProof x R d with hcBaseDef
  have hbaseAcc : V.acceptLocal x R cBase := hdAcc.1
  have hbaseCompat : V.queryCompatible x R cBase := by
    intro j
    cases hq : V.query x R j with
    | inl k =>
        have hcopy := hdAcc.2.1
          (finProdFinEquiv (j, weightedInputCopy inputRepeat proofRepeat hInput))
        have hquery : exactWeightedQuery V hK hProofLen x R
            (finProdFinEquiv (j, weightedInputCopy inputRepeat proofRepeat hInput)) =
            Sum.inl k := by
          have hsCopy : (weightedInputCopy inputRepeat proofRepeat hInput).1 < inputRepeat := by
            change 0 < inputRepeat
            exact hInput
          simp [exactWeightedQuery, finProdFinEquiv.symm_apply_apply, hsCopy, hq]
        rw [hquery] at hcopy
        simpa [hcBaseDef, exactWeightedBaseView, weightedBaseView, hq] using hcopy
    | inr p =>
        have hcopy := hdAcc.2.1
          (finProdFinEquiv (j, weightedProofCopy inputRepeat proofRepeat hInput hProof))
        have hquery : exactWeightedQuery V hK hProofLen x R
            (finProdFinEquiv (j, weightedProofCopy inputRepeat proofRepeat hInput hProof)) =
            Sum.inr p := by
          have hsCopy : inputRepeat ≤
              (weightedProofCopy inputRepeat proofRepeat hInput hProof).1 := by
            simp [weightedProofCopy]
          simp [exactWeightedQuery, finProdFinEquiv.symm_apply_apply, hsCopy, hq]
        rw [hquery] at hcopy
        simpa [hcBaseDef, exactWeightedBaseView, weightedBaseView, hq] using hcopy
  rcases hbranch cBase hbaseAcc hbaseCompat with hp | hi
  · refine le_trans (min_le_left _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hp spielmanRobustFactor_nonneg) ?_
    exact exactWeightedBinary_proofContribution_le_relativeDistance V hQuery hK hProofLen
      hInput hProof hA x z R c' hc''
  · refine le_trans (min_le_right _ _) ?_
    refine le_trans hi ?_
    exact exactWeightedBinary_inputContribution_le_relativeDistance V hQuery hK hProofLen
      hInput hProof hA x z R c' hc''


end
end
end PCP.BGHSV04
