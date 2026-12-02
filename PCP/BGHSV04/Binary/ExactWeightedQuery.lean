import PCP.BGHSV04.Binary.WeightedQuery

/-!
# Weighting of PCPP queries with fixed input and proof blocks

Section 8.3 gives the input and proof oracles separate weights in the local view. Here every
base query `j` of a mixed verifier `V` is replaced by `inputRepeat + proofRepeat` copies: the first
`inputRepeat` copies (the input block) query the input oracle and the remaining `proofRepeat`
copies (the proof block) query the proof oracle. The block matching the oracle of the base query
is active and repeats the base query; the other block queries a fixed dummy position. The local
predicate ignores the dummy block, so the two block lengths do not depend on the random string.
This differs from `weightedMixedQueryVerifier`, whose inactive copies still query the base
position.

## Main results

* `exactWeightedMixedPCPPVerifier`: the weighted verifier is a PCPP verifier with the same
  completeness and soundness as `V`.
* `exactWeightedDistanceToAccept_ge_of_base`: lower bounds on the weighted distance between base
  views transfer to the distance of the lifted view to the weighted accepting set.
* `exactWeightedDistanceToAccept_avg_ge_of_expected_separate_distances`: the expected weighted
  local distance is at least `min (proofWeight * proofLower) (inputWeight * inputLower)`, given
  expected lower bounds on the proof or the input distance.
* `exactWeightedBinaryQueryVerifier`: the weighted verifier composed with the binary alphabet
  reduction `binaryProofQueryVerifier`.
-/

namespace PCP.BGHSV04
section

open PCP
open MixedQueryPCPVerifier

noncomputable section

/-- The query of copy `s` of base query `j` (with `q ↔ (j, s)`). In the input block
(`s < inputRepeat`) it is the base query's input bit if the base query reads the input, and input
bit `0` otherwise; in the proof block it is the base query's proof position if the base query
reads the proof, and proof position `0` otherwise. -/
def exactWeightedQuery
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (x : X) (R : Rand)
    (q : Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :
    MixedQueryTarget K proofLen :=
  let js := finProdFinEquiv.symm q
  if js.2.1 < inputRepeat then
    match V.query x R js.1 with
    | Sum.inl k => Sum.inl k
    | Sum.inr _ => Sum.inl ⟨0, hK⟩
  else
    match V.query x R js.1 with
    | Sum.inl _ => Sum.inr ⟨0, hProofLen⟩
    | Sum.inr p => Sum.inr p

/-- The base view recovered from a weighted view: for each base query, the answer at its first
active copy (`weightedBaseView`). -/
def exactWeightedBaseView
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) :
    Fin queryCount → MixedQueryAnswer a :=
  weightedBaseView V hInput hProof x R w

/-- The weighted view answers every copy with a bit or a symbol according to whether
`exactWeightedQuery` reads the input or the proof there. -/
def exactWeightedQueryCompatible
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) : Prop :=
  ∀ q, match exactWeightedQuery V hK hProofLen x R q with
    | Sum.inl _ => ∃ b, w q = Sum.inl b
    | Sum.inr _ => ∃ π, w q = Sum.inr π

/-- All active copies of each base query carry the same answer as the first active copy
(`weightedActiveAgreement`). -/
def exactWeightedActiveAgreement
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) : Prop :=
  weightedActiveAgreement V hInput hProof x R w

/-- The acceptance predicate of the weighted verifier: `V` accepts the recovered base view, the
view is compatible with the weighted queries, and the active copies agree. The dummy copies are
unconstrained beyond compatibility. -/
def exactWeightedAcceptLocal
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) : Prop :=
  V.acceptLocal x R (exactWeightedBaseView V hInput hProof x R w) ∧
    exactWeightedQueryCompatible V hK hProofLen x R w ∧
    exactWeightedActiveAgreement V hInput hProof x R w

/-- The weighted mixed verifier: queries `exactWeightedQuery` and acceptance predicate
`exactWeightedAcceptLocal`. -/
def exactWeightedMixedQueryVerifier
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) :
    MixedQueryPCPVerifier X K proofLen a
      (weightedQueryCount queryCount inputRepeat proofRepeat) Rand where
  query := exactWeightedQuery V hK hProofLen
  acceptLocal := exactWeightedAcceptLocal V hK hProofLen hInput hProof

/-- The weighted view of a base view `c`: active copies repeat `c j`, dummy input copies are
`false` and dummy proof copies are the all-`false` symbol. -/
def exactWeightedLiftView
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (c : Fin queryCount → MixedQueryAnswer a) :
    Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a :=
  fun q =>
    let js := finProdFinEquiv.symm q
    if js.2.1 < inputRepeat then
      match V.query x R js.1 with
      | Sum.inl _ => c js.1
      | Sum.inr _ => Sum.inl false
    else
      match V.query x R js.1 with
      | Sum.inl _ => Sum.inr (fun _ => false)
      | Sum.inr _ => c js.1

theorem exactWeightedBaseView_lift_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (c : Fin queryCount → MixedQueryAnswer a) :
    exactWeightedBaseView V hInput hProof x R
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R c) = c := by
  funext j
  cases hq : V.query x R j with
  | inl k =>
      simp [exactWeightedBaseView, exactWeightedLiftView, weightedBaseView,
        weightedInputCopy, hInput, hq]
  | inr p =>
      simp [exactWeightedBaseView, exactWeightedLiftView, weightedBaseView,
        weightedProofCopy, hq]

theorem exactWeightedQueryCompatible_lift
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (x : X) (R : Rand) (c : Fin queryCount → MixedQueryAnswer a)
    (hc : ∀ j, match V.query x R j with
      | Sum.inl _ => ∃ b, c j = Sum.inl b
      | Sum.inr _ => ∃ π, c j = Sum.inr π) :
    exactWeightedQueryCompatible V hK hProofLen x R
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R c) := by
  intro q
  let js := finProdFinEquiv.symm q
  by_cases hs : js.2.1 < inputRepeat
  · cases hq : V.query x R js.1 with
    | inl k =>
        have hq' : exactWeightedQuery V hK hProofLen x R q = Sum.inl k := by
          change (if js.2.1 < inputRepeat then
            match V.query x R js.1 with
            | Sum.inl k => Sum.inl k
            | Sum.inr _ => Sum.inl ⟨0, hK⟩
          else
            match V.query x R js.1 with
            | Sum.inl _ => Sum.inr ⟨0, hProofLen⟩
            | Sum.inr p => Sum.inr p) = Sum.inl k
          simp [hs, hq]
        rw [hq']
        have hc' : ∃ b, c js.1 = Sum.inl b := by simpa [hq] using hc js.1
        rcases hc' with ⟨b, hb⟩
        refine ⟨b, ?_⟩
        have hqeq : q = finProdFinEquiv js :=
          (finProdFinEquiv.apply_symm_apply q).symm
        rw [hqeq]
        simp [exactWeightedLiftView, finProdFinEquiv.symm_apply_apply,
          hs, hq, hb]
    | inr p =>
        have hq' : exactWeightedQuery V hK hProofLen x R q = Sum.inl ⟨0, hK⟩ := by
          change (if js.2.1 < inputRepeat then
            match V.query x R js.1 with
            | Sum.inl k => Sum.inl k
            | Sum.inr _ => Sum.inl ⟨0, hK⟩
          else
            match V.query x R js.1 with
            | Sum.inl _ => Sum.inr ⟨0, hProofLen⟩
            | Sum.inr p => Sum.inr p) = Sum.inl ⟨0, hK⟩
          simp [hs, hq]
        rw [hq']
        have hqeq : q = finProdFinEquiv js :=
          (finProdFinEquiv.apply_symm_apply q).symm
        rw [hqeq]
        exact ⟨false, by
          simp [exactWeightedLiftView, finProdFinEquiv.symm_apply_apply,
            hs, hq]⟩
  · cases hq : V.query x R js.1 with
    | inl k =>
        have hq' : exactWeightedQuery V hK hProofLen x R q =
            Sum.inr ⟨0, hProofLen⟩ := by
          change (if js.2.1 < inputRepeat then
            match V.query x R js.1 with
            | Sum.inl k => Sum.inl k
            | Sum.inr _ => Sum.inl ⟨0, hK⟩
          else
            match V.query x R js.1 with
            | Sum.inl _ => Sum.inr ⟨0, hProofLen⟩
            | Sum.inr p => Sum.inr p) = Sum.inr ⟨0, hProofLen⟩
          simp [hs, hq]
        rw [hq']
        have hqeq : q = finProdFinEquiv js :=
          (finProdFinEquiv.apply_symm_apply q).symm
        rw [hqeq]
        exact ⟨(fun _ => false), by
          simp [exactWeightedLiftView, finProdFinEquiv.symm_apply_apply,
            hs, hq]⟩
    | inr p =>
        have hq' : exactWeightedQuery V hK hProofLen x R q = Sum.inr p := by
          change (if js.2.1 < inputRepeat then
            match V.query x R js.1 with
            | Sum.inl k => Sum.inl k
            | Sum.inr _ => Sum.inl ⟨0, hK⟩
          else
            match V.query x R js.1 with
            | Sum.inl _ => Sum.inr ⟨0, hProofLen⟩
            | Sum.inr p => Sum.inr p) = Sum.inr p
          simp [hs, hq]
        rw [hq']
        have hc' : ∃ π, c js.1 = Sum.inr π := by simpa [hq] using hc js.1
        rcases hc' with ⟨π, hπ⟩
        refine ⟨π, ?_⟩
        have hqeq : q = finProdFinEquiv js :=
          (finProdFinEquiv.apply_symm_apply q).symm
        rw [hqeq]
        simp [exactWeightedLiftView, finProdFinEquiv.symm_apply_apply,
          hs, hq, hπ]

theorem exactWeightedActiveAgreement_lift
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (c : Fin queryCount → MixedQueryAnswer a) :
    exactWeightedActiveAgreement V hInput hProof x R
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R c) := by
  intro j s
  cases hq : V.query x R j with
  | inl k =>
      intro hs
      simp [weightedBaseView, exactWeightedLiftView,
        weightedInputCopy, finProdFinEquiv.symm_apply_apply, hq, hs, hInput]
  | inr p =>
      intro hs
      simp [weightedBaseView, exactWeightedLiftView,
        weightedProofCopy, finProdFinEquiv.symm_apply_apply, hq, hs]

theorem exactWeightedRelativeDistance_le
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a)
    (hw : exactWeightedActiveAgreement V hInput hProof x R w) :
    weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u (exactWeightedBaseView V hInput hProof x R w) ≤
      RobustLTC.relativeDistance
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u) w := by
  classical
  let S : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) :=
    weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u (exactWeightedBaseView V hInput hProof x R w)
  let T : Finset (Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :=
    Finset.univ.filter (fun q =>
      exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u q ≠ w q)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn finProdFinEquiv
    · intro js hjs
      have hjs' :
          (match V.query x R js.1 with
          | Sum.inl _ => js.2.1 < inputRepeat
          | Sum.inr _ => inputRepeat ≤ js.2.1) ∧
            u js.1 ≠ exactWeightedBaseView V hInput hProof x R w js.1 := by
        change (match V.query x R js.1 with
          | Sum.inl _ => js.2.1 < inputRepeat
          | Sum.inr _ => inputRepeat ≤ js.2.1) ∧
            u js.1 ≠ weightedBaseView V hInput hProof x R w js.1
        change js ∈ Finset.univ.filter (fun js =>
          (match V.query x R js.1 with
          | Sum.inl _ => js.2.1 < inputRepeat
          | Sum.inr _ => inputRepeat ≤ js.2.1) ∧
            u js.1 ≠ weightedBaseView V hInput hProof x R w js.1) at hjs
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hjs
      rcases hjs' with ⟨hactive, huv⟩
      cases hq : V.query x R js.1 with
      | inl k =>
          have hs : js.2.1 < inputRepeat := by simpa [hq] using hactive
          have hwj := hw js.1 js.2
          simp only [hq] at hwj
          have hcand : w (finProdFinEquiv (js.1, js.2)) =
              exactWeightedBaseView V hInput hProof x R w js.1 := hwj hs
          have hne : exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R u
                (finProdFinEquiv (js.1, js.2)) ≠
              w (finProdFinEquiv (js.1, js.2)) := by
            intro heq
            apply huv
            calc
              u js.1 = exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                  V x R u
                  (finProdFinEquiv (js.1, js.2)) := by
                simp [exactWeightedLiftView, hs, hq]
              _ = w (finProdFinEquiv (js.1, js.2)) := heq
              _ = exactWeightedBaseView V hInput hProof x R w js.1 := hcand
          simpa [T] using hne
      | inr p =>
          have hs : inputRepeat ≤ js.2.1 := by simpa [hq] using hactive
          have hwj := hw js.1 js.2
          simp only [hq] at hwj
          have hcand : w (finProdFinEquiv (js.1, js.2)) =
              exactWeightedBaseView V hInput hProof x R w js.1 := hwj hs
          have hne : exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R u
                (finProdFinEquiv (js.1, js.2)) ≠
              w (finProdFinEquiv (js.1, js.2)) := by
            intro heq
            apply huv
            calc
              u js.1 = exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
                  V x R u
                  (finProdFinEquiv (js.1, js.2)) := by
                simp [exactWeightedLiftView, hs, hq]
              _ = w (finProdFinEquiv (js.1, js.2)) := heq
              _ = exactWeightedBaseView V hInput hProof x R w js.1 := hcand
          simpa [T] using hne
    · intro p hp q hq heq
      exact finProdFinEquiv.injective heq
  have hS : weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u
        (exactWeightedBaseView V hInput hProof x R w) =
      (S.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    rfl
  have hT : RobustLTC.relativeDistance
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u) w =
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

theorem exactWeightedDistanceToAccept_ge_of_base
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a) (rho : ℝ)
    (hbase : ∀ c, V.acceptLocal x R c →
      (∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π) →
      rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧
      ∀ j, match V.query x R j with
        | Sum.inl _ => ∃ b, c j = Sum.inl b
        | Sum.inr _ => ∃ π, c j = Sum.inr π}) :
    rho ≤ RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u) := by
  have hweightedC : Set.Nonempty
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w} := by
    obtain ⟨c, hc⟩ := hC
    change V.acceptLocal x R c ∧ _ at hc
    refine ⟨exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R c, ?_⟩
    change exactWeightedAcceptLocal V hK hProofLen hInput hProof x R
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R c)
    refine ⟨?_, ?_, ?_⟩
    · rw [exactWeightedBaseView_lift_eq V hInput hProof x R c]
      exact hc.1
    · exact exactWeightedQueryCompatible_lift V hK hProofLen x R c hc.2
    · exact exactWeightedActiveAgreement_lift V hInput hProof x R c
  obtain ⟨w, hwC, hmin⟩ := RobustLTC.Proximity.exists_closest_word
    (C := {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w})
      (r := exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u) hweightedC
  have hwBase : V.acceptLocal x R
      (exactWeightedBaseView V hInput hProof x R w) := hwC.1
  have hwCompat : ∀ j, match V.query x R j with
      | Sum.inl _ => ∃ b, (exactWeightedBaseView V hInput hProof x R w) j = Sum.inl b
      | Sum.inr _ => ∃ π, (exactWeightedBaseView V hInput hProof x R w) j = Sum.inr π := by
    intro j
    cases hq : V.query x R j with
    | inl k =>
        let qcopy := finProdFinEquiv (j, weightedInputCopy inputRepeat proofRepeat hInput)
        have hcopy := hwC.2.1 qcopy
        have hquery : exactWeightedQuery V hK hProofLen x R qcopy = Sum.inl k := by
          have hsCopy : (weightedInputCopy inputRepeat proofRepeat hInput).1 < inputRepeat := by
            change 0 < inputRepeat
            exact hInput
          simp [qcopy, exactWeightedQuery, finProdFinEquiv.symm_apply_apply,
            hsCopy, hq]
        rw [hquery] at hcopy
        simpa [exactWeightedBaseView, weightedBaseView, qcopy, hq] using hcopy
    | inr p =>
        let qcopy := finProdFinEquiv (j, weightedProofCopy inputRepeat proofRepeat hInput hProof)
        have hcopy := hwC.2.1 qcopy
        have hquery : exactWeightedQuery V hK hProofLen x R qcopy = Sum.inr p := by
          have hsCopy : inputRepeat ≤
              (weightedProofCopy inputRepeat proofRepeat hInput hProof).1 := by
            simp [weightedProofCopy]
          simp [qcopy, exactWeightedQuery, finProdFinEquiv.symm_apply_apply,
            hsCopy, hq]
        rw [hquery] at hcopy
        simpa [exactWeightedBaseView, weightedBaseView, qcopy, hq] using hcopy
  calc
    rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u (exactWeightedBaseView V hInput hProof x R w) :=
      hbase _ hwBase hwCompat
    _ ≤ RobustLTC.relativeDistance
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u) w :=
      exactWeightedRelativeDistance_le V hQuery hInput hProof x R u w hwC.2.2
    _ = RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u) := hmin.symm

theorem exactWeightedDistanceToAccept_ge_of_separate_contributions
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    {proofLower inputLower : ℝ}
    (hbranch : ∀ c, V.acceptLocal x R c →
      V.queryCompatible x R c →
      proofLower ≤ weightedProofContribution
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c ∨
        inputLower ≤ weightedInputContribution
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c}) :
    min proofLower inputLower ≤ RobustLTC.distanceToCode
      {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u) := by
  apply exactWeightedDistanceToAccept_ge_of_base V hQuery hK hProofLen hInput hProof
      x R u
      (rho := min proofLower inputLower) (hC := hC)
  intro c hacc hcompat
  exact weightedRelativeDistance_ge_min_of_contributions V x R u c
    (hbranch c hacc hcompat)

theorem exactWeightedDistanceToAccept_ge_of_separate_relative_distances
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    {proofLower inputLower : ℝ}
    (hbranch : ∀ c, V.acceptLocal x R c →
      V.queryCompatible x R c →
      proofLower ≤ PCP.BGHSV04.weightedProofRelativeDistance
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c ∨
        inputLower ≤ PCP.BGHSV04.weightedInputRelativeDistance
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c)
    (hI : 0 < (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card)
    (hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c}) :
    min
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * proofLower)
        (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * inputLower) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
      (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u) := by
  apply exactWeightedDistanceToAccept_ge_of_base V hQuery hK hProofLen hInput hProof
      x R u (rho := min
        (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * proofLower)
        (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * inputLower))
      (hC := hC)
  intro c hacc hcompat
  have hdist := weightedRelativeDistance_eq_weighted_oracle_distances
    V hQuery hInput hProof x R u c hI hP
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have htotal : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    exact_mod_cast hprod
  have hinputRel : 0 ≤
      PCP.BGHSV04.weightedInputRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c := by
    unfold PCP.BGHSV04.weightedInputRelativeDistance
    exact div_nonneg (by positivity) (by positivity)
  have hproofRel : 0 ≤
      PCP.BGHSV04.weightedProofRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c := by
    unfold PCP.BGHSV04.weightedProofRelativeDistance
    exact div_nonneg (by positivity) (by positivity)
  have hinputNonneg : 0 ≤
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
        PCP.BGHSV04.weightedInputRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u c := by
    exact mul_nonneg (div_nonneg (by positivity) (le_of_lt htotal)) hinputRel
  have hproofNonneg : 0 ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
        PCP.BGHSV04.weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u c := by
    exact mul_nonneg (div_nonneg (by positivity) (le_of_lt htotal)) hproofRel
  rcases hbranch c hacc hcompat with hpf | hinp
  · calc
      min
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * proofLower)
          (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * inputLower) ≤
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * proofLower :=
        min_le_left _ _
      _ ≤ ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          PCP.BGHSV04.weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R u c := by
        exact mul_le_mul_of_nonneg_left hpf (by positivity)
      _ ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u c := by
        rw [hdist]
        exact le_add_of_nonneg_left hinputNonneg
  · calc
      min
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * proofLower)
          (((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * inputLower) ≤
          ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) * inputLower :=
        min_le_right _ _
      _ ≤ ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          PCP.BGHSV04.weightedInputRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R u c := by
        exact mul_le_mul_of_nonneg_left hinp (by positivity)
      _ ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u c := by
        rw [hdist]
        exact le_add_of_nonneg_right hproofNonneg

/-- The base views that `V` accepts at `(x, R)` and that are compatible with its queries. -/
noncomputable def exactWeightedAcceptingBaseCandidates
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) :
    Finset (Fin queryCount → MixedQueryAnswer a) := by
  classical
  exact Finset.univ.filter (fun c => V.acceptLocal x R c ∧
    V.queryCompatible x R c)

/-- The least weighted proof distance (`weightedProofRelativeDistance`) from `u` to an accepted
compatible base view, or `0` if there is none. -/
noncomputable def exactWeightedProofDistanceToAccept
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a) : ℝ := by
  classical
  let candidates := exactWeightedAcceptingBaseCandidates V x R
  exact if h : candidates.Nonempty then
    candidates.inf' h (fun c => weightedProofRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c)
    else 0

/-- The least weighted input distance (`weightedInputRelativeDistance`) from `u` to an accepted
compatible base view, or `0` if there is none. -/
noncomputable def exactWeightedInputDistanceToAccept
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a) : ℝ := by
  classical
  let candidates := exactWeightedAcceptingBaseCandidates V x R
  exact if h : candidates.Nonempty then
    candidates.inf' h (fun c => weightedInputRelativeDistance
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c)
    else 0

theorem exactWeightedProofDistanceToAccept_le
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (c : Fin queryCount → MixedQueryAnswer a)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates V x R) :
    exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u ≤
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u c := by
  classical
  unfold exactWeightedProofDistanceToAccept
  dsimp
  split
  · next h => exact Finset.inf'_le _ hc
  · next h => exact (h hC).elim

theorem exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    {proofLower : ℝ}
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (hbase : ∀ c ∈ exactWeightedAcceptingBaseCandidates V x R,
      proofLower ≤ weightedProofRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c) :
    proofLower ≤ exactWeightedProofDistanceToAccept
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u := by
  classical
  unfold exactWeightedProofDistanceToAccept
  dsimp
  split
  · next h =>
      exact Finset.le_inf' h _ hbase
  · next h => exact (h hC).elim

theorem exactWeightedInputDistanceToAccept_le
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (c : Fin queryCount → MixedQueryAnswer a)
    (hc : c ∈ exactWeightedAcceptingBaseCandidates V x R) :
    exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u ≤
      weightedInputRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u c := by
  classical
  unfold exactWeightedInputDistanceToAccept
  dsimp
  split
  · next h => exact Finset.inf'_le _ hc
  · next h => exact (h hC).elim

theorem exactWeightedInputDistanceToAccept_ge_of_candidate_lower_bound
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    {inputLower : ℝ}
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (hbase : ∀ c ∈ exactWeightedAcceptingBaseCandidates V x R,
      inputLower ≤ weightedInputRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c) :
    inputLower ≤ exactWeightedInputDistanceToAccept
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u := by
  classical
  unfold exactWeightedInputDistanceToAccept
  dsimp
  split
  · next h =>
      exact Finset.le_inf' h _ hbase
  · next h => exact (h hC).elim

theorem exactWeightedProofDistanceToAccept_nonneg
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a) :
    0 ≤ exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u := by
  classical
  unfold exactWeightedProofDistanceToAccept
  dsimp
  split
  · next h =>
      apply Finset.le_inf' h
      intro c hc
      unfold weightedProofRelativeDistance
      exact div_nonneg (by positivity) (by positivity)
  · next h => positivity

theorem exactWeightedInputDistanceToAccept_nonneg
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a) :
    0 ≤ exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u := by
  classical
  unfold exactWeightedInputDistanceToAccept
  dsimp
  split
  · next h =>
      apply Finset.le_inf' h
      intro c hc
      unfold weightedInputRelativeDistance
      exact div_nonneg (by positivity) (by positivity)
  · next h => positivity

theorem exactWeightedInputDistanceToAccept_eq_zero_of_carrier_empty
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (hI : (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card = 0) :
    exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R u = 0 := by
  classical
  unfold exactWeightedInputDistanceToAccept
  dsimp
  split
  · next h =>
      apply Finset.inf'_eq_of_forall h
      intro c hc
      simp [weightedInputRelativeDistance, hI]
  · next h => exact (h hC).elim

theorem exactWeightedProofDistanceToAccept_avg_ge_of_candidate_lower_bound
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand] [Nonempty Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (u : Rand → Fin queryCount → MixedQueryAnswer a)
    {proofLower : ℝ}
    (hC : ∀ R, (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (hbase : ∀ R, ∀ c ∈ exactWeightedAcceptingBaseCandidates V x R,
      proofLower ≤ PCP.BGHSV04.weightedProofRelativeDistance
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R (u R) c) :
    proofLower ≤ Probability.avg (fun R =>
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R (u R)) := by
  calc
    proofLower = Probability.avg (fun _ : Rand => proofLower) := by
      rw [Probability.avg_const]
    _ ≤ Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R (u R)) := by
      apply Probability.avg_le_avg
      intro R
      exact exactWeightedProofDistanceToAccept_ge_of_candidate_lower_bound
        V x R (u R) (hC R) (hbase R)

theorem exactWeightedDistanceToAccept_ge_of_proof_distance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    (hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty) :
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R u ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u) := by
  have hCSet : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c} := by
    have hC' := hC
    rcases hC' with ⟨c, hc⟩
    have hc' : V.acceptLocal x R c ∧ V.queryCompatible x R c := by
      simpa [exactWeightedAcceptingBaseCandidates] using hc
    exact ⟨c, hc'⟩
  apply exactWeightedDistanceToAccept_ge_of_base V hQuery hK hProofLen hInput hProof
      x R u (rho :=
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R u) (hC := hCSet)
  intro c hacc hcompat
  have hc : c ∈ exactWeightedAcceptingBaseCandidates V x R := by
    simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hacc, hcompat⟩
  have hmin := exactWeightedProofDistanceToAccept_le
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u hC c hc
  have hdist := weightedRelativeDistance_eq_add_contributions
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c
  have hproofContribution := weightedProofContribution_eq_weight_mul_relativeDistance
    V hQuery hInput hProof x R u c hP
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have htotal : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    exact_mod_cast hprod
  have hproofWeight : 0 ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt htotal)
  have hinputContribution : 0 ≤ weightedInputContribution
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c := by
    unfold weightedInputContribution
    exact div_nonneg (by positivity) (le_of_lt htotal)
  calc
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R u ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R u c := mul_le_mul_of_nonneg_left hmin hproofWeight
    _ ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u c := by
      rw [hdist, hproofContribution]
      exact le_add_of_nonneg_left hinputContribution

theorem exactWeightedDistanceToAccept_ge_of_input_distance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    (hI : 0 < (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card)
    (hC : (exactWeightedAcceptingBaseCandidates V x R).Nonempty) :
    ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
        exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R u ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u) := by
  have hCSet : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c} := by
    have hC' := hC
    rcases hC' with ⟨c, hc⟩
    have hc' : V.acceptLocal x R c ∧ V.queryCompatible x R c := by
      simpa [exactWeightedAcceptingBaseCandidates] using hc
    exact ⟨c, hc'⟩
  apply exactWeightedDistanceToAccept_ge_of_base V hQuery hK hProofLen hInput hProof
      x R u (rho :=
        ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R u) (hC := hCSet)
  intro c hacc hcompat
  have hc : c ∈ exactWeightedAcceptingBaseCandidates V x R := by
    simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hacc, hcompat⟩
  have hmin := exactWeightedInputDistanceToAccept_le
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u hC c hc
  have hdist := weightedRelativeDistance_eq_add_contributions
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c
  have hinputContribution := weightedInputContribution_eq_weight_mul_relativeDistance
    V hQuery hInput hProof x R u c hI
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have htotal : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    exact_mod_cast hprod
  have hinputWeight : 0 ≤
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt htotal)
  have hproofContribution : 0 ≤ weightedProofContribution
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c := by
    unfold weightedProofContribution
    exact div_nonneg (by positivity) (le_of_lt htotal)
  calc
    ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
        exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R u ≤
        ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          weightedInputRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R u c := mul_le_mul_of_nonneg_left hmin hinputWeight
    _ ≤ weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u c := by
      rw [hdist, hinputContribution]
      exact le_add_of_nonneg_right hproofContribution

/-- The expected weighted local distance is at least
`min (proofWeight * proofLower) (inputWeight * inputLower)`, provided the proof carrier always has
weight at least `proofWeight`, the input carrier is empty or has weight at least `inputWeight`,
accepted compatible base views always exist, and either the expected proof distance is at least
`proofLower` or the expected input distance is at least `inputLower`. -/
theorem exactWeightedDistanceToAccept_avg_ge_of_expected_separate_distances
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (u : Rand → Fin queryCount → MixedQueryAnswer a)
    {proofWeight inputWeight proofLower inputLower : ℝ}
    (hproofWeight : 0 ≤ proofWeight)
    (hinputWeight : 0 ≤ inputWeight)
    (hproofCarrier : ∀ R : Rand, proofWeight ≤
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ))
    (hinputCarrier : ∀ R : Rand,
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card = 0 ∨
        inputWeight ≤
          ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ))
    (hC : ∀ R : Rand, (exactWeightedAcceptingBaseCandidates V x R).Nonempty)
    (hbranch : proofLower ≤ Probability.avg (fun R =>
        exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R (u R)) ∨
      inputLower ≤ Probability.avg (fun R =>
        exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R (u R))) :
    min (proofWeight * proofLower) (inputWeight * inputLower) ≤
      Probability.avg (fun R => RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R (u R))) := by
  have hproofPoint : ∀ R, proofWeight *
      exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R (u R) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R (u R)) := by
    intro R
    calc
      proofWeight * exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R (u R) ≤
          ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
            exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V x R (u R) := by
        exact mul_le_mul_of_nonneg_right (hproofCarrier R)
          (exactWeightedProofDistanceToAccept_nonneg V x R (u R))
      _ ≤ _ := by
        by_cases hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R).card
        · exact exactWeightedDistanceToAccept_ge_of_proof_distance V hQuery hK hProofLen
            hInput hProof x R (u R) hP (hC R)
        · have hP0 : (weightedProofCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V x R).card = 0 :=
            Nat.eq_zero_of_not_pos hP
          rw [hP0]
          simpa using (RobustLTC.distanceToCode_nonneg
            {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
            (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R (u R)))
  have hinputPoint : ∀ R, inputWeight *
      exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R (u R) ≤
      RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R (u R)) := by
    intro R
    calc
      inputWeight * exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) V x R (u R) ≤
          ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R).card : ℝ) /
            (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
            exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V x R (u R) := by
        rcases hinputCarrier R with hzero | hweight
        · have hdist0 := exactWeightedInputDistanceToAccept_eq_zero_of_carrier_empty
            V x R (u R) (hC R) hzero
          rw [hzero, hdist0]
          simp
        · exact mul_le_mul_of_nonneg_right hweight
            (exactWeightedInputDistanceToAccept_nonneg V x R (u R))
      _ ≤ _ := by
        by_cases hI : 0 < (weightedInputCarrier (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R).card
        · exact exactWeightedDistanceToAccept_ge_of_input_distance V hQuery hK hProofLen
            hInput hProof x R (u R) hI (hC R)
        · have hI0 : (weightedInputCarrier (inputRepeat := inputRepeat)
              (proofRepeat := proofRepeat) V x R).card = 0 :=
            Nat.eq_zero_of_not_pos hI
          have hdist0 := exactWeightedInputDistanceToAccept_eq_zero_of_carrier_empty
            V x R (u R) (hC R) hI0
          rw [hI0, hdist0]
          simpa using (RobustLTC.distanceToCode_nonneg
            {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
            (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
              V x R (u R)))
  have hproofAvg : proofWeight *
      Probability.avg (fun R => exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R (u R)) ≤
      Probability.avg (fun R => RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R (u R))) := by
    calc
      _ = Probability.avg (fun R => proofWeight *
          exactWeightedProofDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R (u R)) := by
        rw [Probability.avg_mul_left]
      _ ≤ _ := Probability.avg_le_avg hproofPoint
  have hinputAvg : inputWeight *
      Probability.avg (fun R => exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R (u R)) ≤
      Probability.avg (fun R => RobustLTC.distanceToCode
        {w | exactWeightedAcceptLocal V hK hProofLen hInput hProof x R w}
        (exactWeightedLiftView (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R (u R))) := by
    calc
      _ = Probability.avg (fun R => inputWeight *
          exactWeightedInputDistanceToAccept (inputRepeat := inputRepeat)
            (proofRepeat := proofRepeat) V x R (u R)) := by
        rw [Probability.avg_mul_left]
      _ ≤ _ := Probability.avg_le_avg hinputPoint
  rcases hbranch with hproof | hinput
  · exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left hproof hproofWeight).trans hproofAvg)
  · exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_left hinput hinputWeight).trans hinputAvg)

theorem exactWeightedBaseView_localView_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    exactWeightedBaseView V hInput hProof x R
        (fun q => (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView
          x y π R q) = V.localView x y π R := by
  funext j
  cases hq : V.query x R j with
  | inl k =>
      simp [exactWeightedBaseView, exactWeightedMixedQueryVerifier,
        exactWeightedQuery, weightedBaseView, MixedQueryPCPVerifier.localView,
        weightedInputCopy, hq, hInput]
  | inr p =>
      simp [exactWeightedBaseView, exactWeightedMixedQueryVerifier,
        exactWeightedQuery, weightedBaseView, MixedQueryPCPVerifier.localView,
        weightedProofCopy, hq]

theorem exactWeightedMixedQueryVerifier_localView_queryCompatible
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    exactWeightedQueryCompatible V hK hProofLen x R
      ((exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView
        x y π R) := by
  intro q
  cases hq : exactWeightedQuery V hK hProofLen x R q with
  | inl k =>
      exact ⟨y k, by
        simp [exactWeightedMixedQueryVerifier, MixedQueryPCPVerifier.localView, hq]⟩
  | inr p =>
      exact ⟨π p, by
        simp [exactWeightedMixedQueryVerifier, MixedQueryPCPVerifier.localView, hq]⟩

theorem exactWeightedMixedQueryVerifier_localView_activeAgreement
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    exactWeightedActiveAgreement V hInput hProof x R
      ((exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView
        x y π R) := by
  intro j s
  cases hq : V.query x R j with
  | inl k =>
      intro hs
      have hcopy : (weightedInputCopy inputRepeat proofRepeat hInput).1 < inputRepeat := by
        change 0 < inputRepeat
        exact hInput
      simp [exactWeightedMixedQueryVerifier, exactWeightedQuery,
        weightedBaseView, MixedQueryPCPVerifier.localView, hq, hs, hcopy]
  | inr p =>
      intro hs
      have hcopy : inputRepeat ≤
          (weightedProofCopy inputRepeat proofRepeat hInput hProof).1 := by
        simp [weightedProofCopy]
      have hsnot : ¬ (↑s < inputRepeat) := Nat.not_lt_of_ge hs
      have hcopynot : ¬ ((weightedProofCopy inputRepeat proofRepeat hInput hProof).1 <
          inputRepeat) := Nat.not_lt_of_ge hcopy
      simp [exactWeightedMixedQueryVerifier, exactWeightedQuery,
        weightedBaseView, MixedQueryPCPVerifier.localView, hq, hsnot, hcopynot]

/-- The weighted verifier accepts the honest local view of `(y, π)` exactly when `V` does. -/
theorem exactWeightedMixedQueryVerifier_accepts_iff
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).accepts
        x y π R ↔ V.accepts x y π R := by
  constructor
  · intro h
    change exactWeightedAcceptLocal V hK hProofLen hInput hProof x R
      ((exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView
        x y π R) at h
    change V.acceptLocal x R (V.localView x y π R)
    rw [← exactWeightedBaseView_localView_eq V hK hProofLen hInput hProof x y π R]
    exact h.1
  · intro h
    change exactWeightedAcceptLocal V hK hProofLen hInput hProof x R
      ((exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).localView
        x y π R)
    refine ⟨?_, ?_, ?_⟩
    · rw [exactWeightedBaseView_localView_eq V hK hProofLen hInput hProof x y π R]
      exact h
    · exact exactWeightedMixedQueryVerifier_localView_queryCompatible
        V hK hProofLen hInput hProof x y π R
    · exact exactWeightedMixedQueryVerifier_localView_activeAgreement
        V hK hProofLen hInput hProof x y π R

theorem exactWeightedMixedQueryVerifier_acceptanceProb_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) :
    (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).acceptanceProb
        x y π = V.acceptanceProb x y π := by
  unfold MixedQueryPCPVerifier.acceptanceProb
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext R
  by_cases hR : (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof).accepts
      x y π R
  · have hR' : V.accepts x y π R :=
      (exactWeightedMixedQueryVerifier_accepts_iff V hK hProofLen hInput hProof x y π R).mp hR
    simp [hR, hR']
  · have hR' : ¬ V.accepts x y π R := by
      intro h'
      exact hR ((exactWeightedMixedQueryVerifier_accepts_iff
        V hK hProofLen hInput hProof x y π R).mpr h')
    simp [hR, hR']

/-- The weighted verifier as a PCPP verifier for the same language, with the same proximity
parameter `δ` and soundness error `s` as `V`. -/
def exactWeightedMixedPCPPVerifier
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand] {L : BinaryPairLanguage X K} {δ s : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) :
    MixedPCPPVerifier X K proofLen a
      (weightedQueryCount queryCount inputRepeat proofRepeat) Rand L δ s where
  toQueryVerifier := exactWeightedMixedQueryVerifier V.toQueryVerifier hK hProofLen hInput hProof
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    refine ⟨π, ?_⟩
    intro R
    exact (exactWeightedMixedQueryVerifier_accepts_iff
      V.toQueryVerifier hK hProofLen hInput hProof x y π R).2 (hπ R)
  soundness := by
    intro x y hfar π
    rw [exactWeightedMixedQueryVerifier_acceptanceProb_eq
      V.toQueryVerifier hK hProofLen hInput hProof x y π]
    exact V.soundness x y hfar π

/-- The binary verifier obtained by applying the alphabet reduction `binaryProofQueryVerifier` to
the weighted verifier. -/
def exactWeightedBinaryQueryVerifier
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) (hA : 0 < a) :
    QueryPCPVerifier X (K + binaryProofLength a proofLen) 1
      (binaryQueryCount a (weightedQueryCount queryCount inputRepeat proofRepeat)) Rand :=
  binaryProofQueryVerifier
    (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA

theorem exactWeightedBinaryQueryVerifier_accepts_augmented_iff
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) (hA : 0 < a)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (exactWeightedBinaryQueryVerifier V hK hProofLen hInput hProof hA).accepts x
        (binaryAugmentedOracle y π) R ↔ V.accepts x y π R := by
  change (binaryProofQueryVerifier
      (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof) hA).accepts x
        (binaryAugmentedOracle y π) R ↔ V.accepts x y π R
  rw [binaryProofQueryVerifier_accepts_augmented_iff]
  exact exactWeightedMixedQueryVerifier_accepts_iff V hK hProofLen hInput hProof x y π R

/-- On honest binary proofs, the weighted binary verifier accepts with the same probability as
`V`. -/
theorem exactWeightedBinaryQueryVerifier_acceptanceProb_augmented_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hK : 0 < K) (hProofLen : 0 < proofLen)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) (hA : 0 < a)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) :
    (exactWeightedBinaryQueryVerifier V hK hProofLen hInput hProof hA).acceptanceProb x
        (binaryAugmentedOracle y π) = V.acceptanceProb x y π := by
  unfold PCP.QueryPCPVerifier.acceptanceProb
  unfold MixedQueryPCPVerifier.acceptanceProb
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext R
  by_cases hR :
      (exactWeightedBinaryQueryVerifier V hK hProofLen hInput hProof hA).accepts x
        (binaryAugmentedOracle y π) R
  · have hR' : V.accepts x y π R :=
      (exactWeightedBinaryQueryVerifier_accepts_augmented_iff
        V hK hProofLen hInput hProof hA x y π R).mp hR
    simp [hR, hR']
  · have hR' : ¬ V.accepts x y π R := by
      intro h'
      exact hR ((exactWeightedBinaryQueryVerifier_accepts_augmented_iff
        V hK hProofLen hInput hProof hA x y π R).mpr h')
    simp [hR, hR']

end

end
end PCP.BGHSV04
