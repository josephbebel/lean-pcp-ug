import PCP.BGHSV05.Theorem26.BudgetChain
import PCP.BGHSV05.Theorem26.RepetitionCircuitValue

/-!
# Repetition of verifier-local answers

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. A verifier whose local decision predicate has circuits of
size at most `B queryCount` is turned into one with a linear circuit presentation, by repeating
the local answer word up to length `n ≥ B queryCount` (`repeatLocalPCPPVerifier`). Repetition by
a multiple of `queryCount` preserves the local relative distance (`distanceToCode_le_repLift`), so
this conversion, done before composition, leaves the robustness parameter unchanged.
`exists_decisionBudget_repeatLocal_presentedRobustVerifierSpec` applies it to the paper's decision
circuit size `decisionBudget c q = c · q · logFactor q ^ 4`.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV05
open PCP.BGHSV04
open PCP

noncomputable section

variable {X Rand : Type} [Fintype Rand]
variable {K proofLen queryCount n : ℕ}
variable {L : PCP.BGHSV04.PairLanguage X K 1} {δ s ρ s' : ℝ}

/-- Repeat each answer in a verifier's local query word, and require the repeated word to encode
an accepting original local word. -/
def repeatLocalQueryVerifier
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (n : ℕ) :
    QueryPCPVerifier X (K + proofLen) 1 n Rand where
  query := fun x R j => V.toQueryVerifier.query x R (repSourceIdx hq j)
  acceptLocal := fun x R z =>
    repLift n (PCP.BGHSV04.compositionInnerLang V) (x, R) z
  validProof := V.toQueryVerifier.validProof

theorem repeatLocalQueryVerifier_localView
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (n : ℕ)
    (x : X) (proof : QueryProof (K + proofLen) 1) (R : Rand) :
    (repeatLocalQueryVerifier V hq n).localView x proof R =
      repEncode (n := n) (V.toQueryVerifier.localView x proof R) := by
  funext j
  rw [repEncode_apply hq]
  rfl

theorem repeatLocalQueryVerifier_accepts_iff
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (x : X) (proof : QueryProof (K + proofLen) 1) (R : Rand) :
    (repeatLocalQueryVerifier V hq n).accepts x proof R ↔
      V.toQueryVerifier.accepts x proof R := by
  rw [QueryPCPVerifier.accepts, repeatLocalQueryVerifier_localView]
  constructor
  · intro h
    have hmem := mem_of_repLift hqn (x, R)
      (repEncode (n := n) (V.toQueryVerifier.localView x proof R)) h
    change V.toQueryVerifier.acceptLocal x R
      (fun i => repEncode (n := n) (V.toQueryVerifier.localView x proof R)
        (Fin.castLE hqn i)) at hmem
    simpa only [repEncode_castLE, QueryPCPVerifier.accepts] using hmem
  · intro h
    exact repLift_repEncode (n := n) (x, R)
      (V.toQueryVerifier.localView x proof R) h

theorem repeatLocalQueryVerifier_acceptanceProb
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (x : X) (proof : QueryProof (K + proofLen) 1) :
    (repeatLocalQueryVerifier V hq n).acceptanceProb x proof =
      V.toQueryVerifier.acceptanceProb x proof := by
  unfold QueryPCPVerifier.acceptanceProb
  congr 1
  funext R
  apply propext
  exact repeatLocalQueryVerifier_accepts_iff V hq hqn x proof R

/-- The PCPP verifier `repeatLocalQueryVerifier V hq n` for `queryCount ≤ n`: it has the same
language `L`, proximity parameter `δ` and soundness error `s` as `V`, since a repeated local word
is accepted exactly when the original one is. -/
def repeatLocalPCPPVerifier
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n) :
    PCP.BGHSV04.PCPPVerifier X K proofLen 1 n Rand L δ s where
  toQueryVerifier := repeatLocalQueryVerifier V hq n
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    exact ⟨π, fun R =>
      (repeatLocalQueryVerifier_accepts_iff V hq hqn x
        (PCP.BGHSV04.combineProof y π) R).2 (hπ R)⟩
  soundness := by
    intro x y hfar π
    rw [repeatLocalQueryVerifier_acceptanceProb V hq hqn]
    exact V.soundness x y hfar π

/-- For `0 < K ≤ n` with `K ∣ n`, the relative distance of `y` to `L x` is at most the relative
distance of its repetition `repEncode y` to the repeated language `repLift n L x`. -/
theorem distanceToCode_le_repLift
    {X : Type} {K n : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n)
    (x : X) (y : PCP.BGHSV04.ImplicitInput K 1) :
    RobustLTC.distanceToCode {z | L x z} y ≤
      RobustLTC.distanceToCode {z | repLift n L x z} (repEncode y) := by
  classical
  let C : Set (PCP.BGHSV04.ImplicitInput K 1) := {z | L x z}
  let Cn : Set (PCP.BGHSV04.ImplicitInput n 1) := {z | repLift n L x z}
  change RobustLTC.distanceToCode C y ≤
    RobustLTC.distanceToCode Cn (repEncode y)
  by_cases hCn : Cn.Nonempty
  · apply PCP.BGHSV04.le_distanceToCode_of_forall hCn
    have hfar : PCP.BGHSV04.IsFarFromLanguage L x y
        (RobustLTC.distanceToCode C y) := by
      intro z hz
      exact RobustLTC.distanceToCode_le hz
    exact isFarFromLanguage_repLift hK hKn hdvd hfar
  · have hC : ¬ C.Nonempty := by
      intro h
      obtain ⟨z, hz⟩ := h
      apply hCn
      exact ⟨repEncode z, repLift_repEncode x z hz⟩
    unfold RobustLTC.distanceToCode
    dsimp
    split
    · rename_i h
      obtain ⟨z, hz⟩ := h
      exact False.elim (hC ⟨z, (Finset.mem_filter.mp hz).2⟩)
    · split
      · rename_i h
        obtain ⟨z, hz⟩ := h
        exact False.elim (hCn ⟨z, (Finset.mem_filter.mp hz).2⟩)
      · norm_num

theorem repeatLocalPCPPVerifier_localDistToAccept
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (hdvd : queryCount ∣ n)
    (x : X) (proof : QueryProof (K + proofLen) 1) (R : Rand) :
    V.localDistToAccept x proof R ≤
      (repeatLocalPCPPVerifier V hq hqn).localDistToAccept x proof R := by
  unfold PCP.BGHSV04.PCPPVerifier.localDistToAccept
  change RobustLTC.distanceToCode
      {w | V.toQueryVerifier.acceptLocal x R w}
      (V.toQueryVerifier.localView x proof R) ≤
    RobustLTC.distanceToCode
      {w | repLift n (PCP.BGHSV04.compositionInnerLang V) (x, R) w}
      ((repeatLocalQueryVerifier V hq n).localView x proof R)
  rw [repeatLocalQueryVerifier_localView]
  exact distanceToCode_le_repLift
    (L := PCP.BGHSV04.compositionInnerLang V) hq hqn hdvd (x, R)
      (V.toQueryVerifier.localView x proof R)

/-- When `queryCount ∣ n`, local-answer repetition preserves robust soundness: if `V` satisfies
`RobustSoundnessProb ρ s'`, so does `repeatLocalPCPPVerifier V hq hqn`. -/
theorem repeatLocalPCPPVerifier_robustSoundnessProb
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (hdvd : queryCount ∣ n)
    (hrob : V.RobustSoundnessProb ρ s') :
    (repeatLocalPCPPVerifier V hq hqn).RobustSoundnessProb ρ s' := by
  intro x y hfar π
  calc
    Probability.eventProb (fun R =>
        (repeatLocalPCPPVerifier V hq hqn).localDistToAccept x
          (PCP.BGHSV04.combineProof y π) R ≤ ρ) ≤
      Probability.eventProb (fun R =>
        V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ) := by
      apply Probability.eventProb_mono
      intro R hR
      exact (repeatLocalPCPPVerifier_localDistToAccept
        V hq hqn hdvd x (PCP.BGHSV04.combineProof y π) R).trans hR
    _ ≤ s' := hrob x y hfar π

/-- Given a uniform linear presentation `hpresent` (with constant `c₀`) of repeated languages,
if `V`'s local decision predicate has circuits of size at most `B queryCount ≤ n`, then the
repeated verifier `repeatLocalPCPPVerifier V hq hqn` satisfies `DecisionPresented c₀`. -/
theorem repeatLocalPCPPVerifier_decisionPresented
    (c₀ : ℕ)
    (hpresent : ∀ (X : Type) (K n gates : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1),
      0 < K → K ≤ gates → gates ≤ n → Nonempty (CircuitPresentation X K gates L) →
        LinearCircuitPresented c₀ X n (repLift n L))
    (B : ℕ → ℕ)
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (hbudget : B queryCount ≤ n)
    (hdec : DecisionPresentedWithin B V) :
    DecisionPresented c₀ (repeatLocalPCPPVerifier V hq hqn) := by
  obtain ⟨gates, hqg, hgB, hP⟩ := hdec
  change LinearCircuitPresented c₀ (X × Rand) n
    (repLift n (PCP.BGHSV04.compositionInnerLang V))
  exact hpresent (X × Rand) queryCount n gates
    (PCP.BGHSV04.compositionInnerLang V) hq hqg (hgB.trans hbudget) hP

theorem exists_repeatLocalPCPPVerifier_decisionPresented
    (B : ℕ → ℕ)
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (hbudget : B queryCount ≤ n)
    (hdec : DecisionPresentedWithin B V) :
    ∃ c₀, 0 < c₀ ∧
      DecisionPresented c₀ (repeatLocalPCPPVerifier V hq hqn) := by
  obtain ⟨gates, hqg, hgB, hP⟩ := hdec
  obtain ⟨c₀, hc₀, hpresent⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c₀, hc₀, ?_⟩
  exact repeatLocalPCPPVerifier_decisionPresented c₀ hpresent B V hq hqn hbudget
    ⟨gates, hqg, hgB, hP⟩

/-- Given a uniform linear presentation `hpresent` (with constant `c₀`) of repeated languages, a
`BudgetRobustVerifierSpec` whose decision circuits have size at most `B queryCount ≤ n`, with
`queryCount ∣ n`, yields a `PresentedRobustVerifierSpec c₀` with `n` queries and the same `δ`,
`s`, `ρ`, proof length and time bounds. The constant `c₀` is supplied by
`exists_repLift_linearCircuitPresented` in `exists_repeatLocal_presentedRobustVerifierSpec`. -/
theorem repeatLocal_presentedRobustVerifierSpec
    (c₀ : ℕ)
    (hpresent : ∀ (X : Type) (K n gates : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1),
      0 < K → K ≤ gates → gates ≤ n → Nonempty (CircuitPresentation X K gates L) →
        LinearCircuitPresented c₀ X n (repLift n L))
    (B : ℕ → ℕ)
    (S : BudgetRobustVerifierSpec B X K proofLen queryCount Rand L δ s ρ
      perQueryTimeBound decisionTimeBound)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (hdvd : queryCount ∣ n) (hbudget : B queryCount ≤ n) :
    Nonempty (PresentedRobustVerifierSpec c₀ X K proofLen n Rand L δ s ρ
      perQueryTimeBound decisionTimeBound) := by
  let V := S.toSpec.toPCPPVerifier
  refine ⟨{
    toRobustVerifierSpec := {
      toSpec := {
        toPCPPVerifier := repeatLocalPCPPVerifier V hq hqn
      }
      robust := repeatLocalPCPPVerifier_robustSoundnessProb
        V hq hqn hdvd S.robust
    }
    decisionPresented := (repeatLocalPCPPVerifier_decisionPresented
      c₀ hpresent B V hq hqn hbudget S.decisionPresented).toDecisionComplexity
  }⟩

theorem exists_repeatLocal_presentedRobustVerifierSpec
    (B : ℕ → ℕ)
    (S : BudgetRobustVerifierSpec B X K proofLen queryCount Rand L δ s ρ
      perQueryTimeBound decisionTimeBound)
    (hq : 0 < queryCount) (hqn : queryCount ≤ n)
    (hdvd : queryCount ∣ n) (hbudget : B queryCount ≤ n) :
    ∃ c₀, 0 < c₀ ∧ Nonempty
      (PresentedRobustVerifierSpec c₀ X K proofLen n Rand L δ s ρ
        perQueryTimeBound decisionTimeBound) := by
  obtain ⟨c₀, hc₀, hpresent⟩ := exists_repLift_linearCircuitPresented
  exact ⟨c₀, hc₀,
    repeatLocal_presentedRobustVerifierSpec c₀ hpresent B S hq hqn hdvd hbudget⟩

theorem queryCount_dvd_decisionBudget (c q : ℕ) :
    q ∣ decisionBudget c q := by
  refine ⟨c * logFactor q ^ 4, ?_⟩
  simp only [decisionBudget]
  ac_rfl

theorem queryCount_le_decisionBudget (c q : ℕ) (hc : 0 < c) :
    q ≤ decisionBudget c q := by
  have hfactor : 0 < c * logFactor q ^ 4 :=
    Nat.mul_pos hc (pow_pos (logFactor_pos q) 4)
  calc
    q = q * 1 := by simp
    _ ≤ q * (c * logFactor q ^ 4) :=
      Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hfactor))
    _ = decisionBudget c q := by
      simp only [decisionBudget]
      ac_rfl

/-- The paper's `q · polylog(q)` decision circuit size can be absorbed into the local query word
before composition: from a `BudgetRobustVerifierSpec (decisionBudget c)` there is `c₀ > 0` and a
`PresentedRobustVerifierSpec c₀` with `decisionBudget c queryCount` queries and the same `δ`, `s`,
`ρ`. -/
theorem exists_decisionBudget_repeatLocal_presentedRobustVerifierSpec
    (c : ℕ) (hc : 0 < c)
    (S : BudgetRobustVerifierSpec (decisionBudget c) X K proofLen queryCount Rand
      L δ s ρ perQueryTimeBound decisionTimeBound)
    (hq : 0 < queryCount) :
    ∃ c₀, 0 < c₀ ∧ Nonempty
      (PresentedRobustVerifierSpec c₀ X K proofLen (decisionBudget c queryCount)
        Rand L δ s ρ perQueryTimeBound decisionTimeBound) := by
  exact exists_repeatLocal_presentedRobustVerifierSpec
    (decisionBudget c) S hq (queryCount_le_decisionBudget c queryCount hc)
      (queryCount_dvd_decisionBudget c queryCount) le_rfl

end

end
end PCP.BGHSV05
