import PCP.GoldreichSudan.ThreeProver
import PCP.HarshaSudan.MIPClass
import PCP.HarshaSudan.PCPClass
import PCP.Verifier.Query
import Probability.Average.Basic
import Probability.Average.Fubini
import Probability.Average.Lemmas
import Probability.Events.Basic
import PCP.GoldreichSudan.Codes.TruncatedFS
import PCP.GoldreichSudan.PCPComposition
import PCP.HarshaSudan.AroraSudan
import PCP.HarshaSudan.Lemma6
import PCP.HarshaSudan.PromiseLemma6
import PCP.RobustLTC.CBound

/-! # Acceptance transport for a finite three-prover promise -/

namespace PCP.GoldreichSudan.AcceptanceTransport

open PCP.HarshaSudan

noncomputable section

def PromiseStmt (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop) (n : ℕ) :=
  {φ : Instance n // Valid n φ ∨ Invalid n φ}

def promiseValid {Instance : ℕ → Type} {Valid Invalid : ∀ n, Instance n → Prop}
    (n : ℕ) (φ : PromiseStmt Instance Valid Invalid n) : Prop :=
  Valid n φ.1

noncomputable def smallMembershipOfAlmostPromise
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {μ ε : ℝ}
    (M : MIP p 1 μ r a Instance Valid Invalid) (hμε : μ < ε) :
    MIPMembership p (PromiseStmt Instance Valid Invalid) promiseValid 1 ε r a := by
  letI : ∀ n, Fintype (M.Question n) := M.questionFintype
  exact {
    Question := M.Question
    verifier := fun n => {
      query := fun φ R i => (smallMIPVerifierOfAlmost (M.verifier n)).query φ.1 R i
      accept := fun φ R answers =>
        (smallMIPVerifierOfAlmost (M.verifier n)).accept φ.1 R answers }
    completeness := by
      intro n φ hφ
      obtain ⟨strat, hstrat⟩ := M.completeness n φ.1 hφ
      refine ⟨fun i q => (bitAnswerEquiv (a n)).symm (strat i q), ?_⟩
      change 1 ≤ (smallMIPVerifierOfAlmost (M.verifier n)).acceptanceProb φ.1
        (fun i q => (bitAnswerEquiv (a n)).symm (strat i q))
      rw [smallMIPVerifierOfAlmost_acceptanceProb_eq]
      simpa using hstrat
    soundness := by
      intro n φ hφ strat
      change (smallMIPVerifierOfAlmost (M.verifier n)).acceptanceProb φ.1 strat < ε
      rw [smallMIPVerifierOfAlmost_acceptanceProb_eq]
      have hInvalid : Invalid n φ.1 := φ.2.resolve_left hφ
      exact lt_of_le_of_lt
        (M.soundness n φ.1 hInvalid
          (fun i q => bitAnswerEquiv (a n) (strat i q)))
        hμε }

noncomputable def almostVerifierOfSmallPromise
    {p n r a : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop}
    {Question : Type*} [Fintype Question]
    (V : MIPVerifier p (PromiseStmt Instance Valid Invalid n) Question r a) :
    PCP.BSVW03.ProverOneRound p (Instance n) (Fin (2 ^ r))
      (Option Question) (Fin (2 ^ a)) := by
  classical
  exact {
    query := fun i φ R =>
      if h : Valid n φ ∨ Invalid n φ then
        some (V.query ⟨φ, h⟩ (finRandEquiv r R) i)
      else
        none
    decide := fun φ R answers =>
      if h : Valid n φ ∨ Invalid n φ then
        V.accept ⟨φ, h⟩ (finRandEquiv r R)
          (fun i => (bitAnswerEquiv a).symm (answers i)) = true
      else
        False }

theorem almostVerifierOfSmallPromise_acceptanceProb_eq
    {p n r a : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop}
    {Question : Type*} [Fintype Question]
    (V : MIPVerifier p (PromiseStmt Instance Valid Invalid n) Question r a)
    (φ : Instance n) (hφ : Valid n φ ∨ Invalid n φ)
    (strat : PCP.BSVW03.ProverOneRound.Strategy p (Option Question) (Fin (2 ^ a))) :
    (almostVerifierOfSmallPromise V).acceptanceProb φ strat =
      V.acceptanceProb ⟨φ, hφ⟩
        (fun i q => (bitAnswerEquiv a).symm (strat i (some q))) := by
  change Probability.eventProb (fun R : Fin (2 ^ r) =>
      (almostVerifierOfSmallPromise V).accepts φ strat R) =
    Probability.eventProb (fun R : PCP.HarshaSudan.RandTape r =>
      V.accepts ⟨φ, hφ⟩
        (fun i q => (bitAnswerEquiv a).symm (strat i (some q))) R)
  apply Probability.eventProb_equiv (finRandEquiv r)
  intro R
  simp [PCP.BSVW03.ProverOneRound.accepts, MIPVerifier.accepts,
    almostVerifierOfSmallPromise, hφ]

noncomputable def almostMIPOfSmallPromise
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {σ μ₁ : ℝ}
    (S : MIPMembership p (PromiseStmt Instance Valid Invalid) promiseValid 1 σ r a)
    (hdisjoint : ∀ n φ, Invalid n φ → ¬ Valid n φ)
    (hσ : σ ≤ μ₁) :
    MIP p 1 μ₁ r a Instance Valid Invalid := by
  classical
  exact {
    Question := fun n => Option (S.Question n)
    questionFintype := fun _ => inferInstance
    verifier := fun n => almostVerifierOfSmallPromise (S.verifier n)
    completeness := by
      intro n φ hφ
      obtain ⟨strat, hstrat⟩ :=
        S.completeness n ⟨φ, Or.inl hφ⟩ hφ
      let strat' : PCP.BSVW03.ProverOneRound.Strategy p
          (Option (S.Question n)) (Fin (2 ^ a n)) :=
        fun i q => match q with
          | some q' => bitAnswerEquiv (a n) (strat i q')
          | none => 0
      refine ⟨strat', ?_⟩
      rw [almostVerifierOfSmallPromise_acceptanceProb_eq
        (S.verifier n) φ (Or.inl hφ)]
      simpa [strat'] using hstrat
    soundness := by
      intro n φ hφ strat
      rw [almostVerifierOfSmallPromise_acceptanceProb_eq
        (S.verifier n) φ (Or.inr hφ)]
      exact (S.soundness n ⟨φ, Or.inr hφ⟩
        (hdisjoint n φ hφ)
        (fun i q => (bitAnswerEquiv (a n)).symm (strat i (some q)))).le.trans hσ }

theorem invalid_not_valid_of_soundness_lt_one
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {μ : ℝ}
    (M : MIP p 1 μ r a Instance Valid Invalid) (hμ : μ < 1) :
    ∀ n φ, Invalid n φ → ¬ Valid n φ := by
  intro n φ hInvalid hValid
  obtain ⟨strat, hcomplete⟩ := M.completeness n φ hValid
  have hsound := M.soundness n φ hInvalid strat
  linarith

theorem cast_clog_two_add_two_le (a : ℕ) :
    (Nat.clog 2 (a + 2) : ℝ) ≤
      (2 / Real.log 2) * Real.log ((a : ℝ) + 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log ((a : ℝ) + 2) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast (show 2 ≤ a + 2 by omega)
  have h := cast_clog_two_le_logb_add_one (a + 2) (by omega)
  rw [Real.logb] at h
  norm_num only [Nat.cast_add, Nat.cast_ofNat] at h
  have hone : (1 : ℝ) ≤ Real.log ((a : ℝ) + 2) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    simpa using hL
  calc
    (Nat.clog 2 (a + 2) : ℝ) ≤
        Real.log ((a : ℝ) + 2) / Real.log 2 + 1 := h
    _ ≤ 2 * (Real.log ((a : ℝ) + 2) / Real.log 2) := by linarith
    _ = (2 / Real.log 2) * Real.log ((a : ℝ) + 2) := by ring

end

end PCP.GoldreichSudan.AcceptanceTransport
