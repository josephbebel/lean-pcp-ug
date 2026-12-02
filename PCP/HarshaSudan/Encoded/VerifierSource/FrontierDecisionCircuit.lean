import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactDecision
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCircuitEmitter
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness

namespace PCP.HarshaSudan.BinaryPolynomial

open Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuit_eval_decision
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (h : ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierHSFramedDecision scale w)
    (source tape : List Bool)
    (answers : Fin (3 * frontierHSPaddedAnswerWidth C scale u source) → Bool) :
    (frontierHSAnswerCircuit circuits C scale u source tape).eval interpretation answers 0 =
      frontierHSContextDecision scale (frontierHSContext C scale u source tape) (List.ofFn answers) := by
  rw [frontierHSAnswerCircuit_eval circuits C scale u (frontierHSFramedDecision scale) h]
  simp only [frontierHSFramedDecision, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM in
/-- Compile the framed verifier decision using Frontier's uniform circuit construction. -/
theorem exists_frontierHSFramedDecisionCircuits (scale : ℕ) :
    ∃ circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1,
      ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode ∧
      ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 =
        frontierHSFramedDecision scale w :=
  Cslib.Complexity.CircuitValue.exists_uniformCircuits
    (frontierHSFramedDecision_computableInPolyTime scale)

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM UniqueGames.DKKMS in
/-- Uniformly emit and evaluate the answer-only verifier in CSLib's circuit format. -/
theorem exists_frontierHSAnswerCircuitCode (scale : ℕ) :
    ∃ (emit : ℕ → ℕ → List Bool → List Bool → List (Op × List ℕ) × List ℕ) (z : ℕ),
      (∀ C u, ComputableInPolyTime (fun p : List Bool × List Bool => emit C u p.1 p.2)
        (encPair encBits encBits) encCode) ∧
      (∀ (C u : ℕ) (source tape : List Bool),
        (Cslib.Circuits.Circuit.ofCode (3 * frontierHSPaddedAnswerWidth C scale u source) 1
          (emit C u source tape) : Option (Cslib.Circuits.Circuit signature _ 1)).isSome = true) ∧
      (∀ (C u : ℕ) (source tape : List Bool) (a : ℕ),
        frontierHSPaddedAnswerWidth C scale u source = a →
        (frontierHSContext C scale u source tape).length ≤ (2 * scale + 120) * (a + 1) →
        (emit C u source tape).1.length ≤ (a + 2) ^ z) ∧
      ∀ (C u : ℕ) (source tape : List Bool),
        0 < frontierSourceE C scale (frontierTotalSourceSize source) →
        2 ^ frontierSourceE C scale (frontierTotalSourceSize source) ≤
          (sourceCapProgram C scale source).length →
        ∀ (answers : Fin (3 * frontierHSPaddedAnswerWidth C scale u source) → Bool),
        let code := emit C u source tape
        code.2.map (evalOutput (List.ofFn answers) code.1) =
          [frontierHSFullAccept C scale u source tape (List.ofFn answers)] := by
  obtain ⟨circuits, hcode, hcorrect⟩ := exists_frontierHSFramedDecisionCircuits scale
  obtain ⟨z, hsize⟩ := frontierHSAnswerCircuitCode_size_bound circuits scale hcode
  refine ⟨fun C u => frontierHSAnswerCircuitCode circuits C scale u, z,
    fun C u => frontierHSAnswerCircuitCode_computableInPolyTime circuits C scale u hcode,
    fun C u => frontierHSAnswerCircuitCode_isSome circuits C scale u, hsize, ?_⟩
  intro C u source tape he hc answers
  dsimp only
  rw [frontierHSAnswerCircuitCode_eval circuits C scale u _ hcorrect]
  simp only [frontierHSFramedDecision, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [frontierHSContextDecision_eq_fullAccept_of_schedule C scale u source tape _ he hc]

end PCP.HarshaSudan.BinaryPolynomial
