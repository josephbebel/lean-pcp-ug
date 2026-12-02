import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactContext
import PCP.HarshaSudan.Encoded.Circuit.FrontierGenerator
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution

/-! Bind the compact Frontier context into an answer-only circuit. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Emit CSLib's circuit code after hardwiring the compact verifier context. -/
def frontierHSAnswerCircuitCode (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ) (source tape : List Bool) : List (Op × List ℕ) × List ℕ :=
  let fixed := wirePair (frontierHSContext C scale u source tape) []
  let live := 3 * frontierHSPaddedAnswerWidth C scale u source
  prefixCode fixed live (circuits (fixed.length + live)).code

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierHSAnswerCircuitCode_computableInPolyTime
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      frontierHSAnswerCircuitCode circuits C scale u p.1 p.2) (encPair encBits encBits) encCode := by
  have hfixed := wirePair_computableInPolyTime.comp
    ((frontierHSContext_computableInPolyTime C scale u).prod (const []))
  have hlive := unary_mul' (const 3) ((frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp
    (fst encBits encBits))
  have hcode := h.comp (unary_add' (length_bits.comp hfixed) hlive)
  exact computableInPolyTime_prefixCode hfixed (unary_to_binary.comp hlive) hcode

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Serialize the hardwired CSLib circuit in the gate-stream format read by the cube checks. -/
def frontierHSAnswerCircuitBits (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ) (source tape : List Bool) : List Bool :=
  frontierCircuitBits (3 * frontierHSPaddedAnswerWidth C scale u source,
    frontierHSAnswerCircuitCode circuits C scale u source tape)

open Cslib.Circuits Cslib.Circuits.Boolean in
def frontierHSAnswerCircuitEmitter (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ) (input : List Bool) : List Bool :=
  frontierHSAnswerCircuitBits circuits C scale u (wirePairPrefix input) (wirePairSuffix input)

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierHSAnswerCircuitBits_computableInPolyTime
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      frontierHSAnswerCircuitBits circuits C scale u p.1 p.2) (encPair encBits encBits) encBits := by
  have hlive := unary_mul' (const 3) ((frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp
    (fst encBits encBits))
  exact frontierCircuitBits_computableInPolyTime.comp
    (hlive.prod (frontierHSAnswerCircuitCode_computableInPolyTime circuits C scale u h))

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
attribute [local irreducible] frontierHSAnswerCircuitBits in
theorem frontierHSAnswerCircuitEmitter_computableInPolyTime
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ComputableInPolyTime (frontierHSAnswerCircuitEmitter circuits C scale u) encBits encBits :=
  ((frontierHSAnswerCircuitBits_computableInPolyTime circuits C scale u h).comp
    (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)).of_enc_eq
      fun _ => rfl

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuitBits_gateCount
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ) (source tape : List Bool) :
    ((frontierHSAnswerCircuitBits circuits C scale u source tape).takeWhile id).length =
      (frontierHSAnswerCircuitCode circuits C scale u source tape).1.length + 1 := by
  simp only [frontierHSAnswerCircuitBits, frontierCircuitBits, frontierUnaryCode, List.append_assoc]
  rw [List.takeWhile_append_of_pos (by simp)]
  simp

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuitCode_isSome
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ) (source tape : List Bool) :
    (Cslib.Circuits.Circuit.ofCode (3 * frontierHSPaddedAnswerWidth C scale u source) 1
      (frontierHSAnswerCircuitCode circuits C scale u source tape) :
      Option (Cslib.Circuits.Circuit signature _ 1)).isSome = true := by
  simp only [frontierHSAnswerCircuitCode, ofCode_prefixCode, Option.isSome_some]

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- The typed circuit represented by the hardwired answer code. -/
def frontierHSAnswerCircuit
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ) (source tape : List Bool) :
    Cslib.Circuits.Circuit signature (3 * frontierHSPaddedAnswerWidth C scale u source) 1 :=
  (Circuit.ofCode _ 1 (frontierHSAnswerCircuitCode circuits C scale u source tape)).get
    (frontierHSAnswerCircuitCode_isSome circuits C scale u source tape)

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuit_code
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ) (source tape : List Bool) :
    (frontierHSAnswerCircuit circuits C scale u source tape).code =
      frontierHSAnswerCircuitCode circuits C scale u source tape :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuit_bits
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u : ℕ) (source tape : List Bool) :
    frontierCircuitBits (3 * frontierHSPaddedAnswerWidth C scale u source,
      (frontierHSAnswerCircuit circuits C scale u source tape).code) =
      frontierHSAnswerCircuitBits circuits C scale u source tape := by
  rw [frontierHSAnswerCircuit_code]
  rfl

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM in
theorem frontierHSAnswerCircuitCode_size_bound
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (scale : ℕ)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ∃ z : ℕ, ∀ (C u : ℕ) (source tape : List Bool) (a : ℕ),
      frontierHSPaddedAnswerWidth C scale u source = a →
      (frontierHSContext C scale u source tape).length ≤ (2 * scale + 120) * (a + 1) →
      (frontierHSAnswerCircuitCode circuits C scale u source tape).1.length ≤ (a + 2) ^ z := by
  let K := 2 * (2 * scale + 120) + 3
  obtain ⟨z, hz⟩ := frontierCircuit_bound_after_binding circuits h K 1
  refine ⟨z, ?_⟩
  intro C u source tape a ha hctx
  let n := (wirePair (frontierHSContext C scale u source tape) []).length +
    3 * frontierHSPaddedAnswerWidth C scale u source
  have hn : n + 1 ≤ K * (a + 1) ^ 1 := by
    simp only [n, wirePair_length, List.length_nil, Nat.add_zero, ha, K, pow_one]
    nlinarith only [hctx]
  have hnpos : 1 ≤ n := by
    simp only [n, wirePair_length]
    omega
  simp only [frontierHSAnswerCircuitCode, (length_prefixCode _ _ _).1]
  change 2 + (circuits n).code.1.length ≤ _
  rw [(circuits n).length_code_fst]
  exact (by omega : 2 + (circuits n).size ≤ n + ((circuits n).size + 1)).trans (hz a n hn)

theorem getElem_append_ofFn_eq_finAppend (fixed : List Bool) {n : ℕ} (answers : Fin n → Bool)
    (i : Fin (fixed.length + n)) :
    (fixed ++ List.ofFn answers)[i.val]'(by simp) =
      Fin.append (fun j => fixed[j.val]) answers i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact List.getElem_append_left j.isLt
  · simp [List.getElem_append_right, List.getElem_ofFn]

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuitCode_eval
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (f : List Bool → Bool)
    (h : ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 = f w)
    (source tape : List Bool)
    (answers : Fin (3 * frontierHSPaddedAnswerWidth C scale u source) → Bool) :
    let code := frontierHSAnswerCircuitCode circuits C scale u source tape
    code.2.map (evalOutput (List.ofFn answers) code.1) =
      [f (wirePair (frontierHSContext C scale u source tape) (List.ofFn answers))] := by
  let fixed := wirePair (frontierHSContext C scale u source tape) []
  let live := 3 * frontierHSPaddedAnswerWidth C scale u source
  change (prefixCode fixed live (circuits (fixed.length + live)).code).2.map
    (evalOutput (List.ofFn answers) (prefixCode fixed live (circuits (fixed.length + live)).code).1) = _
  rw [evalOutputs_prefixCode]
  have hlen : (fixed ++ List.ofFn answers).length = fixed.length + live := by simp [live]
  have hget : ∀ i : Fin (fixed.length + live),
      (fixed ++ List.ofFn answers)[(Fin.cast hlen.symm i).val] =
        Fin.append (fun j => fixed[j.val]) answers i := by
    intro i
    simpa only [Fin.val_cast] using getElem_append_ofFn_eq_finAppend fixed answers i
  have hcast (w : List Bool) (n : ℕ) (hn : w.length = n) :
      (circuits n).eval interpretation (fun i => w[(Fin.cast hn.symm i).val]) 0 = f w := by
    subst n
    exact h w
  have heval :
      (circuits (fixed.length + live)).eval interpretation
        (Fin.append (fun j => fixed[j.val]) answers) 0 =
          f (fixed ++ List.ofFn answers) := by
    rw [← funext hget]
    exact hcast _ _ hlen
  have hframe : fixed ++ List.ofFn answers =
      wirePair (frontierHSContext C scale u source tape) (List.ofFn answers) := by
    simp [fixed, wirePair, List.append_assoc]
  rw [← hframe]
  simp [heval]

open Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierHSAnswerCircuit_eval
    (circuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (C scale u : ℕ)
    (f : List Bool → Bool)
    (h : ∀ w : List Bool, (circuits w.length).eval interpretation (fun i => w[i]) 0 = f w)
    (source tape : List Bool)
    (answers : Fin (3 * frontierHSPaddedAnswerWidth C scale u source) → Bool) :
    (frontierHSAnswerCircuit circuits C scale u source tape).eval interpretation answers 0 =
      f (wirePair (frontierHSContext C scale u source tape) (List.ofFn answers)) := by
  let c := frontierHSAnswerCircuit circuits C scale u source tape
  have hev := frontierHSAnswerCircuitCode_eval circuits C scale u f h source tape answers
  change _ = _
  rw [← frontierHSAnswerCircuit_code] at hev
  change c.code.2.map (evalOutput (List.ofFn answers) c.code.1) = _ at hev
  rw [c.eval_eq_evalOutput]
  have hout : c.code.2 = [(c.outputs 0).toNat] := by
    simp [Circuit.code, List.ofFn_succ]
  rw [hout, List.map_singleton] at hev
  exact List.singleton_inj.mp hev

end PCP.HarshaSudan.BinaryPolynomial
