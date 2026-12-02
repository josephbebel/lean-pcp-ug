import PCP.DHK.Machine.Circuit.Continuation

/-!
# Semantics of `let` prefixes

Evaluating a `let` node (tag 4) evaluates the bound subtree, then evaluates the body once in
the environment extended by the bound value (`evalAlgCircuit_let`); pushing the pending `let`
frame (tag 6) preserves the meaning of the remaining computation
(`evalCircuitContinuation_letPrefix`).

Part of the correctness proof for the main loop of the circuit RAM interpreter
`circuitCoreCmd`.
-/

namespace PCP.DHK.Encoding

open PCP.HPS.QuadEq (unaryBits readUnary_unaryBits_append)

/-- For `p ≠ 0`, evaluating `unaryBits 4 ++ bits` evaluates the bound subtree from `bits`
and then the body, from the remaining input, in the environment `Fin.snoc env bound`. -/
theorem evalAlgCircuit_let (p width n : ℕ) (env : Fin n → ℕ) (bits : List Bool) (hp : p ≠ 0) :
    evalAlgCircuit p width n env (unaryBits 4 ++ bits) =
      (evalAlgCircuit p width n env bits).bind (fun bound =>
        evalAlgCircuit p width (n + 1) (Fin.snoc env bound.1) bound.2) := by
  let fuel := (unaryBits 4 ++ bits).length
  have hfuel : bits.length < fuel := by simp [fuel, unaryBits]
  have hfirst : evalAlgCircuitAux fuel p width n env bits = evalAlgCircuit p width n env bits := by
    rw [evalAlgCircuit, ite_eq_right hp]
    exact evalAlgCircuitAux_fuel_stable fuel (bits.length + 1) p width n env bits hfuel (by omega)
  conv_lhs => rw [evalAlgCircuit, ite_eq_right hp]
  change evalAlgCircuitAux (fuel + 1) p width n env (unaryBits 4 ++ bits) = _
  rw [evalAlgCircuitAux]
  simp only [readUnary_unaryBits_append, bind, Option.bind_some, hfirst]
  cases ha : evalAlgCircuit p width n env bits with
  | none => rfl
  | some result =>
      obtain ⟨a, tail⟩ := result
      simp only [Option.bind_some]
      have ha' : evalAlgCircuitAux (bits.length + 1) p width n env bits = some (a, tail) := by
        rw [evalAlgCircuit, ite_eq_right hp] at ha
        exact ha
      obtain ⟨consumed, hc, hpos⟩ := evalAlgCircuitAux_consumes ha'
      have htail : tail.length < bits.length := by
        rw [← hc, List.length_append]
        omega
      rw [evalAlgCircuit, ite_eq_right hp]
      exact evalAlgCircuitAux_fuel_stable fuel (tail.length + 1) p width (n + 1)
        (Fin.snoc env a) tail (by omega) (by omega)

/-- Evaluating a `let` node and then the continuation `frames` gives the same result as
evaluating its bound subtree and then the continuation with the pending frame `(6, ignored)`
pushed on top. -/
theorem evalCircuitContinuation_letPrefix (p width ignored : ℕ)
    (frames : List (ℕ × ℕ)) (env : List ℕ) (bits : List Bool) (hp : p ≠ 0) :
    (evalAlgCircuit p width env.length (fun i => env[i.val]) (unaryBits 4 ++ bits)).bind
      (fun result => evalCircuitContinuation p width frames env result.1 result.2) =
    (evalAlgCircuit p width env.length (fun i => env[i.val]) bits).bind
      (fun result => evalCircuitContinuation p width ((6, ignored) :: frames)
        env result.1 result.2) := by
  have hbody (value : ℕ) (tail : List Bool) :
      evalAlgCircuit p width (env.length + 1)
        (Fin.snoc (α := fun _ => ℕ) (fun j : Fin env.length => env[j.val]) value) tail =
      evalAlgCircuit p width (env ++ [value]).length (fun i => (env ++ [value])[i.val]) tail := by
    congr 1
    · simp
    · apply (Fin.heq_fun_iff (by simp)).mpr
      intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [i.isLt]
  rw [evalAlgCircuit_let p width env.length (fun i => env[i.val]) bits hp]
  simp [evalCircuitContinuation, bind, Option.bind_assoc, hbody]

end PCP.DHK.Encoding
