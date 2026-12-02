import PCP.DHK.Machine.Circuit.Continuation

/-!
# Semantics of binary prefixes

Evaluating a node with tag 2 (addition) or 3 (multiplication) evaluates its two subtrees in
sequence and combines the values modulo `p` (`evalAlgCircuit_binary`); pushing the matching
pending frame onto the continuation stack preserves the meaning of the remaining computation
(`evalCircuitContinuation_binaryPrefix`).

Part of the correctness proof for the main loop of the circuit RAM interpreter
`circuitCoreCmd`.
-/

namespace PCP.DHK.Encoding

open PCP.HPS.QuadEq (unaryBits readUnary_unaryBits_append)

/-- For `p ≠ 0` and tag `2` or `3`, `evalAlgCircuit` on `unaryBits tag ++ bits` evaluates
the left subtree from `bits`, then the right subtree from the remaining input, and returns
the sum (tag `2`) or product (tag `3`) of the two values modulo `p` with the input left after
the right subtree. -/
theorem evalAlgCircuit_binary (p width n tag : ℕ) (env : Fin n → ℕ) (bits : List Bool)
    (hp : p ≠ 0) (htag : tag = 2 ∨ tag = 3) :
    evalAlgCircuit p width n env (unaryBits tag ++ bits) =
      (evalAlgCircuit p width n env bits).bind (fun left =>
        (evalAlgCircuit p width n env left.2).bind (fun right =>
          some ((if tag = 2 then left.1 + right.1 else left.1 * right.1) % p, right.2))) := by
  let fuel := (unaryBits tag ++ bits).length
  have hfuel : bits.length < fuel := by
    dsimp [fuel]
    simp [unaryBits]
    omega
  have hfirst : evalAlgCircuitAux fuel p width n env bits = evalAlgCircuit p width n env bits := by
    rw [evalAlgCircuit, ite_eq_right hp]
    exact evalAlgCircuitAux_fuel_stable fuel (bits.length + 1) p width n env bits hfuel (by omega)
  have hsecond (a : ℕ) (tail : List Bool)
      (ha : evalAlgCircuit p width n env bits = some (a, tail)) :
      evalAlgCircuitAux fuel p width n env tail = evalAlgCircuit p width n env tail := by
    have ha' : evalAlgCircuitAux (bits.length + 1) p width n env bits = some (a, tail) := by
      rw [evalAlgCircuit, ite_eq_right hp] at ha
      exact ha
    obtain ⟨consumed, hc, hpos⟩ := evalAlgCircuitAux_consumes ha'
    have htail : tail.length < bits.length := by
      rw [← hc, List.length_append]
      omega
    rw [evalAlgCircuit, ite_eq_right hp]
    exact evalAlgCircuitAux_fuel_stable fuel (tail.length + 1) p width n env tail (by omega) (by omega)
  conv_lhs => rw [evalAlgCircuit, ite_eq_right hp]
  change evalAlgCircuitAux (fuel + 1) p width n env (unaryBits tag ++ bits) = _
  rw [evalAlgCircuitAux]
  simp only [readUnary_unaryBits_append, bind, Option.bind_some]
  rcases htag with rfl | rfl
  · simp only [hfirst, ↓reduceIte]
    cases ha : evalAlgCircuit p width n env bits with
    | none => rfl
    | some result =>
        obtain ⟨a, tail⟩ := result
        simp only [Option.bind_some]
        rw [hsecond a tail ha]
  · simp only [hfirst, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    cases ha : evalAlgCircuit p width n env bits with
    | none => rfl
    | some result =>
        obtain ⟨a, tail⟩ := result
        simp only [Option.bind_some]
        rw [hsecond a tail ha]

/-- Evaluating a binary node (tag `2` or `3`) and then the continuation `frames` gives the same
result as evaluating its left subtree and then the continuation with the pending frame
`(tag - 1, ignored)` (pending addition or multiplication) pushed on top. -/
theorem evalCircuitContinuation_binaryPrefix (p width tag ignored : ℕ)
    (frames : List (ℕ × ℕ)) (env : List ℕ) (bits : List Bool)
    (hp : p ≠ 0) (htag : tag = 2 ∨ tag = 3) :
    (evalAlgCircuit p width env.length (fun i => env[i.val]) (unaryBits tag ++ bits)).bind
      (fun result => evalCircuitContinuation p width frames env result.1 result.2) =
    (evalAlgCircuit p width env.length (fun i => env[i.val]) bits).bind
      (fun result => evalCircuitContinuation p width ((tag - 1, ignored) :: frames)
        env result.1 result.2) := by
  rw [evalAlgCircuit_binary p width env.length tag (fun i => env[i.val]) bits hp htag]
  rcases htag with rfl | rfl <;> simp [evalCircuitContinuation, bind, Option.bind_assoc]

end PCP.DHK.Encoding
