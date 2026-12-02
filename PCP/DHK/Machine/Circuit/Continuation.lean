import PCP.DHK.Machine.Circuit.Fuel

/-!
# Continuation semantics for the circuit RAM interpreter

`evalCircuitContinuation` gives the meaning of the interpreter's continuation stack (top frame
first) in terms of the circuit evaluator `evalAlgCircuit`, with lemmas for entering a `let` body
and for returning from a left operand.

Part of the structured-RAM interpreter `circuitCoreCmd` for prefix-encoded algebraic circuits,
used to show that the verifier of Dinur–Harsha–Kindler (DHK) is computed by a machine.
-/

namespace PCP.DHK.Encoding

/-- The result of finishing a computation from the continuation stack `frames` (top first), when
the current subcircuit has produced `value` and `bits` is the remaining input. Frame tags: `1`/`2`
a pending addition/multiplication whose right operand is still to be evaluated, `3`/`4` the same
with saved left operand `payload`, `5` restoring the environment to its first `payload` entries,
and `6` a `let` whose body is still to be evaluated with `value` bound. Any other tag fails. -/
def evalCircuitContinuation (p width : ℕ) :
    List (ℕ × ℕ) → List ℕ → ℕ → List Bool → Option (ℕ × List Bool)
  | [], _, value, bits => some (value, bits)
  | (tag, payload) :: frames, env, value, bits =>
      match tag with
      | 1 => do
          let (right, tail) ← evalAlgCircuit p width env.length (fun i => env[i.val]) bits
          evalCircuitContinuation p width frames env ((value + right) % p) tail
      | 2 => do
          let (right, tail) ← evalAlgCircuit p width env.length (fun i => env[i.val]) bits
          evalCircuitContinuation p width frames env ((value * right) % p) tail
      | 3 => evalCircuitContinuation p width frames env ((payload + value) % p) bits
      | 4 => evalCircuitContinuation p width frames env ((payload * value) % p) bits
      | 5 => evalCircuitContinuation p width frames (env.take payload) value bits
      | 6 => do
          let extended := env ++ [value]
          let (body, tail) ← evalAlgCircuit p width extended.length (fun i => extended[i.val]) bits
          evalCircuitContinuation p width frames env body tail
      | _ => none

/-- Entering a `let` body: a tag-`6` frame evaluates the body in the extended environment and
then continues from a tag-`5` frame that restores the old environment size. -/
theorem evalCircuitContinuation_letEnter (p width ignored value : ℕ)
    (frames : List (ℕ × ℕ)) (env : List ℕ) (bits : List Bool) :
    evalCircuitContinuation p width ((6, ignored) :: frames) env value bits =
      (evalAlgCircuit p width (env ++ [value]).length (fun i => (env ++ [value])[i.val]) bits).bind
        (fun result => evalCircuitContinuation p width ((5, env.length) :: frames)
          (env ++ [value]) result.1 result.2) := by
  simp [evalCircuitContinuation, bind]

/-- Returning from a left operand: a tag-`1` or `2` frame evaluates the right operand and
continues from the frame with tag `+ 2` that saves the left value. -/
theorem evalCircuitContinuation_leftReturn (p width tag ignored value : ℕ)
    (frames : List (ℕ × ℕ)) (env : List ℕ) (bits : List Bool) (hknown : tag = 1 ∨ tag = 2) :
    evalCircuitContinuation p width ((tag, ignored) :: frames) env value bits =
      (evalAlgCircuit p width env.length (fun i => env[i.val]) bits).bind
        (fun result => evalCircuitContinuation p width ((tag + 2, value) :: frames)
          env result.1 result.2) := by
  rcases hknown with rfl | rfl <;> simp [evalCircuitContinuation, bind]

end PCP.DHK.Encoding
