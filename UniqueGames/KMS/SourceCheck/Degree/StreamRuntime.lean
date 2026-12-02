import UniqueGames.KMS.Raw.Machine

/-!
# KMS: the degree-five check as a stream over variables

The KMS source instance must have every variable in exactly five equations. For a single
variable `i`, the binary universal machine running `rawSourceDegreeUniversalTable` on the
encoded row tape accepts iff `i` has degree five
(`rawSourceDegreeVariableUniversalMachine_accept_iff`). This file runs that per-variable check
over the ordered list of all variables, keeping the row tape fixed and a Boolean validity
accumulator, and shows that the run halts after `n + 1` steps with value
`rawSourceDegreePhysical? bits`. The equivalence of that value with the degree-five promise
`Raw.sourceDegreeFive?` is `rawSourceDegreePhysical?_iff`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- Whether the universal machine, running the degree table program with the unary index
`n - 1 - i` (the position of `i` in `Raw.finList n`) on the binary row tape of `bits`, is in its
accept state after `rawSourceDegreeVariableWork bits i` steps; by
`rawSourceDegreeVariableUniversalMachine_accept_iff` this holds iff variable `i` occurs in exactly
five equations. -/
def rawSourceDegreeVariablePhysical?
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (i : Fin n) : Bool := by
  classical
  exact if universalMachine
      (universalEncodeProgram
        (universalTableProgram rawSourceDegreeUniversalTable) ++
        universalEncodeWord (universalUnaryNat (n - 1 - i.val)))
      (rawSourceDegreeVariableWork bits i)
      (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).length
      (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)).get then
    true
  else
    false

/-- States of the variable-stream run: `running remaining valid` with the variables still to
check and the conjunction of the checks so far, or `halted valid` with the final verdict. -/
inductive RawSourceDegreeVariableStreamState
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) where
  | running : List (Fin n) → Bool →
      RawSourceDegreeVariableStreamState bits
  | halted : Bool → RawSourceDegreeVariableStreamState bits

/-- One step of the variable-stream run: check the next variable and conjoin the result into the
accumulator, or halt on the empty list. `halted` is absorbing. -/
def rawSourceDegreeVariableStreamStep
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    RawSourceDegreeVariableStreamState bits → RawSourceDegreeVariableStreamState bits
  | .running [] valid => .halted valid
  | .running (i :: remaining) valid =>
      .running remaining (valid && rawSourceDegreeVariablePhysical? bits i)
  | .halted valid => .halted valid

/-- The variable-stream run iterated for the given number of steps. -/
def rawSourceDegreeVariableStreamRun
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    ℕ → RawSourceDegreeVariableStreamState bits → RawSourceDegreeVariableStreamState bits
  | 0, state => state
  | steps + 1, state =>
      rawSourceDegreeVariableStreamRun bits steps
        (rawSourceDegreeVariableStreamStep bits state)

theorem rawSourceDegreeVariableStreamRun_length_succ_running
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (indices : List (Fin n)) (valid : Bool) :
    rawSourceDegreeVariableStreamRun bits (indices.length + 1)
        (.running indices valid) =
      .halted (valid && indices.all (rawSourceDegreeVariablePhysical? bits)) := by
  induction indices generalizing valid with
  | nil => simp [rawSourceDegreeVariableStreamRun, rawSourceDegreeVariableStreamStep]
  | cons i indices ih =>
      rw [show (i :: indices).length + 1 = (indices.length + 1) + 1 by simp]
      rw [rawSourceDegreeVariableStreamRun]
      rw [rawSourceDegreeVariableStreamStep]
      rw [ih]
      simp [List.all, Bool.and_assoc]

/-- The ordered `all` over a finite index list agrees with a dependent `if` on the universal
statement. The predicate is a variable here, so no machine term is unfolded. -/
theorem finList_all_eq_dite {n : ℕ} (Q : Fin n → Prop) (instQ : ∀ i, Decidable (Q i))
    (instAll : Decidable (∀ i, Q i)) (b : Fin n → Bool)
    (hb : ∀ i, b i = @ite Bool (Q i) (instQ i) true false) :
    (ExecutableSourceEncoding.Raw.finList n).all b =
      @dite Bool (∀ i, Q i) instAll (fun _ => true) (fun _ => false) := by
  by_cases hq : ∀ i, Q i
  · rw [dite_eq_left hq]
    apply List.all_eq_true.mpr
    intro i _
    rw [hb i, ite_eq_left (hq i)]
  · rw [dite_eq_right hq]
    cases hvalue : (ExecutableSourceEncoding.Raw.finList n).all b with
    | false => rfl
    | true =>
        exact False.elim (hq fun i => by
          have hi := (List.all_eq_true.mp hvalue) i
            (ExecutableSourceEncoding.Raw.finList_mem n i)
          rw [hb i] at hi
          by_contra hn
          rw [ite_eq_right hn] at hi
          exact Bool.false_ne_true hi)

/-- Started on all variables with accumulator `true`, the variable-stream run halts after
`n + 1` steps with value `rawSourceDegreePhysical? bits`. -/
theorem rawSourceDegreeVariableStreamRun_initial_eq_physical
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceDegreeVariableStreamRun bits
        ((ExecutableSourceEncoding.Raw.finList n).length + 1)
        (.running (ExecutableSourceEncoding.Raw.finList n) true) =
      .halted (rawSourceDegreePhysical? bits) := by
  rw [rawSourceDegreeVariableStreamRun_length_succ_running, Bool.true_and]
  exact congrArg _ (finList_all_eq_dite _ _ _ _ fun _ => rfl)

end
end ComputationalEncoding
end UniqueGames.KMS
