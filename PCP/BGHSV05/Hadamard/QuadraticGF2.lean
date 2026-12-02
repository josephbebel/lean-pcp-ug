import PCP.BGHSV05.Hadamard.IndexedBLR
import PCP.HPS.SatReduction
import Codes.Hadamard.Basic

/-!
# Arithmetizing a circuit into `GF(2)` quadratic constraints, in Hadamard coefficient form

The Hadamard PCP of proximity checks the circuit by checking a system of quadratic equations over
`GF(2)` in the circuit's *own* variables, read off the proof through self-corrected Hadamard
queries. For that, the equations must be presented as **coefficient triples**
`(constant, linear, quadratic)`, the shape `Codes.Hadamard.quadraticPolynomialEval` evaluates and
`Codes.Hadamard.quadraticPolynomialQuery` turns into a single query into the quadratic-Hadamard
table.

Two formulations elsewhere in the library are close, but neither fits as it stands.

* `PCP.Circuit.toQSystem` (in `PCP.HPS.SatReduction`) is a reduction to quadratic equations over
  `ZMod p`, with assignment-level completeness and soundness
  (`PCP.Circuit.gadgetFullySat_of_satByInput`, `PCP.Circuit.satByInput_of_gadgetFullySat`). But it
  represents each equation as an `MvPolynomial`, which a Hadamard query does not read, and it
  doubles the variable count to `2 * C.numVars`, adding an auxiliary `zᵢ` per variable together
  with the constraints `zᵢ = xᵢ` and `xᵢ(1-zᵢ) = 0` to force `0/1` values. Over `GF(2)` this is
  unnecessary, since `x² = x` holds identically. The doubling would also be too costly: a Hadamard
  proof over `2M` variables has a tensor table of `2^{4M²}` entries, while the terminal base test
  allows proofs of length `2^{(M+1)²}` (`PCP.BGHSV05.proofLen_le_pow_of_hadamardLayout`), which is
  smaller for every `M ≥ 1`.
* `Codes.Hadamard.quadraticPolynomialEval` has the right shape but knows nothing about circuits.

This file gives the `GF(2)` arithmetization of a straight-line program over exactly its own
`C.numVars` variables, in coefficient form, with completeness and soundness proved at the level of
individual assignments (not merely satisfiability), plus the identity that rewrites a constraint as
one quadratic-Hadamard query.

`PCP.BGHSV05.GF2Constraint.holds_iff_quadraticHadamard` is that last identity. With it the whole
system is checkable by a *constant* number of proof queries: a random `GF(2)` combination of the
`1 + gates` constraints is again a coefficient triple, hence again one query.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## Quadratic constraints in coefficient form -/

/-- A `GF(2)` quadratic constraint on variables indexed by `ι`, stored as the coefficient triple
that a quadratic-Hadamard query reads: the equation is
`const + ∑ᵢ lin i · aᵢ + ∑ᵢⱼ quad (i,j) · aᵢaⱼ = 0`. -/
structure GF2Constraint (ι : Type*) where
  /-- The constant term. -/
  const : ZMod 2
  /-- The linear coefficients. -/
  lin : ι → ZMod 2
  /-- The quadratic coefficients, indexed by ordered pairs. -/
  quad : ι × ι → ZMod 2

namespace GF2Constraint

variable {ι : Type*} [Fintype ι]

/-- The left-hand side of the constraint, evaluated at an assignment. -/
def eval (c : GF2Constraint ι) (a : ι → ZMod 2) : ZMod 2 :=
  Codes.Hadamard.quadraticPolynomialEval c.const c.lin c.quad a

/-- An assignment satisfies the constraint when its left-hand side vanishes. -/
def holds (c : GF2Constraint ι) (a : ι → ZMod 2) : Prop := c.eval a = 0

/-- **A constraint is one quadratic-Hadamard query.**

Evaluating a constraint at `a` is reading the quadratic-Hadamard encoding of `a` at the single
point `Codes.Hadamard.quadraticPolynomialQuery c.lin c.quad`, then adding the constant. So a
verifier with access to a (self-corrected) quadratic-Hadamard table can test the constraint with
one query, independently of the number of variables. -/
theorem holds_iff_quadraticHadamard (c : GF2Constraint ι) (a : ι → ZMod 2) :
    c.holds a ↔
      c.const + Codes.Hadamard.quadraticHadamard a
          (Codes.Hadamard.quadraticPolynomialQuery c.lin c.quad) = 0 := by
  unfold holds eval
  rw [Codes.Hadamard.quadraticHadamard_polynomialQuery]

end GF2Constraint

/-! ## `GF(2)` bit arithmetic -/

/-- Every element of `GF(2)` is `0` or `1`, so the `0/1`-forcing constraints of the general
`QS_p` gadget are vacuous over `GF(2)`. -/
theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- Reading a `GF(2)` element as a bit and back is the identity. -/
theorem boolToZMod_two_decide (x : ZMod 2) : PCP.HPS.boolToZMod 2 (decide (x = 1)) = x := by
  revert x
  decide

/-- Negation is addition of one over `GF(2)`. -/
theorem boolToZMod_two_not (b : Bool) :
    PCP.HPS.boolToZMod 2 (!b) = 1 + PCP.HPS.boolToZMod 2 b := by
  cases b <;> decide

/-! ## The coefficient sums -/

/-- The linear part of a basis-vector coefficient reads a single variable. -/
theorem sum_basisVector_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι) (a : ι → ZMod 2) :
    (∑ i : ι, Codes.Hadamard.basisVector (K := ZMod 2) v i * a i) = a v := by
  classical
  unfold Codes.Hadamard.basisVector
  simp [ite_mul]

/-- The quadratic part of a single-pair coefficient reads one product of variables. -/
theorem sum_pairIndicator_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (j k : ι)
    (a : ι → ZMod 2) :
    (∑ ij : ι × ι, (if ij = (j, k) then (1 : ZMod 2) else 0) * (a ij.1 * a ij.2))
      = a j * a k := by
  classical
  simp [ite_mul]

/-! ## The arithmetization of a single gate -/

/-- The `GF(2)` constraint expressing that the variable `out` carries the value of the gate `g`.

* `andGate j k` becomes `a out + a j · a k = 0`;
* `notGate j` becomes `1 + (a out + a j) = 0`.

Over `GF(2)` no `0/1`-forcing constraint is needed, which keeps the variable count at
`C.numVars` rather than the `2 * C.numVars` of `PCP.Circuit.toQSystem`. -/
def constraintOfGate {N : ℕ} (out : Fin N) : PCP.Gate N → GF2Constraint (Fin N)
  | PCP.Gate.andGate j k =>
      { const := 0
        lin := Codes.Hadamard.basisVector out
        quad := fun ij => if ij = (j, k) then 1 else 0 }
  | PCP.Gate.notGate j =>
      { const := 1
        lin := fun i =>
          Codes.Hadamard.basisVector (K := ZMod 2) out i + Codes.Hadamard.basisVector (K := ZMod 2) j i
        quad := fun _ => 0 }

@[simp] theorem eval_constraintOfGate_and {N : ℕ} (out j k : Fin N) (a : Fin N → ZMod 2) :
    (constraintOfGate out (PCP.Gate.andGate j k)).eval a = a out + a j * a k := by
  classical
  unfold GF2Constraint.eval constraintOfGate Codes.Hadamard.quadraticPolynomialEval
  rw [sum_basisVector_mul, sum_pairIndicator_mul]
  ring

@[simp] theorem eval_constraintOfGate_not {N : ℕ} (out j : Fin N) (a : Fin N → ZMod 2) :
    (constraintOfGate out (PCP.Gate.notGate j)).eval a = 1 + (a out + a j) := by
  classical
  unfold GF2Constraint.eval constraintOfGate Codes.Hadamard.quadraticPolynomialEval
  have hsum : (∑ i : Fin N, (Codes.Hadamard.basisVector (K := ZMod 2) out i
        + Codes.Hadamard.basisVector (K := ZMod 2) j i) * a i) = a out + a j := by
    rw [show (fun i : Fin N => (Codes.Hadamard.basisVector (K := ZMod 2) out i
          + Codes.Hadamard.basisVector (K := ZMod 2) j i) * a i)
        = (fun i : Fin N => Codes.Hadamard.basisVector (K := ZMod 2) out i * a i
          + Codes.Hadamard.basisVector (K := ZMod 2) j i * a i) from
      funext (fun i => by ring)]
    rw [Finset.sum_add_distrib, sum_basisVector_mul, sum_basisVector_mul]
  rw [hsum]
  simp

/-! ## The constraint system of a circuit -/

variable {n : ℕ}

/-- The gate constraint attached to gate `t`, on the circuit's own variables. -/
def gf2GateConstraint (C : PCP.Circuit n) (t : Fin (C.numVars - n)) :
    GF2Constraint (Fin C.numVars) :=
  constraintOfGate (C.gateOut t) (C.gate t)

/-- The output constraint `1 + a output = 0`, i.e. the circuit accepts. -/
def gf2OutputConstraint (C : PCP.Circuit n) : GF2Constraint (Fin C.numVars) :=
  { const := 1
    lin := Codes.Hadamard.basisVector C.output
    quad := fun _ => 0 }

@[simp] theorem eval_gf2OutputConstraint (C : PCP.Circuit n) (a : Fin C.numVars → ZMod 2) :
    (gf2OutputConstraint C).eval a = 1 + a C.output := by
  classical
  unfold GF2Constraint.eval gf2OutputConstraint Codes.Hadamard.quadraticPolynomialEval
  rw [sum_basisVector_mul]
  simp

/-- The full constraint system: one constraint per gate, plus the output constraint. -/
def gf2Constraint (C : PCP.Circuit n) :
    Option (Fin (C.numVars - n)) → GF2Constraint (Fin C.numVars)
  | none => gf2OutputConstraint C
  | some t => gf2GateConstraint C t

/-- An assignment satisfies the whole arithmetized system. -/
def GF2FullySat (C : PCP.Circuit n) (a : Fin C.numVars → ZMod 2) : Prop :=
  ∀ idx, (gf2Constraint C idx).holds a

/-- The `GF(2)` assignment induced by running the circuit on a Boolean input. -/
def gf2Assign (C : PCP.Circuit n) (inp : Fin n → Bool) : Fin C.numVars → ZMod 2 :=
  fun i => PCP.HPS.boolToZMod 2 (C.value inp i)

/-- The Boolean input read off a `GF(2)` assignment's input block. -/
def gf2Input (C : PCP.Circuit n) (a : Fin C.numVars → ZMod 2) : Fin n → Bool :=
  fun j => decide (a ⟨(j : ℕ), lt_of_lt_of_le j.2 C.inputs_le⟩ = 1)

/-! ## Completeness of the arithmetization -/

/-- The honest assignment satisfies every gate constraint. -/
theorem gf2GateConstraint_holds (C : PCP.Circuit n) (inp : Fin n → Bool)
    (t : Fin (C.numVars - n)) :
    (gf2GateConstraint C t).holds (gf2Assign C inp) := by
  classical
  have hval : C.value inp (C.gateOut t) = (C.gate t).eval (C.value inp) :=
    C.value_gateOut inp t
  show (constraintOfGate (C.gateOut t) (C.gate t)).eval (gf2Assign C inp) = 0
  cases hgt : C.gate t with
  | andGate j k =>
      rw [eval_constraintOfGate_and]
      simp only [gf2Assign]
      rw [hgt, PCP.Gate.eval] at hval
      rw [hval, PCP.HPS.boolToZMod_and]
      have hself : ∀ x : ZMod 2, x + x = 0 := by decide
      exact hself _
  | notGate j =>
      rw [eval_constraintOfGate_not]
      simp only [gf2Assign]
      rw [hgt, PCP.Gate.eval] at hval
      rw [hval, boolToZMod_two_not]
      have hself : ∀ x : ZMod 2, 1 + (1 + x + x) = 0 := by decide
      exact hself _

/-- **Completeness of the arithmetization.** If `inp` satisfies the circuit, the assignment that
runs the circuit on `inp` satisfies every constraint. -/
theorem gf2FullySat_of_satByInput (C : PCP.Circuit n) (inp : Fin n → Bool)
    (h : C.satByInput inp) : GF2FullySat C (gf2Assign C inp) := by
  intro idx
  cases idx with
  | some t => exact gf2GateConstraint_holds C inp t
  | none =>
      show (gf2OutputConstraint C).holds (gf2Assign C inp)
      show (gf2OutputConstraint C).eval (gf2Assign C inp) = 0
      rw [eval_gf2OutputConstraint]
      simp only [gf2Assign]
      have hout : C.value inp C.output = true := h
      rw [hout]
      decide

/-! ## Soundness of the arithmetization -/

/-- **The core soundness induction.**

If `a` satisfies every gate constraint, then on every circuit variable the circuit's own value on
the decoded input agrees with `a`. This is the `GF(2)` analogue of
`PCP.Circuit.value_eq_root_of_gadgetFullySat`, over the circuit's own variables only: the auxiliary
`zᵢ` block, which forces `0/1` values, is unnecessary over `GF(2)`. -/
theorem gf2Value_eq_of_gateConstraints (C : PCP.Circuit n) {a : Fin C.numVars → ZMod 2}
    (h : ∀ t, (gf2GateConstraint C t).holds a) :
    ∀ i : Fin C.numVars, PCP.HPS.boolToZMod 2 (C.value (gf2Input C a) i) = a i := by
  intro i
  induction hi : (i : ℕ) using Nat.strong_induction_on generalizing i with
  | _ v ih =>
    subst hi
    by_cases hlt : (i : ℕ) < n
    · -- an input variable: the decoded bit reproduces `a i`
      rw [C.value_input (gf2Input C a) i hlt]
      show PCP.HPS.boolToZMod 2 (decide (a _ = 1)) = a i
      have hxv : (⟨(i : ℕ), lt_of_lt_of_le (⟨(i : ℕ), hlt⟩ : Fin n).2 C.inputs_le⟩
          : Fin C.numVars) = i := Fin.ext rfl
      rw [hxv]
      exact boolToZMod_two_decide (a i)
    · -- a gate variable `i = gateOut t`
      rw [not_lt] at hlt
      have ht : (i : ℕ) - n < C.numVars - n := by have := i.2; omega
      set t : Fin (C.numVars - n) := ⟨(i : ℕ) - n, ht⟩ with htdef
      have hgo : C.gateOut t = i := Fin.ext (by show n + ((i : ℕ) - n) = (i : ℕ); omega)
      have hvalgate : C.value (gf2Input C a) (C.gateOut t)
          = (C.gate t).eval (C.value (gf2Input C a)) := C.value_gateOut (gf2Input C a) t
      rw [hgo] at hvalgate
      have hrefbnd := C.gate_ref_lt_out t
      rw [hgo] at hrefbnd
      have hcon : (constraintOfGate (C.gateOut t) (C.gate t)).eval a = 0 := h t
      rw [hgo] at hcon
      cases hgt : C.gate t with
      | andGate j k =>
          rw [hgt, eval_constraintOfGate_and] at hcon
          have hjlt : (j : ℕ) < (i : ℕ) := by
            have : (j : ℕ) ≤ (C.gate t).maxRef := by rw [hgt]; exact le_max_left _ _
            omega
          have hklt : (k : ℕ) < (i : ℕ) := by
            have : (k : ℕ) ≤ (C.gate t).maxRef := by rw [hgt]; exact le_max_right _ _
            omega
          have hj := ih (j : ℕ) hjlt j rfl
          have hk := ih (k : ℕ) hklt k rfl
          rw [hvalgate, hgt, PCP.Gate.eval, PCP.HPS.boolToZMod_and, hj, hk]
          have hsolve : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
          exact hsolve _ _ hcon
      | notGate j =>
          rw [hgt, eval_constraintOfGate_not] at hcon
          have hjlt : (j : ℕ) < (i : ℕ) := by
            have : (j : ℕ) ≤ (C.gate t).maxRef := by rw [hgt]; exact le_refl _
            omega
          have hj := ih (j : ℕ) hjlt j rfl
          rw [hvalgate, hgt, PCP.Gate.eval, boolToZMod_two_not, hj]
          have hsolve : ∀ x y : ZMod 2, 1 + (x + y) = 0 → 1 + y = x := by decide
          exact hsolve _ _ hcon

/-- **Soundness of the arithmetization.** Any assignment satisfying the whole system decodes, on
the input block, to a Boolean input that satisfies the circuit. -/
theorem satByInput_of_gf2FullySat (C : PCP.Circuit n) {a : Fin C.numVars → ZMod 2}
    (h : GF2FullySat C a) : C.satByInput (gf2Input C a) := by
  have hval := gf2Value_eq_of_gateConstraints C (a := a) (fun t => h (some t)) C.output
  have hout : (gf2OutputConstraint C).eval a = 0 := h none
  rw [eval_gf2OutputConstraint] at hout
  have haout : a C.output = 1 := by
    have hsolve : ∀ x : ZMod 2, 1 + x = 0 → x = 1 := by decide
    exact hsolve _ hout
  rw [haout] at hval
  show C.value (gf2Input C a) C.output = true
  by_contra hne
  rw [Bool.not_eq_true] at hne
  rw [hne] at hval
  simp only [PCP.HPS.boolToZMod_false] at hval
  exact zero_ne_one hval

end

end
end PCP.BGHSV05
