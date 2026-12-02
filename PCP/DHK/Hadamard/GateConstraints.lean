import PCP.DHK.Hadamard.QuadraticVerifier

/-!
# Boolean gate systems as quadratic constraints

The reduction from Boolean circuits to quadratic constraint systems used by the initial verifier
of Dinur–Harsha–Kindler (DHK Lemma 6.8). A finite Boolean gate system over field-valued wire
variables is compiled into quadratic constraints:

* every wire is Boolean: `x - x² = 0`;
* constants: `x = 0` or `x = 1`;
* NOT gates: `z + x - 1 = 0`;
* AND gates: `z - x y = 0`;
* OR gates: `z - x - y + x y = 0`;
* XOR gates: `z - x - y + 2 x y = 0`.

The main theorems (`BooleanGateSystem.toQuadraticConstraintSystem_validVector_iff` and its circuit
version) say that the compiled system has exactly the same valid vectors as the direct Boolean
semantics. The file then builds the corresponding `InitialVerifierCertificate`s, used by the
Boolean-circuit random-combination verifier.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace ExternalIngredients

variable {Wire Gate F : Type*}

/-- A Boolean gate over the wire set `Wire`: a constant, NOT, AND, OR or XOR gate, with its input
and output wires. -/
inductive BooleanGate (Wire : Type*) where
  | const (out : Wire) (value : Bool)
  | not (input out : Wire)
  | and (left right out : Wire)
  | or (left right out : Wire)
  | xor (left right out : Wire)
  deriving DecidableEq

/-- A finite Boolean gate system: one gate descriptor for each gate index. -/
structure BooleanGateSystem (Gate Wire : Type*) where
  gate : Gate → BooleanGate Wire

/-- A Boolean circuit is a gate system together with an asserted output wire. -/
structure BooleanCircuit (Gate Wire : Type*) where
  gate : Gate → BooleanGate Wire
  output : Wire

/-- Constraints generated from a Boolean gate system: one per wire and one per gate. -/
inductive BooleanGateConstraint (Wire Gate : Type*) where
  | bool (w : Wire)
  | gate (g : Gate)
  deriving DecidableEq

/-- Constraints generated from a Boolean circuit: the gate-system constraints and one constraint
asserting the output wire. -/
inductive BooleanCircuitConstraint (Wire Gate : Type*) where
  | gateConstraint (c : BooleanGateConstraint Wire Gate)
  | output
  deriving DecidableEq

namespace BooleanGateConstraint

instance [Fintype Wire] [Fintype Gate] : Fintype (BooleanGateConstraint Wire Gate) :=
  Fintype.ofEquiv (Wire ⊕ Gate)
    { toFun := fun x =>
        match x with
        | .inl w => .bool w
        | .inr g => .gate g
      invFun := fun c =>
        match c with
        | .bool w => .inl w
        | .gate g => .inr g
      left_inv := by
        intro x
        cases x <;> rfl
      right_inv := by
        intro c
        cases c <;> rfl }

end BooleanGateConstraint

namespace BooleanCircuitConstraint

instance [Fintype Wire] [Fintype Gate] : Fintype (BooleanCircuitConstraint Wire Gate) :=
  Fintype.ofEquiv ((BooleanGateConstraint Wire Gate) ⊕ Unit)
    { toFun := fun x =>
        match x with
        | .inl c => .gateConstraint c
        | .inr _ => .output
      invFun := fun c =>
        match c with
        | .gateConstraint c => .inl c
        | .output => .inr ()
      left_inv := by
        intro x
        cases x <;> rfl
      right_inv := by
        intro c
        cases c <;> rfl }

end BooleanCircuitConstraint

namespace BooleanGateSystem
open Codes

variable [DecidableEq Wire]

/-- A field element is Boolean when it is either `0` or `1`. -/
def IsBoolValue [Zero F] [One F] (x : F) : Prop :=
  x = 0 ∨ x = 1

/-- The field-valued semantics of one Boolean gate, as the vanishing of its gate polynomial. -/
def GateSatisfied [Zero F] [One F] [Add F] [Sub F] [Mul F]
    (x : Wire → F) : BooleanGate Wire → Prop
  | .const out value => x out = if value then 1 else 0
  | .not input out => x out + x input - 1 = 0
  | .and left right out => x out - x left * x right = 0
  | .or left right out => x out - x left - x right + x left * x right = 0
  | .xor left right out =>
      x out - x left - x right + (1 + 1) * (x left * x right) = 0

/-- A wire assignment is valid for a gate system when every wire is `0` or `1` and every gate is
satisfied. -/
def ValidVector [Zero F] [One F] [Add F] [Sub F] [Mul F]
    (C : BooleanGateSystem Gate Wire) (x : Wire → F) : Prop :=
  (∀ w : Wire, IsBoolValue (F := F) (x w)) ∧
    ∀ g : Gate, GateSatisfied (F := F) x (C.gate g)

section Polynomials

variable [Fintype Wire] [Field F]

/-- Quadratic polynomial for the Booleanity constraint `x_w - x_w^2 = 0`. -/
def boolPolynomial (w : Wire) : QuadraticPolynomialData Wire F where
  constant := 0
  linear := fun i => if i = w then 1 else 0
  quadratic := fun ij => if ij = (w, w) then -1 else 0

/-- Quadratic polynomial for the constant constraint `x_out = value`. -/
def constPolynomial (out : Wire) (value : Bool) : QuadraticPolynomialData Wire F where
  constant := if value then -1 else 0
  linear := fun i => if i = out then 1 else 0
  quadratic := fun _ => 0

/-- Quadratic polynomial for the NOT constraint `x_out + x_input - 1 = 0`. -/
def notPolynomial (input out : Wire) : QuadraticPolynomialData Wire F where
  constant := -1
  linear := fun i => (if i = out then 1 else 0) + if i = input then 1 else 0
  quadratic := fun _ => 0

/-- Quadratic polynomial for the AND constraint `x_out - x_left*x_right = 0`. -/
def andPolynomial (left right out : Wire) : QuadraticPolynomialData Wire F where
  constant := 0
  linear := fun i => if i = out then 1 else 0
  quadratic := fun ij => if ij = (left, right) then -1 else 0

/-- Quadratic polynomial for the OR constraint `x_out - x_left - x_right + x_left*x_right = 0`. -/
def orPolynomial (left right out : Wire) : QuadraticPolynomialData Wire F where
  constant := 0
  linear := fun i => (if i = out then 1 else 0) -
    (if i = left then 1 else 0) - if i = right then 1 else 0
  quadratic := fun ij => if ij = (left, right) then 1 else 0

/-- Quadratic polynomial for the XOR constraint
`x_out - x_left - x_right + 2 * x_left * x_right = 0`. -/
def xorPolynomial (left right out : Wire) : QuadraticPolynomialData Wire F where
  constant := 0
  linear := fun i => (if i = out then 1 else 0) -
    (if i = left then 1 else 0) - if i = right then 1 else 0
  quadratic := fun ij => if ij = (left, right) then (1 : F) + 1 else 0

/-- The quadratic polynomial generated by one Boolean gate descriptor. -/
def gatePolynomial : BooleanGate Wire → QuadraticPolynomialData Wire F
  | .const out value => constPolynomial (F := F) out value
  | .not input out => notPolynomial (F := F) input out
  | .and left right out => andPolynomial (F := F) left right out
  | .or left right out => orPolynomial (F := F) left right out
  | .xor left right out => xorPolynomial (F := F) left right out

/-- Compile a Boolean gate system into a quadratic constraint system. -/
def toQuadraticConstraintSystem
    (C : BooleanGateSystem Gate Wire) :
    QuadraticConstraintSystem (BooleanGateConstraint Wire Gate) Wire F where
  constraint
    | .bool w => boolPolynomial (F := F) w
    | .gate g => gatePolynomial (F := F) (C.gate g)

theorem selectorLinearSum
    (w : Wire) (x : Wire → F) :
    (∑ i : Wire, (if i = w then (1 : F) else 0) * x i) = x w := by
  classical
  simp

theorem boolPolynomial_eval
    (w : Wire) (x : Wire → F) :
    (boolPolynomial (F := F) w).eval x = x w - x w * x w := by
  classical
  simp [boolPolynomial, QuadraticPolynomialData.eval,
    Hadamard.quadraticPolynomialEval]
  ring

theorem constPolynomial_eval
    (out : Wire) (value : Bool) (x : Wire → F) :
    (constPolynomial (F := F) out value).eval x =
      x out - if value then 1 else 0 := by
  classical
  cases value <;>
    simp [constPolynomial, QuadraticPolynomialData.eval,
      Hadamard.quadraticPolynomialEval]
  ring

theorem notPolynomial_eval
    (input out : Wire) (x : Wire → F) :
    (notPolynomial (F := F) input out).eval x =
      x out + x input - 1 := by
  classical
  calc
    (notPolynomial (F := F) input out).eval x
        = -1 + ∑ i : Wire,
            (((if i = out then (1 : F) else 0) +
                if i = input then (1 : F) else 0) * x i) := by
          simp [notPolynomial, QuadraticPolynomialData.eval,
            Hadamard.quadraticPolynomialEval]
    _ = -1 +
          ((∑ i : Wire, (if i = out then (1 : F) else 0) * x i) +
            ∑ i : Wire, (if i = input then (1 : F) else 0) * x i) := by
          congr 1
          calc
            (∑ i : Wire,
                (((if i = out then (1 : F) else 0) +
                    if i = input then (1 : F) else 0) * x i))
                = ∑ i : Wire,
                    ((if i = out then (1 : F) else 0) * x i +
                      (if i = input then (1 : F) else 0) * x i) := by
                  apply Finset.sum_congr rfl
                  intro i _hi
                  ring
            _ = (∑ i : Wire, (if i = out then (1 : F) else 0) * x i) +
                  ∑ i : Wire, (if i = input then (1 : F) else 0) * x i := by
                rw [Finset.sum_add_distrib]
    _ = x out + x input - 1 := by
          rw [selectorLinearSum, selectorLinearSum]
          ring

theorem andPolynomial_eval
    (left right out : Wire) (x : Wire → F) :
    (andPolynomial (F := F) left right out).eval x =
      x out - x left * x right := by
  classical
  simp [andPolynomial, QuadraticPolynomialData.eval,
    Hadamard.quadraticPolynomialEval]
  ring

theorem orPolynomial_eval
    (left right out : Wire) (x : Wire → F) :
    (orPolynomial (F := F) left right out).eval x =
      x out - x left - x right + x left * x right := by
  classical
  calc
    (orPolynomial (F := F) left right out).eval x
        = ∑ i : Wire,
            ((((if i = out then (1 : F) else 0) -
                if i = left then (1 : F) else 0) -
                if i = right then (1 : F) else 0) * x i) +
            x left * x right := by
          simp [orPolynomial, QuadraticPolynomialData.eval,
            Hadamard.quadraticPolynomialEval]
    _ = ((∑ i : Wire, (if i = out then (1 : F) else 0) * x i) -
          (∑ i : Wire, (if i = left then (1 : F) else 0) * x i) -
          (∑ i : Wire, (if i = right then (1 : F) else 0) * x i)) +
            x left * x right := by
          congr 1
          calc
            (∑ i : Wire,
                ((((if i = out then (1 : F) else 0) -
                    if i = left then (1 : F) else 0) -
                    if i = right then (1 : F) else 0) * x i))
                = ∑ i : Wire,
                    (((if i = out then (1 : F) else 0) * x i -
                      (if i = left then (1 : F) else 0) * x i) -
                      (if i = right then (1 : F) else 0) * x i) := by
                  apply Finset.sum_congr rfl
                  intro i _hi
                  ring
            _ = ((∑ i : Wire, (if i = out then (1 : F) else 0) * x i) -
                  (∑ i : Wire, (if i = left then (1 : F) else 0) * x i)) -
                  (∑ i : Wire, (if i = right then (1 : F) else 0) * x i) := by
                rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = x out - x left - x right + x left * x right := by
          rw [selectorLinearSum, selectorLinearSum, selectorLinearSum]

theorem xorPolynomial_eval
    (left right out : Wire) (x : Wire → F) :
    (xorPolynomial (F := F) left right out).eval x =
      x out - x left - x right + 2 * (x left * x right) := by
  classical
  calc
    (xorPolynomial (F := F) left right out).eval x
        = ∑ i : Wire,
            ((((if i = out then (1 : F) else 0) -
                if i = left then (1 : F) else 0) -
                if i = right then (1 : F) else 0) * x i) +
            2 * (x left * x right) := by
          simp [xorPolynomial, QuadraticPolynomialData.eval,
            Hadamard.quadraticPolynomialEval]
          norm_num
    _ = ((∑ i : Wire, (if i = out then (1 : F) else 0) * x i) -
          (∑ i : Wire, (if i = left then (1 : F) else 0) * x i) -
          (∑ i : Wire, (if i = right then (1 : F) else 0) * x i)) +
            2 * (x left * x right) := by
          congr 1
          calc
            (∑ i : Wire,
                ((((if i = out then (1 : F) else 0) -
                    if i = left then (1 : F) else 0) -
                    if i = right then (1 : F) else 0) * x i))
                = ∑ i : Wire,
                    (((if i = out then (1 : F) else 0) * x i -
                      (if i = left then (1 : F) else 0) * x i) -
                      (if i = right then (1 : F) else 0) * x i) := by
                  apply Finset.sum_congr rfl
                  intro i _hi
                  ring
            _ = ((∑ i : Wire, (if i = out then (1 : F) else 0) * x i) -
                  (∑ i : Wire, (if i = left then (1 : F) else 0) * x i)) -
                  (∑ i : Wire, (if i = right then (1 : F) else 0) * x i) := by
                rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = x out - x left - x right + 2 * (x left * x right) := by
          rw [selectorLinearSum, selectorLinearSum, selectorLinearSum]

theorem gatePolynomial_eval_eq_zero_iff
    (gate : BooleanGate Wire) (x : Wire → F) :
    (gatePolynomial (F := F) gate).eval x = 0 ↔
      GateSatisfied (F := F) x gate := by
  cases gate with
  | const out value =>
      rw [gatePolynomial, constPolynomial_eval]
      cases value with
      | false =>
          simp [GateSatisfied]
      | true =>
          simpa [GateSatisfied] using (sub_eq_zero : x out - (1 : F) = 0 ↔ x out = 1)
  | not input out =>
      rw [gatePolynomial, notPolynomial_eval]
      simp [GateSatisfied]
  | and left right out =>
      rw [gatePolynomial, andPolynomial_eval]
      simp [GateSatisfied]
  | or left right out =>
      rw [gatePolynomial, orPolynomial_eval]
      simp [GateSatisfied]
  | xor left right out =>
      rw [gatePolynomial, xorPolynomial_eval]
      simp [GateSatisfied, show ((1 : F) + 1) = 2 by norm_num]

theorem boolPolynomial_eval_eq_zero_iff
    (w : Wire) (x : Wire → F) :
    (boolPolynomial (F := F) w).eval x = 0 ↔ IsBoolValue (F := F) (x w) := by
  rw [boolPolynomial_eval, IsBoolValue]
  constructor
  · intro h
    have hfactor : x w * (1 - x w) = 0 := by
      calc
        x w * (1 - x w) = x w - x w * x w := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hfactor with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (sub_eq_zero.mp hone).symm
  · intro h
    rcases h with hzero | hone
    · simp [hzero]
    · simp [hone]

/--
The gate-system compiler is exact: satisfying all generated quadratic
constraints is equivalent to satisfying Booleanity for every wire and the
direct semantics of every gate.
-/
theorem toQuadraticConstraintSystem_validVector_iff
    [Fintype Gate]
    (C : BooleanGateSystem Gate Wire) (x : Wire → F) :
    (toQuadraticConstraintSystem (F := F) C).validVector x ↔
      C.ValidVector (F := F) x := by
  constructor
  · intro hvalid
    refine ⟨?_, ?_⟩
    · intro w
      exact (boolPolynomial_eval_eq_zero_iff (F := F) w x).1
        (hvalid (.bool w))
    · intro g
      exact (gatePolynomial_eval_eq_zero_iff (F := F) (C.gate g) x).1
        (hvalid (.gate g))
  · intro hvalid c
    cases c with
    | bool w =>
        exact (boolPolynomial_eval_eq_zero_iff (F := F) w x).2 (hvalid.1 w)
    | gate g =>
        exact (gatePolynomial_eval_eq_zero_iff (F := F) (C.gate g) x).2
          (hvalid.2 g)

variable {Instance : Type*}

/--
The initial verifier certificate for Boolean gate systems.

For each instance, the verifier samples coefficients for all generated Booleanity and gate
constraints and checks a random linear combination. Valid proofs are the assignments satisfying
the direct Boolean gate semantics; completeness and soundness come from
`toQuadraticConstraintSystem_validVector_iff` and
`QuadraticConstraintSystem.toInitialVerifierCertificate`.
-/
def toInitialVerifierCertificate
    [Fintype Gate] [DecidableEq Gate] [Fintype F] [DecidableEq F]
    (system : Instance → BooleanGateSystem Gate Wire) :
    InitialVerifierCertificate Wire F (BooleanGateConstraint Wire Gate → F)
      Instance (Wire → F) :=
  QuadraticConstraintSystem.toInitialVerifierCertificate
    (Constraint := BooleanGateConstraint Wire Gate) (Coord := Wire) (K := F)
    (Instance := Instance) (Proof := Wire → F)
    (fun inst => toQuadraticConstraintSystem (F := F) (system inst))
    (fun inst x => (system inst).ValidVector (F := F) x)
    (fun x => x)
    (by
      intro inst x
      exact (toQuadraticConstraintSystem_validVector_iff (F := F) (system inst) x).symm)

end Polynomials

end BooleanGateSystem

namespace BooleanCircuit

variable [DecidableEq Wire]

/-- Forget the output assertion and retain the underlying Boolean gate system. -/
def toGateSystem (C : BooleanCircuit Gate Wire) : BooleanGateSystem Gate Wire where
  gate := C.gate

/-- Direct semantics for an accepting Boolean circuit over field-valued wires. -/
def AcceptingVector [Zero F] [One F] [Add F] [Sub F] [Mul F]
    (C : BooleanCircuit Gate Wire) (x : Wire → F) : Prop :=
  C.toGateSystem.ValidVector (F := F) x ∧ x C.output = 1

section Polynomials

variable [Fintype Wire] [Field F]

/-- Compile a Boolean circuit into a quadratic constraint system: the gate-system constraints
and the constraint `x_output = 1`. -/
def toQuadraticConstraintSystem
    (C : BooleanCircuit Gate Wire) :
    QuadraticConstraintSystem (BooleanCircuitConstraint Wire Gate) Wire F where
  constraint
    | .gateConstraint c =>
        (C.toGateSystem.toQuadraticConstraintSystem (F := F)).constraint c
    | .output => BooleanGateSystem.constPolynomial (F := F) C.output true

/--
The accepting-circuit compiler is exact: satisfying all generated quadratic
constraints is equivalent to satisfying every gate constraint and setting the
designated output wire to `1`.
-/
theorem toQuadraticConstraintSystem_validVector_iff
    [Fintype Gate]
    (C : BooleanCircuit Gate Wire) (x : Wire → F) :
    (toQuadraticConstraintSystem (F := F) C).validVector x ↔
      C.AcceptingVector (F := F) x := by
  constructor
  · intro hvalid
    refine ⟨?_, ?_⟩
    · exact
        (BooleanGateSystem.toQuadraticConstraintSystem_validVector_iff
          (F := F) C.toGateSystem x).1
          (fun c => hvalid (.gateConstraint c))
    · have houtput :=
        hvalid (BooleanCircuitConstraint.output (Wire := Wire) (Gate := Gate))
      rw [toQuadraticConstraintSystem,
        BooleanGateSystem.constPolynomial_eval] at houtput
      exact sub_eq_zero.mp houtput
  · intro hvalid c
    cases c with
    | gateConstraint c =>
        exact
          (BooleanGateSystem.toQuadraticConstraintSystem_validVector_iff
            (F := F) C.toGateSystem x).2 hvalid.1 c
    | output =>
        rw [toQuadraticConstraintSystem,
          BooleanGateSystem.constPolynomial_eval]
        exact sub_eq_zero.mpr hvalid.2

variable {Instance : Type*}

/--
The initial verifier certificate for Boolean circuits: valid proofs are accepting field-valued
Boolean assignments, and the verifier checks random linear combinations of the generated
Booleanity, gate and output constraints. This is the circuit version of
`BooleanGateSystem.toInitialVerifierCertificate`.
-/
def toInitialVerifierCertificate
    [Fintype Gate] [DecidableEq Gate] [Fintype F] [DecidableEq F]
    (system : Instance → BooleanCircuit Gate Wire) :
    InitialVerifierCertificate Wire F (BooleanCircuitConstraint Wire Gate → F)
      Instance (Wire → F) :=
  QuadraticConstraintSystem.toInitialVerifierCertificate
    (Constraint := BooleanCircuitConstraint Wire Gate) (Coord := Wire) (K := F)
    (Instance := Instance) (Proof := Wire → F)
    (fun inst => toQuadraticConstraintSystem (F := F) (system inst))
    (fun inst x => (system inst).AcceptingVector (F := F) x)
    (fun x => x)
    (by
      intro inst x
      exact (toQuadraticConstraintSystem_validVector_iff (F := F) (system inst) x).symm)

end Polynomials

end BooleanCircuit

end ExternalIngredients

end

end PCP.DHK
