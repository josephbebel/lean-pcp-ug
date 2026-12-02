import PCP.DHK.Hadamard.GateConstraints
import PCP.Repetition.Sequential

/-!
# Boolean-circuit PCP verifier via random quadratic combinations

The random-linear-combination verifier for compiled Boolean circuits, with the circuit semantics
`BooleanCircuit.AcceptingVector` as its proof predicate. It checks that a random linear combination
of the quadratic constraints generated from the circuit (the same quadratic verifier as in the
Hadamard construction of Dinur–Harsha–Kindler) vanishes on the proof. The file proves perfect
completeness, soundness `2 / |F|`, and completeness and soundness of its sequential repetition
along a hitter sampler.
-/

namespace PCP.DHK

noncomputable section

namespace ExternalIngredients
namespace BooleanCircuit

variable {F Wire Gate Instance : Type*}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Wire] [DecidableEq Wire] [Fintype Gate] [DecidableEq Gate]

/--
The ordinary PCP verifier for a finite Boolean circuit: a proof is a field
assignment to wires, a random seed is one coefficient for each generated
Booleanity/gate/output constraint, and acceptance means that the sampled
linear combination of generated quadratic constraints vanishes.
-/
def pcpVerifier
    (system : Instance → BooleanCircuit Gate Wire) :
    PCP.PCPVerifier Instance (Wire → F) (BooleanCircuitConstraint Wire Gate → F) where
  accepts := fun inst x coeff =>
    (((system inst).toQuadraticConstraintSystem (F := F)).linearCombination coeff).eval x = 0
  validProof := fun inst x =>
    (system inst).AcceptingVector (F := F) x

omit [DecidableEq F] in
/--
Perfect completeness of the Boolean-circuit random-combination verifier.
-/
theorem pcpVerifier_completenessOne
    (system : Instance → BooleanCircuit Gate Wire) :
    (pcpVerifier (F := F) system).CompletenessOne := by
  intro inst hvalid
  rcases hvalid with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  intro coeff
  exact
    ((system inst).toQuadraticConstraintSystem (F := F)).linearCombination_eval_eq_zero_of_validVector
      ((toQuadraticConstraintSystem_validVector_iff (F := F) (system inst) x).2 hx)
      coeff

/--
Soundness of the Boolean-circuit random-combination verifier: if the circuit of an instance has no
accepting field-valued Boolean assignment, then every proof assignment is accepted with
probability at most `2 / |F|`.
-/
theorem pcpVerifier_soundness
    (system : Instance → BooleanCircuit Gate Wire) :
    (pcpVerifier (F := F) system).Soundness
      (2 / (Fintype.card F : ℝ)) := by
  intro inst hno x
  exact
    QuadraticConstraintSystem.linearCombination_zero_eventProb_le_two_div_card_of_not_validVector
      ((system inst).toQuadraticConstraintSystem (F := F))
      (by
        intro hvalid
        exact hno
          ⟨x, (toQuadraticConstraintSystem_validVector_iff
            (F := F) (system inst) x).1 hvalid⟩)

/--
Sequential repetition of the Boolean-circuit verifier along a hitter sampler `H` for base error
`2 / |F|` has perfect completeness and soundness `εRepeat`.
-/
theorem pcpVerifier_sequentialRepeat_complete_sound
    {Sample : Type*} [Fintype Sample]
    {t : ℕ} {εRepeat : ℝ}
    (system : Instance → BooleanCircuit Gate Wire)
    (H : PCP.HitterSampler
      (BooleanCircuitConstraint Wire Gate → F) Sample t
      (2 / (Fintype.card F : ℝ)) εRepeat) :
    (PCP.HitterSampler.sequentialRepeat (pcpVerifier (F := F) system) H).CompletenessOne ∧
      (PCP.HitterSampler.sequentialRepeat (pcpVerifier (F := F) system) H).Soundness
        εRepeat :=
  PCP.HitterSampler.sequentialRepetition_complete_sound
    (pcpVerifier (F := F) system) H
    (pcpVerifier_completenessOne (F := F) system)
    (pcpVerifier_soundness (F := F) system)

end BooleanCircuit
end ExternalIngredients

end

end PCP.DHK
