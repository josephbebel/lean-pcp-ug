import CslibFrontier.Computability.Circuit.Replication

/-!
# Circuits on selected input blocks

Run a family of circuits on selected, possibly overlapping blocks of a
common input. The wiring costs no gates and preserves each member's
internal sharing.
-/

namespace ForMathlib

open Cslib Cslib.Circuits
open scoped BigOperators

variable {σ : Signature} {U : Type*} {n k l m : ℕ}

/-- Run each circuit on its selected wires and concatenate the results in block order. -/
def selectedBlockCircuits (circuits : Fin k → Circuit σ l m)
    (wires : Fin k → Fin l → Fin n) : Circuit σ n (k * m) :=
  (Circuit.parallelFamily circuits).comp
    (Circuit.wiring σ fun i =>
      let ji := finProdFinEquiv.symm i
      wires ji.1 ji.2)

/-- The output at block `j` and coordinate `b` is computed from the wires of block `j`. -/
theorem eval_selectedBlockCircuits_apply (circuits : Fin k → Circuit σ l m)
    (wires : Fin k → Fin l → Fin n) (I : Interpretation σ U) (x : Fin n → U)
    (j : Fin k) (b : Fin m) :
    (selectedBlockCircuits circuits wires).eval I x (finProdFinEquiv (j, b)) =
      (circuits j).eval I (x ∘ wires j) b := by
  simp only [selectedBlockCircuits, circuit_simps, Circuit.eval_parallelFamily_apply]
  congr 2
  funext i
  simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply]

/-- The same evaluation law stated for a full output block. -/
theorem block_eval_selectedBlockCircuits (circuits : Fin k → Circuit σ l m)
    (wires : Fin k → Fin l → Fin n) (I : Interpretation σ U) (x : Fin n → U) (j : Fin k) :
    BitString.block ((selectedBlockCircuits circuits wires).eval I x) j =
      (circuits j).eval I (x ∘ wires j) := by
  funext b
  rw [BitString.block_apply, eval_selectedBlockCircuits_apply]

/-- The total cost is the sum of the costs of the members for any gate weights. -/
theorem cost_program_selectedBlockCircuits (circuits : Fin k → Circuit σ l m)
    (wires : Fin k → Fin l → Fin n) (cost : σ.Op → ℕ) :
    (selectedBlockCircuits circuits wires).program.cost cost =
      ∑ j, (circuits j).program.cost cost := by
  simp only [selectedBlockCircuits, circuit_simps, Circuit.cost_program_parallelFamily, Nat.zero_add]

/-- Selected wires contribute no gates. -/
@[simp] theorem size_selectedBlockCircuits (circuits : Fin k → Circuit σ l m)
    (wires : Fin k → Fin l → Fin n) :
    (selectedBlockCircuits circuits wires).size = ∑ j, (circuits j).size := by
  simp only [selectedBlockCircuits, circuit_simps, Circuit.size_parallelFamily, Nat.zero_add]

end ForMathlib
