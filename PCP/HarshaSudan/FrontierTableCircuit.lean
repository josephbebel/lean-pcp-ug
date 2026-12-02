import ForMathlib.Complexity.BooleanTableCircuit
import ForMathlib.Complexity.SelectedCircuitBlocks
import PCP.HarshaSudan.AnswerEncoding

namespace PCP.HarshaSudan

open Cslib.Circuits Cslib.Circuits.Boolean

/-- The shared Boolean table compiler used by the verifier's local operations. -/
def frontierTableCircuit {n m : ℕ} (table : (Fin n → Bool) → Fin m → Bool) :
    Circuit signature n m :=
  ForMathlib.booleanTableCircuit table

@[simp] theorem eval_frontierTableCircuit {n m : ℕ}
    (table : (Fin n → Bool) → Fin m → Bool) (x : Fin n → Bool) :
    (frontierTableCircuit table).eval interpretation x = table x :=
  ForMathlib.eval_booleanTableCircuit table x

theorem size_frontierTableCircuit_le {n m : ℕ}
    (table : (Fin n → Bool) → Fin m → Bool) :
    (frontierTableCircuit table).size ≤ (m + 4) * 2 ^ n :=
  ForMathlib.size_booleanTableCircuit_le table

/-- Run a fixed Boolean circuit on each selected input block. -/
def frontierSelectedBlocks {n k l m : ℕ}
    (c : Circuit signature l m) (wires : Fin k → Fin l → Fin n) :
    Circuit signature n (k * m) :=
  ForMathlib.selectedBlockCircuits (fun _ => c) wires

theorem eval_frontierSelectedBlocks {n k l m : ℕ}
    (c : Circuit signature l m) (wires : Fin k → Fin l → Fin n) (x : Answer n) :
    (frontierSelectedBlocks c wires).eval interpretation x =
      answerFlatten k m (fun j => c.eval interpretation (fun i => x (wires j i))) := by
  funext i
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [frontierSelectedBlocks, ForMathlib.eval_selectedBlockCircuits_apply, answerFlatten_apply]
  rfl

theorem size_frontierSelectedBlocks {n k l m : ℕ}
    (c : Circuit signature l m) (wires : Fin k → Fin l → Fin n) :
    (frontierSelectedBlocks c wires).size = k * c.size := by
  simp [frontierSelectedBlocks]

end PCP.HarshaSudan
