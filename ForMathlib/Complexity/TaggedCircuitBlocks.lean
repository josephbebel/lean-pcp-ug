import ForMathlib.Complexity.BooleanConjunction
import ForMathlib.Complexity.SelectedCircuitBlocks

/-!
# Tagged block decisions in Frontier

The decoder emits a validity bit and a payload for each selected block.
The circuit conjoins the input tags, the decoder validity bits, and a
predicate on the decoded tuple. Each decoder contributes its gates once.
-/

namespace ForMathlib

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Read the selected tags and decoded outputs in a shared first stage.
Then evaluate the predicate and conjoin its result with all the guards. -/
def taggedBlockCircuit {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : Circuit signature width (decodedWidth + 1))
    (accept : Circuit signature (q * decodedWidth) 1) :
    Circuit signature (n * (width + 1)) 1 :=
  let tags := Circuit.wiring signature (fun i => finProdFinEquiv (position i, 0))
  let payloads := selectedBlockCircuits (fun _ => decoder)
    (fun i j => finProdFinEquiv (position i, j.succ))
  let guards : Circuit signature (q + q * (decodedWidth + 1)) (q + q) :=
    Circuit.wiring signature (Fin.addCases (Fin.castAdd _)
      (fun i => Fin.natAdd q (finProdFinEquiv (i, 0))))
  let predicate := accept.comp (Circuit.wiring signature fun p =>
    Fin.natAdd q (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2.succ)))
  (allBitsCircuit (q + q + 1)).comp ((guards.append predicate).comp (tags.append payloads))

theorem eval_taggedBlockCircuit {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : Circuit signature width (decodedWidth + 1))
    (accept : Circuit signature (q * decodedWidth) 1) (word : Fin (n * (width + 1)) → Bool) :
    let decoded (i : Fin q) :=
      decoder.eval interpretation (fun k => word (finProdFinEquiv (position i, k.succ)))
    (taggedBlockCircuit position decoder accept).eval interpretation word 0 = true ↔
      (∀ i, word (finProdFinEquiv (position i, (0 : Fin (width + 1)))) = true) ∧
      (∀ i, decoded i 0 = true) ∧
      accept.eval interpretation
        (fun p => decoded (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2.succ) 0 = true := by
  simp only [taggedBlockCircuit, circuit_simps, eval_allBitsCircuit]
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, Fin.forall_fin_add, Fin.addCases_left,
    Fin.addCases_right, Fin.forall_fin_one, eval_selectedBlockCircuits_apply, Function.comp_def,
    and_assoc]

theorem size_taggedBlockCircuit {width decodedWidth q n : ℕ} (position : Fin q → Fin n)
    (decoder : Circuit signature width (decodedWidth + 1))
    (accept : Circuit signature (q * decodedWidth) 1) :
    (taggedBlockCircuit position decoder accept).size = q * decoder.size + accept.size + 2 * q := by
  simp [taggedBlockCircuit, circuit_simps, size_allBitsCircuit, two_mul]

end ForMathlib
