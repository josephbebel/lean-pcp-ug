import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Simps

/-! # Conjunction of a finite block of bits -/

namespace ForMathlib

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Conjoin all input bits, accepting the empty input. -/
def allBitsCircuit (k : ℕ) : Circuit signature k 1 :=
  (Formula.andList ((List.finRange k).map Formula.input)).toCircuit

theorem eval_allBitsCircuit {k : ℕ} (bits : Fin k → Bool) :
    (allBitsCircuit k).eval interpretation bits 0 = true ↔ ∀ j, bits j = true := by
  simp [allBitsCircuit, circuit_simps, List.all_eq_true]

/-- The empty conjunction uses a true constant. Every nonempty conjunction uses one AND
for each input after the first. -/
theorem size_allBitsCircuit (k : ℕ) :
    (allBitsCircuit k).size = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => simp [allBitsCircuit, circuit_simps]
  | succ k =>
    let inputs := (List.finRange (k + 1)).map (Formula.input (σ := signature))
    have hne : inputs ≠ [] := by simp [inputs]
    have h := Formula.size_andList_add_one hne
    simp only [inputs, List.map_map, Function.comp_def, Formula.size_input, List.map_const',
      List.sum_replicate, smul_eq_mul, mul_zero, List.length_map, Nat.zero_add,
      List.length_finRange] at h
    simp only [allBitsCircuit, circuit_simps, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    omega

theorem size_allBitsCircuit_le (k : ℕ) : (allBitsCircuit k).size ≤ k + 1 := by
  rw [size_allBitsCircuit]
  split <;> omega

end ForMathlib
