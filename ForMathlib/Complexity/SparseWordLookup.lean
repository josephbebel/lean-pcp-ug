import ForMathlib.Complexity.BooleanConjunction
import CslibFrontier.Computability.Circuit.Boolean.ShannonConstruction

/-!
# Sparse Boolean word lookup in Frontier

Compare the input with each stored key once. Each output disjoins the
matching rows that have a true bit in that column. Keys outside the
table give the all-false output.
-/

namespace ForMathlib

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Match a bit word against a fixed key. -/
def wordMatchCircuit {n : ℕ} (key : Fin n → Bool) : Circuit signature n 1 :=
  (allBitsCircuit n).comp (Circuit.pi fun i => (Formula.literal key i).toCircuit)

theorem eval_wordMatchCircuit {n : ℕ} (key input : Fin n → Bool) :
    (wordMatchCircuit key).eval interpretation input 0 = true ↔ input = key := by
  simp only [wordMatchCircuit, circuit_simps, eval_allBitsCircuit, Formula.eval_literal, beq_iff_eq,
    funext_iff]

theorem size_wordMatchCircuit_le {n : ℕ} (key : Fin n → Bool) :
    (wordMatchCircuit key).size ≤ 2 * n + 1 := by
  rw [wordMatchCircuit, Circuit.size_comp, Circuit.size_pi]
  have hsum : ∑ i, (Formula.literal key i).toCircuit.size ≤ ∑ _i : Fin n, 1 := by
    apply Finset.sum_le_sum
    intro i _
    cases hi : key i <;> simp [Formula.literal, hi, circuit_simps]
  simpa [two_mul, Nat.add_assoc] using Nat.add_le_add hsum (size_allBitsCircuit_le n)

/-- A bank of shared key-match gates followed by the selected output disjunctions. -/
def sparseWordLookupCircuit {n m outputs : ℕ} (keys : Fin m → Fin n → Bool)
    (rows : Fin m → Fin outputs → Bool) : Circuit signature n outputs :=
  (Circuit.pi fun j => (ShannonSynthesis.columnFormula fun i => rows i j).toCircuit).comp
    (Circuit.pi fun i => wordMatchCircuit (keys i))

theorem eval_sparseWordLookupCircuit {n m outputs : ℕ} (keys : Fin m → Fin n → Bool)
    (rows : Fin m → Fin outputs → Bool) (input : Fin n → Bool) (j : Fin outputs) :
    (sparseWordLookupCircuit keys rows).eval interpretation input j = true ↔
      ∃ i, input = keys i ∧ rows i j = true := by
  simp only [sparseWordLookupCircuit, circuit_simps, ShannonSynthesis.eval_columnFormula,
    decide_eq_true_eq, eval_wordMatchCircuit, and_comm]

theorem eval_sparseWordLookupCircuit_key {n m outputs : ℕ} (keys : Fin m → Fin n → Bool)
    (rows : Fin m → Fin outputs → Bool) (hkeys : Function.Injective keys) (i : Fin m) :
    (sparseWordLookupCircuit keys rows).eval interpretation (keys i) = rows i := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [eval_sparseWordLookupCircuit]
  exact ⟨fun ⟨k, h, hk⟩ => hkeys h ▸ hk, fun hj => ⟨i, rfl, hj⟩⟩

theorem eval_sparseWordLookupCircuit_missing {n m outputs : ℕ} (keys : Fin m → Fin n → Bool)
    (rows : Fin m → Fin outputs → Bool) (input : Fin n → Bool) (h : ∀ i, input ≠ keys i) :
    (sparseWordLookupCircuit keys rows).eval interpretation input = fun _ => false := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp [eval_sparseWordLookupCircuit, h]

theorem size_sparseWordLookupCircuit_le {n m outputs : ℕ} (keys : Fin m → Fin n → Bool)
    (rows : Fin m → Fin outputs → Bool) :
    (sparseWordLookupCircuit keys rows).size ≤ m * (2 * n + 1) + outputs * max 1 m := by
  rw [sparseWordLookupCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_pi]
  have hkeys : ∑ i, (wordMatchCircuit (keys i)).size ≤ ∑ _i : Fin m, (2 * n + 1) :=
    Finset.sum_le_sum fun i _ => size_wordMatchCircuit_le (keys i)
  have hrows : ∑ j, (ShannonSynthesis.columnFormula fun i => rows i j).toCircuit.size ≤
      ∑ _j : Fin outputs, max 1 m := by
    apply Finset.sum_le_sum
    intro j _
    rw [Formula.size_toCircuit]
    cases m with
    | zero => simp [ShannonSynthesis.columnFormula]
    | succ m =>
      exact (ShannonSynthesis.size_columnFormula_le (Nat.succ_pos m) _).trans (le_max_right _ _)
  simpa using Nat.add_le_add hkeys hrows

end ForMathlib
