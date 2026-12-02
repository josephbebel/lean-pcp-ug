import CslibFrontier.Computability.Circuit.Boolean.ShannonConstruction

/-!
# Boolean table circuits with shared minterms

Compile a Boolean function with several output bits by building the input
minterms once and sharing those wires across the output disjunctions.
-/

namespace ForMathlib

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Compile a finite Boolean table by sharing its input minterms across all output wires. -/
def booleanTableCircuit {n m : ℕ} (table : (Fin n → Bool) → Fin m → Bool) :
    Circuit signature n m :=
  (Circuit.pi fun j => (ShannonSynthesis.columnFormula
    (fun i => table ((Cslib.BitString.equivFin n).symm i) j)).toCircuit).comp
      (mintermCircuit n)

@[simp] theorem eval_booleanTableCircuit {n m : ℕ}
    (table : (Fin n → Bool) → Fin m → Bool) (x : Fin n → Bool) :
    (booleanTableCircuit table).eval interpretation x = table x := by
  funext j
  simp only [booleanTableCircuit, circuit_simps, ShannonSynthesis.eval_columnFormula,
    eval_mintermCircuit, decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := of_decide_eq_true h
    simpa using hi
  · intro h
    exact decide_eq_true ⟨Cslib.BitString.equivFin n x, by simpa using h, rfl⟩

theorem size_booleanTableCircuit_le {n m : ℕ}
    (table : (Fin n → Bool) → Fin m → Bool) :
    (booleanTableCircuit table).size ≤ (m + 4) * 2 ^ n := by
  have hcolumns (j : Fin m) := ShannonSynthesis.size_columnFormula_le
    (show 0 < 2 ^ n by positivity)
    (fun i => table ((Cslib.BitString.equivFin n).symm i) j)
  have hminterms := size_mintermCircuit_add_three_le n
  circuit_bound [booleanTableCircuit, Nat.add_mul]

end ForMathlib
