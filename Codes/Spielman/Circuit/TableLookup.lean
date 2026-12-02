import Codes.Spielman.Circuit.BooleanGates
import Codes.Spielman.TannerCircuit

/-!
# Shared circuits for finite word lookup

Compare the input with each stored key once. Each output bit is the XOR
of the matching rows' bits. Distinct keys guarantee that at most one row
contributes, and inputs absent from the table give the all-false word.
-/

namespace Codes.Spielman

open SharedBinaryEncoderCircuit
open PCP.DinurReingold
open scoped BigOperators

noncomputable section

/-- Test equality of the input with a fixed bit word. -/
def wordMatchSharedCircuit {n : ℕ} (key : Fin n → Bool) : SharedBinaryEncoderCircuit n 1 :=
  andDecisionFamilySharedCircuit fun i =>
    let wire := wireCircuit (fun _ : Fin 1 => i)
    if key i then wire else compose wire notGateSharedCircuit

theorem wordMatchSharedCircuit_eval_iff {n : ℕ} (key x : Fin n → Bool) :
    (wordMatchSharedCircuit key).evalOutputs x 0 = true ↔ x = key := by
  rw [wordMatchSharedCircuit, andDecisionFamilySharedCircuit_eval_eq_true_iff]
  rw [funext_iff]
  apply forall_congr'
  intro i
  cases key i
  · simp only [Bool.false_eq_true, ↓reduceIte, compose_evalOutputs,
      notGateSharedCircuit_eval, wireCircuit_evalOutputs]
    cases x i <;> decide
  · simp only [↓reduceIte, wireCircuit_evalOutputs]

theorem wordMatchSharedCircuit_size_le {n : ℕ} (key : Fin n → Bool) :
    (wordMatchSharedCircuit key).size ≤ 2 * n + 1 := by
  unfold wordMatchSharedCircuit
  calc
    _ ≤ n * 1 + n + 1 := andDecisionFamilySharedCircuit_size_le _ (B := 1) (fun i => by
      cases key i <;> simp [compose_size, wireCircuit_size])
    _ = _ := by omega

/-- A finite table with reusable match bits, one for each key. Give a
row an extra true output to distinguish a match from the default word. -/
def lookupSharedCircuit {n m outputs : ℕ}
    (keys : Fin m → Fin n → Bool) (rows : Fin m → Fin outputs → Bool) :
    SharedBinaryEncoderCircuit n outputs :=
  compose
    (compose (parallelFixedOutput (fun i => wordMatchSharedCircuit (keys i)))
      (wireCircuit (fun i : Fin m => parallelFixedOutputIndex i (0 : Fin 1))))
    (parallelXorLinearSharedCircuit (fun j i => rows i j))

theorem lookupSharedCircuit_size_le {n m outputs : ℕ}
    (keys : Fin m → Fin n → Bool) (rows : Fin m → Fin outputs → Bool) :
    (lookupSharedCircuit keys rows).size ≤ m * (2 * n + 1 + outputs) := by
  rw [lookupSharedCircuit, compose_size, compose_size, wireCircuit_size, Nat.add_zero]
  have hkeys := parallelFixedOutput_size_le (fun i => wordMatchSharedCircuit (keys i)) _
    (fun i => wordMatchSharedCircuit_size_le (keys i))
  have hrows := parallelXorLinearSharedCircuit_size_le (fun j i => rows i j)
  exact (Nat.add_le_add hkeys hrows).trans_eq (by ring)

theorem lookupSharedCircuit_eval {n m outputs : ℕ}
    (keys : Fin m → Fin n → Bool) (rows : Fin m → Fin outputs → Bool) (x : Fin n → Bool) :
    (lookupSharedCircuit keys rows).evalOutputs x =
      fun j => xorLinearValue (fun i => rows i j) (fun i => decide (x = keys i)) := by
  rw [lookupSharedCircuit, compose_evalOutputs, compose_evalOutputs, wireCircuit_evalOutputs,
    parallelXorLinearSharedCircuit_eval]
  have hmatch :
      (fun i : Fin m => (parallelFixedOutput (fun j => wordMatchSharedCircuit (keys j))).evalOutputs
        x (parallelFixedOutputIndex i (0 : Fin 1))) =
        fun i => decide (x = keys i) := by
    funext i
    rw [parallelFixedOutput_evalOutputs_apply]
    exact Bool.eq_iff_iff.2 (by rw [wordMatchSharedCircuit_eval_iff, decide_eq_true_eq])
  rw [hmatch]

theorem lookupSharedCircuit_eval_key {n m outputs : ℕ}
    (keys : Fin m → Fin n → Bool) (rows : Fin m → Fin outputs → Bool)
    (hkeys : Function.Injective keys) (i : Fin m) :
    (lookupSharedCircuit keys rows).evalOutputs (keys i) = rows i := by
  classical
  funext j
  apply bitOfBool_injective
  rw [lookupSharedCircuit_eval, bitOfBool_xorLinearValue, Finset.sum_eq_single i]
  · simp [bitOfBool]
  · intro l _ hli
    have hne : keys i ≠ keys l := fun hx => hli (hkeys hx).symm
    simp [hne, bitOfBool]
  · simp

theorem lookupSharedCircuit_eval_missing {n m outputs : ℕ}
    (keys : Fin m → Fin n → Bool) (rows : Fin m → Fin outputs → Bool)
    (x : Fin n → Bool) (hx : ∀ i, x ≠ keys i) :
    (lookupSharedCircuit keys rows).evalOutputs x = fun _ => false := by
  funext j
  apply bitOfBool_injective
  rw [lookupSharedCircuit_eval, bitOfBool_xorLinearValue]
  simp [hx, bitOfBool]

end

end Codes.Spielman
