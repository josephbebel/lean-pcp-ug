import PCP.HarshaSudan.MIPClass
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit indices for Boolean function tables

These equivalences assign each Boolean function a binary index, then flatten products of
function coordinates with `finProdFinEquiv`. They provide computable indices for the random
tables in the composed verifier.
-/

namespace PCP.HarshaSudan
section

/-- Explicit binary indexing of truth tables on `Fin n`. -/
def boolFunIndex : (n : ℕ) → (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 =>
      (Equiv.ofUnique (Fin 0 → Bool) (Fin 1)).trans
        (Equiv.cast (congrArg Fin (by norm_num : 1 = 2 ^ 0)))
  | n + 1 =>
      (Fin.succFunEquiv Bool n).trans
        ((Equiv.prodCongr (boolFunIndex n) finTwoEquiv.symm).trans
          (finProdFinEquiv.trans
            (Equiv.cast (congrArg Fin (by rw [Nat.pow_succ])))))

/-- The truth-table index is the most-significant-first value of its bits. -/
theorem boolFunIndex_val_eq_binaryValue (n : ℕ) (bits : Fin n → Bool) :
    (boolFunIndex n bits).val = Cslib.BitString.binaryValue (List.ofFn bits) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, Cslib.BitString.binaryValue_snoc, ← ih]
    change (finTwoEquiv.symm (bits (Fin.last n))).val +
      2 * (boolFunIndex n (fun i => bits i.castSucc)).val = _
    rw [Nat.add_comm]
    cases bits (Fin.last n) <;> rfl

/-- Index `Fin (p * 2 ^ a)` by pairs of a prover index in `Fin p` and an answer function
`Fin a → Bool`. -/
def fsIndex (p a : ℕ) : Fin (p * 2 ^ a) ≃ (Fin p × (Fin a → Bool)) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) (boolFunIndex a).symm)

/-- Index `Fin (2 ^ (p * a))` by curried Boolean functions `Fin p → Fin a → Bool` on the joint
prover/answer-bit index. -/
def bsFunctionIndex (p a : ℕ) : Fin (2 ^ (p * a)) ≃ (Fin p → Fin a → Bool) :=
  (boolFunIndex (p * a)).symm.trans
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin p) (Fin a) Bool))

/-- Index `Fin (5 * 2 ^ (p * a))` by pairs of a table label in `Fin 5` and a full answer
function `Fin p → Fin a → Bool`. -/
def bsIndex (p a : ℕ) : Fin (5 * 2 ^ (p * a)) ≃ (Fin 5 × (Fin p → Fin a → Bool)) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) (bsFunctionIndex p a))

end
end PCP.HarshaSudan
