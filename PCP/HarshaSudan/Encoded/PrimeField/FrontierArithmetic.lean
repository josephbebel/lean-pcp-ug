import PCP.HarshaSudan.Encoded.PrimeField.FrontierCodec
import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod

/-! Modular arithmetic and binary runtime proofs for the Frontier compression programs. -/

namespace PCP.HarshaSudan

/-- The three ring operations needed by interpolation. -/
inductive PrimeRingOp where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- Canonical natural residue arithmetic; subtraction reduces both inputs
before truncated subtraction. The modulus is always at least two. -/
def primeRingValue (op : PrimeRingOp) (q x y : ℕ) : ℕ :=
  let Q := max 2 q
  match op with
  | .add => (x+y)%Q
  | .sub => (x%Q+Q-y%Q)%Q
  | .mul => (x*y)%Q

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeRingValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (op : PrimeRingOp) {q x y : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => primeRingValue op (q a) (x a) (y a)) enc encNat := by
  have hQ := binary_max' (const 2) hq
  cases op
  · exact binary_mod' (binary_add' hx hy) hQ
  · exact binary_mod' (binary_sub' (binary_add' (binary_mod' hx hQ) hQ) (binary_mod' hy hQ)) hQ
  · exact binary_mod' (binary_mul' hx hy) hQ

/-- `x^n mod max 2 q`, computed by `n` multiplications by `x`, each followed by reduction. -/
def primePowerValue (q x n : ℕ) : ℕ :=
  ((fun r => (x*r)%(max 2 q))^[n]) (1%(max 2 q))

theorem primePowerValue_lt (q x n : ℕ) : primePowerValue q x n < max 2 q := by
  induction n with
  | zero => exact Nat.mod_lt _ (by omega)
  | succ n ih =>
    rw [primePowerValue, Function.iterate_succ_apply']
    exact Nat.mod_lt _ (by omega)

theorem primePowerValue_eq_pow_mod (q x n : ℕ) :
    primePowerValue q x n = x^n % (max 2 q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [primePowerValue, Function.iterate_succ_apply']
    change (x*primePowerValue q x n)%(max 2 q) = _
    rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']

/-- Inversion is total at zero, including characteristic two. -/
def primeInverseValue (q x : ℕ) : ℕ :=
  if x%(max 2 q) = 0 then 0 else primePowerValue q x (max 2 q-2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeInverseValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => primeInverseValue (q a) (x a)) enc encNat := by
  have hQ := binary_max' (const 2) hq
  have hpow := binary_powMod hx (binary_sub' hQ (const 2)) hQ
    (fun a => lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 (q a)))
  have h := ComputableInPolyTime.ite' (decide_eq' (binary_mod' hx hQ) (const 0)) (const 0) hpow
  simpa only [primeInverseValue, primePowerValue_eq_pow_mod, decide_eq_true_eq] using h

end PCP.HarshaSudan
