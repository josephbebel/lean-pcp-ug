import PCP.HarshaSudan.Encoded.PrimeField.FrontierArithmetic
import UniqueGames.DKKMS.WirePairReader
import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Prime-field arithmetic on unary residues

Programs for addition, subtraction, multiplication, powering and inversion in `ZMod q`, on
residues written in unary, with correctness lemmas (`primeRingProgram_zmod`,
`primePowerProgram_zmod`, `primeInverseProgram_zmod`) for prime `q`. The programs reduce modulo
`max 2 q`, so they are total on every input; for prime `q` this is `q`. Powering reduces after each
multiplication, so the intermediate unary words stay below the modulus, and the inverse of `0` is
`0`.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS

/-- The ring operation `op` in `ZMod q`. -/
def PrimeRingOp.eval {q : ℕ} (op : PrimeRingOp) (x y : ZMod q) : ZMod q :=
  match op with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y

/-- The ring operation `op` on unary residues: on `wirePair (unary q) (wirePair (unary x) (unary y))` it
returns `primeRingValue op q x y` in unary. -/
def primeRingProgram (op : PrimeRingOp) (z : List Bool) : List Bool :=
  List.replicate (primeRingValue op (wirePairPrefix z).length
    (wirePairPrefix (wirePairSuffix z)).length (wirePairSuffix (wirePairSuffix z)).length) true

theorem primeRingValue_lt (op : PrimeRingOp) (q x y : ℕ) :
    primeRingValue op q x y < max 2 q := by
  cases op <;> exact Nat.mod_lt _ (by omega)

theorem primeRingValue_zmod {q : ℕ} [Fact q.Prime] (op : PrimeRingOp) (x y : ZMod q) :
    primeRingValue op q x.val y.val = (op.eval x y).val := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  cases op with
  | add => simp only [primeRingValue, max_eq_right hq, PrimeRingOp.eval, ZMod.val_add]
  | mul => simp only [primeRingValue, max_eq_right hq, PrimeRingOp.eval, ZMod.val_mul]
  | sub =>
    simp only [primeRingValue, max_eq_right hq, Nat.mod_eq_of_lt (ZMod.val_lt x),
      Nat.mod_eq_of_lt (ZMod.val_lt y), PrimeRingOp.eval]
    have hcast : ((x.val+q-y.val : ℕ) : ZMod q) = x-y := by
      rw [Nat.cast_sub (by have hy := ZMod.val_lt y; omega), Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
    have h := congrArg ZMod.val hcast
    simpa only [ZMod.val_natCast] using h

theorem primeRingProgram_zmod {q : ℕ} [Fact q.Prime] (op : PrimeRingOp)
    (qword : List Bool) (hq : qword.length = q) (x y : ZMod q) :
    primeRingProgram op (wirePair qword
        (wirePair (List.replicate x.val false) (List.replicate y.val false))) =
      List.replicate (op.eval x y).val true := by
  simp only [primeRingProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hq,
    primeRingValue_zmod]

/-- Modular powering in unary: on `wirePair (unary q) (wirePair (unary x) (unary n))` it returns
`x^n mod max 2 q` in unary. -/
def primePowerProgram (z : List Bool) : List Bool :=
  List.replicate (primePowerValue (wirePairPrefix z).length
    (wirePairPrefix (wirePairSuffix z)).length (wirePairSuffix (wirePairSuffix z)).length) true

theorem primePowerValue_zmod {q : ℕ} [Fact q.Prime] (x : ZMod q) (n : ℕ) :
    primePowerValue q x.val n = (x^n).val := by
  rw [primePowerValue_eq_pow_mod, max_eq_right (Fact.out : q.Prime).two_le]
  have h := congrArg ZMod.val (show ((x.val^n : ℕ) : ZMod q) = x^n by simp)
  simpa only [ZMod.val_natCast] using h

theorem primePowerProgram_zmod {q : ℕ} [Fact q.Prime]
    (qword : List Bool) (hq : qword.length = q) (x : ZMod q) (n : List Bool) :
    primePowerProgram (wirePair qword (wirePair (List.replicate x.val false) n)) =
      List.replicate (x^n.length).val true := by
  simp only [primePowerProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hq,
    primePowerValue_zmod]


/-- Modular inversion in unary: on `wirePair (unary q) (unary x)` it returns `primeInverseValue q x`,
which is the inverse of `x` in `ZMod q` for prime `q`. -/
def primeInverseProgram (z : List Bool) : List Bool :=
  List.replicate (primeInverseValue (wirePairPrefix z).length (wirePairSuffix z).length) true

theorem primeInverseValue_zmod {q : ℕ} [Fact q.Prime] (x : ZMod q) :
    primeInverseValue q x.val = (x⁻¹).val := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  simp only [primeInverseValue, max_eq_right hq, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  by_cases hx : x = 0
  · subst x
    simp
  · have hxval : x.val ≠ 0 := by
      intro h
      apply hx
      have hc := ZMod.natCast_zmod_val x
      rw [h] at hc
      simpa only [Nat.cast_zero] using hc.symm
    rw [ite_eq_right hxval, primePowerValue_zmod]
    have hpow : x^(q-2) = x⁻¹ := by
      apply (mul_right_cancel₀ hx)
      rw [inv_mul_cancel₀ hx, ← pow_succ]
      have he : q-2+1 = q-1 := by omega
      rw [he]
      exact ZMod.pow_card_sub_one_eq_one hx
    rw [hpow]

theorem primeInverseProgram_zmod {q : ℕ} [Fact q.Prime]
    (qword : List Bool) (hq : qword.length = q) (x : ZMod q) :
    primeInverseProgram (wirePair qword (List.replicate x.val false)) =
      List.replicate (x⁻¹).val true := by
  simp only [primeInverseProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, hq,
    primeInverseValue_zmod]

end PCP.HarshaSudan
