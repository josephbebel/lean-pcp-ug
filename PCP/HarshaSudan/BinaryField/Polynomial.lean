import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Executable arithmetic in `GF(2)[X]` on bit lists

Polynomials over `ZMod 2` are represented as lists of bits, listing coefficients from the constant
term upwards. This file defines addition, multiplication, reduction modulo a monic polynomial
`X^ℓ + lower`, and zero and equality tests on such lists, and proves each correct with respect to
`decode`. The operations act only on Boolean lists, so they can be run by the executable search for
the field modulus used in Harsha–Sudan's Lemma 4 reduction.
-/

namespace PCP.HarshaSudan

theorem zmodTwo_eq_bit (x : ZMod 2) :
    (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by
  fin_cases x
  · rfl
  · rfl

section
namespace BinaryPolynomial

open Polynomial

/-- A bit as an element of `ZMod 2`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The polynomial over `ZMod 2` represented by a bit list, constant coefficient first:
`decode [b₀, b₁, …] = b₀ + b₁ X + ⋯`. -/
noncomputable def decode : List Bool → Polynomial (ZMod 2)
  | [] => 0
  | b :: bs => C (bit b) + X * decode bs

theorem decode_coeff (xs : List Bool) (n : ℕ) :
    (decode xs).coeff n = bit (xs.getD n false) := by
  induction xs generalizing n with
  | nil => simp [decode, bit]
  | cons b bs ih =>
    cases n with
    | zero => simp [decode]
    | succ n => simp [decode, Polynomial.coeff_X_mul, ih]

/-- Discarding known-zero high coefficients preserves the represented polynomial. -/
theorem decode_take_eq_of_degree_lt (w : List Bool) (n : ℕ)
    (h : (decode w).degree < (n : WithBot ℕ)) : decode (w.take n) = decode w := by
  ext i
  rw [decode_coeff, decode_coeff]
  by_cases hi : i < n
  · simp [List.getD, hi]
  · have hi' : n ≤ i := by omega
    have hz := (Polynomial.degree_lt_iff_coeff_zero _ _).mp h i hi'
    rw [decode_coeff] at hz
    simp [List.getD, hi, bit]
    exact hz.symm

theorem degree_decode_lt (xs : List Bool) :
    (decode xs).degree < (xs.length : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [decode_coeff]
  simp [List.getD, List.getElem?_eq_none hn, bit]

theorem decode_append (xs ys : List Bool) :
    decode (xs ++ ys) = decode xs + X ^ xs.length * decode ys := by
  induction xs with
  | nil => simp [decode]
  | cons x xs ih =>
    simp only [List.cons_append, decode, List.length_cons, ih, pow_succ]
    ring

/-- Addition of represented polynomials: coefficientwise `xor`, padding the shorter list with
zeros (`decode_add`). -/
def add : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Bool.xor x y :: add xs ys

theorem bit_xor (a b : Bool) : bit (Bool.xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem decode_add (xs ys : List Bool) : decode (add xs ys) = decode xs + decode ys := by
  induction xs generalizing ys with
  | nil => simp [add, decode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, decode]
    | cons y ys =>
      simp only [add, decode, bit_xor, map_add, ih, mul_add]
      ring

/-- Multiplication of represented polynomials by shift-and-add (`decode_mul`). -/
def mul : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: bs, ys => add (if b then ys else []) (false :: mul bs ys)

theorem decode_mul (xs ys : List Bool) : decode (mul xs ys) = decode xs * decode ys := by
  induction xs with
  | nil => simp [mul, decode]
  | cons b bs ih =>
    cases b <;> simp [mul, decode_add, decode, bit, ih, add_mul, mul_assoc]

theorem decode_split_high (w : List Bool) (e : ℕ) (hw : w.length ≤ e + 1) :
  decode w = decode (w.take e) + C (bit (w.getD e false)) * X ^ e := by
  ext n
  rw [Polynomial.coeff_add, decode_coeff, decode_coeff]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < e
  · have hne : n ≠ e := Nat.ne_of_lt hn
    simp [List.getD, hn, hne]
  · by_cases hne : n = e
    · subst n
      simp [List.getD, bit]
    · have hge : w.length ≤ n := by omega
      simp [List.getD, hn, hne, List.getElem?_eq_none hge, bit]

/-- One step of reduction modulo `modulus lower = X^ℓ + lower`, with `ℓ = lower.length`: given a
reduced remainder `r` and a new constant coefficient `b`, it returns the reduced form of `b + X·r`
(`decode_reduceStep`). -/
def reduceStep (lower : List Bool) (b : Bool) (r : List Bool) : List Bool :=
  let w := b :: r
  add (w.take lower.length) (if w.getD lower.length false then lower else [])

theorem reduceStep_identity (lower : List Bool) (b : Bool) (r : List Bool)
  (hr : r.length ≤ lower.length) :
  decode (reduceStep lower b r) +
    C (bit ((b :: r).getD lower.length false)) * (X ^ lower.length + decode lower) =
  C (bit b) + X * decode r := by
  have hw : (b :: r).length ≤ lower.length + 1 := by simp; omega
  have hs := decode_split_high (b :: r) lower.length hw
  cases h : (b :: r).getD lower.length false with
  | false =>
    rw [h] at hs
    simp only [bit, Bool.false_eq_true, ↓reduceIte, C_0, zero_mul, add_zero] at hs
    simp only [reduceStep, h, Bool.false_eq_true, ↓reduceIte, decode_add, decode, bit, C_0, zero_mul, add_zero]
    exact hs.symm
  | true =>
    rw [h] at hs
    simp only [bit, ↓reduceIte, C_1, one_mul] at hs
    simp only [reduceStep, h, ↓reduceIte, decode_add, bit, C_1, one_mul]
    calc
      decode ((b :: r).take lower.length) + decode lower + (X ^ lower.length + decode lower) =
        decode ((b :: r).take lower.length) + X ^ lower.length +
          (decode lower + decode lower) := by ring
      _ = C (bit b) + X * decode r := by rw [CharTwo.add_self_eq_zero, add_zero]; exact hs.symm

theorem length_add (xs ys : List Bool) : (add xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [add]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add]
    | cons y ys => simp [add, ih, Nat.succ_max_succ]

theorem length_reduceStep (lower : List Bool) (b : Bool) (r : List Bool) :
  (reduceStep lower b r).length ≤ lower.length := by
  unfold reduceStep
  rw [length_add]
  apply max_le
  · rw [List.length_take]
    exact Nat.min_le_left _ _
  · split <;> simp

/-- The monic polynomial `X^ℓ + decode lower` of degree `ℓ = lower.length`; the list `lower` gives
its coefficients below the leading one. -/
noncomputable def modulus (lower : List Bool) : Polynomial (ZMod 2) :=
  X ^ lower.length + decode lower

theorem modulus_monic (lower : List Bool) : (modulus lower).Monic :=
  monic_X_pow_add (degree_decode_lt lower)

theorem modulus_degree (lower : List Bool) : (modulus lower).degree = lower.length := by
  unfold modulus
  rw [degree_add_eq_left_of_degree_lt]
  · simp
  · simp only [degree_X_pow]
    exact degree_decode_lt lower

theorem decode_reduceStep (lower : List Bool) (b : Bool) (r : List Bool)
  (hr : r.length ≤ lower.length) :
  decode (reduceStep lower b r) = (C (bit b) + X * decode r) %ₘ modulus lower := by
  have hid := reduceStep_identity lower b r hr
  change decode (reduceStep lower b r) +
    C (bit ((b :: r).getD lower.length false)) * modulus lower =
    C (bit b) + X * decode r at hid
  have hsmall : decode (reduceStep lower b r) %ₘ modulus lower =
      decode (reduceStep lower b r) := by
    apply (modByMonic_eq_self_iff (modulus_monic lower)).mpr
    rw [modulus_degree]
    exact lt_of_lt_of_le (degree_decode_lt _) (by exact_mod_cast length_reduceStep lower b r)
  have hm := congrArg (fun p => p %ₘ modulus lower) hid
  rw [add_modByMonic, mul_self_modByMonic (modulus_monic lower), add_zero, hsmall] at hm
  exact hm

/-- The remainder of a represented polynomial modulo `modulus lower`, computed by Horner's scheme
from the highest coefficient down (`decode_remainder`). -/
def remainder (lower : List Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => reduceStep lower b (remainder lower bs)

theorem length_remainder (lower w : List Bool) : (remainder lower w).length ≤ lower.length := by
  cases w with
  | nil => simp [remainder]
  | cons b bs => exact length_reduceStep _ _ _

theorem decode_remainder (lower w : List Bool) :
  decode (remainder lower w) = decode w %ₘ modulus lower := by
  induction w with
  | nil => simp [remainder, decode]
  | cons b bs ih =>
    simp only [remainder, decode]
    rw [decode_reduceStep lower b _ (length_remainder lower bs)]
    rw [add_modByMonic, add_modByMonic]
    congr 1
    rw [mul_modByMonic X (decode (remainder lower bs)) (modulus lower),
      mul_modByMonic X (decode bs) (modulus lower), ← ih]
    have hsmall : decode (remainder lower bs) %ₘ modulus lower = decode (remainder lower bs) := by
      apply (modByMonic_eq_self_iff (modulus_monic lower)).mpr
      rw [modulus_degree]
      exact lt_of_lt_of_le (degree_decode_lt _) (by exact_mod_cast length_remainder lower bs)
    rw [hsmall]

/-- Whether a bit list represents the zero polynomial, i.e. has no `true` entry. -/
def isZero (w : List Bool) : Bool := w.all (fun b => !b)

theorem isZero_eq_true_iff (w : List Bool) : isZero w = true ↔ decode w = 0 := by
  induction w with
  | nil => simp [isZero, decode]
  | cons b bs ih =>
    cases b with
    | false =>
      simp [isZero, decode, bit] at *
      exact ih
    | true =>
      have hne : decode (true :: bs) ≠ 0 := by
        intro h
        have hh := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
        simp [decode, bit] at hh
      simp [isZero, hne]

/-- Equality of represented polynomials, allowing trailing zero coefficients. -/

def isEqual (xs ys : List Bool) : Bool := isZero (add xs ys)

theorem isEqual_eq_true_iff (xs ys : List Bool) :
    isEqual xs ys = true ↔ decode xs = decode ys := by
  rw [isEqual, isZero_eq_true_iff, decode_add]
  exact CharTwo.add_eq_zero

end BinaryPolynomial
end
end PCP.HarshaSudan
