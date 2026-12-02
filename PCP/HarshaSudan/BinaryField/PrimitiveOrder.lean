import PCP.HarshaSudan.BinaryField.Polynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.OrderOfElement

/-!
# Executable order test for the primitive inner modulus

For a monic binary modulus `X^e + lower`, this file computes the residues of the powers `X^k`
with the Boolean polynomial operations (`BinaryPolynomial.powMod`), and decides with them whether
the root of the modulus has multiplicative order exactly `2^e - 1`
(`BinaryPolynomial.hasPrimitiveOrder_iff`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial

/-- The residue of `X^k` modulo `X^e + decode lower`, as Boolean coefficients. -/
def powMod (lower : List Bool) : ℕ → List Bool
  | 0 => remainder lower [true]
  | k + 1 => remainder lower (mul [false, true] (powMod lower k))

theorem decode_powMod (lower : List Bool) (k : ℕ) :
    decode (powMod lower k) = X ^ k %ₘ modulus lower := by
  induction k with
  | zero =>
    simp [powMod, decode_remainder, decode, bit]
  | succ k ih =>
    simp only [powMod, decode_remainder, decode_mul, ih]
    have hX : decode [false, true] = (X : Polynomial (ZMod 2)) := by
      simp [decode, bit]
    rw [hX, mul_modByMonic]
    rw [pow_succ]
    have hsmall : (X ^ k %ₘ modulus lower) %ₘ modulus lower =
        X ^ k %ₘ modulus lower :=
      (modByMonic_eq_self_iff (modulus_monic lower)).mpr
        (degree_modByMonic_lt _ (modulus_monic lower))
    rw [hsmall]
    rw [← mul_modByMonic X (X ^ k) (modulus lower)]
    rw [mul_comm]

/-- The Boolean residue test `powMod lower k = powMod lower 0` holds exactly when the `k`-th power
of the adjoined root is `1`. -/
theorem powMod_isEqual_one_iff (lower : List Bool) (k : ℕ) :
    isEqual (powMod lower k) (powMod lower 0) = true ↔
      (AdjoinRoot.root (modulus lower)) ^ k = 1 := by
  rw [isEqual_eq_true_iff, decode_powMod, decode_powMod]
  have hm := modulus_monic lower
  have hpow : (AdjoinRoot.root (modulus lower)) ^ k =
      AdjoinRoot.mk (modulus lower) (X ^ k) := by
    rw [map_pow, AdjoinRoot.mk_X]
  have hone : (1 : AdjoinRoot (modulus lower)) =
      AdjoinRoot.mk (modulus lower) 1 := by simp
  have hinj : Function.Injective (AdjoinRoot.modByMonicHom hm) :=
    (AdjoinRoot.mk_leftInverse hm).injective
  have h : (X ^ k %ₘ modulus lower) = (1 %ₘ modulus lower) ↔
      AdjoinRoot.mk (modulus lower) (X ^ k) =
        AdjoinRoot.mk (modulus lower) 1 := by
    constructor
    · intro heq
      apply hinj
      simpa only [AdjoinRoot.modByMonicHom_mk] using heq
    · intro heq
      have hc := congrArg (AdjoinRoot.modByMonicHom hm) heq
      simpa only [AdjoinRoot.modByMonicHom_mk] using hc
  rw [hpow, hone]
  exact h

/-- Whether the residue of `X` modulo `X^e + decode lower` (with `e = lower.length`) has
multiplicative order exactly `2^e - 1`: `X^(2^e - 1) ≡ 1`, and `X^k ≢ 1` for `0 < k < 2^e - 1`. -/
def hasPrimitiveOrder (lower : List Bool) : Bool :=
  let period := 2 ^ lower.length - 1
  isEqual (powMod lower period) (powMod lower 0) &&
    (List.range period).all fun k =>
      k == 0 || !(isEqual (powMod lower k) (powMod lower 0))

theorem hasPrimitiveOrder_iff (lower : List Bool) (he : 0 < lower.length) :
    hasPrimitiveOrder lower = true ↔
      orderOf (AdjoinRoot.root (modulus lower)) = 2 ^ lower.length - 1 := by
  have hperiod : 0 < 2 ^ lower.length - 1 :=
    Nat.sub_pos_iff_lt.mpr (Nat.one_lt_two_pow (by omega))
  simp [hasPrimitiveOrder, List.all_eq_true, powMod_isEqual_one_iff,
    orderOf_eq_iff hperiod, Nat.pos_iff_ne_zero]
  intro _
  constructor
  · intro hscan m hm hm0 hroot
    obtain hzero | hfalse := hscan m hm
    · exact hm0 hzero
    · have htrue := (powMod_isEqual_one_iff lower m).mpr hroot
      rw [hfalse] at htrue
      contradiction
  · intro hscan m hm
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · apply Or.inr
      cases hb : isEqual (powMod lower m) (powMod lower 0) with
      | false => rfl
      | true =>
        have hroot := (powMod_isEqual_one_iff lower m).mp hb
        exact False.elim (hscan m hm hm0 hroot)

end BinaryPolynomial
end
end PCP.HarshaSudan
