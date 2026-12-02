import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

/-! Powers of the root of a binary modulus. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open Polynomial Cslib.AffineDisperser.Li

/-- Reduce the layer monomial modulo the monic polynomial. -/
def frontierRootPowerWord (lower : List Bool) (layer : ℕ) : List Bool :=
  polyMod (List.replicate layer false ++ [true]) (lower ++ [true])

theorem frontierRootPowerWord_length_le (lower : List Bool) (layer : ℕ) :
    (frontierRootPowerWord lower layer).length ≤ lower.length :=
  frontierRemainder_length_le _ _

theorem decode_monomial_word (k : ℕ) :
    decode (List.replicate k false ++ [true]) =
      (Polynomial.X : Polynomial (ZMod 2)) ^ k := by
  rw [decode_append, decode_zero_run]
  simp [decode, bit]

theorem frontierRootPowerWord_reflect (lower : List Bool) (layer : ℕ) :
    AdjoinRoot.mk (modulus lower) (decode (frontierRootPowerWord lower layer)) =
      (AdjoinRoot.root (modulus lower)) ^ layer := by
  rw [frontierRootPowerWord, frontierRemainder_decode, decode_monomial_word,
    mk_mod, map_pow, AdjoinRoot.mk_X]

end PCP.HarshaSudan.BinaryPolynomial
