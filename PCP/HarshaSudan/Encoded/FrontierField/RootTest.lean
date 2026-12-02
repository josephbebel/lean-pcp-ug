import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.BinaryField.FrontierZero

namespace PCP.HarshaSudan.BinaryPolynomial

open Polynomial

theorem decode_monicWord (lower : List Bool) :
    decode (lower ++ [true]) = modulus lower := by
  rw [decode_append]
  simp [decode, bit, modulus]
  ring

/-- A word of length at most `lower.length` is zero in `AdjoinRoot (modulus lower)` exactly when
it decodes to the zero polynomial. -/
theorem mk_decode_eq_zero_iff (lower w : List Bool) (h : w.length ≤ lower.length) :
    AdjoinRoot.mk (modulus lower) (decode w) = 0 ↔ decode w = 0 := by
  constructor
  · intro hz
    have hm := congrArg (AdjoinRoot.modByMonicHom (modulus_monic lower)) hz
    rw [AdjoinRoot.modByMonicHom_mk, map_zero] at hm
    have hsmall : decode w %ₘ modulus lower = decode w := by
      apply (Polynomial.modByMonic_eq_self_iff (modulus_monic lower)).mpr
      rw [modulus_degree]
      exact lt_of_lt_of_le (degree_decode_lt w) (by exact_mod_cast h)
    rw [hsmall] at hm
    exact hm
  · intro hz
    rw [hz]
    simp

/-- Test a root by evaluating the monic inner modulus in the outer field. -/
def frontierRootTest (outer inner beta : List Bool) : Bool :=
  isZero (frontierEval outer beta (inner ++ [true]))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRootTest_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      frontierRootTest p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) encBool := by
  let rest := Turing.MultiTapeTM.encPair encBits encBits
  have ht := snd encBits rest
  have hi := bitsAppend ht.fst' (const [true])
  have he := frontierEval_computableInPolyTime.comp ((fst encBits rest |>.prod ht.snd').prod hi)
  exact isZero_computableInPolyTime.comp he

theorem frontierRootTest_reflect (outer inner beta : List Bool) :
    frontierRootTest outer inner beta = true ↔
      aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0 := by
  have hi : decode (inner ++ [true]) = modulus inner := by
    rw [decode_append]
    simp [modulus, decode, bit, add_comm]
  have he := frontierEval_reflect outer beta (inner ++ [true])
  rw [hi] at he
  rw [frontierRootTest, isZero_eq_true_iff, ← he]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    have h' : AdjoinRoot.mk (modulus outer) (decode (frontierEval outer beta (inner ++ [true]))) =
        AdjoinRoot.mk (modulus outer) (decode []) := by simpa [decode] using h
    exact decode_eq_of_mk_eq_of_length (frontierEval_length_le _ _ _) (by simp) h'

end PCP.HarshaSudan.BinaryPolynomial
