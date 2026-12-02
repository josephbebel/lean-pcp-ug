import PCP.BGHSV05.AdditiveFFT.SubspacePolynomial
import Codes.Spielman.Circuit.XorHom

/-!
# XOR circuits for additive maps on encoded field elements

The inverse additive FFT uses only addition and multiplication by fixed field elements at each
butterfly. When field elements are written in a bit encoding that turns addition into XOR, such maps
are linear over `𝔽₂` on the bits. The shared `xorHomSharedCircuit` compiler realizes such maps
using at most `outputs · inputs` XOR gates. This file provides the decoding map
`additiveDecodeBits` from bit vectors back to field elements.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman

export Codes.Spielman (xorLinearValue_eq_of_xorHom xorHomSharedCircuit
  xorHomSharedCircuit_eval xorHomSharedCircuit_size_le)

/-- Decode a complete additive coordinate vector back to its field element. -/
noncomputable def additiveDecodeBits
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (bits : Fin b → Bool) : F :=
  (additiveEncodingEquiv enc hinj hcard).symm bits

@[simp] theorem additiveDecodeBits_encode
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (x : F) :
    additiveDecodeBits enc hinj hcard (enc x) = x := by
  exact (additiveEncodingEquiv enc hinj hcard).symm_apply_apply x

theorem additiveDecodeBits_zero
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) :
    additiveDecodeBits enc hinj hcard (fun _ => false) = 0 := by
  apply hinj
  calc
    enc (additiveDecodeBits enc hinj hcard (fun _ => false)) =
        fun _ => false := by
      exact (additiveEncodingEquiv enc hinj hcard).apply_symm_apply _
    _ = enc 0 := (additiveEncoding_zero enc hadd).symm

theorem additiveDecodeBits_xor
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (x y : Fin b → Bool) :
    additiveDecodeBits enc hinj hcard (fun i => x i ^^ y i) =
      additiveDecodeBits enc hinj hcard x + additiveDecodeBits enc hinj hcard y := by
  apply hinj
  calc
    enc (additiveDecodeBits enc hinj hcard (fun i => x i ^^ y i)) =
        fun i => x i ^^ y i := by
      exact (additiveEncodingEquiv enc hinj hcard).apply_symm_apply _
    _ = fun i =>
        enc (additiveDecodeBits enc hinj hcard x) i ^^
          enc (additiveDecodeBits enc hinj hcard y) i := by
      have hx : enc (additiveDecodeBits enc hinj hcard x) = x := by
        exact (additiveEncodingEquiv enc hinj hcard).apply_symm_apply x
      have hy : enc (additiveDecodeBits enc hinj hcard y) = y := by
        exact (additiveEncodingEquiv enc hinj hcard).apply_symm_apply y
      rw [hx, hy]
    _ = enc
        (additiveDecodeBits enc hinj hcard x +
          additiveDecodeBits enc hinj hcard y) := by
      funext i
      exact (hadd _ _ i).symm

end

end
end PCP.BGHSV05
