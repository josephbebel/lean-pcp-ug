import PCP.HarshaSudan.Encoded.BinaryField.QuotientWord

/-!
# Injectivity of fixed-width binary quotient words

For `p` monic of degree `E`, distinct `E`-bit coefficient words decode to distinct elements of
`AdjoinRoot p` (`quotientWord_injective`). Together with `exists_word_representation` this makes
decoding a bijection (`quotientCoeffEquiv`); the color encodings of Proposition 23 use it to
recover a coefficient word from its field value.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial

/-- For `p` monic of degree `E`, distinct `E`-bit coefficient words decode to distinct elements of
`AdjoinRoot p`. -/
theorem quotientWord_injective (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) :
    Function.Injective (fun bits : Fin E → Bool =>
      AdjoinRoot.mk p (decode (List.ofFn bits))) := by
  intro a b h
  have hm := congrArg (AdjoinRoot.modByMonicHom hp) h
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk] at hm
  have hsmall (bits : Fin E → Bool) :
      decode (List.ofFn bits) %ₘ p = decode (List.ofFn bits) := by
    apply (Polynomial.modByMonic_eq_self_iff hp).mpr
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdegree]
    have hd := degree_decode_lt (List.ofFn bits)
    simp only [List.length_ofFn] at hd
    exact hd
  rw [hsmall a, hsmall b] at hm
  funext i
  have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff i.val) hm
  rw [decode_coeff, decode_coeff] at hc
  have ha : (List.ofFn a).getD i.val false = a i := by simp [List.getD]
  have hb : (List.ofFn b).getD i.val false = b i := by simp [List.getD]
  rw [ha, hb] at hc
  cases ha' : a i <;> cases hb' : b i <;> simp_all [bit]

end BinaryPolynomial
end
end PCP.HarshaSudan
