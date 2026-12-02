import PCP.HarshaSudan.Encoded.BinaryField.QuotientWordInjective

/-!
# Coefficient words of elements of a binary quotient ring

For a monic `p : (ZMod 2)[X]` of degree `E`, every element of `AdjoinRoot p` has a unique
representative of degree below `E`. `quotientCoeffEquiv` is the resulting bijection between
`E`-bit coefficient words and `AdjoinRoot p`, with inverse `quotientCoeffBits`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial

/-- The `E` coefficients, as bits, of the reduced representative `β %ₘ p` of `β`. -/
noncomputable def quotientCoeffBits (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (β : AdjoinRoot p) : Fin E → Bool :=
  fun i => decide ((AdjoinRoot.modByMonicHom hp β).coeff i = 1)

theorem quotientCoeffBits_mk (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) (bits : Fin E → Bool) :
    quotientCoeffBits p E hp (AdjoinRoot.mk p (decode (List.ofFn bits))) = bits := by
  funext i
  have hsmall : decode (List.ofFn bits) %ₘ p = decode (List.ofFn bits) := by
    apply (Polynomial.modByMonic_eq_self_iff hp).mpr
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdegree]
    have hd := degree_decode_lt (List.ofFn bits)
    simp only [List.length_ofFn] at hd
    exact hd
  simp only [quotientCoeffBits, AdjoinRoot.modByMonicHom_mk, hsmall, decode_coeff]
  have hget : (List.ofFn bits).getD i.val false = bits i := by simp [List.getD]
  rw [hget]
  cases bits i <;> simp [bit]

theorem quotientCoeffBits_rightInverse (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) (β : AdjoinRoot p) :
    AdjoinRoot.mk p (decode (List.ofFn (quotientCoeffBits p E hp β))) = β := by
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective β
  have hrepr : AdjoinRoot.modByMonicHom hp β = g %ₘ p := by
    rw [← hg, AdjoinRoot.modByMonicHom_mk]
  have hqdeg : (AdjoinRoot.modByMonicHom hp β).degree < (E : WithBot ℕ) := by
    rw [hrepr]
    calc
      (g %ₘ p).degree < p.degree := Polynomial.degree_modByMonic_lt g hp
      _ = E := by rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdegree]
  obtain ⟨bits, hdec⟩ := exists_ofFn_decode_eq_of_degree_lt
    (AdjoinRoot.modByMonicHom hp β) E hqdeg
  have hβ : AdjoinRoot.mk p (decode (List.ofFn bits)) = β := by
    rw [hdec]
    exact AdjoinRoot.mk_leftInverse hp β
  have hbits : quotientCoeffBits p E hp β = bits := by
    rw [← hβ]
    exact quotientCoeffBits_mk p E hp hdegree bits
  rw [hbits]
  exact hβ

/-- For monic `p` of degree `E`, decoding is a bijection from `E`-bit coefficient words to
`AdjoinRoot p`; the inverse reads the coefficients of the reduced representative. -/
noncomputable def quotientCoeffEquiv (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) :
    (Fin E → Bool) ≃ AdjoinRoot p where
  toFun bits := AdjoinRoot.mk p (decode (List.ofFn bits))
  invFun := quotientCoeffBits p E hp
  left_inv := quotientCoeffBits_mk p E hp hdegree
  right_inv := quotientCoeffBits_rightInverse p E hp hdegree

end BinaryPolynomial
end
end PCP.HarshaSudan
