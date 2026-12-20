import PCP.GoldreichSudan.CorollaryA4.Transport
import PCP.HarshaSudan.AnswerEncoding
import PCP.HarshaSudan.CoefficientBox

/-!
# Bit encodings of prover answers for Corollary A.4

In the three-prover verifier of Goldreich–Sudan Corollary A.4, the provers answer with a field
element (a point value) or with a low-degree polynomial. This file encodes both as bit strings
of a common width `a`: a field element as its `f`-bit code, and a polynomial as the `f`-bit codes
of all coefficients in the box `HSCoefficientBox v d` of exponent vectors with entries at most
`d`; both are padded with `false` bits to width `a`. Decoding inverts encoding, so the encodings are
injections into `Fin (2 ^ a)` (`a4FieldAnswerEmbedding`, `a4PolynomialAnswerEmbedding`), and a bit
string lies in their image iff re-encoding its decoding returns it.

The conversion `algBitAnswerFinEquiv` from bits to `Fin (2 ^ a)` agrees definitionally with
`PCP.GoldreichSudan.bitAnswerEquiv`. Circuit size bounds for the image tests are proved in
`PCP.GoldreichSudan.CorollaryA4.ImageCircuits`.
-/

namespace PCP.GoldreichSudan
section
noncomputable section
open PCP.HarshaSudan
open scoped BigOperators

/-- The `a`-bit encoding of a field element: its `f`-bit code padded with `false` bits. -/
def a4FieldAnswerEncode {F : Type*} [Field F] [Fintype F] {f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : f ≤ a) (x : F) : Answer a :=
  answerPad (algBitEncodeField hF x)

/-- Decodes a field element from the first `f` bits of an `a`-bit answer. -/
def a4FieldAnswerDecode (F : Type*) [Field F] [Fintype F] {f a : ℕ}
    (hfit : f ≤ a) (bits : Answer a) : F :=
  algBitDecodeField F f (answerPrefix hfit bits)

@[simp] theorem a4FieldAnswerDecode_encode
    {F : Type*} [Field F] [Fintype F] {f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : f ≤ a) (x : F) :
    a4FieldAnswerDecode F hfit (a4FieldAnswerEncode hF hfit x) = x := by
  simp [a4FieldAnswerDecode, a4FieldAnswerEncode]

/-- The `a`-bit encoding of a polynomial of total degree at most `d` in `v` variables: the
`f`-bit codes of its coefficients on the box `HSCoefficientBox v d`, concatenated and padded with
`false` bits. -/
def a4PolynomialAnswerEncode {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a)
    (P : ↥(degreeLEPolynomialFinset F v d)) : Answer a :=
  answerPad (answerFlatten ((d + 1) ^ v) f (fun i =>
    algBitEncodeField hF
      (encodeHSCoefficientBox P.val ((hsCoefficientBoxFinEquiv v d).symm i))))

/-- Decodes an `a`-bit answer to a polynomial of total degree at most `d`: coefficients are read
from the box, and those of monomials of total degree above `d` are dropped. -/
def a4PolynomialAnswerDecode (F : Type*) [Field F] [Fintype F] {v d f a : ℕ}
    (hfit : (d + 1) ^ v * f ≤ a) (bits : Answer a) :
    ↥(degreeLEPolynomialFinset F v d) :=
  ⟨decodeHSCoefficientBox (fun e : HSCoefficientBox v d =>
    algBitDecodeField F f
      ((answerFlatten ((d + 1) ^ v) f).symm (answerPrefix hfit bits)
        (hsCoefficientBoxFinEquiv v d e))),
    (mem_degreeLEPolynomialFinset _).mpr (totalDegree_decodeHSCoefficientBox_le _)⟩

/-- Decoding the encoding of a polynomial returns it. -/
@[simp] theorem a4PolynomialAnswerDecode_encode
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a)
    (P : ↥(degreeLEPolynomialFinset F v d)) :
    a4PolynomialAnswerDecode F hfit (a4PolynomialAnswerEncode hF hfit P) = P := by
  apply Subtype.ext
  simp only [a4PolynomialAnswerDecode, a4PolynomialAnswerEncode, answerPrefix_pad,
    Equiv.symm_apply_apply, algBitDecodeField_encode]
  exact decodeHSCoefficientBox_encode P.val ((mem_degreeLEPolynomialFinset _).mp P.property)

/-- The encoding of field elements as an injection `F ↪ Fin (2 ^ a)`. -/
def a4FieldAnswerEmbedding {F : Type*} [Field F] [Fintype F] {f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : f ≤ a) : F ↪ Fin (2 ^ a) where
  toFun x := algBitAnswerFinEquiv a (a4FieldAnswerEncode hF hfit x)
  inj' := by
    intro x y h
    have hbits := (algBitAnswerFinEquiv a).injective h
    have hdecode := congrArg (a4FieldAnswerDecode F hfit) hbits
    simp only [a4FieldAnswerDecode_encode] at hdecode
    exact hdecode

/-- The encoding of polynomials of total degree at most `d` as an injection into `Fin (2 ^ a)`. -/
def a4PolynomialAnswerEmbedding {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a) :
    ↥(degreeLEPolynomialFinset F v d) ↪ Fin (2 ^ a) where
  toFun P := algBitAnswerFinEquiv a (a4PolynomialAnswerEncode hF hfit P)
  inj' := by
    intro P Q h
    have hbits := (algBitAnswerFinEquiv a).injective h
    have hdecode := congrArg (a4PolynomialAnswerDecode F hfit) hbits
    simp only [a4PolynomialAnswerDecode_encode] at hdecode
    exact hdecode

/-- An answer lies in the image of `a4FieldAnswerEmbedding` iff re-encoding its decoding returns
it. -/
theorem a4FieldAnswerEmbedding_mem_range_iff
    {F : Type*} [Field F] [Fintype F] {f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : f ≤ a) (bits : Answer a) :
    algBitAnswerFinEquiv a bits ∈ Set.range (a4FieldAnswerEmbedding hF hfit) ↔
      a4FieldAnswerEncode hF hfit (a4FieldAnswerDecode F hfit bits) = bits := by
  constructor
  · rintro ⟨x, hx⟩
    have hbits := (algBitAnswerFinEquiv a).injective hx
    change a4FieldAnswerEncode hF hfit x = bits at hbits
    rw [← hbits, a4FieldAnswerDecode_encode]
  · intro h
    exact ⟨a4FieldAnswerDecode F hfit bits, congrArg (algBitAnswerFinEquiv a) h⟩

/-- An answer lies in the image of `a4PolynomialAnswerEmbedding` iff re-encoding its decoding
returns it. -/
theorem a4PolynomialAnswerEmbedding_mem_range_iff
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a) (bits : Answer a) :
    algBitAnswerFinEquiv a bits ∈ Set.range (a4PolynomialAnswerEmbedding hF hfit) ↔
      a4PolynomialAnswerEncode hF hfit (a4PolynomialAnswerDecode F hfit bits) = bits := by
  constructor
  · rintro ⟨P, hP⟩
    have hbits := (algBitAnswerFinEquiv a).injective hP
    change a4PolynomialAnswerEncode hF hfit P = bits at hbits
    rw [← hbits, a4PolynomialAnswerDecode_encode]
  · intro h
    exact ⟨a4PolynomialAnswerDecode F hfit bits, congrArg (algBitAnswerFinEquiv a) h⟩

/-- If `d ≤ b` and `r ≤ b`, the width `(b + 2)^6 f` holds a field element (`f` bits), a bivariate
polynomial of degree `d` (`(d+1)^2 f` bits) and a trivariate polynomial of degree `r d`
(`(r d + 1)^3 f` bits). -/
theorem rGapPCS_coefficientTapes_fit {r b d : ℕ} (hd : d ≤ b) (hr : r ≤ b) (f : ℕ) :
    f ≤ (b + 2) ^ 6 * f ∧
      (d + 1) ^ 2 * f ≤ (b + 2) ^ 6 * f ∧
      (r * d + 1) ^ 3 * f ≤ (b + 2) ^ 6 * f := by
  have hfield : 1 ≤ (b + 2) ^ 6 := Nat.one_le_pow 6 (b + 2) (by omega)
  have hplane : (d + 1) ^ 2 ≤ (b + 2) ^ 6 := by
    calc
      (d + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hrd : r * d ≤ b * b := Nat.mul_le_mul hr hd
  have hvarietyBase : r * d + 1 ≤ (b + 2) ^ 2 := by nlinarith
  have hvariety : (r * d + 1) ^ 3 ≤ (b + 2) ^ 6 := by
    calc
      (r * d + 1) ^ 3 ≤ ((b + 2) ^ 2) ^ 3 := Nat.pow_le_pow_left hvarietyBase 3
      _ = (b + 2) ^ 6 := by ring
  refine ⟨?_, Nat.mul_le_mul_right f hplane, Nat.mul_le_mul_right f hvariety⟩
  have h := Nat.mul_le_mul_right f hfield
  simp only [one_mul] at h
  exact h

/-- The coefficient at `e` of the decoded polynomial is the field element decoded from slot `e` if
`e` has total degree at most `d`, and `0` otherwise. -/
theorem a4PolynomialAnswerDecode_coefficient
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    (hfit : (d + 1) ^ v * f ≤ a) (bits : Answer a) (e : HSCoefficientBox v d) :
    encodeHSCoefficientBox (a4PolynomialAnswerDecode F hfit bits).val e =
      if (∑ i, (e i : ℕ)) ≤ d then
        algBitDecodeField F f ((answerFlatten ((d + 1) ^ v) f).symm
          (answerPrefix hfit bits) (hsCoefficientBoxFinEquiv v d e))
      else 0 := by
  classical
  simp only [encodeHSCoefficientBox, a4PolynomialAnswerDecode,
    decodeHSCoefficientBox, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e]
  · by_cases he : (∑ i, (e i : ℕ)) ≤ d <;> simp [he]
  · intro e' he' hne
    have hmono : hsCoefficientMonomial e' ≠ hsCoefficientMonomial e := fun h =>
      hne (hsCoefficientMonomial_injective h)
    by_cases hs : (∑ i, (e' i : ℕ)) ≤ d <;> simp [hs, hmono, hmono.symm]
  · simp

/-- Re-encoding the decoding of an answer replaces the slots of monomials of total degree above `d`
by the code of `0` and keeps the other slots' decoded values. -/
theorem a4PolynomialAnswerEncode_decode
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    (hF : Fintype.card F ≤ 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a) (bits : Answer a) :
    a4PolynomialAnswerEncode hF hfit (a4PolynomialAnswerDecode F hfit bits) =
      answerPad (answerFlatten ((d + 1) ^ v) f (fun j =>
        algBitEncodeField hF
          (if (∑ i, (((hsCoefficientBoxFinEquiv v d).symm j) i : ℕ)) ≤ d then
            algBitDecodeField F f
              ((answerFlatten ((d + 1) ^ v) f).symm (answerPrefix hfit bits) j)
          else 0))) := by
  simp only [a4PolynomialAnswerEncode, a4PolynomialAnswerDecode_coefficient,
    Equiv.apply_symm_apply]


end
end
end PCP.GoldreichSudan
