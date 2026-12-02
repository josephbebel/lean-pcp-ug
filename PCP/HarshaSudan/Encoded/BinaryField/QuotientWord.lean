import PCP.HarshaSudan.BinaryField.Polynomial
import Mathlib.RingTheory.AdjoinRoot

/-!
# Fixed-width representatives of elements of a binary quotient ring

Every polynomial over `ZMod 2` of degree below `E` is the decoding of an `E`-bit coefficient word
(`exists_ofFn_decode_eq_of_degree_lt`), so every element of `AdjoinRoot p`, for `p` monic of
degree `E`, is represented by a word of length `E` (`exists_word_representation`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial

/-- Every polynomial of degree below `E` has an exact `E`-bit coefficient word. -/
theorem exists_ofFn_decode_eq_of_degree_lt (q : Polynomial (ZMod 2)) (E : ℕ)
    (hq : q.degree < (E : WithBot ℕ)) :
    ∃ bits : Fin E → Bool, decode (List.ofFn bits) = q := by
  let bits : Fin E → Bool := fun i => decide (q.coeff i = 1)
  refine ⟨bits, ?_⟩
  ext n
  rw [decode_coeff]
  by_cases hn : n < E
  · have hget : (List.ofFn bits).getD n false = bits ⟨n, hn⟩ := by
      simp [List.getD, hn]
    rw [hget]
    simpa [bits, BinaryPolynomial.bit] using
      (PCP.HarshaSudan.zmodTwo_eq_bit (q.coeff n))
  · have hzero := (Polynomial.degree_lt_iff_coeff_zero _ _).mp hq n (by omega)
    simp [List.getD, hn, bits, BinaryPolynomial.bit, hzero]

/-- Every element of a monic binary polynomial quotient has an exact fixed-width word
representative, with width the polynomial's natural degree. -/
theorem exists_word_representation (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) (β : AdjoinRoot p) :
    ∃ w : List Bool, w.length = E ∧ AdjoinRoot.mk p (decode w) = β := by
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective β
  have hrepr : AdjoinRoot.modByMonicHom hp β = g %ₘ p := by
    rw [← hg, AdjoinRoot.modByMonicHom_mk]
  have hqdeg : (AdjoinRoot.modByMonicHom hp β).degree < (E : WithBot ℕ) := by
    rw [hrepr]
    calc
      (g %ₘ p).degree < p.degree := Polynomial.degree_modByMonic_lt g hp
      _ = E := by rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdegree]
  obtain ⟨bits, hdecode⟩ := exists_ofFn_decode_eq_of_degree_lt
    (AdjoinRoot.modByMonicHom hp β) E hqdeg
  refine ⟨List.ofFn bits, by simp, ?_⟩
  rw [hdecode]
  exact AdjoinRoot.mk_leftInverse hp β

end BinaryPolynomial
end
end PCP.HarshaSudan
