import PCP.HarshaSudan.BitIndex
import PCP.HarshaSudan.BinaryField.Polynomial
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.FinCases

/-!
# Binary candidates for the inner modulus in Lemma 4

The proof of Lemma 4 of Harsha–Sudan (`lemma4_cube`) needs a primitive irreducible polynomial of
degree `e` over `GF(2)`. This file defines the finite search space for it: the `2^e` monic
degree-`e` polynomials, each given by its `e` lower binary coefficients, listed explicitly
(`primitiveModulusWords`) and encoded as little-endian coefficient words
(`primitiveModulusWord`).
-/

namespace PCP.HarshaSudan
section

/-- The monic degree-`e` polynomial encoded by its `e` lower binary coefficients. -/
noncomputable def primitiveModulusCandidate (e : ℕ) (bits : Fin e → Bool) :
    Polynomial (ZMod 2) :=
  Polynomial.X ^ e + Polynomial.ofFn e (fun i => if bits i then 1 else 0)

theorem primitiveModulusCandidate_monic (e : ℕ) (bits : Fin e → Bool) :
    (primitiveModulusCandidate e bits).Monic := by
  unfold primitiveModulusCandidate
  exact Polynomial.monic_X_pow_add
    (Polynomial.ofFn_degree_lt (fun i => if bits i then (1 : ZMod 2) else 0))

theorem primitiveModulusCandidate_natDegree (e : ℕ) (bits : Fin e → Bool) :
    (primitiveModulusCandidate e bits).natDegree = e := by
  unfold primitiveModulusCandidate
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow e
  · rw [Polynomial.degree_X_pow]
    exact Polynomial.ofFn_degree_lt (fun i => if bits i then (1 : ZMod 2) else 0)

/-- Every monic polynomial of degree `e` occurs among the candidate vectors. -/
theorem primitiveModulusCandidate_complete (e : ℕ) (p : Polynomial (ZMod 2))
    (hp : p.Monic) (hdegree : p.natDegree = e) :
    ∃ bits : Fin e → Bool, primitiveModulusCandidate e bits = p := by
  let bits : Fin e → Bool := fun i => decide (p.coeff i = 1)
  refine ⟨bits, ?_⟩
  ext i
  by_cases hi : i < e
  · have hne : i ≠ e := by omega
    simp only [primitiveModulusCandidate, Polynomial.coeff_add,
      Polynomial.coeff_X_pow]
    simp only [hne, ↓reduceIte, zero_add]
    rw [Polynomial.ofFn_coeff_eq_val_of_lt
      (fun j : Fin e => if bits j then (1 : ZMod 2) else 0) hi]
    exact zmodTwo_eq_bit (p.coeff i)
  · by_cases heq : i = e
    · subst i
      simp [primitiveModulusCandidate, Polynomial.coeff_X_pow,
        Polynomial.ofFn_coeff_eq_zero_of_ge, ← hdegree, hp.coeff_natDegree]
    · have hie : e < i := by omega
      have hpzero : p.coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.symm ▸ hie)
      simp [primitiveModulusCandidate, Polynomial.coeff_X_pow, heq, hpzero,
        Polynomial.ofFn_coeff_eq_zero_of_ge (fun i : Fin e => if bits i then
          (1 : ZMod 2) else 0) (by omega : e ≤ i)]

/-- The explicit list of all `2^e` lower-coefficient vectors `Fin e → Bool`, in the order of
`boolFunIndex e`. -/
def primitiveModulusWords (e : ℕ) : List (Fin e → Bool) :=
  (List.finRange (2 ^ e)).map (boolFunIndex e).symm

theorem primitiveModulusWords_length (e : ℕ) :
    (primitiveModulusWords e).length = 2 ^ e := by
  simp [primitiveModulusWords]

theorem mem_primitiveModulusWords (e : ℕ) (bits : Fin e → Bool) :
    bits ∈ primitiveModulusWords e := by
  apply List.mem_map.mpr
  exact ⟨boolFunIndex e bits, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

/-- Every monic degree-`e` polynomial is `primitiveModulusCandidate e bits` for some `bits` in
`primitiveModulusWords e`. -/
theorem primitiveModulusWords_complete (e : ℕ) (p : Polynomial (ZMod 2))
    (hp : p.Monic) (hdegree : p.natDegree = e) :
    ∃ bits ∈ primitiveModulusWords e, primitiveModulusCandidate e bits = p := by
  obtain ⟨bits, hbits⟩ := primitiveModulusCandidate_complete e p hp hdegree
  exact ⟨bits, mem_primitiveModulusWords e bits, hbits⟩

/-- The little-endian coefficient word of `primitiveModulusCandidate e bits`, including the
leading coefficient `1`. -/
def primitiveModulusWord (e : ℕ) (bits : Fin e → Bool) : List Bool :=
  List.ofFn bits ++ [true]

theorem primitiveModulusWord_length (e : ℕ) (bits : Fin e → Bool) :
    (primitiveModulusWord e bits).length = e + 1 := by
  simp [primitiveModulusWord]

/-- Decoding `primitiveModulusWord e bits` gives `primitiveModulusCandidate e bits`. -/
theorem primitiveModulusWord_decode (e : ℕ) (bits : Fin e → Bool) :
    BinaryPolynomial.decode (primitiveModulusWord e bits) =
      primitiveModulusCandidate e bits := by
  ext i
  rw [BinaryPolynomial.decode_coeff]
  by_cases hi : i < e
  · have hword : (primitiveModulusWord e bits).getD i false = bits ⟨i, hi⟩ := by
      rw [primitiveModulusWord, List.getD_append _ _ _ _ (by simpa using hi)]
      simp [List.getD, hi]
    rw [hword]
    have hne : i ≠ e := by omega
    simp [primitiveModulusCandidate, BinaryPolynomial.bit, Polynomial.coeff_X_pow,
      hne, Polynomial.ofFn_coeff_eq_val_of_lt
        (fun j : Fin e => if bits j then (1 : ZMod 2) else 0) hi]
  · by_cases heq : i = e
    · subst i
      simp [primitiveModulusWord, primitiveModulusCandidate, BinaryPolynomial.bit,
        Polynomial.coeff_X_pow, Polynomial.ofFn_coeff_eq_zero_of_ge, List.getD]
    · have hie : e < i := by omega
      have hword : (primitiveModulusWord e bits).getD i false = false := by
        simp [primitiveModulusWord, List.getD, hie]
      rw [hword]
      simp [primitiveModulusCandidate, BinaryPolynomial.bit, Polynomial.coeff_X_pow,
        heq, Polynomial.ofFn_coeff_eq_zero_of_ge
          (fun j : Fin e => if bits j then (1 : ZMod 2) else 0) hie.le]

end
end PCP.HarshaSudan
