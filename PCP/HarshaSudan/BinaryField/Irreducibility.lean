import PCP.HarshaSudan.BinaryField.ModulusSelector
import Mathlib.Algebra.Field.ZMod

/-!
# Executable irreducibility test for binary monic polynomials

`irreducibleWord e bits` decides whether the monic degree-`e` candidate
`primitiveModulusCandidate e bits` over `GF(2)` is irreducible, by testing every monic divisor of
positive degree below `e` with the Boolean remainder algorithm. The file proves that a zero
Boolean remainder means polynomial divisibility, and that the test is correct
(`irreducibleWord_eq_true_iff`).
-/

namespace PCP.HarshaSudan
section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- A lower-coefficient word denotes the same monic divisor in the Boolean
remainder algorithm and in the candidate enumeration. -/
theorem modulus_ofFn_eq_candidate (d : ℕ) (bits : Fin d → Bool) :
    BinaryPolynomial.modulus (List.ofFn bits) =
      primitiveModulusCandidate d bits := by
  have h := primitiveModulusWord_decode d bits
  rw [primitiveModulusWord, BinaryPolynomial.decode_append] at h
  simp [BinaryPolynomial.modulus, BinaryPolynomial.decode, BinaryPolynomial.bit] at h ⊢
  rw [← h]
  ring

/-- Whether `primitiveModulusCandidate e bits` has a monic divisor of some degree `d` with
`0 < d < e`, decided by computing the Boolean remainder modulo every monic degree-`d`
candidate. -/
def hasProperMonicDivisor (e : ℕ) (bits : Fin e → Bool) : Bool :=
  (List.range e).any fun d =>
    decide (0 < d) &&
      (primitiveModulusWords d).any fun lower =>
        BinaryPolynomial.isZero
          (BinaryPolynomial.remainder (List.ofFn lower)
            (primitiveModulusWord e bits))

/-- Unfolding of `hasProperMonicDivisor`: some degree `0 < d < e` and some lower-coefficient word
`lower` of length `d` give a zero Boolean remainder of the candidate word. -/
theorem hasProperMonicDivisor_eq_true_iff (e : ℕ) (bits : Fin e → Bool) :
    hasProperMonicDivisor e bits = true ↔
      ∃ d, 0 < d ∧ d < e ∧
        ∃ lower ∈ primitiveModulusWords d,
          BinaryPolynomial.isZero
            (BinaryPolynomial.remainder (List.ofFn lower)
              (primitiveModulusWord e bits)) = true := by
  unfold hasProperMonicDivisor
  rw [List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨d, hde, hd, lower, hlower, hzero⟩
    exact ⟨d, hd, hde, lower, hlower, hzero⟩
  · rintro ⟨d, hd, hde, lower, hlower, hzero⟩
    exact ⟨d, hde, hd, lower, hlower, hzero⟩

/-- The Boolean divisor test is exactly the existence of a proper monic
polynomial divisor of the candidate. -/
theorem hasProperMonicDivisor_iff_semantic (e : ℕ) (bits : Fin e → Bool) :
    hasProperMonicDivisor e bits = true ↔
      ∃ q : Polynomial (ZMod 2),
        q.Monic ∧ 0 < q.natDegree ∧
        q.natDegree < (primitiveModulusCandidate e bits).natDegree ∧
        q ∣ primitiveModulusCandidate e bits := by
  constructor
  · intro h
    obtain ⟨d, hd, hde, lower, _, hzero⟩ :=
      (hasProperMonicDivisor_eq_true_iff e bits).mp h
    refine ⟨primitiveModulusCandidate d lower,
      primitiveModulusCandidate_monic d lower, ?_, ?_, ?_⟩
    · rw [primitiveModulusCandidate_natDegree]
      exact hd
    · rw [primitiveModulusCandidate_natDegree,
        primitiveModulusCandidate_natDegree]
      exact hde
    · have hrem := (BinaryPolynomial.isZero_eq_true_iff _).mp hzero
      rw [BinaryPolynomial.decode_remainder,
        primitiveModulusWord_decode, modulus_ofFn_eq_candidate] at hrem
      exact (Polynomial.modByMonic_eq_zero_iff_dvd
        (primitiveModulusCandidate_monic d lower)).mp hrem
  · rintro ⟨q, hq, hqpos, hqlt, hqdiv⟩
    have hqe : q.natDegree < e := by
      rw [primitiveModulusCandidate_natDegree] at hqlt
      exact hqlt
    obtain ⟨lower, hlower, hqeq⟩ :=
      primitiveModulusWords_complete q.natDegree q hq rfl
    apply (hasProperMonicDivisor_eq_true_iff e bits).mpr
    refine ⟨q.natDegree, hqpos, hqe, lower, hlower, ?_⟩
    apply (BinaryPolynomial.isZero_eq_true_iff _).mpr
    rw [BinaryPolynomial.decode_remainder,
      primitiveModulusWord_decode, modulus_ofFn_eq_candidate, hqeq]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hqdiv

/-- A monic polynomial of positive degree is irreducible exactly when it has
no monic divisor of positive strictly smaller degree. -/
theorem noProperMonicDivisor_iff_irreducible
    (p : Polynomial (ZMod 2)) (hp : p.Monic) (he : 0 < p.natDegree) :
    (∀ q : Polynomial (ZMod 2), q.Monic → 0 < q.natDegree →
      q.natDegree < p.natDegree → ¬ q ∣ p) ↔ Irreducible p := by
  constructor
  · intro h
    have hp1 : p ≠ 1 := by
      intro hp1
      rw [hp1] at he
      simp at he
    apply (hp.irreducible_iff_lt_natDegree_lt hp1).mpr
    intro q hq hdeg
    have hdeg' : 0 < q.natDegree ∧ q.natDegree ≤ p.natDegree / 2 := by
      simpa using hdeg
    apply h q hq hdeg'.1
    omega
  · intro h q hq hq0 hqLt hdvd
    rcases (h.dvd_iff).mp hdvd with hu | ha
    · exact (Polynomial.not_isUnit_of_natDegree_pos q hq0) hu
    · have hpq : p = q := Polynomial.eq_of_monic_of_associated hp hq ha
      rw [← hpq] at hqLt
      exact (lt_irrefl _ hqLt)

/-- The Boolean irreducibility test for the monic degree-`e` candidate: `e > 0` and there is no
monic divisor of positive degree below `e`. -/
def irreducibleWord (e : ℕ) (bits : Fin e → Bool) : Bool :=
  decide (0 < e) && !hasProperMonicDivisor e bits

/-- Correctness of the irreducibility test: `irreducibleWord e bits` holds exactly when the monic
degree-`e` candidate `primitiveModulusCandidate e bits` is irreducible over `GF(2)`. -/
theorem irreducibleWord_eq_true_iff (e : ℕ) (bits : Fin e → Bool) :
    irreducibleWord e bits = true ↔
      Irreducible (primitiveModulusCandidate e bits) := by
  by_cases he : 0 < e
  · have hcriterion :=
      noProperMonicDivisor_iff_irreducible
        (primitiveModulusCandidate e bits)
        (primitiveModulusCandidate_monic e bits)
        (by rw [primitiveModulusCandidate_natDegree]; exact he)
    have hbad :
        hasProperMonicDivisor e bits = true ↔
          ¬ Irreducible (primitiveModulusCandidate e bits) := by
      constructor
      · intro h hirr
        obtain ⟨q, hq, hqpos, hqlt, hqdiv⟩ :=
          (hasProperMonicDivisor_iff_semantic e bits).mp h
        exact (hcriterion.mpr hirr) q hq hqpos hqlt hqdiv
      · intro hn
        by_contra hnot
        have hall : ∀ q : Polynomial (ZMod 2), q.Monic →
            0 < q.natDegree →
            q.natDegree < (primitiveModulusCandidate e bits).natDegree →
            ¬ q ∣ primitiveModulusCandidate e bits := by
          intro q hq hqpos hqlt hqdiv
          apply hnot
          exact (hasProperMonicDivisor_iff_semantic e bits).mpr
            ⟨q, hq, hqpos, hqlt, hqdiv⟩
        exact hn (hcriterion.mp hall)
    cases htest : hasProperMonicDivisor e bits with
    | false =>
        have hirr : Irreducible (primitiveModulusCandidate e bits) := by
          by_contra hn
          have ht := hbad.mpr hn
          rw [htest] at ht
          cases ht
        simp [irreducibleWord, he, htest, hirr]
    | true =>
        have hn : ¬ Irreducible (primitiveModulusCandidate e bits) :=
          hbad.mp htest
        simp [irreducibleWord, he, htest, hn]
  · have hz : e = 0 := by omega
    subst e
    simp [irreducibleWord, primitiveModulusCandidate]

end
end PCP.HarshaSudan
