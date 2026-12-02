import PCP.BenSassonSudan.DeBruijn.Embedding
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Finite-field choices for the wrapped de Bruijn embedding

Proposition 5.11 of the full version of Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and
Query Complexity*, chooses a primitive polynomial `S` over `GF(2)` and an irreducible quotient
polynomial `q`. The embedding itself is in `PCP.BenSassonSudan.DeBruijn.Embedding`; this file
proves that both polynomials exist for every positive degree (`exists_primitivePolynomial`,
`exists_irreduciblePolynomial`).

The conference version's nine-map optimization is not formalized; these choices serve the
ten-query construction of the full version. The SAT-to-coloring routing is in
`PCP.BenSassonSudan.Theorem9.CnfEmbedding`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open Polynomial

/-- Every positive degree `s` has a primitive polynomial over `GF(2)`: a monic irreducible `S` of
degree `s` whose root has multiplicative order exactly `2^s - 1` (`PrimitivePolynomial`). This is
the period used in the corrected form of Proposition 5.11 (`ERRATA.md` E147). -/
theorem exists_primitivePolynomial (s : ℕ) (hs : 0 < s) :
    ∃ S : Polynomial (ZMod 2), PrimitivePolynomial s S := by
  let E := GaloisField 2 s
  let F := ZMod 2
  let : Fintype E := Fintype.ofFinite E
  let : FiniteDimensional F E := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  let K : IntermediateField F E := IntermediateField.adjoin F {(g : E)}
  have htop : K = (⊤ : IntermediateField F E) := by
    apply top_unique
    intro x hx
    by_cases hzero : x = 0
    · rw [hzero]
      exact K.zero_mem
    · obtain ⟨n, hn⟩ :=
        (Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hzero)))
      have hxeq : x = (g : E) ^ n := by
        norm_cast
        rw [hn, Units.val_mk0]
      rw [hxeq]
      have hgmem : (g : E) ∈ K := by
        simpa [K] using
          (IntermediateField.subset_adjoin F ({(g : E)} : Set E) (by simp))
      exact zpow_mem hgmem n
  let S : Polynomial F := minpoly F (g : E)
  have hαint : IsIntegral F (g : E) := Algebra.IsIntegral.isIntegral (g : E)
  have hfin : Module.finrank F E = s := by
    dsimp [F, E]
    exact GaloisField.finrank 2 hs.ne'
  have hSdeg : S.natDegree = s := by
    have hdegfull : S.natDegree = Module.finrank F E := by
      apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : E)).mp
      simpa [S, K] using htop
    exact hdegfull.trans hfin
  have hcard : Fintype.card E = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 s hs.ne']
  have hpow : (g : E) ^ (2 ^ s - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (g : E) (Units.ne_zero g)
  have hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1) := by
    apply (minpoly.dvd_iff).2
    simp [Polynomial.aeval_def, hpow]
  have hno : ∀ d : ℕ, 0 < d → d < 2 ^ s - 1 →
      ¬S ∣ (Polynomial.X ^ d - 1) := by
    intro d hd hdl hdiv
    have hroot : (g : E) ^ d = 1 := by
      have hz :=
        (minpoly.dvd_iff.mp
          (show minpoly F (g : E) ∣ Polynomial.X ^ d - 1 by
            simpa [S] using hdiv))
      apply sub_eq_zero.mp
      simpa [Polynomial.aeval_def] using hz
    have hunit : g ^ d = 1 := by
      apply Units.ext
      simpa using hroot
    have hord : orderOf g = 2 ^ s - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg,
        Nat.card_units, GaloisField.card 2 s hs.ne']
    have hdl' : 2 ^ s - 1 ∣ d := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hunit
    exact (Nat.not_dvd_of_pos_of_lt hd hdl) hdl'
  exact ⟨S, minpoly.monic hαint, hSdeg, minpoly.irreducible hαint, hperiod, hno⟩

/-- Every positive extension degree has a monic irreducible modulus of that
degree over `GF(2)`. -/
theorem exists_irreduciblePolynomial (ell : ℕ) (hell : 0 < ell) :
    ∃ q : Polynomial (ZMod 2), q.Monic ∧ q.natDegree = ell ∧ Irreducible q := by
  let E := GaloisField 2 ell
  let F := ZMod 2
  let : Fintype E := Fintype.ofFinite E
  let : FiniteDimensional F E := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F E
  let q : Polynomial F := minpoly F α
  have hαint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hfin : Module.finrank F E = ell := by
    dsimp [F, E]
    exact GaloisField.finrank 2 hell.ne'
  have hdegfull : q.natDegree = Module.finrank F E := by
    apply (Field.primitive_element_iff_minpoly_natDegree_eq F α).mp
    simpa [q] using hα
  have hdeg : q.natDegree = ell := hdegfull.trans hfin
  exact ⟨q, minpoly.monic hαint, hdeg, minpoly.irreducible hαint⟩

end
end
end PCP.BenSassonSudan
