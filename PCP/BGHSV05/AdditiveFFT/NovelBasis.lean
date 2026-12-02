import PCP.BGHSV05.AdditiveFFT.SubspacePolynomial
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Data.Nat.BitIndices

/-!
# The additive novel polynomial basis

Products of the binary subspace polynomials indexed by the nonzero bits of `k` form a monic
polynomial of degree exactly `k`.  Consequently these products are a basis of the polynomial
ring, and bounding a polynomial's degree is exactly the condition that its novel-basis
coordinates vanish above the bound.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- The `k`th novel-basis polynomial, formed from the subspace polynomials at the set bits of
`k`. -/
noncomputable def additiveNovelPolynomial {F : Type} [Field F]
    (v : ℕ → F) (k : ℕ) : Polynomial F :=
  (k.bitIndices.map (fun i => additiveSubspacePolynomial v i)).prod

/-- The `k`th novel polynomial is monic of degree exactly `k`. -/
theorem additiveNovelPolynomial_isMonicOfDegree
    {F : Type} [Field F] (v : ℕ → F) (k : ℕ) :
    (additiveNovelPolynomial v k).IsMonicOfDegree k := by
  have hprod : ∀ l : List ℕ,
      ((l.map (fun i => additiveSubspacePolynomial v i)).prod).IsMonicOfDegree
        (l.map (fun i => 2 ^ i)).sum := by
    intro l
    induction l with
    | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil]
        simpa only [pow_zero] using
          (Polynomial.isMonicOfDegree_X_pow F 0)
    | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact (additiveSubspacePolynomial_isMonicOfDegree v i).mul ih
  rw [additiveNovelPolynomial]
  simpa only [Nat.sum_map_two_pow_bitIndices] using hprod k.bitIndices

/-- The novel polynomials packaged as a degree-indexed polynomial sequence. -/
noncomputable def additiveNovelSequence {F : Type} [Field F]
    (v : ℕ → F) : Polynomial.Sequence F where
  elems' := additiveNovelPolynomial v
  degree_eq' k := by
    have h := additiveNovelPolynomial_isMonicOfDegree v k
    rw [Polynomial.degree_eq_natDegree h.ne_zero, h.natDegree_eq]

private theorem additiveNovelLeadingCoeff_isUnit
    {F : Type} [Field F] (v : ℕ → F) (k : ℕ) :
    IsUnit ((additiveNovelSequence v k).leadingCoeff) := by
  change IsUnit ((additiveNovelPolynomial v k).leadingCoeff)
  rw [(additiveNovelPolynomial_isMonicOfDegree v k).monic.leadingCoeff]
  exact isUnit_one

/-- The polynomial basis whose `k`th vector is the `k`th additive novel polynomial. -/
noncomputable def additiveNovelBasis {F : Type} [Field F]
    (v : ℕ → F) : Module.Basis ℕ F (Polynomial F) :=
  (additiveNovelSequence v).basis (additiveNovelLeadingCoeff_isUnit v)

theorem additiveNovelBasis_apply
    {F : Type} [Field F] (v : ℕ → F) (k : ℕ) :
    additiveNovelBasis v k = additiveNovelPolynomial v k := by
  rw [additiveNovelBasis, Polynomial.Sequence.basis_eq_self]
  rfl

/-- Novel-basis support through `d` is equivalent to monomial degree at most `d`. -/
theorem additiveNovelBasis_repr_support_subset_Iic_iff_natDegree_le
    {F : Type} [Field F] (v : ℕ → F) (p : Polynomial F) (d : ℕ) :
    ↑((additiveNovelBasis v).repr p).support ⊆ Set.Iic d ↔ p.natDegree ≤ d := by
  rw [← (additiveNovelBasis v).mem_span_image]
  have himage :
      (additiveNovelBasis v : ℕ → Polynomial F) '' Set.Iic d =
        (additiveNovelSequence v : ℕ → Polynomial F) '' Set.Iic d := by
    ext q
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, by rw [additiveNovelBasis_apply]; rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, by rw [additiveNovelBasis_apply]; rfl⟩
  rw [himage]
  rw [Polynomial.Sequence.span_degreeLE (additiveNovelSequence v)
    (fun i hi => additiveNovelLeadingCoeff_isUnit v i)]
  rw [Polynomial.mem_degreeLE]
  exact Polynomial.natDegree_le_iff_degree_le.symm

end

end
end PCP.BGHSV05
