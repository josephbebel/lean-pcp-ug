import PCP.BGHSV05.AdditiveFFT.SubspacePolynomial
import Mathlib.Algebra.Polynomial.Expand

/-!
# Sparse support of additive subspace polynomials

In characteristic two, the subspace polynomial of an `i`-dimensional binary span is linearized: its
only possible monomials have exponents `2 ^ j` for `j ≤ i`, so it has at most `i + 1` nonzero
coefficients. This sparsity makes each polynomial division in the monomial-to-novel-basis
conversion `monomialToNovelSharedCircuit` cheap.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- The possible monomial exponents of a binary linearized polynomial of level `i`. -/
def binaryPowerSupport (i : ℕ) : Finset ℕ :=
  (Finset.range (i + 1)).image (fun j => 2 ^ j)

/-- A polynomial has binary-linearized support through level `i`. -/
def IsBinaryLinearizedSupport {F : Type} [Field F]
    (i : ℕ) (p : Polynomial F) : Prop :=
  ∀ k : ℕ, p.coeff k ≠ 0 → ∃ j ≤ i, k = 2 ^ j

/-- The recursively constructed subspace polynomial is binary linearized. -/
theorem additiveSubspacePolynomial_isBinaryLinearizedSupport
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) :
    ∀ i, IsBinaryLinearizedSupport i (additiveSubspacePolynomial v i) := by
  intro i
  induction i with
  | zero =>
      intro k hk
      simp only [additiveSubspacePolynomial, Polynomial.coeff_X] at hk
      refine ⟨0, le_rfl, ?_⟩
      split at hk
      · omega
      · simp_all
  | succ i ih =>
      intro k hk
      let p := additiveSubspacePolynomial v i
      let a := p.eval (v i)
      change (p ^ 2 - Polynomial.C a * p).coeff k ≠ 0 at hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hk
      have hcases : (p ^ 2).coeff k ≠ 0 ∨ a * p.coeff k ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2, sub_zero] at hk
        exact hk rfl
      cases hcases with
      | inl hsquare =>
          rw [← Polynomial.map_frobenius_expand (R := F) 2 p] at hsquare
          simp only [Polynomial.coeff_map] at hsquare
          have hexpand : (Polynomial.expand F 2 p).coeff k ≠ 0 := by
            intro hz
            simp [hz] at hsquare
          rw [Polynomial.coeff_expand (R := F) (by omega) p k] at hexpand
          split at hexpand
          next hdiv =>
            obtain ⟨j, hj, hquot⟩ := ih (k / 2) hexpand
            refine ⟨j + 1, by omega, ?_⟩
            rw [pow_succ, ← hquot]
            omega
          next hnot =>
            simp at hexpand
      | inr hmul =>
          have hpcoeff : p.coeff k ≠ 0 := (mul_ne_zero_iff.mp hmul).2
          obtain ⟨j, hj, hkpow⟩ := ih k hpcoeff
          exact ⟨j, by omega, hkpow⟩

/-- Every nonzero subspace-polynomial coefficient occurs at a binary power. -/
theorem additiveSubspacePolynomial_support_subset_binaryPowerSupport
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) (i : ℕ) :
    (additiveSubspacePolynomial v i).support ⊆ binaryPowerSupport i := by
  intro k hk
  have hkne : (additiveSubspacePolynomial v i).coeff k ≠ 0 := by
    simpa [Polynomial.mem_support_iff] using hk
  obtain ⟨j, hj, hpow⟩ :=
    additiveSubspacePolynomial_isBinaryLinearizedSupport v i k hkne
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hpow.symm⟩

/-- A level-`i` subspace polynomial has at most `i + 1` nonzero monomials. -/
theorem additiveSubspacePolynomial_support_card_le
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) (i : ℕ) :
    (additiveSubspacePolynomial v i).support.card ≤ i + 1 := by
  calc
    _ ≤ (binaryPowerSupport i).card :=
      Finset.card_le_card
        (additiveSubspacePolynomial_support_subset_binaryPowerSupport v i)
    _ ≤ (Finset.range (i + 1)).card := Finset.card_image_le
    _ = i + 1 := Finset.card_range _

/-- The sparse expansion `Sᵢ = ∑_{e ≤ i} (coeff of X^{2^e}) · X^{2^e}` of a subspace polynomial in
characteristic two. -/
theorem additiveSubspacePolynomial_eq_sum_binaryPowers
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) (i : ℕ) :
    additiveSubspacePolynomial v i =
      ∑ e ∈ Finset.range (i + 1),
        Polynomial.C ((additiveSubspacePolynomial v i).coeff (2 ^ e)) *
          Polynomial.X ^ (2 ^ e) := by
  classical
  ext k
  by_cases hk : k ∈ binaryPowerSupport i
  · rw [binaryPowerSupport, Finset.mem_image] at hk
    rcases hk with ⟨e, he, rfl⟩
    simp only [Finset.mem_range] at he
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    omega
  · have hnotSupport : k ∉ (additiveSubspacePolynomial v i).support := by
      intro hsupport
      exact hk (additiveSubspacePolynomial_support_subset_binaryPowerSupport
        v i hsupport)
    have hcoeff : (additiveSubspacePolynomial v i).coeff k = 0 := by
      by_contra hne
      exact hnotSupport (Polynomial.mem_support_iff.mpr hne)
    rw [hcoeff]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have hne : k ≠ 2 ^ e := by
      intro h
      apply hk
      rw [binaryPowerSupport, Finset.mem_image]
      exact ⟨e, he, h.symm⟩
    simp [hne]

end

end
end PCP.BGHSV05
