import Slice.Fourier.InnerProduct

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Eigenvalues of the Johnson walk

The eigenvalues `λ_s` of the down-up Johnson walk on the slice `Ω(n,r)` (subsets of size `r` of
an `n`-element set), the constant eigenvector, the annihilating polynomial `∏_s (X - λ_s)`, and
the spectral decomposition `P = ∑_s λ_s π_s`, where `π_s` is the Lagrange basis polynomial
`lagrangeProj` at the node `λ_s` evaluated at the operator `P = markovOpLinear`.

## Eigenvalues
-/

/-- The eigenvalue `λ_s` of the Johnson walk on `Ω(n,r)`; an abbreviation for `lambdaDeg`. -/
abbrev eigenval (n r s : ℕ) : ℝ := lambdaDeg n r s

omit [DecidableEq (Fin n)] in
/-- The degree-0 eigenvalue is `1`. -/
lemma eigenval_zero_eq_one :
    eigenval n r 0 = 1 := by
  unfold eigenval lambdaDeg
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_sub, sub_zero, zero_div, sub_zero]

omit [DecidableEq (Fin n)] in
/-- The degree-1 eigenvalue equals `lambda1` from `Slice.Profile.PsiEigen`. -/
lemma eigenval_one_eq_lambda1 (_hr : 0 < r) (_hrn : r < n) :
    eigenval n r 1 = lambda1 n r := by
  unfold eigenval lambdaDeg lambda1
  simp only [Nat.cast_one, mul_one, one_mul]
  ring_nf

/-! ## Spectral properties -/

/-- Nonzero constant functions are eigenvectors of `markovOpLinear` with eigenvalue `1 = λ_0`. -/
lemma constant_isEigenvector (hm : 0 < m) (hmn : m < n) (c : ℝ) (hc : c ≠ 0) :
    Module.End.HasEigenvector (@markovOpLinear n m _) 1 (fun _ => c) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    ext S
    simp only [markovOpLinear, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
    simp only [Finset.sum_const, Finset.card_attach]
    have h_card : (transitions S).card = m * (n - m) := card_transitions S
    rw [h_card, nsmul_eq_mul]
    have h_sub : (n : ℝ) - m = (n - m : ℕ) := (Nat.cast_sub (Nat.le_of_lt hmn)).symm
    rw [h_sub]
    have h_pos : 0 < n - m := Nat.sub_pos_of_lt hmn
    have h_nonzero : ((n - m : ℕ) : ℝ) ≠ 0 := by
      norm_cast
      exact ne_of_gt h_pos
    field_simp [h_nonzero]
    norm_cast
  · intro h
    have h_nonempty : Nonempty (Slice n m) := by
      have h_card : 0 < Fintype.card (Slice n m) := card_slice_pos hmn.le
      exact Fintype.card_pos_iff.mp h_card
    obtain ⟨S⟩ := h_nonempty
    have : (fun _ : Slice n m => c) S = 0 := congr_fun h S
    simp at this
    exact hc this

/-- `λ_0 = 1` is an eigenvalue of `markovOpLinear`. -/
lemma hasEigenvalue_eigenval_zero (hm : 0 < m) (hmn : m < n) :
    Module.End.HasEigenvalue (@markovOpLinear n m _) (eigenval n m 0) := by
  rw [eigenval_zero_eq_one]
  exact Module.End.hasEigenvalue_of_hasEigenvector (constant_isEigenvector hm hmn 1 one_ne_zero)

/-! ## Polynomial functional calculus -/

/-- The annihilating polynomial `A(X) = ∏_{s=0}^{maxDeg n r} (X - λ_s)`, whose roots are the
eigenvalues of the Johnson walk. -/
def annihilatingPoly (n r : ℕ) : Polynomial ℝ :=
  ∏ s ∈ Finset.range (maxDeg n r + 1), (Polynomial.X - Polynomial.C (eigenval n r s))

omit [DecidableEq (Fin n)] in
/-- The annihilating polynomial vanishes at each eigenvalue. -/
lemma annihilatingPoly_eval_zero (e : ℕ) (he : e ≤ maxDeg n r) :
    Polynomial.eval (eigenval n r e) (annihilatingPoly n r) = 0 := by
  unfold annihilatingPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le he)
  · simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

omit [DecidableEq (Fin n)] in
/-- If `p` vanishes at every eigenvalue `λ_e` (`e ≤ maxDeg n r`), then so does
`p * lagrangeProj n r s`. -/
lemma vanish_mul_lagrange (p : Polynomial ℝ) (s : ℕ)
    (h_vanish : ∀ e : ℕ, e ≤ maxDeg n r → Polynomial.eval (eigenval n r e) p = 0) :
    ∀ e : ℕ, e ≤ maxDeg n r → Polynomial.eval (eigenval n r e) (p * lagrangeProj n r s) = 0 := by
  intro e he
  rw [Polynomial.eval_mul, h_vanish e he, zero_mul]

omit [DecidableEq (Fin n)] in
/-- The eigenvalues `λ_s` are pairwise distinct for `s ≤ maxDeg n r`. -/
lemma eigenval_injOn (hr : 0 < r) (hrn : r < n) :
    Set.InjOn (eigenval n r) (Finset.range (maxDeg n r + 1) : Set ℕ) := by
  intros s hs t ht h_eq
  by_contra hne
  have hs_le : s ≤ maxDeg n r := by have := Finset.mem_range.mp (Finset.mem_coe.mp hs); omega
  have ht_le : t ≤ maxDeg n r := by have := Finset.mem_range.mp (Finset.mem_coe.mp ht); omega
  exact lambdaDeg_distinct hr hrn s t hne hs_le ht_le h_eq

omit [DecidableEq (Fin n)] in
/-- The Lagrange interpolant of the eigenvalue function at the eigenvalue nodes is `X`:
`∑_s λ_s L_s = X`. -/
lemma interpolate_eigenval_eq_X (hr : 0 < r) (hrn : r < n) :
    Lagrange.interpolate (Finset.range (maxDeg n r + 1)) (eigenval n r) (eigenval n r) =
    Polynomial.X := by
  have h_inj := eigenval_injOn hr hrn
  have h_nonempty : (Finset.range (maxDeg n r + 1)).Nonempty := by
    rw [Finset.nonempty_range_iff]; omega
  have h_maxDeg_pos : 0 < maxDeg n r := by
    unfold maxDeg
    have h1 : 0 < r := hr
    have h2 : 0 < n - r := Nat.sub_pos_of_lt hrn
    exact Nat.lt_min.mpr ⟨h1, h2⟩
  have h_card : 1 < (Finset.range (maxDeg n r + 1)).card := by
    rw [Finset.card_range]; omega
  -- `X` has degree `1`, below the number `maxDeg + 1` of nodes, and `X(λ_e) = λ_e`.
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact h_inj
  · simp only [Polynomial.degree_X, Finset.card_range]
    exact WithBot.coe_lt_coe.mpr (by omega : 1 < maxDeg n r + 1)
  · intro e he
    simp only [Polynomial.eval_X]

omit [DecidableEq (Fin n)] in
/-- `∑_s C(λ_s) * lagrangeProj n r s = X` as polynomials. -/
lemma eigenval_lagrangeProj_sum_eq_X (hr : 0 < r) (hrn : r < n) :
    ∑ s ∈ Finset.range (maxDeg n r + 1),
      Polynomial.C (eigenval n r s) * lagrangeProj n r s = Polynomial.X := by
  have h := interpolate_eigenval_eq_X hr hrn
  simp only [Lagrange.interpolate_apply, lagrangeProj] at h ⊢
  exact h

/-- The spectral decomposition `P = ∑_s λ_s π_s` of the Johnson walk operator
`P = markovOpLinear`, where `π_s = aeval P (lagrangeProj n m s)`. It follows from
`∑_s λ_s L_s = X` by evaluating at `P`. -/
lemma spectral_decomposition (hm : 0 < m) (hmn : m < n) :
    ∑ s ∈ Finset.range (maxDeg n m + 1),
      (eigenval n m s) • Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) =
    @markovOpLinear n m _ := by
  have h := eigenval_lagrangeProj_sum_eq_X hm hmn
  calc ∑ s ∈ Finset.range (maxDeg n m + 1),
         (eigenval n m s) • Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s)
      = ∑ s ∈ Finset.range (maxDeg n m + 1),
          Polynomial.aeval (@markovOpLinear n m _) (Polynomial.C (eigenval n m s) * lagrangeProj n m s) := by
        congr 1; ext s
        rw [Polynomial.aeval_mul, Polynomial.aeval_C]
        rfl
    _ = Polynomial.aeval (@markovOpLinear n m _)
          (∑ s ∈ Finset.range (maxDeg n m + 1), Polynomial.C (eigenval n m s) * lagrangeProj n m s) := by
        rw [map_sum]
    _ = Polynomial.aeval (@markovOpLinear n m _) Polynomial.X := by rw [h]
    _ = markovOpLinear := Polynomial.aeval_X _


end Slice.Fourier
