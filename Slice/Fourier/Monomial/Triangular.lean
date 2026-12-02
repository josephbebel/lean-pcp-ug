import Slice.Fourier.DegreeOne.CenteredIndicators

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Triangular expansion of monomials

Monomials on the slice are not pairwise orthogonal: for example
`⟨ψ_0, ψ_1⟩ = -k(m-k)/(m²(m-1)) ≠ 0` when `0 < k < m`. They are compared instead with indicator
monomials through the triangular expansion of `monomial(I)(S) = ∏_{i ∈ I} (1_{i∈S} - k/m)` in
the indicator products `∏_{i ∈ J} 1_{i∈S}` for `J ⊆ I`, in which the leading term `J = I` has coefficient `1`.

This file proves the expansion (`monomial_expand_triangular`) and the construction of slices
extending a subset while avoiding a set of excluded elements (`exists_slice_extending_subset`).
-/


/-- The centred monomial expands triangularly in indicator monomials:
`monomial I = ∑_{J ⊆ I} c_J • indicatorMonomial J` for some coefficients with `c_I = 1`.

Expanding `∏_{i ∈ I} (1_{i∈S} - k/m)` by distributivity gives `c_J = (-k/m)^{|I \ J|}`. -/
lemma monomial_expand_triangular (m k : ℕ) (I : Finset (Fin m)) :
    ∃ c : Finset (Fin m) → ℝ, c I = 1 ∧
    (monomial I : Slice m k → ℝ) = ∑ J ∈ I.powerset, c J • indicatorMonomial J := by
  -- `c(J) = (-k/m)^{|I \ J|}` for `J ⊆ I`.
  let c : Finset (Fin m) → ℝ := fun J =>
    if J ⊆ I then (-(k : ℝ) / m) ^ (I \ J).card else 0
  use c
  constructor
  · simp only [c, Finset.Subset.refl, ↓reduceIte, Finset.sdiff_self, Finset.card_empty, pow_zero]
  · ext S
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Expand `∏_{i ∈ I} (1_{i ∈ S} + (-k/m))` with `Finset.prod_add`.
    unfold monomial centeredCoordIndicator coordIndicator
    conv_lhs => rw [show (fun i => (if i ∈ S.val then 1 else 0) - (k : ℝ) / m) =
        (fun i => (if i ∈ S.val then (1 : ℝ) else 0) + (-(k : ℝ) / m)) by ext i; ring]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [Finset.mem_powerset] at hJ
    -- `∏_{i∈J} 1_{i ∈ S} = indicatorMonomial J S`.
    have h_indicator_prod : ∏ i ∈ J, (if i ∈ S.val then (1 : ℝ) else 0) =
        indicatorMonomial J S := by
      unfold indicatorMonomial
      by_cases hJS : J ⊆ S.val
      · simp only [hJS, ↓reduceIte]
        apply Finset.prod_eq_one
        intro i hi
        simp only [hJS hi, ↓reduceIte]
      · simp only [hJS, ↓reduceIte]
        simp only [Finset.subset_iff, not_forall] at hJS
        obtain ⟨i, hi_in_J, hi_not_in_S⟩ := hJS
        apply Finset.prod_eq_zero hi_in_J
        simp only [hi_not_in_S, ↓reduceIte]
    rw [h_indicator_prod]
    rw [Finset.prod_const]
    simp only [c, hJ, ↓reduceIte]
    ring

/-- A `d`-subset `I` (with `d ≤ k < m`) extends to a slice `S ⊇ I` disjoint from any set `bad`
of fewer than `m - k` elements disjoint from `I`: the complement of `I ∪ bad` has at least
`m - d - |bad| ≥ k - d` elements. -/
lemma exists_slice_extending_subset (m k d : ℕ) (_hk : 0 < k) (hkm : k < m) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d) (bad : Finset (Fin m))
    (hbad_card : bad.card < m - k) (hbad_disj : Disjoint I bad) :
    ∃ S : Slice m k, I ⊆ S.val ∧ Disjoint S.val bad := by
  classical
  -- Choose `k - d` elements of `[m] \ (I ∪ bad)`.
  let complement_I := (Finset.univ : Finset (Fin m)) \ I
  let available := complement_I \ bad
  have h_comp_card : complement_I.card = m - d := by
    simp only [complement_I, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin, hI]
  have h_avail_card : available.card ≥ m - d - bad.card := by
    simp only [available]
    have h1 : (complement_I \ bad).card = complement_I.card - (bad ∩ complement_I).card :=
      Finset.card_sdiff
    have h2 : (bad ∩ complement_I).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have h_need : k - d ≤ available.card := by
    calc k - d ≤ m - d - bad.card := by omega
         _ ≤ available.card := h_avail_card
  obtain ⟨extra, h_extra_sub, h_extra_card⟩ := Finset.exists_subset_card_eq h_need
  let S_val := I ∪ extra
  have h_disj_I_extra : Disjoint I extra := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [← hab] at hb
    have hb' := h_extra_sub hb
    simp only [available, complement_I, Finset.mem_sdiff, Finset.mem_univ, true_and] at hb'
    exact hb'.1 ha
  have hS_card : S_val.card = k := by
    rw [Finset.card_union_of_disjoint h_disj_I_extra, hI, h_extra_card]
    omega
  refine ⟨⟨S_val, hS_card⟩, ?_, ?_⟩
  · exact Finset.subset_union_left
  · rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [← hab] at hb
    simp only [S_val, Finset.mem_union] at ha
    rcases ha with ha_I | ha_extra
    · exact Finset.disjoint_left.mp hbad_disj ha_I hb
    · have ha' := h_extra_sub ha_extra
      simp only [available, complement_I, Finset.mem_sdiff] at ha'
      exact ha'.2 hb


end Slice.Fourier
