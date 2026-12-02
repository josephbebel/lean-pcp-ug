import Slice.Fourier.DegreeOne.DimensionFormulas

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Polynomial filtration

The filtration `polyFilt m k d` of functions on the slice `Slice m k` by degree: the span of
the monomials `x_I = ∏_{i ∈ I} x_i` with `|I| ≤ d`. This file proves that it is monotone in `d`,
that `polyFilt 0` is the constants (of dimension `1` for `0 < k < m`), and that
`polyFilt (d+1) = polyFilt d ⊔ degreeSubspace (d+1)`. The filtration underlies the dimension
identity `dim E_d = C(m,d) - C(m,d-1)` for the Johnson eigenspaces.
-/

/-- The polynomial filtration: the span of all monomials `x_I` with `|I| ≤ d`. -/
noncomputable def polyFilt (m k d : ℕ) : Submodule ℝ (Slice m k → ℝ) :=
  Submodule.span ℝ { f | ∃ I : Finset (Fin m), I.card ≤ d ∧ f = monomial I }

/-- The degree-`d` subspace is contained in the filtration at level `d`. -/
lemma degreeSubspace_le_polyFilt (m k d : ℕ) : degreeSubspace m k d ≤ polyFilt m k d := by
  unfold degreeSubspace polyFilt
  apply Submodule.span_mono
  intro f hf
  obtain ⟨I, hI_card, hf_eq⟩ := hf
  exact ⟨I, le_of_eq hI_card, hf_eq⟩

/-- The polynomial filtration is monotone in degree. -/
lemma polyFilt_mono (m k d : ℕ) : polyFilt m k d ≤ polyFilt m k (d + 1) := by
  unfold polyFilt
  apply Submodule.span_mono
  intro f ⟨I, hI_card, hf_eq⟩
  exact ⟨I, Nat.le_succ_of_le hI_card, hf_eq⟩

/-- The filtration at level 0 is the span of the constant function `1` (the empty monomial). -/
lemma polyFilt_zero (m k : ℕ) :
    polyFilt m k 0 = Submodule.span ℝ {fun _ : Slice m k => (1 : ℝ)} := by
  unfold polyFilt
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨I, hI_card, hf_eq⟩
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hI_card)
    rw [hf_eq, hI_empty, monomial_empty]
  · intro hf
    exact ⟨∅, le_refl 0, by rw [hf, monomial_empty]⟩

/-- The filtration at level `d + 1` is the sup of the filtration at level `d` and the
degree-`(d + 1)` subspace. -/
lemma polyFilt_succ (m k d : ℕ) :
    polyFilt m k (d + 1) = polyFilt m k d ⊔ degreeSubspace m k (d + 1) := by
  apply le_antisymm
  · -- `polyFilt (d+1) ≤ polyFilt d ⊔ degreeSubspace (d+1)`.
    unfold polyFilt degreeSubspace
    rw [Submodule.span_le]
    intro f ⟨I, hI_card, hf_eq⟩
    by_cases h : I.card ≤ d
    · -- `|I| ≤ d`.
      apply Submodule.mem_sup_left
      apply Submodule.subset_span
      exact ⟨I, h, hf_eq⟩
    · -- `|I| = d + 1`.
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      have hI_eq : I.card = d + 1 := by omega
      exact ⟨I, hI_eq, hf_eq⟩
  · -- `polyFilt d ⊔ degreeSubspace (d+1) ≤ polyFilt (d+1)`.
    apply sup_le
    · exact polyFilt_mono m k d
    · exact degreeSubspace_le_polyFilt m k (d + 1)

/-- The set of monomials `x_I` with `|I| ≤ d`, which spans `polyFilt m k d` (it is a spanning set,
not in general linearly independent). -/
def polyFiltBasis (m k d : ℕ) : Set (Slice m k → ℝ) :=
  Set.range (fun I : {I : Finset (Fin m) // I.card ≤ d} => monomial I.val)

lemma polyFilt_eq_span_basis (m k d : ℕ) :
    polyFilt m k d = Submodule.span ℝ (polyFiltBasis m k d) := by
  unfold polyFilt polyFiltBasis
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  constructor
  · intro ⟨I, hI_card, hf_eq⟩; exact ⟨I, hI_card, hf_eq.symm⟩
  · intro ⟨I, hI_card, hf_eq⟩; exact ⟨I, hI_card, hf_eq.symm⟩

/-- The polynomial filtration is monotone in the degree. -/
lemma polyFilt_le_of_le (m k : ℕ) {a b : ℕ} (h : a ≤ b) : polyFilt m k a ≤ polyFilt m k b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (polyFilt_mono m k _)

/-- For `0 < k < m`, `polyFilt m k 0` has dimension 1. -/
lemma finrank_polyFilt_zero (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    Module.finrank ℝ (polyFilt m k 0) = 1 := by
  rw [polyFilt_zero]
  have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
  exact finrank_span_singleton (one_fun_ne_zero m k)



end Slice.Fourier
