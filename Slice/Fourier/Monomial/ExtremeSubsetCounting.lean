import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Extreme subsets in large-extras slices

Let `I` be a `d`-subset all of whose elements are `≤ m-k+d-1`, and `S ⊇ I` a slice whose other
elements (the extras) are all `≥ m-k+d`. This file shows that every extreme `d`-subset `J ⊆ S`
(`isExtremeSubset`, from `Slice.Fourier.Monomial.ExtremeSubsets`) has its small part inside `I`,
its large part inside the extras, and meets both; and that two such `J` with the same large part
have the same elements outside `I`.
-/

namespace Slice.Fourier

/-- **Extreme subsets in large-extras slices.** Let `S` be a slice containing `I`, where every
element of `I` is `≤ m-k+d-1` and every element of `S \ I` is `≥ m-k+d`, and assume
`k - d ≤ m - k + d`. Then every extreme `d`-subset `J ⊆ S` satisfies:

1. the small part of `J` (elements `< k-d`) is contained in `I`;
2. the large part of `J` (elements `≥ m-k+d`) is contained in `S \ I`;
3. `J ∩ I` and `J \ I` are both nonempty. -/
lemma extreme_in_large_extras_slice_structure {m k d : ℕ}
    (hkm : k < m) (hd : d ≤ min k (m - k)) (h_sep : k - d ≤ m - k + d)
    (I : Finset (Fin m)) (hI_card : I.card = d)
    (hI_large_extras : ∀ x ∈ I, x.val ≤ m - k + d - 1)
    (S : Slice m k)
    (h_extras_large : ∀ x ∈ S.val, x ∉ I → x.val ≥ m - k + d)
    (J : Finset (Fin m)) (hJ_card : J.card = d)
    (hJ_sub : J ⊆ S.val)
    (hJ_extreme : isExtremeSubset m k d J):
    -- The small part of J comes from I
    smallPart m k d J ⊆ I ∧
    -- The large part of J comes from the extras (S \ I)
    largePart m k d J ⊆ S.val \ I ∧
    -- J intersects I (has small elements that must come from I)
    (J ∩ I).Nonempty ∧
    -- J intersects the extras (has large elements that must come from extras)
    (J \ I).Nonempty := by
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  have hdmk : d ≤ m - k := le_trans hd (Nat.min_le_right k (m - k))

  have hJ_has_small := extreme_has_small_part J hJ_extreme
  have hJ_has_large := extreme_has_large_part J hJ_extreme

  -- The small part of `J` lies in `I`.
  have h_small_in_I : smallPart m k d J ⊆ I := by
    intro x hx
    simp only [smallPart, Finset.mem_filter] at hx
    have hx_in_J := hx.1
    have hx_small : x.val < k - d := hx.2
    have hx_in_S := hJ_sub hx_in_J
    -- An element outside `I` would be `≥ m - k + d > k - d`.
    by_contra hx_not_in_I
    have hx_large := h_extras_large x hx_in_S hx_not_in_I
    omega

  -- The large part of `J` lies in `S \ I`.
  have h_large_in_extras : largePart m k d J ⊆ S.val \ I := by
    intro x hx
    simp only [largePart, Finset.mem_filter] at hx
    have hx_in_J := hx.1
    have hx_large : x.val ≥ m - k + d := hx.2
    have hx_in_S := hJ_sub hx_in_J
    rw [Finset.mem_sdiff]
    refine ⟨hx_in_S, ?_⟩
    -- x.val ≥ m - k + d, but all elements of I have value ≤ m - k + d - 1
    intro hx_in_I
    have hx_bound := hI_large_extras x hx_in_I
    omega

  -- `J ∩ I` contains the small part of `J`.
  have h_J_inter_I_ne : (J ∩ I).Nonempty := by
    obtain ⟨x, hx⟩ := hJ_has_small
    have hx_in_I := h_small_in_I hx
    have hx_in_J : x ∈ J := (Finset.mem_filter.mp hx).1
    exact ⟨x, Finset.mem_inter.mpr ⟨hx_in_J, hx_in_I⟩⟩

  -- `J \ I` contains the large part of `J`.
  have h_J_minus_I_ne : (J \ I).Nonempty := by
    obtain ⟨x, hx⟩ := hJ_has_large
    have hx_in_extras := h_large_in_extras hx
    have hx_in_J : x ∈ J := (Finset.mem_filter.mp hx).1
    rw [Finset.mem_sdiff] at hx_in_extras
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx_in_J, hx_in_extras.2⟩⟩

  exact ⟨h_small_in_I, h_large_in_extras, h_J_inter_I_ne, h_J_minus_I_ne⟩

/-- In a large-extras slice `S ⊇ I` as in `extreme_in_large_extras_slice_structure`, every
extreme `d`-subset `J ⊆ S` has an element outside `I`. -/
lemma extreme_count_in_large_extras_slice {m k d : ℕ}
    (hkm : k < m) (hd : d ≤ min k (m - k)) (h_sep : k - d ≤ m - k + d)
    (I : Finset (Fin m)) (hI_card : I.card = d)
    (hI_large_extras : ∀ x ∈ I, x.val ≤ m - k + d - 1)
    (S : Slice m k)
    (h_extras_large : ∀ x ∈ S.val, x ∉ I → x.val ≥ m - k + d)
    (extreme_set : Finset {J : Finset (Fin m) // J.card = d})
    (h_extreme : ∀ J ∈ extreme_set, isExtremeSubset m k d J.val)
    (h_in_S : ∀ J ∈ extreme_set, J.val ⊆ S.val) :
    ∀ J ∈ extreme_set, (J.val \ I).Nonempty := by
  intro J hJ
  have hJ_extreme := h_extreme J hJ
  have hJ_sub := h_in_S J hJ
  have hJ_nonempty : J.val.Nonempty := by
    obtain ⟨x, hx⟩ := extreme_has_small_part J.val hJ_extreme
    exact ⟨x, (Finset.mem_filter.mp hx).1⟩
  exact (extreme_in_large_extras_slice_structure hkm hd h_sep I hI_card hI_large_extras
    S h_extras_large J.val J.prop hJ_sub hJ_extreme).2.2.2

/-- In a large-extras slice `S ⊇ I` as in `extreme_in_large_extras_slice_structure`, two extreme
`d`-subsets `J₁, J₂ ⊆ S` with the same large part satisfy `J₁ \ I = J₂ \ I`: for such subsets the
large part is exactly `J \ I`. -/
lemma extreme_in_slice_same_extras_structure {m k d : ℕ}
    (hkm : k < m) (hd : d ≤ min k (m - k)) (h_sep : k - d ≤ m - k + d)
    (I : Finset (Fin m)) (hI_card : I.card = d)
    (hI_large_extras : ∀ x ∈ I, x.val ≤ m - k + d - 1)
    (S : Slice m k)
    (h_extras_large : ∀ x ∈ S.val, x ∉ I → x.val ≥ m - k + d)
    (J₁ J₂ : Finset (Fin m))
    (hJ₁_card : J₁.card = d) (hJ₂_card : J₂.card = d)
    (hJ₁_sub : J₁ ⊆ S.val) (hJ₂_sub : J₂ ⊆ S.val)
    (hJ₁_extreme : isExtremeSubset m k d J₁) (hJ₂_extreme : isExtremeSubset m k d J₂) :
    largePart m k d J₁ = largePart m k d J₂ →
    J₁ \ I = J₂ \ I := by
  intro h_same_large
  have h₁ := extreme_in_large_extras_slice_structure hkm hd h_sep I hI_card hI_large_extras
    S h_extras_large J₁ hJ₁_card hJ₁_sub hJ₁_extreme
  have h₂ := extreme_in_large_extras_slice_structure hkm hd h_sep I hI_card hI_large_extras
    S h_extras_large J₂ hJ₂_card hJ₂_sub hJ₂_extreme
  -- For extreme `J ⊆ S`, `largePart J = J \ I`: an element of `J` outside `I` is an extra,
  -- hence `≥ m - k + d`.
  ext x
  rw [Finset.mem_sdiff, Finset.mem_sdiff]
  constructor
  · intro ⟨hx_J1, hx_not_I⟩
    have hx_in_S := hJ₁_sub hx_J1
    have hx_large := h_extras_large x hx_in_S hx_not_I
    have hx_in_large₁ : x ∈ largePart m k d J₁ := by
      simp only [largePart, Finset.mem_filter]
      exact ⟨hx_J1, hx_large⟩
    rw [h_same_large] at hx_in_large₁
    simp only [largePart, Finset.mem_filter] at hx_in_large₁
    exact ⟨hx_in_large₁.1, hx_not_I⟩
  · intro ⟨hx_J2, hx_not_I⟩
    have hx_in_S := hJ₂_sub hx_J2
    have hx_large := h_extras_large x hx_in_S hx_not_I
    have hx_in_large₂ : x ∈ largePart m k d J₂ := by
      simp only [largePart, Finset.mem_filter]
      exact ⟨hx_J2, hx_large⟩
    rw [← h_same_large] at hx_in_large₂
    simp only [largePart, Finset.mem_filter] at hx_in_large₂
    exact ⟨hx_in_large₂.1, hx_not_I⟩
end Slice.Fourier
