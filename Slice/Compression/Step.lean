import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Finset.Image
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fintype.Powerset
import Slice.Basic
import Slice.Compression.Canonical

/-!
# The `(i,j)`-compression of a family of slices

The compression step `compressStep i j hij U`, its description as the image of `U` under
`compressFn`, and the fact that it preserves the cardinality of `U`.
-/

noncomputable section

namespace Slice

variable [DecidableEq (Fin n)]
/-- A single `(i,j)`-compression step applied to a family `U` of `m`-subsets.

Each slice `S ∈ U` is replaced by `Slice.shift i j hij S` (which replaces `j` by `i` when
`j ∈ S` and `i ∉ S`), except that `S` is kept when its shift already lies in `U`. The result
contains exactly `|U|` slices (see `card_compressStep`), and repeated compression moves the
family toward a left-compressed form.

This is the standard shifting operation of extremal set theory. -/
def compressStep (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) : Finset (Slice n m) :=
  (U.image fun S => Slice.shift i j hij S) ∪
    (U.filter fun S => Slice.shift i j hij S ∈ U)

/-- `compressStep i j hij U` is the image of `U` under `compressFn i j hij U`. -/
lemma compressStep_eq_image (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) :
    compressStep i j hij U
      = U.image (fun S => compressFn i j hij U S) := by
  classical
  ext T; constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_image.mp h with ⟨S, hSU, rfl⟩
      by_cases hx :
          Slice.shift i j hij S ∈ U
      · refine Finset.mem_image.mpr ?_
        refine ⟨Slice.shift i j hij S, ?_, ?_⟩
        · exact hx
        · simp [compressFn, Slice.shift_idem, hx]
      · refine Finset.mem_image.mpr ?_
        refine ⟨S, hSU, ?_⟩
        simp [compressFn, hx]
    · rcases Finset.mem_filter.mp h with ⟨hSU, hx⟩
      refine Finset.mem_image.mpr ?_
      refine ⟨T, hSU, ?_⟩
      have hx' :
          Slice.shift i j hij T ∈ U := hx
      simp [compressFn, hx']
  · intro h
    rcases Finset.mem_image.mp h with ⟨S, hSU, hT⟩
    by_cases hx :
        Slice.shift i j hij S ∈ U
    ·
      have hT' : S = T := by simpa [compressFn, hx] using hT
      subst hT'
      refine Finset.mem_union.mpr ?_
      exact Or.inr (by
        simp [Finset.mem_filter, hSU, hx])
    ·
      have hT' :
          Slice.shift i j hij S = T := by
        simpa [compressFn, hx] using hT
      subst hT'
      refine Finset.mem_union.mpr ?_
      exact Or.inl (Finset.mem_image.mpr ⟨S, hSU, rfl⟩)

/-- The compression step preserves the number of sets: `|compressStep i j hij U| = |U|`, since
`compressFn i j hij U` is injective on `U`. -/
lemma card_compressStep (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) :
    (compressStep i j hij U).card = U.card := by
  classical
  have himg := compressStep_eq_image i j hij U
  have hinj := compressFn_inj i j hij U
  simpa [himg] using
    (Finset.card_image_of_injOn
      (f := fun S => compressFn i j hij U S) hinj)

@[simp] lemma mem_compressStep_iff {i j : Fin n} {hij : i < j}
    {U : Finset (Slice n m)} {S : Slice n m} :
    S ∈ compressStep i j hij U ↔
      (∃ T ∈ U, Slice.shift i j hij T = S) ∨ (S ∈ U ∧ Slice.shift i j hij S ∈ U) := by
  classical
  simp only [compressStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
end Slice
