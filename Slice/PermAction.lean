import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Slice.Basic
import Slice.BlockBump.BlockAverage

/-!
# Permutation Action on Johnson Slices

This file defines the natural action of coordinate permutations on Johnson slices
and establishes key invariance properties.

## Main Definitions

* `permOnSlice`: Action of `Equiv.Perm (Fin n)` on `Slice n r` (apply to each element).
* `permAct`: The induced action on functions `Slice n r → ℝ`.
* `permOnFiber`: Action on `(r-1)`-fibers.

## Main Results

* `avg_perm_invariant`: Uniform average is invariant under permutation.
* `card_inter_sdiff_perm`: Intersection and difference cardinalities are preserved.
-/

namespace Slice
open Probability
open scoped BigOperators

variable {n r : ℕ} [DecidableEq (Fin n)]
/-- The slice `Slice n r` of `r`-element subsets of `Fin n`, as a short name for the sample
space. -/
abbrev Ω := Slice n r

/-- **Permutation action on slices.**

Apply a coordinate permutation `sigma` to each element of a slice `S`.
The result is a new slice `{sigma(x) : x in S}` with the same cardinality. -/
def permOnSlice {n r : ℕ} (σ : Equiv.Perm (Fin n)) (S : Slice n r) : Slice n r := by
  classical
  refine ⟨S.1.image σ, ?_⟩
  -- σ is a bijection; `card (image σ S) = card S = r`
  rw [Finset.card_image_of_injective S.1 σ.injective]
  exact S.2

@[simp] lemma permOnSlice_mem {n r : ℕ} (σ : Equiv.Perm (Fin n)) (S : Slice n r) (i : Fin n) :
  i ∈ (permOnSlice σ S : Slice n r).1 ↔ σ⁻¹ i ∈ S.1 := by
  classical
  simp only [permOnSlice, Finset.mem_image]
  constructor
  · intro ⟨j, hj, hij⟩
    have : σ⁻¹ i = j := by
      rw [← hij]
      simp
    rw [this]
    exact hj
  · intro hi
    use σ⁻¹ i, hi
    simp

/-! ### Group action laws

The permutation action on slices satisfies the group action axioms (composition, identity,
inverses), which give the `MulAction` instance below. -/

/-- The permutation action is compatible with composition: `(σ·τ)(S) = σ(τ(S))`. -/
lemma permOnSlice_comp {m k : ℕ} (σ τ : Equiv.Perm (Fin m)) (S : Slice m k) :
    permOnSlice (σ * τ) S = permOnSlice σ (permOnSlice τ S) := by
  classical
  ext i
  simp only [permOnSlice, Subtype.coe_mk]
  constructor
  · intro h
    rw [Finset.mem_image] at h ⊢
    obtain ⟨j, hj, rfl⟩ := h
    use τ j
    constructor
    · rw [Finset.mem_image]
      exact ⟨j, hj, rfl⟩
    · simp [Equiv.Perm.coe_mul]
  · intro h
    rw [Finset.mem_image] at h ⊢
    obtain ⟨j, hj, rfl⟩ := h
    rw [Finset.mem_image] at hj
    obtain ⟨i', hi', rfl⟩ := hj
    use i'
    exact ⟨hi', by simp [Equiv.Perm.coe_mul]⟩

/-- The identity permutation acts as the identity on slices. -/
lemma permOnSlice_one {m k : ℕ} (S : Slice m k) :
    permOnSlice (1 : Equiv.Perm (Fin m)) S = S := by
  classical
  ext i
  simp [permOnSlice]

/-- Applying `σ` then `σ⁻¹` returns the original slice. -/
lemma permOnSlice_inv {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : Slice m k) :
    permOnSlice σ⁻¹ (permOnSlice σ S) = S := by
  have : permOnSlice σ⁻¹ (permOnSlice σ S) = permOnSlice (σ⁻¹ * σ) S := by
    rw [← permOnSlice_comp]
  simp [this, permOnSlice_one]

/-- Applying `σ⁻¹` then `σ` returns the original slice. -/
lemma permOnSlice_inv' {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : Slice m k) :
    permOnSlice σ (permOnSlice σ⁻¹ S) = S := by
  have : permOnSlice σ (permOnSlice σ⁻¹ S) = permOnSlice (σ * σ⁻¹) S := by
    rw [← permOnSlice_comp]
  simp [this, permOnSlice_one]

/-- The symmetric group `S_n` acts on `Slice n r` by permuting coordinates.

With this instance mathlib's group action lemmas (`smul_smul`, `one_smul`, ...) apply. -/
instance permOnSlice.mulAction {m k : ℕ} : MulAction (Equiv.Perm (Fin m)) (Slice m k) where
  smul := permOnSlice
  one_smul := permOnSlice_one
  mul_smul := fun σ τ S => permOnSlice_comp σ τ S

/-- `σ • S` unfolds to `permOnSlice σ S`. -/
@[simp] lemma smul_eq_permOnSlice {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : Slice m k) :
    σ • S = permOnSlice σ S := rfl

/-! ### Permutation Action on Functions

The action on slices induces an action on functions `f : Slice → ℝ` by
composition: `(σ · f)(S) = f(σ⁻¹(S))`. -/

/--
Permutation action on functions: `(σ · f)(S) = f(σ⁻¹(S))`.

This defines a left action of `S_n` on `Slice n r → ℝ`. The inverse appears because
we want `(σ · τ) · f = σ · (τ · f)` to hold. -/
noncomputable def permAct {m k : ℕ} (σ : Equiv.Perm (Fin m)) (f : Slice m k → ℝ) :
    Slice m k → ℝ :=
  fun S => f (permOnSlice σ⁻¹ S)

/-- The slice `Slice n (r-1)` of `(r-1)`-element subsets of `Fin n` (the fibers). -/
abbrev Ωfib := Slice n (r-1)

/-- **Permutation action on fibers.** The image `σ(F)` of an `(r-1)`-subset `F`; the same
construction as `permOnSlice` at size `r-1`. -/
def permOnFiber {n r : ℕ} (σ : Equiv.Perm (Fin n)) (F : Slice n (r-1)) : Slice n (r-1) := by
  classical
  refine ⟨F.1.image σ, ?_⟩
  rw [Finset.card_image_of_injective F.1 σ.injective]
  exact F.2

/-- **Average invariance under permutation.**

The uniform average of `f` is unchanged when composed with a permutation `sigma`. -/
lemma avg_perm_invariant {α : Type*} [Fintype α] (σ : Equiv.Perm α) (f : α → ℝ) :
  E[fun x => f (σ x)] = E[f] := by
  classical
  unfold avg
  congr 1
  exact (Fintype.sum_equiv σ.symm f (fun x => f (σ x)) (fun a => by simp)).symm

/-- **Image-intersection compatibility.** Permutation images commute with intersection. -/
lemma image_perm_inter (σ : Equiv.Perm (Fin n))
    (X Y : Finset (Fin n)) :
  (X.image σ) ∩ (Y.image σ) = (X ∩ Y).image σ := by
  classical
  ext x; constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxY⟩
    rcases Finset.mem_image.mp hxX with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.mp hxY with ⟨y0, hy0, hσy⟩
    have : x0 = y0 := by
      have h := congrArg (fun z => σ.symm z) hσy
      simpa using h.symm
    subst this
    exact Finset.mem_image.mpr ⟨x0, Finset.mem_inter.mpr ⟨hx0, hy0⟩, rfl⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_inter.mp hz with ⟨hzX, hzY⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨z, hzX, rfl⟩, Finset.mem_image.mpr ⟨z, hzY, rfl⟩⟩

/-- Permutation images commute with set difference. -/
lemma image_perm_sdiff (σ : Equiv.Perm (Fin n))
    (X Y : Finset (Fin n)) :
  (X.image σ) \ (Y.image σ) = (X \ Y).image σ := by
  classical
  ext x; constructor
  · intro hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxNY⟩
    rcases Finset.mem_image.mp hxX with ⟨x0, hx0, rfl⟩
    have hx0NY : σ x0 ∉ Y.image σ := hxNY
    have : x0 ∉ Y := by
      intro hx0Y
      exact hx0NY (Finset.mem_image.mpr ⟨x0, hx0Y, rfl⟩)
    exact Finset.mem_image.mpr ⟨x0, Finset.mem_sdiff.mpr ⟨hx0, this⟩, rfl⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_sdiff.mp hz with ⟨hzX, hzNY⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨z, hzX, rfl⟩,
       by
         intro hIn
         rcases Finset.mem_image.mp hIn with ⟨w, hwY, hσ⟩
         have : w = z := by simpa using congrArg (fun t => σ.symm t) hσ
         subst this; exact hzNY hwY⟩

/-- **Cardinality preservation under simultaneous permutation.**

Intersection and set-difference cardinalities are preserved when both operands
are permuted by the same `sigma`. -/
lemma card_inter_sdiff_perm
  (σ : Equiv.Perm (Fin n)) (F : Slice n (r-1)) (A : Finset (Fin n)) :
  ((F.1 ∩ A).card = ((permOnFiber σ F).1 ∩ permOnBlock σ A).card)
  ∧ ((A \ F.1).card = (permOnBlock σ A \ (permOnFiber σ F).1).card) := by
  have h1 : (F.1.image σ) ∩ (A.image σ) = (F.1 ∩ A).image σ := image_perm_inter σ F.1 A
  have h2 : (A.image σ) \ (F.1.image σ) = (A \ F.1).image σ := image_perm_sdiff σ A F.1
  constructor
  · simp only [permOnFiber, permOnBlock]
    have := Finset.card_image_of_injective (F.1 ∩ A) σ.injective
    rw [← h1] at this
    convert this.symm
  · simp only [permOnFiber, permOnBlock]
    have := Finset.card_image_of_injective (A \ F.1) σ.injective
    rw [← h2] at this
    convert this.symm

end Slice
