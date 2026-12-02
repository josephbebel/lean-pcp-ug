import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Slice.PermOnBlock

namespace Slice
variable {n: ℕ}
/-!
# The family of `r`-blocks

The family `blocks n r` of all `r`-subsets of `Fin n`, its cardinality, and its invariance
under the action `A ↦ σ · A` of a permutation `σ` (`permOnBlock`).
-/

/-- The family of all `r`-subsets of `Fin n`, implemented via `powersetCard`. -/
def blocks (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard r

@[simp] lemma mem_blocks {r : ℕ} {A : Finset (Fin n)} :
  A ∈ blocks n r ↔ A ⊆ (Finset.univ : Finset (Fin n)) ∧ A.card = r := by
  classical
  simp [blocks, Finset.mem_powersetCard]

/-- The number of `r`-blocks equals the binomial coefficient `C(n, r)`. -/
lemma card_blocks :
  (blocks n r).card = Nat.choose n r := by
  classical
  simp [blocks, Finset.card_powersetCard]

/-- The map `A ↦ σ · A` is a bijection on the set of `r`-blocks. -/
lemma permOnBlock_maps_blocks (σ : Equiv.Perm (Fin n)) (r : ℕ) :
  (blocks n r).image (fun A => permOnBlock σ A) = blocks n r := by
  classical
  apply Finset.ext
  intro B; constructor
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    rcases mem_blocks.mp hA with ⟨hAU, hAr⟩
    refine mem_blocks.mpr ?_
    refine ⟨by intro x hx; simp, by simp [hAr]⟩
  · intro hB
    -- Construct preimage using inverse permutation
    have hB' : (permOnBlock σ⁻¹ B) ∈ blocks n r := by
      rcases mem_blocks.mp hB with ⟨hBU, hBr⟩
      exact mem_blocks.mpr
        ⟨by intro x hx; simp, by simp [hBr]⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨permOnBlock σ⁻¹ B, hB', ?_⟩
    -- Verify σ(σ⁻¹ B) = B
    classical
    ext x; constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨z, hzB, hzy⟩
      have : σ⁻¹ z = y := by simpa [permOnBlock] using hzy
      subst this
      simpa [permOnBlock] using hzB
    · intro hx
      refine Finset.mem_image.mpr ?_
      refine ⟨σ⁻¹ x, ?_, by simp⟩
      refine Finset.mem_image.mpr ⟨x, hx, rfl⟩

/-- **Sum reindexing under block permutation.**

For any function `f` on `r`-blocks, summation is invariant under `A ↦ σ · A`,
since the permutation is a bijection on the index set. -/
lemma sum_blocks_perm (σ : Equiv.Perm (Fin n)) (r : ℕ)
  (f : Finset (Fin n) → ℝ) :
  ∑ A ∈ blocks n r, f (permOnBlock σ A) = ∑ A ∈ blocks n r, f A := by
  classical
  have hmap : (blocks n r).image (fun A => permOnBlock σ A) = blocks n r :=
    permOnBlock_maps_blocks σ r
  have hinj : Set.InjOn (fun A => permOnBlock σ A) (blocks n r : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ h
    unfold permOnBlock at h
    exact Finset.image_injective (σ.injective) h
  calc ∑ A ∈ blocks n r, f (permOnBlock σ A)
      = ∑ B ∈ (blocks n r).image (fun A => permOnBlock σ A), f B :=
          (Finset.sum_image hinj).symm
    _ = ∑ B ∈ blocks n r, f B := by rw [hmap]
end Slice
