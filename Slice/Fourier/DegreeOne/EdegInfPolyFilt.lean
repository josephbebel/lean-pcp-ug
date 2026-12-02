import Slice.Fourier.DegreeOne.PolyFiltEqSup

/-!
# Degree-one eigenvectors in the first filtration level

`Edeg m k 1 ⊓ polyFilt m k 1 = degreeSubspace m k 1`: a `λ₁`-eigenvector in the span of
monomials of degree at most one has no constant component.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- For `0 < k < m` with `1 ≤ min k (m - k)`, `Edeg m k 1 ⊓ polyFilt m k 1 = degreeSubspace m k 1`.

If `f ∈ Edeg 1 ⊓ polyFilt 1`, write `f = f₀ + f₁` with `f₀ ∈ Edeg 0` and
`f₁ ∈ degreeSubspace 1`, using `polyFilt 1 = Edeg 0 ⊔ degreeSubspace 1`. Since
`degreeSubspace 1 ≤ Edeg 1`, `f₀ = f - f₁` lies in `Edeg 0 ⊓ Edeg 1 = ⊥`, so `f = f₁`. -/
lemma Edeg_one_inf_polyFilt_one_eq_degreeSubspace (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : 1 ≤ min k (m - k)) :
    Edeg m k 1 ⊓ polyFilt m k 1 = degreeSubspace m k 1 := by
  apply le_antisymm
  · -- Edeg 1 ⊓ polyFilt 1 ≤ degreeSubspace 1
    intro f hf
    rw [Submodule.mem_inf] at hf
    obtain ⟨hf_Edeg, hf_polyFilt⟩ := hf
    rw [polyFilt_one_eq_Edeg_zero_sup_degreeSubspace m k hk hkm hd] at hf_polyFilt
    rw [Submodule.mem_sup] at hf_polyFilt
    obtain ⟨f₀, hf₀, f₁, hf₁, hf_eq⟩ := hf_polyFilt
    -- `f₁ ∈ degreeSubspace 1 ≤ Edeg 1`
    have hf₁_Edeg : f₁ ∈ Edeg m k 1 := degreeSubspace_le_Edeg m k 1 hk hkm (by omega) hf₁
    have hf₀_eq : f₀ = f - f₁ := by
      have h : f₀ + f₁ = f := hf_eq
      ext x
      simp only [Pi.sub_apply]
      have := congrFun h x
      simp only [Pi.add_apply] at this
      linarith
    -- f₀ ∈ Edeg 1 since f ∈ Edeg 1 and f₁ ∈ Edeg 1
    have hf₀_Edeg1 : f₀ ∈ Edeg m k 1 := by
      rw [hf₀_eq]
      exact Submodule.sub_mem (Edeg m k 1) hf_Edeg hf₁_Edeg
    -- `f₀ ∈ Edeg 0 ⊓ Edeg 1 = ⊥`
    have h_disjoint : Edeg m k 0 ⊓ Edeg m k 1 = ⊥ :=
      Edeg_disjoint m k 0 1 hkm (by omega) hd (by omega)
    have hf₀_bot : f₀ ∈ (⊥ : Submodule ℝ (Slice m k → ℝ)) := by
      rw [← h_disjoint]
      exact Submodule.mem_inf.mpr ⟨hf₀, hf₀_Edeg1⟩
    rw [Submodule.mem_bot] at hf₀_bot
    -- So f₀ = 0 and f = f₁ ∈ degreeSubspace 1
    rw [hf₀_bot] at hf_eq
    simp only [zero_add] at hf_eq
    rw [← hf_eq]
    exact hf₁
  · -- degreeSubspace 1 ≤ Edeg 1 ⊓ polyFilt 1
    intro f hf
    rw [Submodule.mem_inf]
    constructor
    · exact degreeSubspace_le_Edeg m k 1 hk hkm (by omega) hf
    · exact degreeSubspace_le_polyFilt m k 1 hf

end Slice.Fourier
