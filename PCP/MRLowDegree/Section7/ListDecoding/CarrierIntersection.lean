import PCP.MRLowDegree.Section7.Frame.Geometry
import PCP.MRLowDegree.Section7.Frame.ChartAlignment

/-!
# Intersection of transverse flats

`SubfieldAffineFlat.inter_nonempty_of_directionFSubmodule_sup_eq_top` shows that
two affine flats intersect when their `F`-direction submodules span the ambient
space. It is used in the proof of `carrierVertex_direction_eq_of_disjoint` in
`PCP.MRLowDegree.Section9.Lemma91Boundaries`.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.Graph
open Section8.FixedCore.FlatIndexed

noncomputable section

open scoped BigOperators

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-! ## Affine solvability of two transverse flats

Two `SubfieldAffineFlat`s whose `F`-direction submodules sum to `⊤` always meet:
solve `base₁ - base₂ = u₁ + u₂` with `uᵢ ∈ Dᵢ`, then `z := base₁ - u₁ = base₂ + u₂`
lies in both carriers. -/

/-- Two represented flats whose `F`-direction submodules span the ambient space
have nonempty intersection. -/
theorem SubfieldAffineFlat.inter_nonempty_of_directionFSubmodule_sup_eq_top
    {k₁ k₂ m : ℕ} (s₁ : SubfieldAffineFlat K F k₁ m) (s₂ : SubfieldAffineFlat K F k₂ m)
    (hsup : s₁.directionFSubmodule ⊔ s₂.directionFSubmodule = ⊤) :
    (s₁.carrier ∩ s₂.carrier).Nonempty := by
  classical
  -- `base₁ - base₂ ∈ ⊤ = D₁ ⊔ D₂`, decompose it.
  have hmem : s₁.base - s₂.base ∈ s₁.directionFSubmodule ⊔ s₂.directionFSubmodule := by
    rw [hsup]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at hmem
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := hmem
  refine ⟨s₁.base - u₁, ?_, ?_⟩
  · rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule]
    exact ⟨-u₁, by simpa using s₁.directionFSubmodule.neg_mem hu₁, by ring⟩
  · rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule]
    refine ⟨u₂, hu₂, ?_⟩
    -- `s₂.base + u₂ = s₁.base - u₁` ⟺ `s₁.base - s₂.base = u₁ + u₂`.
    show s₂.base + u₂ = s₁.base - u₁
    linear_combination hsum

end

end
end PCP.MRLowDegree
