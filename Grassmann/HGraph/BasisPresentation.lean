import Grassmann.HGraph.FullRowRank
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Row spaces of transported bases

Reindexing a submodule basis and applying a linear coordinate map describe
the image submodule as the row space of the resulting full-rank map.
-/

namespace Grassmann.FullRowRankMap

open Boolean

theorem rowSpace_ofRows_map_basis
    {ι κ β E : Type*} [Fintype κ] [AddCommGroup E] [Module F2 E]
    (S : Submodule F2 E) (b : Module.Basis β F2 S)
    (L : E →ₗ[F2] (ι → F2)) (e : κ ≃ β)
    (h : LinearIndependent F2 (fun j => L (b (e j) : E))) :
    (ofRows (fun j => L (b (e j) : E)) h).rowSpace = S.map L := by
  rw [rowSpace_ofRows]
  have hr : Set.range (fun j => L (b (e j) : E)) =
      L '' (S.subtype '' Set.range b) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨S.subtype (b (e j)), ⟨b (e j), ⟨e j, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      refine ⟨e.symm j, ?_⟩
      change L (b (e (e.symm j)) : E) = L (b j : E)
      rw [e.apply_symm_apply]
  rw [hr, ← Submodule.map_span, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

end Grassmann.FullRowRankMap
