import Grassmann.Pseudorandom.NormalForm.LiveProjectionBasis

/-!
# Split-basis live range

A range computation used in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), after basis (26) is constructed. There the coordinates
are split into *live* ones (the variables of the blocks `K₁, …, K₄` on which the restrictions
`λ_s` are Fourier-expanded) and *static* ones (held fixed). If a basis of a module is indexed by
a live summand and a static summand, projecting its coordinate representation onto the live
coordinates is surjective (`basisLeftCoordinateMap_surjective`), so composing that projection
with any linear map on the live coordinates (such as a map displayed in the paper) does not
change its range (`range_comp_basisLeftCoordinateMap`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x

variable {K : Type u} {V : Type v} {L : Type w}
variable [DivisionRing K] [AddCommGroup V] [Module K V]
variable [AddCommGroup L] [Module K L]

/-- Read only the left summand of a split-index basis representation, as a
finite function rather than a finitely supported function. -/
noncomputable def basisLeftCoordinateMap
    {liveIdx : Type x} {staticIdx : Type*} [Fintype liveIdx]
    (b : Module.Basis (liveIdx ⊕ staticIdx) K V) : V →ₗ[K] (liveIdx → K) :=
  (Finsupp.linearEquivFunOnFinite K K liveIdx).toLinearMap.comp
    ((Finsupp.lcomapDomain (M := K) Sum.inl Sum.inl_injective).comp
      b.repr.toLinearMap)

/-- Projection onto the live coordinates of a split basis is surjective. -/
theorem basisLeftCoordinateMap_surjective
    {liveIdx : Type x} {staticIdx : Type*} [Fintype liveIdx]
    (b : Module.Basis (liveIdx ⊕ staticIdx) K V) :
    Function.Surjective (basisLeftCoordinateMap b) := by
  classical
  intro x
  let liveFinsupp : liveIdx →₀ K :=
    (Finsupp.linearEquivFunOnFinite K K liveIdx).symm x
  let splitFinsupp : (liveIdx ⊕ staticIdx) →₀ K :=
    Finsupp.embDomain Function.Embedding.inl liveFinsupp
  refine ⟨b.repr.symm splitFinsupp, ?_⟩
  apply funext
  intro i
  change
    (Finsupp.linearEquivFunOnFinite K K liveIdx)
        ((Finsupp.lcomapDomain (R := K) (M := K)
          (fun j : liveIdx => (Sum.inl j : liveIdx ⊕ staticIdx))
          (fun _ _ h => Sum.inl.inj h))
          (b.repr (b.repr.symm splitFinsupp))) i = x i
  rw [b.repr.apply_symm_apply]
  change splitFinsupp (Sum.inl i) = x i
  rw [show splitFinsupp (Sum.inl i) = liveFinsupp i by
    exact Finsupp.embDomain_apply_self Function.Embedding.inl liveFinsupp i]
  exact congrFun
    ((Finsupp.linearEquivFunOnFinite K K liveIdx).apply_symm_apply x) i

/-- A linear map on the live coordinates, composed with the live-coordinate projection of a
split basis, has the same range as the map itself. -/
theorem range_comp_basisLeftCoordinateMap
    {liveIdx : Type x} {staticIdx : Type*} [Fintype liveIdx]
    (b : Module.Basis (liveIdx ⊕ staticIdx) K V)
    (displayed : (liveIdx → K) →ₗ[K] L) :
    LinearMap.range (displayed.comp (basisLeftCoordinateMap b)) =
      LinearMap.range displayed := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    exact ⟨basisLeftCoordinateMap b v, rfl⟩
  · rintro y ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := basisLeftCoordinateMap_surjective b x
    exact ⟨v, by rw [LinearMap.comp_apply, hv]⟩

end Grassmann.Pseudorandom
