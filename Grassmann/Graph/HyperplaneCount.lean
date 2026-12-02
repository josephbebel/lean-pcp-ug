import Grassmann.Graph.Expansion

/-!
# Counting the hyperplanes of a Grassmann vertex inside `Gr_{k,ℓ-1}`

`card_nonzero_dual` counts the hyperplanes of an `ell`-dimensional `F₂`-space as nonzero
functionals. The up–down argument of `Grassmann.Graph.DensityEdgeBound` needs the same count
phrased one layer down, as a count of vertices `T` of `Gr_{k,ℓ-1}` with `T ≤ L`. This file
transports the count along `b ↦ ker b` (`card_grVertex_le_eq`), and proves that two distinct
non-adjacent `ell`-dimensional subspaces cannot share an `(ell-1)`-dimensional subspace
(`eq_of_not_adjacent_of_le`).
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section HyperplaneCount

variable [Fintype V] [DecidableEq V]

/-! ## Hyperplanes of a vertex, as Grassmann vertices one dimension down -/

/-- The hyperplane of `L` cut out by a nonzero functional, viewed as a vertex of
`Gr_{k,ℓ-1}`. -/
def grKerVertex {L : GrVertex ell V} {b : (L : Submodule F2 V) →ₗ[F2] F2} (hb : b ≠ 0) :
    GrVertex (ell - 1) V :=
  ⟨Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b), by
    rw [Submodule.finrank_map_subtype_eq]
    have h := finrank_ker_add_one hb
    rw [L.2] at h
    omega⟩

omit [DecidableEq V] in
@[simp] theorem grKerVertex_coe {L : GrVertex ell V}
    {b : (L : Submodule F2 V) →ₗ[F2] F2} (hb : b ≠ 0) :
    ((grKerVertex hb : GrVertex (ell - 1) V) : Submodule F2 V) =
      Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b) :=
  rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The hyperplane count.**  An `ell`-dimensional `F₂`-space has `2 ^ ell - 1`
hyperplanes; here they are counted inside `Gr_{k,ℓ-1}`. -/
theorem card_grVertex_le_eq (hell : 0 < ell) (L : GrVertex ell V) :
    (Finset.univ.filter fun T : GrVertex (ell - 1) V =>
        (T : Submodule F2 V) ≤ (L : Submodule F2 V)).card = 2 ^ ell - 1 := by
  classical
  have hcard :
      (Finset.univ.filter fun b : (L : Submodule F2 V) →ₗ[F2] F2 => b ≠ 0).card = 2 ^ ell - 1 := by
    rw [← card_nonzero_dual (L := (L : Submodule F2 V)) L.2,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcard]
  refine (Finset.card_bij (fun b hb => grKerVertex (Finset.mem_filter.1 hb).2) ?_ ?_ ?_).symm
  · intro b hb
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [grKerVertex_coe]
    exact Submodule.map_subtype_le _ _
  · intro b₁ hb₁ b₂ hb₂ heq
    have hmap := congrArg (fun X : GrVertex (ell - 1) V => (X : Submodule F2 V)) heq
    simp only [grKerVertex_coe] at hmap
    have hker : LinearMap.ker b₁ = LinearMap.ker b₂ :=
      Submodule.map_injective_of_injective
        (Submodule.injective_subtype (L : Submodule F2 V)) hmap
    exact eq_of_ker_eq_ker (Finset.mem_filter.1 hb₁).2 hker
  · intro T hT
    have hTL : (T : Submodule F2 V) ≤ (L : Submodule F2 V) := (Finset.mem_filter.1 hT).2
    have hrank : Module.finrank F2 ((T : Submodule F2 V).comap (L : Submodule F2 V).subtype) +
        1 = Module.finrank F2 (L : Submodule F2 V) := by
      have h1 : Module.finrank F2 ((T : Submodule F2 V).comap (L : Submodule F2 V).subtype) =
          ell - 1 := by
        have he := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hTL)
        rwa [T.2] at he
      rw [h1, L.2]
      omega
    obtain ⟨b, hb, hker⟩ := exists_ker_eq_of_finrank_add_one hrank
    refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, GrVertex.ext ?_⟩
    rw [grKerVertex_coe, hker, Submodule.map_comap_subtype, inf_eq_right.2 hTL]

omit [DecidableEq V] in
/-- Two non-adjacent `ell`-dimensional subspaces sharing an `(ell-1)`-dimensional subspace
must coincide: their intersection has dimension at least `ell - 1`, hence exactly `ell`. -/
theorem eq_of_not_adjacent_of_le {L L' : GrVertex ell V}
    (hadj : ¬ GrVertex.Adjacent L L') {T : Submodule F2 V}
    (hT : Module.finrank F2 T = ell - 1) (h1 : T ≤ (L : Submodule F2 V))
    (h2 : T ≤ (L' : Submodule F2 V)) : L = L' := by
  have hlow : ell - 1 ≤ Module.finrank F2
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) := by
    rw [← hT]
    exact Submodule.finrank_mono (le_inf h1 h2)
  have hhigh : Module.finrank F2
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) ≤ ell := by
    have h : Module.finrank F2
        ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) ≤
        Module.finrank F2 (L : Submodule F2 V) := Submodule.finrank_mono inf_le_left
    rwa [L.2] at h
  have hne : Module.finrank F2
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) ≠ ell - 1 := hadj
  have heq : Module.finrank F2
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) = ell := by omega
  have hL : ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) = (L : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq, L.2])
  have hL' : ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) = (L' : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq, L'.2])
  exact GrVertex.ext (hL.symm.trans hL')

end HyperplaneCount

end Grassmann
