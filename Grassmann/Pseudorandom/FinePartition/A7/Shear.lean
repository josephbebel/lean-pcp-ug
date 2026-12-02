import Grassmann.Pseudorandom.FinePartition.GraphSplits
import Grassmann.Subspace.DirectSumBasis
import Grassmann.Pseudorandom.Section7.BlockCoordinates

/-!
# The A7 graph split after the pivot-absorption shear

Step 2 of Section 5.5 of Khot–Minzer–Safra (ECCC TR18-006) splits the seventh Lemma A.2 family
`A₇ = {z_k : k ∈ Ψ₇}` of basis (19). After the `p_{Δ₁}` parts are removed, its rows are graph
vectors `(z, f z)` over the `z_{Ψ₇}` coordinates, with `f : Z → P` linear (`P` the `p_{Δ₀}`
coordinates). The pivot-absorption shear
`FinePartition.GraphSplits.pivotAbsorbShear f : (z, p) ↦ (z, p - f z)` moves them onto the pure
pivot axis `Z × 0` and fixes the auxiliary axis `0 × P`. `FinePartition.GraphSplits` proves the
pointwise and spanning forms of this; this file builds the resulting bases (lifts of a basis of
`range f`, giving `A₇a`, and a basis of `ker f`, giving `A₇b`, followed by a basis of `P`) and
proves the direct-sum and rank statements for the `A₇a`/`A₇b` split of the pivot axis.

The file ends with two index-level statements: `aA7bIndexSplitEquiv`, rank–nullity
`Fin (finrank Z) ≃ Fin (rank f) ⊕ Fin (nullity f)`, and `cleanKAYZReplicationEquiv`, the
bijection describing how equation (29) replicates each `Σ`/`Φ` pivot into several `a,y,z`
coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y

variable {K : Type u} {Z : Type v} {P : Type w}
variable [DivisionRing K]
variable [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

variable {ι : Type x} {κ : Type y}

/--
The pivot-absorption shear maps `range (z ↦ (z, f z)) ⊔ (0 × P)` onto `(Z × 0) ⊔ (0 × P)`:
the graph block goes to the pure pivot axis and the auxiliary axis is fixed.
-/
theorem FinePartition.A7Shear.pivotAbsorbShear_map_graphRange_sup_rightAxis
    (f : Z →ₗ[K] P) :
    (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊔
        LinearMap.range (LinearMap.inr K Z P)).map
        (FinePartition.GraphSplits.pivotAbsorbShear f : (Z × P) →ₗ[K] (Z × P)) =
      LinearMap.range (LinearMap.inl K Z P) ⊔
        LinearMap.range (LinearMap.inr K Z P) := by
  rw [Submodule.map_sup]
  rw [FinePartition.GraphSplits.pivotAbsorbShear_map_graphRange]
  rw [FinePartition.GraphSplits.pivotAbsorbShear_map_rightAxis]

/--
The pivot-absorption shear maps `range (z ↦ (z, f z)) ⊔ (0 × P)` onto all of `Z × P`.
-/
theorem FinePartition.A7Shear.pivotAbsorbShear_map_graphRange_sup_rightAxis_eq_top
    (f : Z →ₗ[K] P) :
    (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊔
        LinearMap.range (LinearMap.inr K Z P)).map
        (FinePartition.GraphSplits.pivotAbsorbShear f : (Z × P) →ₗ[K] (Z × P)) =
      (⊤ : Submodule K (Z × P)) := by
  rw [FinePartition.A7Shear.pivotAbsorbShear_map_graphRange_sup_rightAxis]
  exact FinePartition.GraphSplits.leftAxis_sup_rightAxis_eq_top

/-- The inverse of the pivot-absorption shear fixes the auxiliary axis `0 × P`. -/
theorem FinePartition.A7Shear.pivotAbsorbShear_symm_map_rightAxis
    (f : Z →ₗ[K] P) :
    (LinearMap.range (LinearMap.inr K Z P)).map
        ((FinePartition.GraphSplits.pivotAbsorbShear f).symm : (Z × P) →ₗ[K] (Z × P)) =
      LinearMap.range (LinearMap.inr K Z P) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨p, rfl⟩
    exact ⟨p, by simp⟩
  · rintro ⟨p, rfl⟩
    refine ⟨LinearMap.inr K Z P p, ⟨p, rfl⟩, ?_⟩
    simp

/--
The inverse of the pivot-absorption shear maps `(Z × 0) ⊔ (0 × P)` back onto
`range (z ↦ (z, f z)) ⊔ (0 × P)`.
-/
theorem FinePartition.A7Shear.pivotAbsorbShear_symm_map_leftAxis_sup_rightAxis
    (f : Z →ₗ[K] P) :
    (LinearMap.range (LinearMap.inl K Z P) ⊔
        LinearMap.range (LinearMap.inr K Z P)).map
        ((FinePartition.GraphSplits.pivotAbsorbShear f).symm : (Z × P) →ₗ[K] (Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊔
        LinearMap.range (LinearMap.inr K Z P) := by
  rw [Submodule.map_sup]
  rw [FinePartition.GraphSplits.pivotAbsorbShear_symm_map_leftAxis]
  rw [FinePartition.A7Shear.pivotAbsorbShear_symm_map_rightAxis]

/--
The pivot-absorption shear, restricted to the graph range `{(z, f z)}`, as a linear
equivalence onto the pure pivot axis `Z × 0`.

This is the change of coordinates behind the paper's replacement of the graph vectors
`z_k + σ(p)` by pure `z` coordinates.
-/
def FinePartition.A7Shear.graphRangeShearEquiv
    (f : Z →ₗ[K] P) :
    LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ≃ₗ[K]
      LinearMap.range (LinearMap.inl K Z P) where
  toFun x :=
    ⟨FinePartition.GraphSplits.pivotAbsorbShear f (x : Z × P), by
      rcases x.2 with ⟨z, hz⟩
      rw [← hz]
      exact ⟨z, by simp [FinePartition.GraphSplits.a7GraphMap]⟩⟩
  invFun x :=
    ⟨((FinePartition.GraphSplits.pivotAbsorbShear f).symm :
        (Z × P) →ₗ[K] (Z × P)) (x : Z × P), by
      rcases x.2 with ⟨z, hz⟩
      rw [← hz]
      exact ⟨z, by simp [FinePartition.GraphSplits.a7GraphMap]⟩⟩
  left_inv x := by
    ext <;> simp
  right_inv x := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  map_smul' a x := by
    ext <;> simp

/--
The `A₇a`/`A₇b` basis of the pure pivot axis `Z × 0`: the image under `graphRangeShearEquiv` of
the graph-split basis. The `ι` vectors are `(lift i, 0)` (the `A₇a` pivots matched with the
basis `imageBasis` of `range f`) and the `κ` vectors are `(kernel k, 0)` (the `A₇b` coordinates).
-/
noncomputable def FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Basis (ι ⊕ κ) K (LinearMap.range (LinearMap.inl K Z P)) :=
  (FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift hk_ind
    hk_span).map (FinePartition.A7Shear.graphRangeShearEquiv f)

@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_apply_image
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (i : ι) :
    ((FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis
        f imageBasis lift kernel hlift hk_ind hk_span (Sum.inl i) :
          LinearMap.range (LinearMap.inl K Z P)) : Z × P) =
      LinearMap.inl K Z P (lift i) := by
  simp [FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis,
    FinePartition.A7Shear.graphRangeShearEquiv, hlift i]

@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_apply_kernel
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (k : κ) :
    ((FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis
        f imageBasis lift kernel hlift hk_ind hk_span (Sum.inr k) :
          LinearMap.range (LinearMap.inl K Z P)) : Z × P) =
      LinearMap.inl K Z P (kernel k) := by
  have hmem : kernel k ∈ LinearMap.ker f := by
    rw [← hk_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hzero : f (kernel k) = 0 := by
    simpa [LinearMap.mem_ker] using hmem
  simp [FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis,
    FinePartition.A7Shear.graphRangeShearEquiv, hzero]

/--
The basis of `range (z ↦ (z, f z)) ⊔ (0 × P)` formed by the graph-split basis of the graph range
followed by `rightBasis` on the auxiliary axis, before the shear is applied.
-/
noncomputable def FinePartition.A7Shear.graphSplitBasis_supRightAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Basis ((ι ⊕ κ) ⊕ τ) K
      ↥(LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊔
          LinearMap.range (LinearMap.inr K Z P)) :=
  submodulePairSumBasisSup
    (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f))
    (LinearMap.range (LinearMap.inr K Z P))
    (FinePartition.GraphSplits.a7GraphMap_disjoint_rightAxis f)
    (FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
      hk_ind hk_span)
    ((rightBasis.map
      (LinearEquiv.ofInjective (LinearMap.inr K Z P) (by
        intro p q hpq
        exact congrArg Prod.snd hpq))))

/--
The basis of `Z × P` obtained by applying the pivot-absorption shear to
`graphSplitBasis_supRightAxis`: the `A₇a`/`A₇b` vectors lie on the pure pivot axis and the
`rightBasis` vectors on the unchanged auxiliary axis.
-/
noncomputable def FinePartition.A7Shear.graphSplitBasis_sheared_top
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Basis ((ι ⊕ κ) ⊕ τ) K (Z × P) :=
  (((FinePartition.A7Shear.graphSplitBasis_supRightAxis
    f imageBasis lift kernel rightBasis hlift hk_ind hk_span).map
      (LinearEquiv.ofEq _ _
        (FinePartition.GraphSplits.a7GraphMap_sup_rightAxis_eq_top f))).map
    Submodule.topEquiv).map (FinePartition.GraphSplits.pivotAbsorbShear f)

@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_image
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (i : ι) :
    FinePartition.A7Shear.graphSplitBasis_sheared_top
        f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inl i)) =
      LinearMap.inl K Z P (lift i) := by
  simp [FinePartition.A7Shear.graphSplitBasis_sheared_top,
    FinePartition.A7Shear.graphSplitBasis_supRightAxis, hlift i]

@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_kernel
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (k : κ) :
    FinePartition.A7Shear.graphSplitBasis_sheared_top
        f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inr k)) =
      LinearMap.inl K Z P (kernel k) := by
  have hmem : kernel k ∈ LinearMap.ker f := by
    rw [← hk_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hzero : f (kernel k) = 0 := by
    simpa [LinearMap.mem_ker] using hmem
  simp [FinePartition.A7Shear.graphSplitBasis_sheared_top,
    FinePartition.A7Shear.graphSplitBasis_supRightAxis, hzero]

@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_right
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (t : τ) :
    FinePartition.A7Shear.graphSplitBasis_sheared_top
        f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inr t) =
      LinearMap.inr K Z P (rightBasis t) := by
  simp [FinePartition.A7Shear.graphSplitBasis_sheared_top,
    FinePartition.A7Shear.graphSplitBasis_supRightAxis]
  have hright :
      ↑((LinearEquiv.ofInjective (LinearMap.inr K Z P) (by
        intro p q hpq
        exact congrArg Prod.snd hpq)) (rightBasis t)) =
        LinearMap.inr K Z P (rightBasis t) := rfl
  rw [hright, FinePartition.GraphSplits.pivotAbsorbShear_apply_inr]
  rfl

/--
The `ι ⊕ κ` part of `graphSplitBasis_sheared_top` is the basis
`graphSplitBasis_sheared_leftAxis` of the pivot axis, viewed in `Z × P`.
-/
@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_leftBranch
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (s : ι ⊕ κ) :
    ((FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis
        f imageBasis lift kernel hlift hk_ind hk_span s :
          LinearMap.range (LinearMap.inl K Z P)) : Z × P) =
      FinePartition.A7Shear.graphSplitBasis_sheared_top
        f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl s) := by
  cases s <;> simp

/--
The `τ` part of `graphSplitBasis_sheared_top` is `rightBasis` embedded in the axis `0 × P`.
-/
@[simp] theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_rightBranch
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (t : τ) :
    (((rightBasis.map
        (LinearEquiv.ofInjective (LinearMap.inr K Z P) (by
          intro p q hpq
          exact congrArg Prod.snd hpq))) t :
          LinearMap.range (LinearMap.inr K Z P)) : Z × P) =
      FinePartition.A7Shear.graphSplitBasis_sheared_top
        f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inr t) := by
  simp
  rfl

/--
`finrank (Z × P) = |ι| + |κ| + |τ|` for the basis `graphSplitBasis_sheared_top`: image pivots,
kernel coordinates and the auxiliary axis together.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_finrank_eq_card_add
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    [Fintype ι] [Fintype κ] [Fintype τ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K (Z × P) =
      (Fintype.card ι + Fintype.card κ) + Fintype.card τ := by
  rw [Module.finrank_eq_card_basis
    (FinePartition.A7Shear.graphSplitBasis_sheared_top
      f imageBasis lift kernel rightBasis hlift hk_ind hk_span)]
  simp

/--
After the pivot-absorption shear, the spans of the `A₇a` image vectors and the `A₇b` kernel
vectors are disjoint.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_image_disjoint_kernel_span
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Disjoint
      (Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inl i) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)))
      (Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inr k) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))) := by
  rw [FinePartition.GraphSplits.a7GraphSplitBasis_sheared_image_span_eq
    f imageBasis lift kernel hlift hk_ind hk_span]
  rw [FinePartition.GraphSplits.a7GraphSplitBasis_sheared_kernel_span_eq_inf_leftAxis
    f imageBasis lift kernel hlift hk_ind hk_span]
  rw [← FinePartition.GraphSplits.a7GraphMap_ker_map_inl_eq_inf_leftAxis f]
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : P)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range f).subtype)
        (Submodule.ker_subtype (LinearMap.range f))
  have hq_ind : LinearIndependent K (f ∘ lift) := by
    have hfun : f ∘ lift = fun i => (imageBasis i : P) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  have hdomain :
      Disjoint (Submodule.span K (Set.range lift)) (LinearMap.ker f) :=
    NormalForm.PullbackBasis.disjoint_span_ker_of_linearIndependent_image f lift hq_ind
  rw [Submodule.disjoint_def]
  intro x hxImage hxKernel
  rcases hxImage with ⟨z, hz, rfl⟩
  rcases hxKernel with ⟨z', hz', hmap⟩
  have hz_eq : z' = z := by
    have := congrArg Prod.fst hmap
    exact this
  have hz_kernel : z ∈ LinearMap.ker f := by
    rwa [hz_eq] at hz'
  rw [Submodule.disjoint_def] at hdomain
  have hz_zero : z = 0 := hdomain z hz hz_kernel
  simp [hz_zero]

/--
After the pivot-absorption shear, the `A₇a` and `A₇b` vectors together span the pure pivot axis
`Z × 0`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_image_sup_kernel_span_eq_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inl i) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inr k) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (LinearMap.inl K Z P) := by
  let imageFamily : ι → Z × P := fun i =>
    FinePartition.GraphSplits.pivotAbsorbShear f
      ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inl i) :
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  let kernelFamily : κ → Z × P := fun k =>
    FinePartition.GraphSplits.pivotAbsorbShear f
      ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inr k) :
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  let fullFamily : ι ⊕ κ → Z × P := Sum.elim imageFamily kernelFamily
  change Submodule.span K (Set.range imageFamily) ⊔
      Submodule.span K (Set.range kernelFamily) =
    LinearMap.range (LinearMap.inl K Z P)
  have hfull :
      Submodule.span K (Set.range fullFamily) =
        LinearMap.range (LinearMap.inl K Z P) := by
    have hfullFamily :
        fullFamily =
          fun s : ι ⊕ κ =>
            FinePartition.GraphSplits.pivotAbsorbShear f
              ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
                hk_ind hk_span s :
                  LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) := by
      funext s
      cases s <;> rfl
    rw [hfullFamily]
    exact FinePartition.GraphSplits.a7GraphSplitBasis_sheared_ambient_span_eq_leftAxis
      f imageBasis lift kernel hlift hk_ind hk_span
  have hsplit :
      Submodule.span K (Set.range fullFamily) =
        Submodule.span K (Set.range imageFamily) ⊔
          Submodule.span K (Set.range kernelFamily) := by
    change Submodule.span K (Set.range (Sum.elim imageFamily kernelFamily)) =
      Submodule.span K (Set.range imageFamily) ⊔
        Submodule.span K (Set.range kernelFamily)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨s, rfl⟩
      cases s with
      | inl i =>
          exact (le_sup_left : Submodule.span K (Set.range imageFamily) ≤
            Submodule.span K (Set.range imageFamily) ⊔
              Submodule.span K (Set.range kernelFamily))
            (Submodule.subset_span ⟨i, rfl⟩)
      | inr k =>
          exact (le_sup_right : Submodule.span K (Set.range kernelFamily) ≤
            Submodule.span K (Set.range imageFamily) ⊔
              Submodule.span K (Set.range kernelFamily))
            (Submodule.subset_span ⟨k, rfl⟩)
    · apply sup_le
      · rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
      · rw [Submodule.span_le]
        rintro x ⟨k, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr k, rfl⟩
  rw [← hsplit]
  exact hfull

/--
In `graphSplitBasis_sheared_top`, the `τ` vectors span exactly the auxiliary axis `0 × P`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_right_span_eq_rightAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun t : τ =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inr t)) =
      LinearMap.range (LinearMap.inr K Z P) := by
  have hcoords :
      (fun t : τ =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inr t)) =
        fun t : τ => LinearMap.inr K Z P (rightBasis t) := by
    funext t
    exact FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_right
      f imageBasis lift kernel rightBasis hlift hk_ind hk_span t
  rw [hcoords]
  calc
    Submodule.span K (Set.range fun t : τ => LinearMap.inr K Z P (rightBasis t)) =
        (Submodule.span K (Set.range fun t : τ => rightBasis t)).map
          (LinearMap.inr K Z P) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨rightBasis t, ⟨t, rfl⟩, rfl⟩
          · rintro ⟨p, ⟨t, rfl⟩, rfl⟩
            exact ⟨t, rfl⟩
    _ = (⊤ : Submodule K P).map (LinearMap.inr K Z P) := by
          rw [rightBasis.span_eq]
    _ = LinearMap.range (LinearMap.inr K Z P) := by
          ext x
          constructor
          · rintro ⟨p, _hp, rfl⟩
            exact ⟨p, rfl⟩
          · rintro ⟨p, rfl⟩
            exact ⟨p, trivial, rfl⟩

/--
In `graphSplitBasis_sheared_top`, the `ι` and `κ` vectors together span the pure pivot axis
`Z × 0`.
-/
theorem
    FinePartition.A7Shear.imageKernel_span_eq_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inl i))) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inr k))) =
      LinearMap.range (LinearMap.inl K Z P) := by
  let topImageFamily : ι → Z × P := fun i =>
    FinePartition.A7Shear.graphSplitBasis_sheared_top
      f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inl i))
  let topKernelFamily : κ → Z × P := fun k =>
    FinePartition.A7Shear.graphSplitBasis_sheared_top
      f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inr k))
  let rawImageFamily : ι → Z × P := fun i =>
    FinePartition.GraphSplits.pivotAbsorbShear f
      ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inl i) :
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  let rawKernelFamily : κ → Z × P := fun k =>
    FinePartition.GraphSplits.pivotAbsorbShear f
      ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inr k) :
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  change Submodule.span K (Set.range topImageFamily) ⊔
      Submodule.span K (Set.range topKernelFamily) =
    LinearMap.range (LinearMap.inl K Z P)
  have himage : topImageFamily = rawImageFamily := by
    funext i
    dsimp [topImageFamily, rawImageFamily]
    rw [FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_image]
    rw [FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_image]
  have hkernel : topKernelFamily = rawKernelFamily := by
    funext k
    dsimp [topKernelFamily, rawKernelFamily]
    rw [FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_kernel]
    rw [FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_kernel]
  rw [himage, hkernel]
  exact FinePartition.A7Shear.graphSplitBasis_sheared_image_sup_kernel_span_eq_leftAxis
    f imageBasis lift kernel hlift hk_ind hk_span

/--
In `graphSplitBasis_sheared_top`, the span of the `A₇a`/`A₇b` vectors is disjoint from the span of
the auxiliary `τ` vectors.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_imageKernel_disjoint_right
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Disjoint
      (Submodule.span K
          (Set.range fun i : ι =>
            FinePartition.A7Shear.graphSplitBasis_sheared_top
              f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inl i))) ⊔
        Submodule.span K
          (Set.range fun k : κ =>
            FinePartition.A7Shear.graphSplitBasis_sheared_top
              f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inr k))))
      (Submodule.span K
        (Set.range fun t : τ =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inr t))) := by
  rw [FinePartition.A7Shear.imageKernel_span_eq_leftAxis
    f imageBasis lift kernel rightBasis hlift hk_ind hk_span]
  rw [FinePartition.A7Shear.graphSplitBasis_sheared_top_right_span_eq_rightAxis
    f imageBasis lift kernel rightBasis hlift hk_ind hk_span]
  exact FinePartition.GraphSplits.leftAxis_disjoint_rightAxis (K := K) (Z := Z) (P := P)

/--
In `graphSplitBasis_sheared_top`, the span of the `A₇a`/`A₇b` vectors (the pivot axis) and the span
of the `τ` vectors (the auxiliary axis) together give all of `Z × P`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_branch_sup_eq_top
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (rightBasis : Basis τ K P)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    (Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inl i))) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inl (Sum.inr k)))) ⊔
      Submodule.span K
        (Set.range fun t : τ =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis hlift hk_ind hk_span (Sum.inr t)) =
      (⊤ : Submodule K (Z × P)) := by
  rw [FinePartition.A7Shear.imageKernel_span_eq_leftAxis
    f imageBasis lift kernel rightBasis hlift hk_ind hk_span]
  rw [FinePartition.A7Shear.graphSplitBasis_sheared_top_right_span_eq_rightAxis
    f imageBasis lift kernel rightBasis hlift hk_ind hk_span]
  exact FinePartition.GraphSplits.leftAxis_sup_rightAxis_eq_top

/--
The span of the sheared `A₇a` vectors has dimension `|ι|`, one per basis vector of `range f`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_imageBranch_finrank_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype ι]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K
        (Submodule.span K
          (Set.range fun i : ι =>
            FinePartition.GraphSplits.pivotAbsorbShear f
              ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inl i) :
                  LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))) =
      Fintype.card ι := by
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : P)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range f).subtype)
        (Submodule.ker_subtype (LinearMap.range f))
  have hq_ind : LinearIndependent K (f ∘ lift) := by
    have hfun : f ∘ lift = fun i => (imageBasis i : P) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  have hlift_ind : LinearIndependent K lift := LinearIndependent.of_comp f hq_ind
  have hinl_ker : (LinearMap.inl K Z P).ker = ⊥ := by
    ext z
    simp
  have hli : LinearIndependent K (fun i : ι => LinearMap.inl K Z P (lift i)) :=
    LinearIndependent.map' hlift_ind (LinearMap.inl K Z P) hinl_ker
  have hcoords :
      (fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inl i) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        fun i : ι => LinearMap.inl K Z P (lift i) := by
    funext i
    exact FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_image
      f imageBasis lift kernel hlift hk_ind hk_span i
  rw [hcoords]
  exact finrank_span_eq_card hli

/--
The span of the sheared `A₇b` vectors has dimension `|κ|`, one per kernel basis vector.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_kernelBranch_finrank_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype κ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K
        (Submodule.span K
          (Set.range fun k : κ =>
            FinePartition.GraphSplits.pivotAbsorbShear f
              ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inr k) :
                  LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))) =
      Fintype.card κ := by
  have hinl_ker : (LinearMap.inl K Z P).ker = ⊥ := by
    ext z
    simp
  have hli : LinearIndependent K (fun k : κ => LinearMap.inl K Z P (kernel k)) :=
    LinearIndependent.map' hk_ind (LinearMap.inl K Z P) hinl_ker
  have hcoords :
      (fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inr k) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        fun k : κ => LinearMap.inl K Z P (kernel k) := by
    funext k
    exact FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_kernel
      f imageBasis lift kernel hlift hk_ind hk_span k
  rw [hcoords]
  exact finrank_span_eq_card hli

/--
The pure pivot axis has dimension `|ι| + |κ|`, split as the sheared `A₇a` and `A₇b` spans.

This is the count behind the split of the `Ψ₇` coordinates into the displayed `Ψ₇a` and
`Ψ₇b` blocks in Section 5.5.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_finrank_eq_card_add
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K (LinearMap.range (LinearMap.inl K Z P)) =
      Fintype.card ι + Fintype.card κ := by
  let imageSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun i : ι =>
        FinePartition.GraphSplits.pivotAbsorbShear f
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
  let kernelSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun k : κ =>
        FinePartition.GraphSplits.pivotAbsorbShear f
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
  have hdis : Disjoint imageSpan kernelSpan := by
    dsimp [imageSpan, kernelSpan]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_image_disjoint_kernel_span
      f imageBasis lift kernel hlift hk_ind hk_span
  have himage : Module.finrank K imageSpan = Fintype.card ι := by
    dsimp [imageSpan]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_imageBranch_finrank_eq
      f imageBasis lift kernel hlift hk_ind hk_span
  have hkernel : Module.finrank K kernelSpan = Fintype.card κ := by
    dsimp [kernelSpan]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_kernelBranch_finrank_eq
      f imageBasis lift kernel hlift hk_ind hk_span
  have hinf : imageSpan ⊓ kernelSpan = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hdis
    exact hdis x hx.1 hx.2
  have hImageFinite : FiniteDimensional K imageSpan := by
    dsimp [imageSpan]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hKernelFinite : FiniteDimensional K kernelSpan := by
    dsimp [kernelSpan]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hdim :=
    Submodule.finrank_sup_add_finrank_inf_eq imageSpan kernelSpan
  have hsup : imageSpan ⊔ kernelSpan = LinearMap.range (LinearMap.inl K Z P) := by
    dsimp [imageSpan, kernelSpan]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_image_sup_kernel_span_eq_leftAxis
      f imageBasis lift kernel hlift hk_ind hk_span
  rw [hinf] at hdim
  simp [himage, hkernel] at hdim
  rw [hsup] at hdim
  exact hdim

/--
Given an `A₇a`/`A₇b` split of `f` (a basis of `range f` with lifts, and a basis of `ker f`), the
pure pivot axis `Z × 0` that the sheared split spans has dimension `finrank Z`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_finrank_eq_domain
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K (LinearMap.range (LinearMap.inl K Z P)) =
      Module.finrank K Z := by
  exact
    (FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_finrank_eq_card_add
      f imageBasis lift kernel hlift hk_ind hk_span).trans
      (FinePartition.GraphSplits.a7GraphSplit_card_add_eq_finrank_domain
        f imageBasis lift kernel hlift hk_ind hk_span)

/--
The case of `graphSplitBasis_sheared_leftAxis_finrank_eq_domain` for the standard choices of a
finite basis of `range f`, its lifts, and a finite basis of `ker f` (the A7 split of
Section 5.5, Step 2).
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_finrank_eq_domain_canonical
    (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)] :
    Module.finrank K (LinearMap.range (LinearMap.inl K Z P)) =
      Module.finrank K Z := by
  exact FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_finrank_eq_domain
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
    (linearMapKernelBasisInclusion f)
    (linearMapRangeBasisLift_apply f)
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)

/--
The A7 split of Section 5.5, Step 2 for the standard choices of range basis, lifts and kernel
basis: the sheared image vectors span the lifted image pivots, the sheared kernel vectors span
the kernel part of the pivot axis, the two spans are disjoint, together they span the pure
`z`-axis, and that axis has the dimension of `Z`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_canonical_package
    (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)] :
    let imageBasis := linearMapRangeFinBasis f
    let lift := linearMapRangeBasisLift f
    let kernel := linearMapKernelBasisInclusion f
    let imageSpan : Submodule K (Z × P) :=
      Submodule.span K
        (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel
              (linearMapRangeBasisLift_apply f)
              (linearMapKernelBasisInclusion_linearIndependent f)
              (linearMapKernelBasisInclusion_span f) (Sum.inl i) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
    let kernelSpan : Submodule K (Z × P) :=
      Submodule.span K
        (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel
              (linearMapRangeBasisLift_apply f)
              (linearMapKernelBasisInclusion_linearIndependent f)
              (linearMapKernelBasisInclusion_span f) (Sum.inr k) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
    imageSpan =
        (Submodule.span K (Set.range lift)).map (LinearMap.inl K Z P) ∧
      kernelSpan =
        LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
          LinearMap.range (LinearMap.inl K Z P) ∧
        Disjoint imageSpan kernelSpan ∧
          imageSpan ⊔ kernelSpan = LinearMap.range (LinearMap.inl K Z P) ∧
            Module.finrank K ↥(imageSpan ⊔ kernelSpan) = Module.finrank K Z := by
  classical
  let imageBasis := linearMapRangeFinBasis f
  let lift := linearMapRangeBasisLift f
  let kernel := linearMapKernelBasisInclusion f
  let imageSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
        FinePartition.GraphSplits.pivotAbsorbShear f
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel
            (linearMapRangeBasisLift_apply f)
            (linearMapKernelBasisInclusion_linearIndependent f)
            (linearMapKernelBasisInclusion_span f) (Sum.inl i) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
  let kernelSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
        FinePartition.GraphSplits.pivotAbsorbShear f
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel
            (linearMapRangeBasisLift_apply f)
            (linearMapKernelBasisInclusion_linearIndependent f)
            (linearMapKernelBasisInclusion_span f) (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
  have hImage :
      imageSpan =
        (Submodule.span K (Set.range lift)).map (LinearMap.inl K Z P) := by
    dsimp [imageSpan, imageBasis, lift, kernel]
    exact FinePartition.GraphSplits.a7GraphSplitBasis_sheared_image_span_eq
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  have hKernel :
      kernelSpan =
        LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
          LinearMap.range (LinearMap.inl K Z P) := by
    dsimp [kernelSpan, imageBasis, lift, kernel]
    exact FinePartition.GraphSplits.a7GraphSplitBasis_sheared_kernel_span_eq_inf_leftAxis
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  have hDis : Disjoint imageSpan kernelSpan := by
    dsimp [imageSpan, kernelSpan, imageBasis, lift, kernel]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_image_disjoint_kernel_span
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  have hSup : imageSpan ⊔ kernelSpan = LinearMap.range (LinearMap.inl K Z P) := by
    dsimp [imageSpan, kernelSpan, imageBasis, lift, kernel]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_image_sup_kernel_span_eq_leftAxis
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  have hRank :
      Module.finrank K ↥(imageSpan ⊔ kernelSpan) = Module.finrank K Z := by
    rw [hSup]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_leftAxis_finrank_eq_domain
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  exact ⟨hImage, hKernel, hDis, hSup, hRank⟩

/--
The full-coordinate form of the A7 split for the standard choices of range basis, lifts, kernel
basis and a basis of `P`: in `graphSplitBasis_sheared_top`, the `A₇a`/`A₇b` vectors span the pure
pivot axis, the auxiliary vectors span the axis `0 × P`, the two spans are disjoint, and together
they span `Z × P`.
-/
theorem FinePartition.A7Shear.graphSplitBasis_sheared_top_canonical_package
    (f : Z →ₗ[K] P)
    [Module.Finite K P]
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)] :
    let imageBasis := linearMapRangeFinBasis f
    let lift := linearMapRangeBasisLift f
    let kernel := linearMapKernelBasisInclusion f
    let rightBasis : Basis (Fin (Module.finrank K P)) K P := Module.finBasis K P
    let imageSpan : Submodule K (Z × P) :=
      Submodule.span K
        (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis
            (linearMapRangeBasisLift_apply f)
            (linearMapKernelBasisInclusion_linearIndependent f)
            (linearMapKernelBasisInclusion_span f) (Sum.inl (Sum.inl i)))
    let kernelSpan : Submodule K (Z × P) :=
      Submodule.span K
        (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis
            (linearMapRangeBasisLift_apply f)
            (linearMapKernelBasisInclusion_linearIndependent f)
            (linearMapKernelBasisInclusion_span f) (Sum.inl (Sum.inr k)))
    let rightSpan : Submodule K (Z × P) :=
      Submodule.span K
        (Set.range fun t : Fin (Module.finrank K P) =>
          FinePartition.A7Shear.graphSplitBasis_sheared_top
            f imageBasis lift kernel rightBasis
            (linearMapRangeBasisLift_apply f)
            (linearMapKernelBasisInclusion_linearIndependent f)
            (linearMapKernelBasisInclusion_span f) (Sum.inr t))
    imageSpan ⊔ kernelSpan = LinearMap.range (LinearMap.inl K Z P) ∧
      rightSpan = LinearMap.range (LinearMap.inr K Z P) ∧
        Disjoint (imageSpan ⊔ kernelSpan) rightSpan ∧
          (imageSpan ⊔ kernelSpan) ⊔ rightSpan = (⊤ : Submodule K (Z × P)) := by
  classical
  let imageBasis := linearMapRangeFinBasis f
  let lift := linearMapRangeBasisLift f
  let kernel := linearMapKernelBasisInclusion f
  let rightBasis : Basis (Fin (Module.finrank K P)) K P := Module.finBasis K P
  let imageSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
        FinePartition.A7Shear.graphSplitBasis_sheared_top
          f imageBasis lift kernel rightBasis
          (linearMapRangeBasisLift_apply f)
          (linearMapKernelBasisInclusion_linearIndependent f)
          (linearMapKernelBasisInclusion_span f) (Sum.inl (Sum.inl i)))
  let kernelSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
        FinePartition.A7Shear.graphSplitBasis_sheared_top
          f imageBasis lift kernel rightBasis
          (linearMapRangeBasisLift_apply f)
          (linearMapKernelBasisInclusion_linearIndependent f)
          (linearMapKernelBasisInclusion_span f) (Sum.inl (Sum.inr k)))
  let rightSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun t : Fin (Module.finrank K P) =>
        FinePartition.A7Shear.graphSplitBasis_sheared_top
          f imageBasis lift kernel rightBasis
          (linearMapRangeBasisLift_apply f)
          (linearMapKernelBasisInclusion_linearIndependent f)
          (linearMapKernelBasisInclusion_span f) (Sum.inr t))
  have hLeft :
      imageSpan ⊔ kernelSpan = LinearMap.range (LinearMap.inl K Z P) := by
    dsimp [imageSpan, kernelSpan, imageBasis, lift, kernel, rightBasis]
    exact
      FinePartition.A7Shear.imageKernel_span_eq_leftAxis
        f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
        (linearMapKernelBasisInclusion f) (Module.finBasis K P)
        (linearMapRangeBasisLift_apply f)
        (linearMapKernelBasisInclusion_linearIndependent f)
        (linearMapKernelBasisInclusion_span f)
  have hRight :
      rightSpan = LinearMap.range (LinearMap.inr K Z P) := by
    dsimp [rightSpan, imageBasis, lift, kernel, rightBasis]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_top_right_span_eq_rightAxis
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (Module.finBasis K P)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  have hDis : Disjoint (imageSpan ⊔ kernelSpan) rightSpan := by
    dsimp [imageSpan, kernelSpan, rightSpan, imageBasis, lift, kernel, rightBasis]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_top_imageKernel_disjoint_right
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (Module.finBasis K P)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  have hTop :
      (imageSpan ⊔ kernelSpan) ⊔ rightSpan = (⊤ : Submodule K (Z × P)) := by
    dsimp [imageSpan, kernelSpan, rightSpan, imageBasis, lift, kernel, rightBasis]
    exact FinePartition.A7Shear.graphSplitBasis_sheared_top_branch_sup_eq_top
      f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (Module.finBasis K P)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f)
  exact ⟨hLeft, hRight, hDis, hTop⟩

/-! ## The `A₇a/A₇b` index split (rank–nullity of the graph map)

The pivot-absorption shear identifies the `A₇` graph range (of dimension `finrank K Z`) with the
pure pivot axis `range inl`, and the sheared `A₇a`/`A₇b` vectors split that axis as
`imageSpan ⊕ kernelSpan` with `finrank (A₇a) = rank f`
(`FinePartition.A7Shear.graphSplitBasis_sheared_imageBranch_finrank_eq`) and
`finrank (A₇b) = nullity f`. Hence the index `Fin (finrank K Z)` of the graph block splits as
`Fin (rank f) ⊕ Fin (nullity f)`: the `A₇a` pivots matched with `Δ₀'` (`|Δ₀'| = |Ψ₇a|`) and the
`A₇b` coordinates. This is rank–nullity for `f` written as an `Equiv` of `Fin` types. -/

/--
**The `A₇a/A₇b` index split.** For `f : Z →ₗ[K] P` with `Z` finite-dimensional,
`Fin (finrank K Z) ≃ Fin (finrank K (range f)) ⊕ Fin (finrank K (ker f))`: the `A₇a` image block
(the pivots matched with `Δ₀'`, `|Δ₀'| = |Ψ₇a|`) plus the `A₇b` kernel block.

The equivalence is rank–nullity (`LinearMap.finrank_range_add_finrank_ker`) realized as a
`Fin`-sum `Equiv`; the corresponding statement about bases is
`graphSplitBasis_sheared_imageBranch_finrank_eq` and
`graphSplitBasis_sheared_kernelBranch_finrank_eq`.
-/
def FinePartition.A7Shear.aA7bIndexSplitEquiv
    (f : Z →ₗ[K] P) [FiniteDimensional K Z] :
    Fin (Module.finrank K Z) ≃
      Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (LinearMap.ker f)) :=
  (finCongr (LinearMap.finrank_range_add_finrank_ker f).symm).trans
    finSumFinEquiv.symm

/--
**The `A₇a/A₇b` index split for a space isomorphic to the domain.** Given a linear equivalence
`e : M ≃ₗ[K] Z` onto the domain of `f : Z →ₗ[K] P`, the index `Fin (finrank K M)` splits as
`Fin (finrank K (range f)) ⊕ Fin (finrank K (ker f))`, via `aA7bIndexSplitEquiv f` and
`finrank M = finrank Z`.

This reduces the statement that the `Ψ₇` coordinates split into `A₇a` and `A₇b` (Section 5.5)
to presenting them as the domain of a graph map `z ↦ z + σ(p)` onto the `Δ₀'` pivots
(Section 5.4).
-/
def FinePartition.A7Shear.aA7bIndexSplitEquiv_ofGraphPresentation
    {M : Type*} [AddCommGroup M] [Module K M]
    (f : Z →ₗ[K] P) [FiniteDimensional K Z] (e : M ≃ₗ[K] Z) :
    Fin (Module.finrank K M) ≃
      Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (LinearMap.ker f)) :=
  (finCongr (LinearEquiv.finrank_eq e)).trans
    (FinePartition.A7Shear.aA7bIndexSplitEquiv f)

/-! ## Equation (29): replicating single-copy `Σ`/`Φ` pivots into `CleanKAYZIndex`

Equations (26) and (29) of the paper replicate each single-copy `a`/`y`/`z` pivot of a `Σ`/`Φ`
block into several `a,y,z` coordinates: a `Σ₁` pivot `a_i` appears in the three displayed copies
`(a+y+z)_1` (i.e. `a₁, y₁, z₁`), a `Σ₂` pivot in two copies `(a+y)_2`, a `Σ₃` pivot in two copies
`(a+z)_3`, a `Σ₄` pivot once, a `Φ₅` pivot in two copies `(y+z)_5`, and a `Φ₆` pivot once.

The index `CleanKAYZIndex` of `Fourier.NormalForm` lays these copies out as
`ThriceIndex σ₁ ⊕ TwiceIndex σ₂ ⊕ TwiceIndex σ₃ ⊕ Fin σ₄ ⊕ TwiceIndex φ₅ ⊕ Fin φ₆`. This section
builds the bijection `cleanKAYZReplicationEquiv` between that index and the disjoint union, over
the single-copy index, of `Fin (multiplicity)` copy labels. -/

namespace Fourier.NormalForm

/--
The single-copy `a,y,z` index: one index per displayed `Σ`/`Φ` block of equation (26), i.e. one
copy of each of `Σ₁, Σ₂, Σ₃, Σ₄, Φ₅, Φ₆`.
-/
abbrev CleanKAYZSingleIndex (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :=
  ((((Fin sigma1 ⊕ Fin sigma2) ⊕ Fin sigma3) ⊕ Fin sigma4) ⊕ Fin phi5) ⊕
    Fin phi6

@[simp] theorem card_cleanKAYZSingleIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Fintype.card (CleanKAYZSingleIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) =
      sigma1 + sigma2 + sigma3 + sigma4 + phi5 + phi6 := by
  simp [CleanKAYZSingleIndex]

/--
The eq.(29) multiplicity of each single-copy `A,Y,Z` named block: a `Σ₁` block
is replicated `3` times (`a₁, y₁, z₁`), `Σ₂` and `Σ₃` twice, `Σ₄` once, `Φ₅`
twice (`y₅, z₅`), and `Φ₆` once.
-/
def cleanKAYZMultiplicity {sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ} :
    CleanKAYZSingleIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl _)))) => 3
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr _)))) => 2
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr _))) => 2
  | Sum.inl (Sum.inl (Sum.inr _)) => 1
  | Sum.inl (Sum.inr _) => 2
  | Sum.inr _ => 1

/--
**Two-copy replication.** `TwiceIndex n = Fin n ⊕ Fin n` is equivalent to `Fin n × Fin 2`: the
two copies of a `Σ₂` (resp. `Σ₃`, `Φ₅`) block, i.e. the displayed pairs `(a+y)_2`, `(a+z)_3` and
`(y+z)_5`. Built from `finSumFinEquiv` and `finProdFinEquiv`.
-/
def cleanKAYZ_twiceReplicationEquiv (n : ℕ) :
    TwiceIndex n ≃ Fin n × Fin 2 :=
  finSumFinEquiv.trans <|
    (finCongr (by ring)).trans <|
      finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 2) (Fin n))

/--
**Three-copy replication for `Σ₁`.** `ThriceIndex sigma1 = (Fin sigma1 ⊕ Fin sigma1) ⊕ Fin sigma1`
is equivalent to `Fin sigma1 × Fin 3`: the three copies `a₁, y₁, z₁` of the displayed triple
`(a+y+z)_1`. Built from `finSumFinEquiv` and `finProdFinEquiv`.
-/
def cleanKAYZ_sigma1ReplicationEquiv (sigma1 : ℕ) :
    ThriceIndex sigma1 ≃ Fin sigma1 × Fin 3 :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin sigma1))).trans <|
    (finSumFinEquiv (m := sigma1 + sigma1) (n := sigma1)).trans <|
      (finCongr (by ring)).trans <|
        finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 3) (Fin sigma1))

/--
**One-copy replication for `Σ₄` and `Φ₆`.** `Fin n ≃ Fin n × Fin 1`.
-/
def cleanKAYZ_onceReplicationEquiv (n : ℕ) :
    Fin n ≃ Fin n × Fin 1 :=
  (finCongr (Nat.mul_one n)).symm.trans (finProdFinEquiv (m := n) (n := 1)).symm

/--
The replicated index of equation (29): each single-copy block paired with `Fin` of its
multiplicity, associated in the same way as `CleanKAYZIndex`.
-/
abbrev CleanKAYZReplicatedIndex (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :=
  (((((Fin sigma1 × Fin 3 ⊕ Fin sigma2 × Fin 2) ⊕ Fin sigma3 × Fin 2) ⊕
        Fin sigma4 × Fin 1) ⊕
      Fin phi5 × Fin 2) ⊕
    Fin phi6 × Fin 1)

/--
**The replication bijection of equation (29).** `CleanKAYZIndex` is equivalent to
`CleanKAYZReplicatedIndex`, the disjoint union over the single-copy blocks of each block paired
with its copy multiplicity: `3` for `Σ₁` (`a₁, y₁, z₁`), `2` for `Σ₂`, `Σ₃`, `Φ₅`, and `1` for
`Σ₄`, `Φ₆`.

This is the index form of the paper's replication of each `Σ`/`Φ` pivot into its displayed
`(a+y+z)/(a+y)/(a+z)/(y+z)` copies; it lets a sum over the single-copy blocks (the `Σ`/`Φ`
partitions of `Form18Block`) be composed with the replicated coordinates.
-/
def cleanKAYZReplicationEquiv (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ≃
      CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr (cleanKAYZ_sigma1ReplicationEquiv sigma1)
            (cleanKAYZ_twiceReplicationEquiv sigma2))
          (cleanKAYZ_twiceReplicationEquiv sigma3))
        (cleanKAYZ_onceReplicationEquiv sigma4))
      (cleanKAYZ_twiceReplicationEquiv phi5))
    (cleanKAYZ_onceReplicationEquiv phi6)

@[simp] theorem card_cleanKAYZReplicatedIndex
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Fintype.card
        (CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) =
      cleanKAYZDim sigma1 sigma2 sigma3 sigma4 phi5 phi6 := by
  simp [CleanKAYZReplicatedIndex, cleanKAYZDim]
  ring

end Fourier.NormalForm

end Grassmann.Pseudorandom
