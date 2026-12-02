import Grassmann.Pseudorandom.FinePartition.Step3.SubspaceFinrank

/-!
# Inverse of the Step 3 shear, and the sheared `A₁₁` basis

In Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the `A₁₁` block is sheared so that it becomes the pure
remaining-`u` axis plus the right-coordinate image (see
`Grassmann.Pseudorandom.FinePartition.Step3.SubspaceFinrank`).  This file shows that the
inverse shear maps that subspace back onto the range of `projectionPair C`, restricts the shear
to a linear equivalence between the two, builds the sheared `A₁₁` basis of the target
subspace, and completes it, using a basis of a complement of the right-coordinate image, to a
basis `projectionSplitBasis_sheared_top` of the whole product coordinate space.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {Z : Type v} {P : Type w}
variable [Field K]
variable [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

variable {ι : Type x} {κ : Type y} {τ : Type z}

/--
Inverse form of the Step 3 shear: the inverse shear maps the pure remaining-`u` axis plus
the right-coordinate image onto the range of `projectionPair C`.
-/
theorem FinePartition.A11Shear.projectionPair_shear_symm_map_axis_sup_rightImage_eq_range
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i) :
    (LinearMap.range
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
        (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)).map
        ((FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)).symm :
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) →ₗ[K]
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) =
      LinearMap.range (FinePartition.A11Shear.projectionPair C) := by
  let U : Type v := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  let noise := FinePartition.A11Shear.projectionSplitNoise C imageBasis lift
  let e := FinePartition.GraphSplits.pivotAbsorbShear noise
  let pairMap := FinePartition.A11Shear.projectionPair C
  let leftAxis : Submodule K (U × P) := LinearMap.range (LinearMap.inl K U P)
  let rightImage : Submodule K (U × P) :=
    (FinePartition.A11Shear.rightCoordinateImage C).map (LinearMap.inr K U P)
  change (leftAxis ⊔ rightImage).map (e.symm : (U × P) →ₗ[K] (U × P)) =
    LinearMap.range pairMap
  have hforward :
      (LinearMap.range pairMap).map (e : (U × P) →ₗ[K] (U × P)) =
        leftAxis ⊔ rightImage := by
    exact FinePartition.A11Shear.projectionPair_sheared_range_eq_axis_sup_rightImage
      C imageBasis lift hlift
  rw [← hforward]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨z, hz, rfl⟩
    simpa [e] using hz
  · intro hx
    refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
    simp [e]

/--
The Step 3 noise-absorbing shear, restricted to the range of `projectionPair C`, as a linear
equivalence onto the pure remaining-`u` axis plus the right-coordinate image.
-/
def FinePartition.A11Shear.projectionPairShearRangeEquiv
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i) :
    LinearMap.range (FinePartition.A11Shear.projectionPair C) ≃ₗ[K]
      FinePartition.A11Shear.ProjectionFinalSubspace C where
  toFun x :=
    ⟨FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
        (x :
          FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P),
      by
        change
          FinePartition.GraphSplits.pivotAbsorbShear
              (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
              (x :
                FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) ∈
            LinearMap.range
                (LinearMap.inl K
                  (FinePartition.A11Shear.ProjectionRange
                    (K := K) (Z := Z) (P := P) C) P) ⊔
              (FinePartition.A11Shear.rightCoordinateImage C).map
                (LinearMap.inr K
                  (FinePartition.A11Shear.ProjectionRange
                    (K := K) (Z := Z) (P := P) C) P)
        rw [← FinePartition.A11Shear.projectionPair_sheared_range_eq_axis_sup_rightImage
          C imageBasis lift hlift]
        exact ⟨x, x.2, rfl⟩⟩
  invFun x :=
    ⟨((FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)).symm :
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) →ₗ[K]
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P))
        (x :
          FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P),
      by
        rw [← FinePartition.A11Shear.projectionPair_shear_symm_map_axis_sup_rightImage_eq_range
          C imageBasis lift hlift]
        exact ⟨x, x.2, rfl⟩⟩
  left_inv x := by
    ext <;> simp
  right_inv x := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  map_smul' a x := by
    ext <;> simp

/--
The sheared Step 3 `A₁₁` basis of the subspace `ProjectionFinalSubspace C`
(axis plus right image).

It transports the basis `FinePartition.GraphSplits.a11ProjectionSplitBasis` of `C` through the
injective coordinates `projectionPair` and then through the noise-absorbing shear.
-/
noncomputable def FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Basis (ι ⊕ κ) K (FinePartition.A11Shear.ProjectionFinalSubspace C) :=
  (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
    hk_ind hk_span).map
    ((LinearEquiv.ofInjective (FinePartition.A11Shear.projectionPair C)
      (FinePartition.A11Shear.projectionPair_injective C)).trans
      (FinePartition.A11Shear.projectionPairShearRangeEquiv C imageBasis lift hlift))

@[simp] theorem
    FinePartition.A11Shear.axisBasis_apply_image
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (i : ι) :
    ((FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage
        C imageBasis lift kernel hlift hk_ind hk_span (Sum.inl i) :
          FinePartition.A11Shear.ProjectionFinalSubspace C) :
        FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (imageBasis i) := by
  simp [FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage,
    FinePartition.A11Shear.projectionPairShearRangeEquiv,
    LinearEquiv.ofInjective_apply]

@[simp] theorem
    FinePartition.A11Shear.axisBasis_apply_kernel
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (k : κ) :
    ((FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage
        C imageBasis lift kernel hlift hk_ind hk_span (Sum.inr k) :
          FinePartition.A11Shear.ProjectionFinalSubspace C) :
        FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      LinearMap.inr K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (((kernel k : C) : Z × P).2) := by
  simp [FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage,
    FinePartition.A11Shear.projectionPairShearRangeEquiv,
    LinearEquiv.ofInjective_apply]

/--
If `Wc` is disjoint from the right-coordinate image, then
`ProjectionFinalSubspace C` is disjoint from the right-axis copy of `Wc`.
-/
theorem FinePartition.A11Shear.projectionFinalSubspace_disjoint_rightComplement
    (C : Submodule K (Z × P))
    (Wc : Submodule K P)
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc) :
    Disjoint (FinePartition.A11Shear.ProjectionFinalSubspace C)
      (Wc.map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) := by
  let U := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  let W := FinePartition.A11Shear.rightCoordinateImage C
  let leftAxis : Submodule K (U × P) := LinearMap.range (LinearMap.inl K U P)
  let rightImage : Submodule K (U × P) := W.map (LinearMap.inr K U P)
  let rightComplement : Submodule K (U × P) := Wc.map (LinearMap.inr K U P)
  change Disjoint (leftAxis ⊔ rightImage) rightComplement
  rw [Submodule.disjoint_def]
  intro x hxFinal hxComp
  rcases hxComp with ⟨pComp, hpComp, hxCompEq⟩
  rcases Submodule.mem_sup.mp hxFinal with ⟨xLeft, hxLeft, xRight, hxRight, hxEq⟩
  rcases hxLeft with ⟨u, huEq⟩
  rcases hxRight with ⟨pRight, hpRight, hxRightEq⟩
  have hu_zero : u = 0 := by
    have hfst := congrArg Prod.fst (hxEq.trans hxCompEq.symm)
    rw [← huEq, ← hxRightEq] at hfst
    simpa using hfst
  have hright_eq_comp : pRight = pComp := by
    have hsnd := congrArg Prod.snd (hxEq.trans hxCompEq.symm)
    rw [← huEq, ← hxRightEq] at hsnd
    simpa using hsnd
  have hpCompW : pComp ∈ W := by
    rw [← hright_eq_comp]
    exact hpRight
  have hpCompBot : pComp ∈ (⊥ : Submodule K P) := by
    rw [Submodule.disjoint_def] at hdis
    exact hdis pComp hpCompW hpComp
  have hpComp_zero : pComp = 0 := by
    simpa using hpCompBot
  rw [← hxCompEq, hpComp_zero]
  rfl

/--
If the right-coordinate image and `Wc` together span `P`, then
`ProjectionFinalSubspace C` plus the right-axis copy of `Wc` is the whole product
coordinate space.
-/
theorem FinePartition.A11Shear.projectionFinalSubspace_sup_rightComplement_eq_top
    (C : Submodule K (Z × P))
    (Wc : Submodule K P)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤) :
    FinePartition.A11Shear.ProjectionFinalSubspace C ⊔
        Wc.map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) =
      (⊤ : Submodule K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) := by
  let U := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  let W := FinePartition.A11Shear.rightCoordinateImage C
  let leftAxis : Submodule K (U × P) := LinearMap.range (LinearMap.inl K U P)
  let rightImage : Submodule K (U × P) := W.map (LinearMap.inr K U P)
  let rightComplement : Submodule K (U × P) := Wc.map (LinearMap.inr K U P)
  change (leftAxis ⊔ rightImage) ⊔ rightComplement = (⊤ : Submodule K (U × P))
  apply le_antisymm
  · intro x hx
    trivial
  · intro x hx
    rcases x with ⟨u, p⟩
    have hpTop : p ∈ (⊤ : Submodule K P) := trivial
    rw [← hsup] at hpTop
    rcases Submodule.mem_sup.mp hpTop with ⟨pW, hpW, pC, hpC, hpEq⟩
    have hleft : LinearMap.inl K U P u ∈ leftAxis := ⟨u, rfl⟩
    have hright : LinearMap.inr K U P pW ∈ rightImage := ⟨pW, hpW, rfl⟩
    have hfinal : LinearMap.inl K U P u + LinearMap.inr K U P pW ∈
        leftAxis ⊔ rightImage :=
      Submodule.add_mem_sup hleft hright
    have hcomp : LinearMap.inr K U P pC ∈ rightComplement := ⟨pC, hpC, rfl⟩
    have hdecomp :
        (u, p) =
          (LinearMap.inl K U P u + LinearMap.inr K U P pW) +
            LinearMap.inr K U P pC := by
      ext
      · simp
      · simp [hpEq]
    rw [hdecomp]
    exact Submodule.add_mem_sup hfinal hcomp

/--
The full Step 3 basis of the product coordinate space, given a complement `Wc` of the
right-coordinate image and a basis of `Wc`.  It is indexed by `(ι ⊕ κ) ⊕ τ`: the image part
(`ι`) lies on the pure remaining-`u` axis, the kernel part (`κ`) lies in the right-coordinate
image, and the `τ` part is the basis of `Wc` placed in the right axis.
-/
noncomputable def FinePartition.A11Shear.projectionSplitBasis_sheared_top
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤) :
    Basis ((ι ⊕ κ) ⊕ τ) K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
  (submodulePairSumBasisSup
      (FinePartition.A11Shear.ProjectionFinalSubspace C)
      (Wc.map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P))
      (FinePartition.A11Shear.projectionFinalSubspace_disjoint_rightComplement
        C Wc hdis)
      (FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage
        C imageBasis lift kernel hlift hk_ind hk_span)
      (rightComplementBasis.map
        (FinePartition.A11Shear.submoduleMapInrEquiv
          (K := K)
          (Z := FinePartition.A11Shear.ProjectionRange
            (K := K) (Z := Z) (P := P) C)
          Wc))).map
    (LinearEquiv.ofEq _ _
      (FinePartition.A11Shear.projectionFinalSubspace_sup_rightComplement_eq_top
        C Wc hsup)) |>.map Submodule.topEquiv

@[simp] theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_apply_image
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤)
    (i : ι) :
    FinePartition.A11Shear.projectionSplitBasis_sheared_top
        C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
        (Sum.inl (Sum.inl i)) =
      LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (imageBasis i) := by
  simp [FinePartition.A11Shear.projectionSplitBasis_sheared_top]

@[simp] theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_apply_kernel
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤)
    (k : κ) :
    FinePartition.A11Shear.projectionSplitBasis_sheared_top
        C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
        (Sum.inl (Sum.inr k)) =
      LinearMap.inr K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (((kernel k : C) : Z × P).2) := by
  simp [FinePartition.A11Shear.projectionSplitBasis_sheared_top]

@[simp] theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_apply_rightComplement
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤)
    (t : τ) :
    FinePartition.A11Shear.projectionSplitBasis_sheared_top
        C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
        (Sum.inr t) =
      LinearMap.inr K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        ((rightComplementBasis t : Wc) : P) := by
  simp [FinePartition.A11Shear.projectionSplitBasis_sheared_top]

/--
On indices `Sum.inl _`, the full sheared Step 3 basis is the sheared basis
`projectionSplitBasis_sheared_axisSupRightImage` of `ProjectionFinalSubspace C`, viewed in the
product coordinate space.
-/
@[simp] theorem
    FinePartition.A11Shear.topBasis_apply_final
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤)
    (s : ι ⊕ κ) :
    ((FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage
        C imageBasis lift kernel hlift hk_ind hk_span s :
          FinePartition.A11Shear.ProjectionFinalSubspace C) :
        FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      FinePartition.A11Shear.projectionSplitBasis_sheared_top
        C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
        (Sum.inl s) := by
  cases s <;> simp

/--
On indices `Sum.inr _`, the full sheared Step 3 basis is the
chosen basis of `Wc` embedded into the product right axis.
-/
@[simp] theorem
    FinePartition.A11Shear.topBasis_apply_complement
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤)
    (t : τ) :
    ((rightComplementBasis.map
        (FinePartition.A11Shear.submoduleMapInrEquiv
          (K := K)
          (Z := FinePartition.A11Shear.ProjectionRange
            (K := K) (Z := Z) (P := P) C)
          Wc) t :
        Wc.map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) :
        FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      FinePartition.A11Shear.projectionSplitBasis_sheared_top
        C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
        (Sum.inr t) := by
  simp


end Grassmann.Pseudorandom
