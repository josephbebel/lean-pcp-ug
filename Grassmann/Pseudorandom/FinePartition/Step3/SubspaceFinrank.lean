import Grassmann.Pseudorandom.FinePartition.GraphSplits
import Grassmann.Subspace.DirectSumBasis
import Grassmann.Pseudorandom.FinePartition.A7.Shear

/-!
# Rank identities for the Step 3 `A₁₁` block

In Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the span of the family `A₁₁ = {q_j + σ(·) : j ∈ Ω₂}`
of basis (19) is a subspace `C ≤ Z × P`, where `Z`
is the space of remaining `u` coordinates and `P` the space of `q_{Ω₂}, v` coordinates
(`FinePartition.GraphSplits.a11Projection` is the projection to `Z`).  This file proves basic
finrank facts (embedding a subspace into a product axis or through a subtype preserves its
finrank), defines the coordinates `projectionPair` (projection to `Z` together with the
`P`-coordinate), the chosen section of the projection with its `P`-coordinate noise, and
proves `projectionPair_sheared_range_eq_axis_sup_rightImage`: after the shear that absorbs the
noise, the block becomes the pure remaining-`u` axis plus the right-coordinate image
`rightCoordinateImage C`.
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

/-- Mapping a subspace into a product right-axis preserves its finrank. -/
theorem FinePartition.A11Shear.finrank_map_inr
    (U : Submodule K P) :
    Module.finrank K (U.map (LinearMap.inr K Z P)) = Module.finrank K U := by
  let liftOnU : U →ₗ[K] Z × P := (LinearMap.inr K Z P).comp U.subtype
  have hlift_inj : Function.Injective liftOnU := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg Prod.snd hxy
  have hrange : LinearMap.range liftOnU = U.map (LinearMap.inr K Z P) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hlift_inj

/-- A subspace embedded into the right coordinate axis is linearly equivalent to
its right-axis image. -/
def FinePartition.A11Shear.submoduleMapInrEquiv
    (U : Submodule K P) :
    U ≃ₗ[K] U.map (LinearMap.inr K Z P) where
  toFun p := ⟨LinearMap.inr K Z P (p : P), ⟨p, p.2, rfl⟩⟩
  invFun x :=
    ⟨(x : Z × P).2, by
      rcases x.2 with ⟨p, hp, hx⟩
      have hp_eq : p = (x : Z × P).2 := by
        have hsnd := congrArg Prod.snd hx
        simpa using hsnd
      rwa [← hp_eq]⟩
  left_inv p := by
    ext
    rfl
  right_inv x := by
    rcases x.2 with ⟨p, hp, hx⟩
    apply Subtype.ext
    change LinearMap.inr K Z P ((x : Z × P).2) = (x : Z × P)
    rw [← hx]
    rfl
  map_add' p q := by
    apply Subtype.ext
    ext <;> simp [map_add]
  map_smul' a p := by
    apply Subtype.ext
    ext <;> simp [map_smul]

@[simp] theorem FinePartition.A11Shear.submoduleMapInrEquiv_apply
    (U : Submodule K P) (p : U) :
    ((FinePartition.A11Shear.submoduleMapInrEquiv (K := K) (Z := Z) U p :
        U.map (LinearMap.inr K Z P)) : Z × P) =
      LinearMap.inr K Z P (p : P) := by
  rfl

/-- Mapping a subspace into a product left-axis preserves its finrank. -/
theorem FinePartition.A11Shear.finrank_map_inl
    (U : Submodule K Z) :
    Module.finrank K (U.map (LinearMap.inl K Z P)) = Module.finrank K U := by
  let liftOnU : U →ₗ[K] Z × P := (LinearMap.inl K Z P).comp U.subtype
  have hlift_inj : Function.Injective liftOnU := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg Prod.fst hxy
  have hrange : LinearMap.range liftOnU = U.map (LinearMap.inl K Z P) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hlift_inj

/-- Mapping a subspace through an ambient subtype preserves its finrank. -/
theorem FinePartition.A11Shear.finrank_map_subtype
    {E : Type*} [AddCommGroup E] [Module K E]
    (C : Submodule K E) (U : Submodule K C) :
    Module.finrank K (U.map C.subtype) = Module.finrank K U := by
  let liftOnU : U →ₗ[K] E := C.subtype.comp U.subtype
  have hlift_inj : Function.Injective liftOnU := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hxy
  have hrange : LinearMap.range liftOnU = U.map C.subtype := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hlift_inj

/-- The range of the remaining-`u` projection of the §5.5 `A₁₁` block. -/
abbrev FinePartition.A11Shear.ProjectionRange
    (C : Submodule K (Z × P)) : Type _ :=
  LinearMap.range (FinePartition.GraphSplits.a11Projection C)

/-- The `A₁₁` projection to `Z`, with codomain restricted to its range. -/
def FinePartition.A11Shear.projectionRangeMap
    (C : Submodule K (Z × P)) :
    C →ₗ[K] FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C :=
  (FinePartition.GraphSplits.a11Projection C).rangeRestrict

/--
The product coordinates of the `A₁₁` block used in Step 3: the first coordinate is
the remaining-`u` projection (in its range), and the second is the `P`-coordinate.
-/
def FinePartition.A11Shear.projectionPair
    (C : Submodule K (Z × P)) :
    C →ₗ[K] FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P :=
  (FinePartition.A11Shear.projectionRangeMap C).prod ((LinearMap.snd K Z P).comp C.subtype)

/--
The Step 3 product-coordinate map is injective: the remaining-`u` projection
together with the `P`-coordinate determines the `A₁₁` vector.
-/
theorem FinePartition.A11Shear.projectionPair_injective
    (C : Submodule K (Z × P)) :
    Function.Injective (FinePartition.A11Shear.projectionPair C) := by
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext
  · have hfstRange := congrArg Prod.fst hxy
    change ((FinePartition.A11Shear.projectionPair C x).1 : Z) =
      ((FinePartition.A11Shear.projectionPair C y).1 : Z)
    exact congrArg Subtype.val hfstRange
  · have hsnd := congrArg Prod.snd hxy
    simpa [FinePartition.A11Shear.projectionPair] using hsnd

/--
The first coordinate of the Step 3 product-coordinate map is the
remaining-`u` projection.
-/
@[simp] theorem FinePartition.A11Shear.projectionPair_fst
    (C : Submodule K (Z × P)) (x : C) :
    ((FinePartition.A11Shear.projectionPair C x).1 : Z) =
      ((x : Z × P).1) := by
  rfl

/--
The range of the (unsheared) Step 3 product-coordinate map has the same rank as the
`A₁₁` block.
-/
theorem FinePartition.A11Shear.projectionPair_range_finrank_eq
    (C : Submodule K (Z × P)) :
    Module.finrank K (LinearMap.range (FinePartition.A11Shear.projectionPair C)) =
      Module.finrank K C :=
  LinearMap.finrank_range_of_inj
    (FinePartition.A11Shear.projectionPair_injective C)

/--
The linear section of the `A₁₁` projection range determined by the chosen image
basis and its chosen lifts.
-/
def FinePartition.A11Shear.projectionSplitSection
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C) :
    FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C →ₗ[K] C :=
  (imageBasis.constr K) lift

/--
The `P`-coordinate noise of the chosen Step 3 section.  This is the
linear `σ` term that is absorbed into the enlarged `A₁₂` pivot block.
-/
def FinePartition.A11Shear.projectionSplitNoise
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C) :
    FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C →ₗ[K] P :=
  (LinearMap.snd K Z P).comp
    (C.subtype.comp (FinePartition.A11Shear.projectionSplitSection C imageBasis lift))

@[simp] theorem FinePartition.A11Shear.projectionSplitNoise_apply_imageBasis
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C) (i : ι) :
    FinePartition.A11Shear.projectionSplitNoise C imageBasis lift (imageBasis i) =
      ((lift i : C) : Z × P).2 := by
  simp [FinePartition.A11Shear.projectionSplitNoise,
    FinePartition.A11Shear.projectionSplitSection]

/--
The chosen Step 3 section is a right inverse of the projection onto the
remaining-`u` range.
-/
theorem FinePartition.A11Shear.projectionRangeMap_splitSection
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (u : FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) :
    FinePartition.A11Shear.projectionRangeMap C
        (FinePartition.A11Shear.projectionSplitSection C imageBasis lift u) =
      u := by
  have hmap :
      (FinePartition.A11Shear.projectionRangeMap C).comp
          (FinePartition.A11Shear.projectionSplitSection C imageBasis lift) =
        LinearMap.id := by
    apply imageBasis.ext
    intro i
    apply Subtype.ext
    simp [FinePartition.A11Shear.projectionRangeMap,
      FinePartition.A11Shear.projectionSplitSection, hlift i]
  exact congrFun (congrArg DFunLike.coe hmap) u

/--
After absorbing the noise of the chosen section, an `A₁₁` basis vector of the image part is
the pure remaining-`u` pivot given by its basis vector of the projection range.
-/
@[simp] theorem FinePartition.A11Shear.projectionSplitBasis_sheared_apply_image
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
    FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
        (FinePartition.A11Shear.projectionPair C
          (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i))) =
      LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (imageBasis i) := by
  rw [FinePartition.GraphSplits.a11ProjectionSplitBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  have hproj :
      (FinePartition.GraphSplits.a11Projection C).rangeRestrict (lift i) = imageBasis i := by
    apply Subtype.ext
    exact hlift i
  ext <;>
    simp [FinePartition.A11Shear.projectionPair,
      FinePartition.A11Shear.projectionRangeMap,
      FinePartition.A11Shear.projectionSplitNoise,
      FinePartition.A11Shear.projectionSplitSection, hproj]

/--
After the same shear, an `A₁₁` basis vector of the kernel part lies in the
right coordinate axis.
-/
@[simp] theorem FinePartition.A11Shear.projectionSplitBasis_sheared_apply_kernel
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
    FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
        (FinePartition.A11Shear.projectionPair C
          (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k))) =
      LinearMap.inr K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (((kernel k : C) : Z × P).2) := by
  rw [FinePartition.GraphSplits.a11ProjectionSplitBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  change FinePartition.GraphSplits.pivotAbsorbShear
      (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
      (FinePartition.A11Shear.projectionPair C (kernel k)) =
    LinearMap.inr K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
      (((kernel k : C) : Z × P).2)
  have hmem : kernel k ∈ LinearMap.ker (FinePartition.GraphSplits.a11Projection C) := by
    rw [← hk_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hzero : FinePartition.GraphSplits.a11Projection C (kernel k) = 0 := by
    simpa [LinearMap.mem_ker] using hmem
  have hpair :
      FinePartition.A11Shear.projectionPair C (kernel k) =
        ((0 :
            FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C),
          ((kernel k : C) : Z × P).2) := by
    ext <;>
      simp [FinePartition.A11Shear.projectionPair,
        FinePartition.A11Shear.projectionRangeMap, hzero]
  rw [hpair]
  simp [FinePartition.GraphSplits.pivotAbsorbShear]

/--
The right-coordinate subspace spanned by the kernel part of the Step 3 `A₁₁` basis:
the `P`-coordinates of the vectors of the `A₁₁` block that lie in the right coordinate axis.
-/
def FinePartition.A11Shear.rightCoordinateImage
    (C : Submodule K (Z × P)) : Submodule K P :=
  (C ⊓ LinearMap.range (LinearMap.inr K Z P)).map (LinearMap.snd K Z P)

/--
The Step 3 target subspace for the `A₁₁` block: the pure
remaining-`u` axis plus the right-coordinate image.
-/
abbrev FinePartition.A11Shear.ProjectionFinalSubspace
    (C : Submodule K (Z × P)) :
    Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
  LinearMap.range
      (LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
    (FinePartition.A11Shear.rightCoordinateImage C).map
      (LinearMap.inr K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)

/--
After choosing the Step 3 section of the projection and absorbing its `P`-coordinate
noise, the `A₁₁` block (in `projectionPair` coordinates) becomes the pure projection axis plus
the right-coordinate image.
-/
theorem FinePartition.A11Shear.projectionPair_sheared_range_eq_axis_sup_rightImage
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i) :
    (LinearMap.range (FinePartition.A11Shear.projectionPair C)).map
        (FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift) :
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) →ₗ[K]
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) =
      LinearMap.range
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
        (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  let U : Type v := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  let secMap := FinePartition.A11Shear.projectionSplitSection C imageBasis lift
  let noise := FinePartition.A11Shear.projectionSplitNoise C imageBasis lift
  let pairMap := FinePartition.A11Shear.projectionPair C
  let leftAxis : Submodule K (U × P) := LinearMap.range (LinearMap.inl K U P)
  let rightImage : Submodule K (U × P) :=
    (FinePartition.A11Shear.rightCoordinateImage C).map (LinearMap.inr K U P)
  change (LinearMap.range pairMap).map
      (FinePartition.GraphSplits.pivotAbsorbShear noise : (U × P) →ₗ[K] (U × P)) =
    leftAxis ⊔ rightImage
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases hy with ⟨c, rfl⟩
    let u : U := FinePartition.A11Shear.projectionRangeMap C c
    let sec : C := secMap u
    have hsec_proj : FinePartition.A11Shear.projectionRangeMap C sec = u := by
      dsimp [sec, secMap]
      exact FinePartition.A11Shear.projectionRangeMap_splitSection C imageBasis lift
        hlift u
    have hproj_eq :
        FinePartition.GraphSplits.a11Projection C sec = FinePartition.GraphSplits.a11Projection C c := by
      change ((FinePartition.A11Shear.projectionRangeMap C sec : U) : Z) =
        ((FinePartition.A11Shear.projectionRangeMap C c : U) : Z)
      rw [hsec_proj]
    have hker : c - sec ∈ LinearMap.ker (FinePartition.GraphSplits.a11Projection C) := by
      rw [LinearMap.mem_ker]
      rw [map_sub, hproj_eq]
      simp
    have hrightAxis :
        ((c - sec : C) : Z × P) ∈ LinearMap.range (LinearMap.inr K Z P) := by
      have hzero : ((c - sec : C) : Z × P).1 = 0 := by
        have hker0 : FinePartition.GraphSplits.a11Projection C (c - sec) = 0 := by
          simpa [LinearMap.mem_ker] using hker
        simpa [FinePartition.GraphSplits.a11Projection] using hker0
      refine ⟨((c - sec : C) : Z × P).2, ?_⟩
      ext
      · exact hzero.symm
      · rfl
    have hrightCoord :
        ((c - sec : C) : Z × P).2 ∈ FinePartition.A11Shear.rightCoordinateImage C := by
      refine ⟨((c - sec : C) : Z × P), ?_, rfl⟩
      exact ⟨(c - sec).2, hrightAxis⟩
    have hleft :
        LinearMap.inl K U P u ∈ leftAxis := ⟨u, rfl⟩
    have hright :
        LinearMap.inr K U P (((c - sec : C) : Z × P).2) ∈ rightImage :=
      ⟨((c - sec : C) : Z × P).2, hrightCoord, rfl⟩
    have hdecomp :
        FinePartition.GraphSplits.pivotAbsorbShear noise (pairMap c) =
          LinearMap.inl K U P u +
            LinearMap.inr K U P (((c - sec : C) : Z × P).2) := by
      ext <;>
        simp [pairMap, noise, secMap, sec, u,
          FinePartition.A11Shear.projectionPair,
          FinePartition.A11Shear.projectionRangeMap,
          FinePartition.A11Shear.projectionSplitNoise,
          FinePartition.A11Shear.projectionSplitSection]
    change FinePartition.GraphSplits.pivotAbsorbShear noise (pairMap c) ∈ leftAxis ⊔ rightImage
    rw [hdecomp]
    exact Submodule.add_mem_sup hleft hright
  · apply sup_le
    · rintro x ⟨u, rfl⟩
      let sec : C := secMap u
      refine ⟨pairMap sec, ⟨sec, rfl⟩, ?_⟩
      have hsec_proj : FinePartition.A11Shear.projectionRangeMap C sec = u := by
        dsimp [sec, secMap]
        exact FinePartition.A11Shear.projectionRangeMap_splitSection C imageBasis lift
          hlift u
      change FinePartition.GraphSplits.pivotAbsorbShear noise (pairMap sec) =
        LinearMap.inl K U P u
      ext
      · change ((FinePartition.A11Shear.projectionRangeMap C sec : U) : Z) = (u : Z)
        exact congrArg Subtype.val hsec_proj
      · change ((sec : C) : Z × P).2 -
          noise (FinePartition.A11Shear.projectionRangeMap C sec) = 0
        rw [hsec_proj]
        have hnoise : noise u = ((sec : C) : Z × P).2 := rfl
        rw [hnoise]
        simp
    · rintro x ⟨p, hp, rfl⟩
      rcases hp with ⟨y, hy, hy_snd⟩
      rcases hy with ⟨hyC, hyRight⟩
      let c : C := ⟨y, hyC⟩
      have hy_fst : y.1 = 0 := by
        rcases hyRight with ⟨p0, hp0⟩
        rw [← hp0]
        rfl
      have hproj_zero : FinePartition.GraphSplits.a11Projection C c = 0 := by
        simp [FinePartition.GraphSplits.a11Projection, c, hy_fst]
      have hu_zero : FinePartition.A11Shear.projectionRangeMap C c = 0 := by
        apply Subtype.ext
        exact hproj_zero
      refine ⟨pairMap c, ⟨c, rfl⟩, ?_⟩
      change FinePartition.GraphSplits.pivotAbsorbShear noise (pairMap c) =
        LinearMap.inr K U P p
      ext
      · change ((FinePartition.A11Shear.projectionRangeMap C c : U) : Z) = ((0 : U) : Z)
        exact congrArg Subtype.val hu_zero
      · change ((c : C) : Z × P).2 - noise (FinePartition.A11Shear.projectionRangeMap C c) =
          p
        rw [hu_zero]
        simp [noise]
        simpa [c] using hy_snd


end Grassmann.Pseudorandom
