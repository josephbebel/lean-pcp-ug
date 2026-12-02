import Grassmann.Pseudorandom.FinePartition.Step3.ShearInverse

/-!
# Spans of the parts of the sheared `A₁₁` basis

In Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the full sheared basis
`FinePartition.A11Shear.projectionSplitBasis_sheared_top` of the product coordinate space has
three parts.  This file shows that the image part spans the pure remaining-`u` axis, the
kernel part spans the right-axis copy of the right-coordinate image, and the complement part
spans the right-axis copy of the chosen complement; it also counts dimensions, shows that a
suitable complement exists, and proves the basis-free rank decomposition
`finrank C = finrank (range of the projection) + finrank (rightCoordinateImage C)` of the
`A₁₁` block.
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
The image part of the full sheared Step 3 `A₁₁` basis spans the pure
remaining-`u` axis.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_image_span_eq_leftAxis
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
    Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inl i))) =
      LinearMap.range
        (LinearMap.inl K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  let U := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  have hcoords :
      (fun i : ι =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inl i))) =
        fun i : ι => LinearMap.inl K U P (imageBasis i) := by
    funext i
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_top_apply_image
      C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup i
  rw [hcoords]
  calc
    Submodule.span K (Set.range fun i : ι => LinearMap.inl K U P (imageBasis i)) =
        (Submodule.span K (Set.range fun i : ι => imageBasis i)).map
          (LinearMap.inl K U P) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨imageBasis i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule K U).map (LinearMap.inl K U P) := by
          rw [imageBasis.span_eq]
    _ = LinearMap.range (LinearMap.inl K U P) := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact ⟨y, rfl⟩
          · rintro ⟨y, rfl⟩
            exact ⟨y, trivial, rfl⟩

/--
The complement part of the full sheared Step 3 `A₁₁` basis spans the
right-axis copy of the chosen complement `Wc` of the right-coordinate image.
-/
theorem
    FinePartition.A11Shear.rightComplement_span_eq_rightAxis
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
    Submodule.span K
        (Set.range fun t : τ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inr t)) =
      Wc.map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  let U := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  have hcoords :
      (fun t : τ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inr t)) =
        fun t : τ => LinearMap.inr K U P ((rightComplementBasis t : Wc) : P) := by
    funext t
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_top_apply_rightComplement
      C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup t
  rw [hcoords]
  calc
    Submodule.span K
        (Set.range fun t : τ => LinearMap.inr K U P ((rightComplementBasis t : Wc) : P)) =
        (Submodule.span K (Set.range fun t : τ => ((rightComplementBasis t : Wc) : P))).map
          (LinearMap.inr K U P) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨((rightComplementBasis t : Wc) : P), ⟨t, rfl⟩, rfl⟩
          · rintro ⟨p, ⟨t, rfl⟩, rfl⟩
            exact ⟨t, rfl⟩
    _ = Wc.map (LinearMap.inr K U P) := by
          rw [submodule_span_subtype_basis_eq Wc rightComplementBasis]

/--
Dimension count for the full Step 3 basis: the dimension of the product coordinate space is
`(Fintype.card ι + Fintype.card κ) + Fintype.card τ` (image pivots, kernel vectors and
the basis of the complement `Wc`).
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_finrank_eq_card_add
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    (Wc : Submodule K P)
    (rightComplementBasis : Basis τ K Wc)
    [Fintype ι] [Fintype κ] [Fintype τ]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (hdis : Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc)
    (hsup : FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤) :
    Module.finrank K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      (Fintype.card ι + Fintype.card κ) + Fintype.card τ := by
  rw [Module.finrank_eq_card_basis
    (FinePartition.A11Shear.projectionSplitBasis_sheared_top
      C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup)]
  simp

/--
There is a subspace `Wc ≤ P` whose right-axis copy is disjoint from
`ProjectionFinalSubspace C` and together with it spans the whole product coordinate space
(any complement of the right-coordinate image will do).
-/
theorem FinePartition.A11Shear.projectionFinalSubspace_exists_rightComplement
    (C : Submodule K (Z × P)) :
    ∃ Wc : Submodule K P,
      Disjoint (FinePartition.A11Shear.ProjectionFinalSubspace C)
        (Wc.map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) ∧
      FinePartition.A11Shear.ProjectionFinalSubspace C ⊔
          Wc.map
            (LinearMap.inr K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) =
        (⊤ : Submodule K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) := by
  rcases Submodule.exists_isCompl (FinePartition.A11Shear.rightCoordinateImage C) with
    ⟨Wc, hWc⟩
  exact ⟨Wc,
    FinePartition.A11Shear.projectionFinalSubspace_disjoint_rightComplement
      C Wc hWc.disjoint,
    FinePartition.A11Shear.projectionFinalSubspace_sup_rightComplement_eq_top
      C Wc hWc.sup_eq_top⟩

/--
The full sheared Step 3 basis exists for the canonical choices: there is a complement `Wc` of
the right-coordinate image and a basis of the product coordinate space indexed by
`(Fin (finrank range) ⊕ Fin (finrank ker)) ⊕ Fin (finrank Wc)`.

This is the form of Step 3 used for basis (26), after the remaining-`u` image pivots have been
absorbed into the enlarged `A₁₂` block and the kernel coordinates have been confined to the
right axis.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_exists_top
    (C : Submodule K (Z × P))
    [Module.Finite K P]
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))] :
    ∃ Wc : Submodule K P,
      IsCompl (FinePartition.A11Shear.rightCoordinateImage C) Wc ∧
      Nonempty
        (Basis
          (((Fin (Module.finrank K (LinearMap.range
              (FinePartition.GraphSplits.a11Projection C)))) ⊕
            Fin (Module.finrank K (LinearMap.ker
              (FinePartition.GraphSplits.a11Projection C)))) ⊕
            Fin (Module.finrank K Wc))
          K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) := by
  classical
  let f := FinePartition.GraphSplits.a11Projection C
  let imageBasis := linearMapRangeFinBasis f
  let lift := linearMapRangeBasisLift f
  let kernel := linearMapKernelBasisInclusion f
  rcases Submodule.exists_isCompl (FinePartition.A11Shear.rightCoordinateImage C) with
    ⟨Wc, hWc⟩
  have : Module.Finite K Wc := inferInstance
  let rightComplementBasis : Basis (Fin (Module.finrank K Wc)) K Wc :=
    Module.finBasis K Wc
  refine ⟨Wc, hWc, ⟨?_⟩⟩
  exact FinePartition.A11Shear.projectionSplitBasis_sheared_top
    C imageBasis lift kernel Wc rightComplementBasis
    (linearMapRangeBasisLift_apply f)
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)
    hWc.disjoint hWc.sup_eq_top

/--
The image under the Step 3 shear of the range of `projectionPair C` has dimension
`finrank C`: the shear and the coordinates `projectionPair` are injective.
-/
theorem FinePartition.A11Shear.projectionPair_sheared_range_finrank_eq_block
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C) :
    Module.finrank K
        ((LinearMap.range (FinePartition.A11Shear.projectionPair C)).map
          (FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift) :
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) →ₗ[K]
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P))) =
      Module.finrank K C := by
  exact
    (LinearEquiv.finrank_map_eq
      (FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift))
      (LinearMap.range (FinePartition.A11Shear.projectionPair C))).trans
      (FinePartition.A11Shear.projectionPair_range_finrank_eq C)

/--
After the chosen section and shear, the pure remaining-`u` axis plus the right-coordinate
image has dimension `finrank C`, the rank of the `A₁₁` block.
-/
theorem FinePartition.A11Shear.projectionPair_axis_sup_rightImage_finrank_eq_block
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i) :
    Module.finrank K ↥
        (LinearMap.range
            (LinearMap.inl K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
          (FinePartition.A11Shear.rightCoordinateImage C).map
            (LinearMap.inr K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) =
      Module.finrank K C := by
  rw [← FinePartition.A11Shear.projectionPair_sheared_range_eq_axis_sup_rightImage
    C imageBasis lift hlift]
  exact FinePartition.A11Shear.projectionPair_sheared_range_finrank_eq_block
    C imageBasis lift

/--
Embedding the right-coordinate image back into the product
recovers the part `C ⊓ range inr` of the `A₁₁` block lying in the right coordinate axis.
-/
theorem FinePartition.A11Shear.rightCoordinateImage_map_inr_eq_inf_rightAxis
    (C : Submodule K (Z × P)) :
    (FinePartition.A11Shear.rightCoordinateImage C).map (LinearMap.inr K Z P) =
      C ⊓ LinearMap.range (LinearMap.inr K Z P) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with ⟨y, hy, hy_snd⟩
    have hy_eq : y = LinearMap.inr K Z P p := by
      rcases hy.2 with ⟨p0, hp0⟩
      have hp0_eq : p0 = p := by
        rw [← hp0] at hy_snd
        exact hy_snd
      rw [← hp0, hp0_eq]
    constructor
    · rw [← hy_eq]
      exact hy.1
    · exact ⟨p, rfl⟩
  · rintro ⟨hC, hright⟩
    rcases hright with ⟨p, rfl⟩
    refine ⟨p, ?_, rfl⟩
    exact ⟨LinearMap.inr K Z P p, ⟨hC, ⟨p, rfl⟩⟩, rfl⟩

/--
The kernel of the Step 3 projection has the same dimension as the right-coordinate image.
-/
theorem FinePartition.A11Shear.projection_ker_finrank_eq_rightCoordinateImage
    (C : Submodule K (Z × P)) :
    Module.finrank K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) =
      Module.finrank K (FinePartition.A11Shear.rightCoordinateImage C) := by
  have hkerMap :=
    FinePartition.A11Shear.finrank_map_subtype C
      (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
  have hrightMap :=
    FinePartition.A11Shear.finrank_map_inr (K := K)
      (Z := Z) (P := P) (FinePartition.A11Shear.rightCoordinateImage C)
  rw [FinePartition.GraphSplits.a11Projection_ker_map_subtype_eq_inf_rightAxis C] at hkerMap
  rw [FinePartition.A11Shear.rightCoordinateImage_map_inr_eq_inf_rightAxis C] at hrightMap
  exact hkerMap.symm.trans hrightMap

/--
Rank decomposition of Step 3: the dimension of the `A₁₁` block is the dimension of the range
of its remaining-`u` projection plus that of the right-coordinate image.
-/
theorem FinePartition.A11Shear.projection_finrank_eq_projectionRange_add_rightCoordinateImage
    (C : Submodule K (Z × P)) [FiniteDimensional K C] :
    Module.finrank K C =
      Module.finrank K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) +
        Module.finrank K (FinePartition.A11Shear.rightCoordinateImage C) := by
  have h :=
    LinearMap.finrank_range_add_finrank_ker (FinePartition.GraphSplits.a11Projection C)
  rw [FinePartition.A11Shear.projection_ker_finrank_eq_rightCoordinateImage C] at h
  exact h.symm

/--
Basis-free form of rank preservation: the pure projection axis plus the
right-coordinate image has dimension `finrank C`.
-/
theorem FinePartition.A11Shear.projection_axis_sup_rightImage_finrank_eq
    (C : Submodule K (Z × P))
    [FiniteDimensional K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C)]
    [FiniteDimensional K (FinePartition.A11Shear.rightCoordinateImage C)]
    [FiniteDimensional K C] :
    Module.finrank K ↥
        ((LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P).range ⊔
          (FinePartition.A11Shear.rightCoordinateImage C).map
            (LinearMap.inr K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) =
      Module.finrank K C := by
  let U := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  let W := FinePartition.A11Shear.rightCoordinateImage C
  let leftAxis : Submodule K (U × P) := LinearMap.range (LinearMap.inl K U P)
  let rightImage : Submodule K (U × P) := W.map (LinearMap.inr K U P)
  change Module.finrank K ↥(leftAxis ⊔ rightImage) = Module.finrank K C
  have hdis :
      Disjoint leftAxis rightImage := by
    have hright_le :
        rightImage ≤ LinearMap.range (LinearMap.inr K U P) := by
      rintro x ⟨p, _hp, rfl⟩
      exact ⟨p, rfl⟩
    dsimp [leftAxis]
    exact Disjoint.mono_right hright_le
      (FinePartition.GraphSplits.leftAxis_disjoint_rightAxis (K := K) (Z := U) (P := P))
  have hinf : leftAxis ⊓ rightImage = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hdis
    exact hdis x hx.1 hx.2
  have hleft : Module.finrank K leftAxis = Module.finrank K U := by
    have h :=
      FinePartition.A11Shear.finrank_map_inl (K := K) (Z := U) (P := P)
        (⊤ : Submodule K U)
    rw [Submodule.map_top] at h
    simpa [leftAxis] using h
  have hright : Module.finrank K rightImage = Module.finrank K W := by
    exact FinePartition.A11Shear.finrank_map_inr (K := K) (Z := U) (P := P) W
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq leftAxis rightImage
  rw [hinf] at hdim
  simp [hleft, hright] at hdim
  have hC :
      Module.finrank K C = Module.finrank K U + Module.finrank K W := by
    dsimp [U, W]
    exact FinePartition.A11Shear.projection_finrank_eq_projectionRange_add_rightCoordinateImage C
  rw [hC]
  exact hdim

/--
The `P`-coordinates of a family spanning the kernel of the Step 3 projection span the
right-coordinate image of `C ⊓ rightAxis`.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_kernel_snd_span_eq_rightCoordinateImage
    (C : Submodule K (Z × P))
    (kernel : κ → C)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P).2) =
      FinePartition.A11Shear.rightCoordinateImage C := by
  have hambient :
      Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P)) =
        C ⊓ LinearMap.range (LinearMap.inr K Z P) := by
    calc
      Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P)) =
          (Submodule.span K (Set.range kernel)).map C.subtype := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨k, rfl⟩
              exact ⟨kernel k, ⟨k, rfl⟩, rfl⟩
            · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
              exact ⟨k, rfl⟩
      _ = (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)).map C.subtype := by
            rw [hk_span]
      _ = C ⊓ LinearMap.range (LinearMap.inr K Z P) :=
            FinePartition.GraphSplits.a11Projection_ker_map_subtype_eq_inf_rightAxis C
  calc
    Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P).2) =
        (Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P))).map
          (LinearMap.snd K Z P) := by
          rw [Submodule.map_span]
          congr 1
          ext p
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨((kernel k : C) : Z × P), ⟨k, rfl⟩, rfl⟩
          · rintro ⟨x, ⟨k, hk⟩, rfl⟩
            rw [← hk]
            exact ⟨k, rfl⟩
    _ = (C ⊓ LinearMap.range (LinearMap.inr K Z P)).map (LinearMap.snd K Z P) := by
          rw [hambient]
    _ = FinePartition.A11Shear.rightCoordinateImage C := rfl

/--
The kernel part of the full sheared Step 3 `A₁₁` basis spans the
right-axis copy of the right-coordinate image.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_kernel_span_eq_rightAxis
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
    Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inr k))) =
      (FinePartition.A11Shear.rightCoordinateImage C).map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  let U := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C
  have hcoords :
      (fun k : κ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inr k))) =
        fun k : κ => LinearMap.inr K U P (((kernel k : C) : Z × P).2) := by
    funext k
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_top_apply_kernel
      C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup k
  rw [hcoords]
  calc
    Submodule.span K
        (Set.range fun k : κ => LinearMap.inr K U P (((kernel k : C) : Z × P).2)) =
        (Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P).2)).map
          (LinearMap.inr K U P) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨((kernel k : C) : Z × P).2, ⟨k, rfl⟩, rfl⟩
          · rintro ⟨p, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
    _ = (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K U P) := by
          rw [FinePartition.A11Shear.projectionSplitBasis_kernel_snd_span_eq_rightCoordinateImage
            C kernel hk_span]

/--
The image and kernel parts of the full sheared Step 3 `A₁₁` basis together span
`ProjectionFinalSubspace C`: the pure remaining-`u` axis plus the
right-coordinate image.
-/
theorem
    FinePartition.A11Shear.imageKernel_span_eq_finalSubspace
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
    Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inl i))) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inr k))) =
      FinePartition.A11Shear.ProjectionFinalSubspace C := by
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_top_image_span_eq_leftAxis
    C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup]
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_top_kernel_span_eq_rightAxis
    C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup]

/--
The span of the image and kernel parts of the full sheared Step 3 basis is disjoint from the
span of the complement part.
-/
theorem
    FinePartition.A11Shear.imageKernel_disjoint_rightComplement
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
    Disjoint
      (Submodule.span K
          (Set.range fun i : ι =>
            FinePartition.A11Shear.projectionSplitBasis_sheared_top
              C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
              (Sum.inl (Sum.inl i))) ⊔
        Submodule.span K
          (Set.range fun k : κ =>
            FinePartition.A11Shear.projectionSplitBasis_sheared_top
              C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
              (Sum.inl (Sum.inr k))))
      (Submodule.span K
        (Set.range fun t : τ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inr t))) := by
  rw [FinePartition.A11Shear.imageKernel_span_eq_finalSubspace
    C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup]
  rw [FinePartition.A11Shear.rightComplement_span_eq_rightAxis
    C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup]
  exact FinePartition.A11Shear.projectionFinalSubspace_disjoint_rightComplement C Wc hdis


end Grassmann.Pseudorandom
