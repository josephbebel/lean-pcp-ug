import Grassmann.Pseudorandom.FinePartition.Step3.TopBasisSplit

/-!
# Rank of the sheared `A₁₁` block in Step 3

Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the `A₁₁` block `C ≤ Z × P` (see
`Grassmann.Pseudorandom.FinePartition.Step3.SubspaceFinrank`) into an image part, lifting a
basis of the range of the projection to `Z`, and a kernel part, a basis of its kernel.  After
the shear that absorbs the noise of the image part, this file shows: the kernel part spans a
space of dimension equal to the number of kernel vectors; the left axis plus the
right-coordinate image has dimension (number of image vectors) + (number of kernel vectors),
which is `finrank C`; and, for the canonical choice of bases, the image and kernel parts span
the left axis and the right-coordinate image, which are disjoint.  The last theorem adds a
basis of a complement of the right-coordinate image and shows that the three parts together
span the whole product space.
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
After the Step 3 shear, the kernel-part vectors of the `A₁₁` basis span a subspace of
dimension `Fintype.card κ`, the number of kernel vectors.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_kernelBranch_finrank_eq
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype κ]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K
        (Submodule.span K
          (Set.range fun k : κ =>
            FinePartition.GraphSplits.pivotAbsorbShear
              (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
              (FinePartition.A11Shear.projectionPair C
                (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                  hk_ind hk_span (Sum.inr k))))) =
      Fintype.card κ := by
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_kernel_span_eq_rightAxis
    C imageBasis lift kernel hlift hk_ind hk_span]
  rw [FinePartition.A11Shear.finrank_map_inr]
  have hrightMap :
      Module.finrank K ↥(C ⊓ LinearMap.range (LinearMap.inr K Z P)) =
        Module.finrank K (FinePartition.A11Shear.rightCoordinateImage C) := by
    have hfin :=
      FinePartition.A11Shear.finrank_map_inr (K := K) (Z := Z) (P := P)
        (FinePartition.A11Shear.rightCoordinateImage C)
    rw [FinePartition.A11Shear.rightCoordinateImage_map_inr_eq_inf_rightAxis C] at hfin
    exact hfin
  rw [← hrightMap]
  exact FinePartition.GraphSplits.a11ProjectionSplitBasis_kernelBranch_finrank_eq_inf_rightAxis
    C imageBasis lift kernel hlift hk_ind hk_span

/--
The left axis plus the right-coordinate image of the sheared Step 3 `A₁₁` block has dimension
`Fintype.card ι + Fintype.card κ`: one for each image-part and each kernel-part basis vector.

This is the dimension count used after the image part has been
absorbed into the enlarged `A₁₂` coordinates and the kernel part of `A₁₁`
has been confined to the right-coordinate block.
-/
theorem
    FinePartition.A11Shear.axisRightImage_finrank_eq_card_add
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K ↥
        ((LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P).range ⊔
          (FinePartition.A11Shear.rightCoordinateImage C).map
            (LinearMap.inr K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) =
      Fintype.card ι + Fintype.card κ := by
  let imageSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun i : ι =>
        FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
          (FinePartition.A11Shear.projectionPair C
            (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inl i))))
  let kernelSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun k : κ =>
        FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
          (FinePartition.A11Shear.projectionPair C
            (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inr k))))
  have hdis : Disjoint imageSpan kernelSpan := by
    dsimp [imageSpan, kernelSpan]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_image_disjoint_kernel_span
      C imageBasis lift kernel hlift hk_ind hk_span
  have himage : Module.finrank K imageSpan = Fintype.card ι := by
    dsimp [imageSpan]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_imageBranch_finrank_eq
      C imageBasis lift kernel hlift hk_ind hk_span
  have hkernel : Module.finrank K kernelSpan = Fintype.card κ := by
    dsimp [kernelSpan]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_kernelBranch_finrank_eq
      C imageBasis lift kernel hlift hk_ind hk_span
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
  have hsup :
      imageSpan ⊔ kernelSpan =
        (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P).range ⊔
          (FinePartition.A11Shear.rightCoordinateImage C).map
            (LinearMap.inr K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
    dsimp [imageSpan, kernelSpan]
    rw [FinePartition.A11Shear.projectionSplitBasis_sheared_image_span_eq_leftAxis
      C imageBasis lift kernel hlift hk_ind hk_span
    ]
    rw [FinePartition.A11Shear.projectionSplitBasis_sheared_kernel_span_eq_rightAxis
      C imageBasis lift kernel hlift hk_ind hk_span
    ]
  rw [hinf] at hdim
  simp [himage, hkernel] at hdim
  rw [hsup] at hdim
  exact hdim

/--
The Step 3 replacement of the `A₁₁` block preserves its rank: the pure remaining-`u` axis
together with the right-coordinate image has dimension `finrank C`.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_axis_sup_rightImage_finrank_eq_block
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K ↥
        ((LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P).range ⊔
          (FinePartition.A11Shear.rightCoordinateImage C).map
            (LinearMap.inr K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) =
      Module.finrank K C := by
  exact
    (FinePartition.A11Shear.axisRightImage_finrank_eq_card_add
      C imageBasis lift kernel hlift hk_ind hk_span).trans
      (FinePartition.GraphSplits.a11ProjectionSplit_finrank_eq
        C imageBasis lift kernel hlift hk_ind hk_span).symm

/--
The Step 3 split of the `A₁₁` block for the canonical bases (`linearMapRangeFinBasis`,
`linearMapRangeBasisLift` and `linearMapKernelBasisInclusion` of the projection to `Z`).

After the shear that absorbs the noise, the image part spans the pure remaining-`u` axis, the
kernel part spans the right-axis copy of the right-coordinate image, the two spans are
disjoint, and their sum has dimension `finrank C`.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_canonical_package
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))] :
    let f := FinePartition.GraphSplits.a11Projection C
    let imageBasis := linearMapRangeFinBasis f
    let lift := linearMapRangeBasisLift f
    let kernel := linearMapKernelBasisInclusion f
    let imageSpan : Submodule K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
      Submodule.span K
        (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel
                (linearMapRangeBasisLift_apply f)
                (linearMapKernelBasisInclusion_linearIndependent f)
                (linearMapKernelBasisInclusion_span f) (Sum.inl i))))
    let kernelSpan : Submodule K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
      Submodule.span K
        (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel
                (linearMapRangeBasisLift_apply f)
                (linearMapKernelBasisInclusion_linearIndependent f)
                (linearMapKernelBasisInclusion_span f) (Sum.inr k))))
    imageSpan =
        LinearMap.range
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ∧
      kernelSpan =
        (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ∧
        Disjoint imageSpan kernelSpan ∧
          Module.finrank K ↥(imageSpan ⊔ kernelSpan) = Module.finrank K C := by
  classical
  let f := FinePartition.GraphSplits.a11Projection C
  let imageBasis := linearMapRangeFinBasis f
  let lift := linearMapRangeBasisLift f
  let kernel := linearMapKernelBasisInclusion f
  let imageSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
        FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
          (FinePartition.A11Shear.projectionPair C
            (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel
              (linearMapRangeBasisLift_apply f)
              (linearMapKernelBasisInclusion_linearIndependent f)
              (linearMapKernelBasisInclusion_span f) (Sum.inl i))))
  let kernelSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
        FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
          (FinePartition.A11Shear.projectionPair C
            (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel
              (linearMapRangeBasisLift_apply f)
              (linearMapKernelBasisInclusion_linearIndependent f)
              (linearMapKernelBasisInclusion_span f) (Sum.inr k))))
  have hImage :
      imageSpan =
        LinearMap.range
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
    dsimp [imageSpan, f, imageBasis, lift, kernel]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_image_span_eq_leftAxis
      C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
  have hKernel :
      kernelSpan =
        (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
    dsimp [kernelSpan, f, imageBasis, lift, kernel]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_kernel_span_eq_rightAxis
      C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
  have hDis : Disjoint imageSpan kernelSpan := by
    dsimp [imageSpan, kernelSpan, f, imageBasis, lift, kernel]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_image_disjoint_kernel_span
      C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
  have hRankAxis :
      Module.finrank K ↥
          ((LinearMap.inl K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P).range ⊔
            (FinePartition.A11Shear.rightCoordinateImage C).map
              (LinearMap.inr K
                (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) =
        Module.finrank K C :=
    FinePartition.A11Shear.projectionSplitBasis_sheared_axis_sup_rightImage_finrank_eq_block
      C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
  have hRank : Module.finrank K ↥(imageSpan ⊔ kernelSpan) = Module.finrank K C := by
    rw [hImage, hKernel]
    exact hRankAxis
  exact ⟨hImage, hKernel, hDis, hRank⟩

/--
The Step 3 split of the full product coordinate space, for the canonical bases.

There is a complement `Wc` of the right-coordinate image and a basis of `Wc` such that, in the
sheared basis `projectionSplitBasis_sheared_top`, the image and kernel parts span
`ProjectionFinalSubspace C`, the complement part spans the image of `Wc` in the right axis,
this is disjoint from the first span, and all three parts span the whole product space.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_exists_canonical_package
    (C : Submodule K (Z × P))
    [Module.Finite K P]
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))] :
    ∃ Wc : Submodule K P,
      ∃ hWc : IsCompl (FinePartition.A11Shear.rightCoordinateImage C) Wc,
        ∃ rightComplementBasis : Basis (Fin (Module.finrank K Wc)) K Wc,
          let f := FinePartition.GraphSplits.a11Projection C
          let imageBasis := linearMapRangeFinBasis f
          let lift := linearMapRangeBasisLift f
          let kernel := linearMapKernelBasisInclusion f
          let imageSpan : Submodule K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
            Submodule.span K
              (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
                FinePartition.A11Shear.projectionSplitBasis_sheared_top
                  C imageBasis lift kernel Wc rightComplementBasis
                  (linearMapRangeBasisLift_apply f)
                  (linearMapKernelBasisInclusion_linearIndependent f)
                  (linearMapKernelBasisInclusion_span f)
                  (show Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc from
                    hWc.disjoint)
                  (show FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤ from
                    hWc.sup_eq_top)
                  (Sum.inl (Sum.inl i)))
          let kernelSpan : Submodule K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
            Submodule.span K
              (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
                FinePartition.A11Shear.projectionSplitBasis_sheared_top
                  C imageBasis lift kernel Wc rightComplementBasis
                  (linearMapRangeBasisLift_apply f)
                  (linearMapKernelBasisInclusion_linearIndependent f)
                  (linearMapKernelBasisInclusion_span f)
                  (show Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc from
                    hWc.disjoint)
                  (show FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤ from
                    hWc.sup_eq_top)
                  (Sum.inl (Sum.inr k)))
          let rightSpan : Submodule K
              (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
            Submodule.span K
              (Set.range fun t : Fin (Module.finrank K Wc) =>
                FinePartition.A11Shear.projectionSplitBasis_sheared_top
                  C imageBasis lift kernel Wc rightComplementBasis
                  (linearMapRangeBasisLift_apply f)
                  (linearMapKernelBasisInclusion_linearIndependent f)
                  (linearMapKernelBasisInclusion_span f)
                  (show Disjoint (FinePartition.A11Shear.rightCoordinateImage C) Wc from
                    hWc.disjoint)
                  (show FinePartition.A11Shear.rightCoordinateImage C ⊔ Wc = ⊤ from
                    hWc.sup_eq_top)
                  (Sum.inr t))
          imageSpan ⊔ kernelSpan = FinePartition.A11Shear.ProjectionFinalSubspace C ∧
            rightSpan =
              Wc.map
                (LinearMap.inr K
                  (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ∧
              Disjoint (imageSpan ⊔ kernelSpan) rightSpan ∧
                (imageSpan ⊔ kernelSpan) ⊔ rightSpan =
                  (⊤ : Submodule K
                    (FinePartition.A11Shear.ProjectionRange
                      (K := K) (Z := Z) (P := P) C × P)) := by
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
  refine ⟨Wc, hWc, rightComplementBasis, ?_⟩
  let imageSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun i : Fin (Module.finrank K (LinearMap.range f)) =>
        FinePartition.A11Shear.projectionSplitBasis_sheared_top
          C imageBasis lift kernel Wc rightComplementBasis
          (linearMapRangeBasisLift_apply f)
          (linearMapKernelBasisInclusion_linearIndependent f)
          (linearMapKernelBasisInclusion_span f)
          hWc.disjoint hWc.sup_eq_top (Sum.inl (Sum.inl i)))
  let kernelSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun k : Fin (Module.finrank K (LinearMap.ker f)) =>
        FinePartition.A11Shear.projectionSplitBasis_sheared_top
          C imageBasis lift kernel Wc rightComplementBasis
          (linearMapRangeBasisLift_apply f)
          (linearMapKernelBasisInclusion_linearIndependent f)
          (linearMapKernelBasisInclusion_span f)
          hWc.disjoint hWc.sup_eq_top (Sum.inl (Sum.inr k)))
  let rightSpan : Submodule K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) :=
    Submodule.span K
      (Set.range fun t : Fin (Module.finrank K Wc) =>
        FinePartition.A11Shear.projectionSplitBasis_sheared_top
          C imageBasis lift kernel Wc rightComplementBasis
          (linearMapRangeBasisLift_apply f)
          (linearMapKernelBasisInclusion_linearIndependent f)
          (linearMapKernelBasisInclusion_span f)
          hWc.disjoint hWc.sup_eq_top (Sum.inr t))
  have hFinal :
      imageSpan ⊔ kernelSpan = FinePartition.A11Shear.ProjectionFinalSubspace C := by
    dsimp [imageSpan, kernelSpan, f, imageBasis, lift, kernel, rightComplementBasis]
    exact
      FinePartition.A11Shear.imageKernel_span_eq_finalSubspace
        C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
        (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
        (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
        Wc (Module.finBasis K Wc)
        (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
        (linearMapKernelBasisInclusion_linearIndependent
          (FinePartition.GraphSplits.a11Projection C))
        (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
        hWc.disjoint hWc.sup_eq_top
  have hRight :
      rightSpan =
        Wc.map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
    dsimp [rightSpan, f, imageBasis, lift, kernel, rightComplementBasis]
    exact FinePartition.A11Shear.rightComplement_span_eq_rightAxis
      C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
      Wc (Module.finBasis K Wc)
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
      hWc.disjoint hWc.sup_eq_top
  have hDis : Disjoint (imageSpan ⊔ kernelSpan) rightSpan := by
    dsimp [imageSpan, kernelSpan, rightSpan, f, imageBasis, lift, kernel,
      rightComplementBasis]
    exact
      FinePartition.A11Shear.imageKernel_disjoint_rightComplement
        C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
        (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
        (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
        Wc (Module.finBasis K Wc)
        (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
        (linearMapKernelBasisInclusion_linearIndependent
          (FinePartition.GraphSplits.a11Projection C))
        (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
        hWc.disjoint hWc.sup_eq_top
  have hTop :
      (imageSpan ⊔ kernelSpan) ⊔ rightSpan =
        (⊤ : Submodule K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) := by
    dsimp [imageSpan, kernelSpan, rightSpan, f, imageBasis, lift, kernel,
      rightComplementBasis]
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_top_branch_sup_eq_top
      C (linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C))
      (linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C))
      Wc (Module.finBasis K Wc)
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))
      hWc.disjoint hWc.sup_eq_top
  exact ⟨hFinal, hRight, hDis, hTop⟩


end Grassmann.Pseudorandom
