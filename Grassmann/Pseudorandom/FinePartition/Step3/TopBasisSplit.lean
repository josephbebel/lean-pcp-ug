import Grassmann.Pseudorandom.FinePartition.Step3.ShearedBasisImageSpan

/-!
# The Step 3 split of the sheared `A₁₁` basis

In Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the `A₁₁` block `C ≤ Z × P` is sheared so that its
basis splits into an image part and a kernel part (see
`Grassmann.Pseudorandom.FinePartition.Step3.SubspaceFinrank`).  This file proves the subspace
form of that split, which is the basis-(26) split for this block: the image part spans the
pure remaining-`u` axis, the kernel part spans the right-axis copy of the right-coordinate
image, the two are disjoint, the image part has one independent vector per image index, and in
the full basis `projectionSplitBasis_sheared_top` the basis of the chosen complement completes
them to the whole product.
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
The three parts of the full Step 3 basis `projectionSplitBasis_sheared_top` (image pivots,
kernel vectors and the complement basis) together span the whole product coordinate space.
This is the basis-(26) split for the `A₁₁` block.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_top_branch_sup_eq_top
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
    (Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inl i))) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inl (Sum.inr k)))) ⊔
      Submodule.span K
        (Set.range fun t : τ =>
          FinePartition.A11Shear.projectionSplitBasis_sheared_top
            C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup
            (Sum.inr t)) =
      (⊤ : Submodule K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P)) := by
  rw [FinePartition.A11Shear.imageKernel_span_eq_finalSubspace
    C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup]
  rw [FinePartition.A11Shear.rightComplement_span_eq_rightAxis
    C imageBasis lift kernel Wc rightComplementBasis hlift hk_ind hk_span hdis hsup]
  exact FinePartition.A11Shear.projectionFinalSubspace_sup_rightComplement_eq_top C Wc hsup

/--
After the Step 3 shear, the image part spans the whole pure remaining-`u` axis.  This
is the subspace form of merging the image part into the enlarged `A₁₂`
block.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_image_span_eq_leftAxis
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
    Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inl i)))) =
      LinearMap.range
        (LinearMap.inl K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  have hcoords :
      (fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inl i)))) =
        fun i : ι =>
          LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
            (imageBasis i) := by
    funext i
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_apply_image
      C imageBasis lift kernel hlift hk_ind hk_span i
  rw [hcoords]
  calc
    Submodule.span K
        (Set.range fun i : ι =>
          LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
            (imageBasis i)) =
        (Submodule.span K (Set.range fun i : ι => imageBasis i)).map
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨imageBasis i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C)).map
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
          rw [imageBasis.span_eq]
    _ = LinearMap.range
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact ⟨y, rfl⟩
          · rintro ⟨y, rfl⟩
            exact ⟨y, trivial, rfl⟩

/--
After the Step 3 shear, the kernel part of the `A₁₁` basis spans the right-axis
copy of the right-coordinate image.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_kernel_span_eq_rightAxis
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
    Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inr k)))) =
      (FinePartition.A11Shear.rightCoordinateImage C).map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  have hcoords :
      (fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inr k)))) =
        fun k : κ =>
          LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
            (((kernel k : C) : Z × P).2) := by
    funext k
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_apply_kernel
      C imageBasis lift kernel hlift hk_ind hk_span k
  rw [hcoords]
  calc
    Submodule.span K
        (Set.range fun k : κ =>
          LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
            (((kernel k : C) : Z × P).2)) =
        (Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P).2)).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨((kernel k : C) : Z × P).2, ⟨k, rfl⟩, rfl⟩
          · rintro ⟨p, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
    _ = (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
          rw [FinePartition.A11Shear.projectionSplitBasis_kernel_snd_span_eq_rightCoordinateImage
            C kernel hk_span]

/--
After the Step 3 shear, the image and kernel parts together span the pure remaining-`u` axis
plus the right-coordinate image.  This is the subspace form of absorbing the image pivots into
`A₁₂` while keeping the kernel part of `A₁₁` on the right axis.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_span_eq_axis_sup_rightImage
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
    Submodule.span K
        (Set.range fun s : ι ⊕ κ =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span s))) =
      LinearMap.range
          (LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
        (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
  let imageFamily : ι →
      FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P :=
    fun i =>
      FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
        (FinePartition.A11Shear.projectionPair C
          (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i)))
  let kernelFamily : κ →
      FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P :=
    fun k =>
      FinePartition.GraphSplits.pivotAbsorbShear
        (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
        (FinePartition.A11Shear.projectionPair C
          (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k)))
  let fullFamily : ι ⊕ κ →
      FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P :=
    Sum.elim imageFamily kernelFamily
  have hfull :
      (fun s : ι ⊕ κ =>
        FinePartition.GraphSplits.pivotAbsorbShear
          (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
          (FinePartition.A11Shear.projectionPair C
            (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
              hk_ind hk_span s))) = fullFamily := by
    funext s
    cases s <;> rfl
  rw [hfull]
  change Submodule.span K (Set.range fullFamily) =
    LinearMap.range
        (LinearMap.inl K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
      (FinePartition.A11Shear.rightCoordinateImage C).map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)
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
  rw [hsplit]
  change Submodule.span K (Set.range imageFamily) ⊔
      Submodule.span K (Set.range kernelFamily) =
    LinearMap.range
        (LinearMap.inl K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ⊔
      (FinePartition.A11Shear.rightCoordinateImage C).map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_image_span_eq_leftAxis
    C imageBasis lift kernel hlift hk_ind hk_span]
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_kernel_span_eq_rightAxis
    C imageBasis lift kernel hlift hk_ind hk_span]

/--
The pure remaining-`u` axis is disjoint from the right-axis copy of the
right-coordinate image.  This is the direct-sum half of the sheared
`A₁₁` split.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_axis_disjoint_rightImage
    (C : Submodule K (Z × P)) :
    Disjoint
      (LinearMap.range
        (LinearMap.inl K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P))
      ((FinePartition.A11Shear.rightCoordinateImage C).map
        (LinearMap.inr K
          (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)) := by
  have hright_le :
      (FinePartition.A11Shear.rightCoordinateImage C).map
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) ≤
        LinearMap.range
          (LinearMap.inr K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P) := by
    rintro x ⟨p, _hp, rfl⟩
    exact ⟨p, rfl⟩
  exact Disjoint.mono_right hright_le
    (FinePartition.GraphSplits.leftAxis_disjoint_rightAxis
      (K := K)
      (Z := FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C)
      (P := P))

/--
After the Step 3 shear, the spans of the image part and of the kernel part are disjoint.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_image_disjoint_kernel_span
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
    Disjoint
      (Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inl i)))))
      (Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inr k))))) := by
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_image_span_eq_leftAxis
    C imageBasis lift kernel hlift hk_ind hk_span]
  rw [FinePartition.A11Shear.projectionSplitBasis_sheared_kernel_span_eq_rightAxis
    C imageBasis lift kernel hlift hk_ind hk_span]
  exact FinePartition.A11Shear.projectionSplitBasis_sheared_axis_disjoint_rightImage C

/--
After the Step 3 shear, the image part spans a subspace of dimension `Fintype.card ι`: one
independent vector for each remaining-`u` pivot merged into `A₁₂`.
-/
theorem FinePartition.A11Shear.projectionSplitBasis_sheared_imageBranch_finrank_eq
    (C : Submodule K (Z × P))
    (imageBasis :
      Basis ι K (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype ι]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K
        (Submodule.span K
          (Set.range fun i : ι =>
            FinePartition.GraphSplits.pivotAbsorbShear
              (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
              (FinePartition.A11Shear.projectionPair C
                (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                  hk_ind hk_span (Sum.inl i))))) =
      Fintype.card ι := by
  have hinl_ker :
      (LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P).ker =
        ⊥ := by
    ext z
    simp
  have hli :
      LinearIndependent K
        (fun i : ι =>
          LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
            (imageBasis i)) :=
    LinearIndependent.map' imageBasis.linearIndependent
      (LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P)
      hinl_ker
  have hcoords :
      (fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear
            (FinePartition.A11Shear.projectionSplitNoise C imageBasis lift)
            (FinePartition.A11Shear.projectionPair C
              (FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
                hk_ind hk_span (Sum.inl i)))) =
        fun i : ι =>
          LinearMap.inl K
            (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
            (imageBasis i) := by
    funext i
    exact FinePartition.A11Shear.projectionSplitBasis_sheared_apply_image
      C imageBasis lift kernel hlift hk_ind hk_span i
  rw [hcoords]
  exact finrank_span_eq_card hli


end Grassmann.Pseudorandom
