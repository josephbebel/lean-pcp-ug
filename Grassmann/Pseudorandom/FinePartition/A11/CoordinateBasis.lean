import Grassmann.Pseudorandom.FinePartition.Step3.SingleCopyPQNamedCarrier

/-!
# A₁₁ coordinate basis

Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits `Span(A₁₁)`, for the family A₁₁ = {q_j + σ(v,u) : j ∈ Ω₂},
into a part `{u_i + σ(q_{Ω₂}, v) : i ∈ Γ̄₀}` merged into A₁₂ and the part
`Span(A₁₁) ∩ Span(q_{Ω₂}, v)` kept as the new A₁₁. Abstractly, `C ⊆ Z × P` with `Z` the remaining
`u` coordinates (`u_{Γ̄}`) and `P` the `q_{Ω₂}, v` coordinates, and the split is along the
projection `a11Projection C : C → Z`.

The general shear construction takes an image basis, chosen lifts, and a kernel basis as
separate arguments. This file fixes the canonical bases of the range and kernel of
`a11Projection` once and defines the resulting sheared basis `shearedCoordinateBasis`, so that
later statements need not repeat those dependent arguments. Every object below is constructed
from `C`; no hypothesis is added.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w

variable {K : Type u} {Z : Type v} {P : Type w}
variable [Field K]
variable [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

/-- The index `Fin r` of the image part, `r` the rank of `a11Projection C`. -/
abbrev FinePartition.A11.CoordinateBasis.ImageIndex (C : Submodule K (Z × P)) :=
  Fin (Module.finrank K
    (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))

/-- The index `Fin k` of the kernel part, `k` the dimension of the kernel of `a11Projection C`. -/
abbrev FinePartition.A11.CoordinateBasis.KernelIndex (C : Submodule K (Z × P)) :=
  Fin (Module.finrank K
    (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)))

/-- The canonical basis of the range of `a11Projection C` (the absorbed `u` directions). -/
noncomputable def FinePartition.A11.CoordinateBasis.imageBasis
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))] :
    Basis (FinePartition.A11.CoordinateBasis.ImageIndex C) K
      (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) :=
  linearMapRangeFinBasis (FinePartition.GraphSplits.a11Projection C)

/-- Canonical preimages in `C` of the vectors of `imageBasis`. -/
noncomputable def FinePartition.A11.CoordinateBasis.imageLift
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))] :
    FinePartition.A11.CoordinateBasis.ImageIndex C → C :=
  linearMapRangeBasisLift (FinePartition.GraphSplits.a11Projection C)

/-- The canonical basis of the kernel of `a11Projection C`, as vectors of `C`. -/
noncomputable def FinePartition.A11.CoordinateBasis.kernelBasis
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))] :
    FinePartition.A11.CoordinateBasis.KernelIndex C → C :=
  linearMapKernelBasisInclusion (FinePartition.GraphSplits.a11Projection C)

/-- Every vector of `kernelBasis` lies in the kernel of `a11Projection C`. -/
@[simp] theorem FinePartition.A11.CoordinateBasis.projection_apply_kernelBasis
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))]
    (k : FinePartition.A11.CoordinateBasis.KernelIndex C) :
    FinePartition.GraphSplits.a11Projection C (FinePartition.A11.CoordinateBasis.kernelBasis C k) = 0 := by
  exact (linearMapKernelFinBasis (FinePartition.GraphSplits.a11Projection C) k).2

/--
The canonical Step-3 sheared basis. Its image part is the `u`-axis basis of the directions merged
into A₁₂, and its kernel part is the retained A₁₁ subspace inside the right coordinates
`Span(q_{Ω₂}, v)`.
-/
noncomputable def FinePartition.A11.CoordinateBasis.shearedCoordinateBasis
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))] :
    Basis
      (FinePartition.A11.CoordinateBasis.ImageIndex C ⊕
        FinePartition.A11.CoordinateBasis.KernelIndex C)
      K (FinePartition.A11Shear.ProjectionFinalSubspace C) :=
  FinePartition.A11Shear.projectionSplitBasis_sheared_axisSupRightImage C
    (FinePartition.A11.CoordinateBasis.imageBasis C)
    (FinePartition.A11.CoordinateBasis.imageLift C)
    (FinePartition.A11.CoordinateBasis.kernelBasis C)
    (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
    (linearMapKernelBasisInclusion_linearIndependent
      (FinePartition.GraphSplits.a11Projection C))
    (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C))

@[simp] theorem FinePartition.A11.CoordinateBasis.shearedCoordinateBasis_apply_image
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))]
    (i : FinePartition.A11.CoordinateBasis.ImageIndex C) :
    ((FinePartition.A11.CoordinateBasis.shearedCoordinateBasis C (Sum.inl i) :
          FinePartition.A11Shear.ProjectionFinalSubspace C) :
        FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      LinearMap.inl K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (FinePartition.A11.CoordinateBasis.imageBasis C i) := by
  exact
    FinePartition.A11Shear.axisBasis_apply_image
      C (FinePartition.A11.CoordinateBasis.imageBasis C)
      (FinePartition.A11.CoordinateBasis.imageLift C)
      (FinePartition.A11.CoordinateBasis.kernelBasis C)
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C)) i

@[simp] theorem FinePartition.A11.CoordinateBasis.shearedCoordinateBasis_apply_kernel
    (C : Submodule K (Z × P))
    [Module.Finite K (LinearMap.range (FinePartition.GraphSplits.a11Projection C))]
    [Module.Finite K (LinearMap.ker (FinePartition.GraphSplits.a11Projection C))]
    (k : FinePartition.A11.CoordinateBasis.KernelIndex C) :
    ((FinePartition.A11.CoordinateBasis.shearedCoordinateBasis C (Sum.inr k) :
          FinePartition.A11Shear.ProjectionFinalSubspace C) :
        FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C × P) =
      LinearMap.inr K
        (FinePartition.A11Shear.ProjectionRange (K := K) (Z := Z) (P := P) C) P
        (((FinePartition.A11.CoordinateBasis.kernelBasis C k : C) : Z × P).2) := by
  exact
    FinePartition.A11Shear.axisBasis_apply_kernel
      C (FinePartition.A11.CoordinateBasis.imageBasis C)
      (FinePartition.A11.CoordinateBasis.imageLift C)
      (FinePartition.A11.CoordinateBasis.kernelBasis C)
      (linearMapRangeBasisLift_apply (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_linearIndependent
        (FinePartition.GraphSplits.a11Projection C))
      (linearMapKernelBasisInclusion_span (FinePartition.GraphSplits.a11Projection C)) k

end Grassmann.Pseudorandom
