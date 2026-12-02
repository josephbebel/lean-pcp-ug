import Grassmann.Pseudorandom.FinePartition.A7.Shear
import Grassmann.Pseudorandom.FinePartition.PQDecomposition

/-!
# The A₇ coordinate basis of `Z × P`

Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the family A₇ = {z_k : k ∈ Ψ₇} of basis (19) along the map
`f : z_{Ψ₇} → p_{Δ₀}` read off its `p_{Δ₀}` components. For a linear map `f : Z → P` (the A₇
graph map), this file builds a basis of `Z × P` in four blocks: lifts to `Z` of a basis of
`range f` (`Ψ₇a`), a basis of `ker f` (`Ψ₇b`), the basis of `range f` itself in `P` (`Δ₀'`), and
a basis of a complement of `range f` in `P` (`Δ₀''`). The coordinate equivalence
`coordinateEquiv` reads the range lifts, the kernel vectors and the two `P`-blocks as standard
basis vectors, and a graph vector `(z, f z)` of a range lift as the sum of its `Ψ₇a` and `Δ₀'`
basis vectors, as required by the rows A₇a = {z_k + p_s : k ∈ Ψ₇a, s ∈ Δ₀'} of equation (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open FinePartition.PQ

universe u v w

variable {K : Type u} {Z : Type v} {P : Type w}
variable [Field K] [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

/-- The basis of `P` formed by a basis of `range f` (indexed by
`Fin (finrank (range f))`) followed by a basis of the complement `a7GraphCodomainComplement f`.
These are the `Δ₀'` and `Δ₀''` blocks of the A₇ split. -/
noncomputable def FinePartition.A7.CoordinateBasis.codomainSplitBasis
    [FiniteDimensional K P] (f : Z →ₗ[K] P) :
    Module.Basis
      (Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (a7GraphCodomainComplement f))) K P :=
  ((linearMapRangeFinBasis f).prod
      (Module.finBasis K (a7GraphCodomainComplement f))).map
    (Submodule.prodEquivOfIsCompl _ _ (a7GraphCodomainComplement_isCompl f))

@[simp] theorem FinePartition.A7.CoordinateBasis.codomainSplitBasis_apply_range
    [FiniteDimensional K P] (f : Z →ₗ[K] P)
    (j : Fin (Module.finrank K (LinearMap.range f))) :
    FinePartition.A7.CoordinateBasis.codomainSplitBasis f (Sum.inl j) =
      (linearMapRangeFinBasis f j : LinearMap.range f) := by
  simp only [FinePartition.A7.CoordinateBasis.codomainSplitBasis, Module.Basis.map_apply,
    Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
    Submodule.coe_prodEquivOfIsCompl']
  simp

@[simp] theorem FinePartition.A7.CoordinateBasis.codomainSplitBasis_apply_complement
    [FiniteDimensional K P] (f : Z →ₗ[K] P)
    (j : Fin (Module.finrank K (a7GraphCodomainComplement f))) :
    FinePartition.A7.CoordinateBasis.codomainSplitBasis f (Sum.inr j) =
      (Module.finBasis K (a7GraphCodomainComplement f) j :
        a7GraphCodomainComplement f) := by
  simp only [FinePartition.A7.CoordinateBasis.codomainSplitBasis, Module.Basis.map_apply,
    Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
    Submodule.coe_prodEquivOfIsCompl']
  simp

/-- The A₇ basis of `Z × P`, with blocks `Ψ₇a` (lifts of the range basis, in `Z`), `Ψ₇b` (the
kernel basis, in `Z`), `Δ₀'` and `Δ₀''` (`codomainSplitBasis f`, in `P`), in that order. -/
noncomputable def FinePartition.A7.CoordinateBasis.axisSplitBasis
    [FiniteDimensional K Z] [FiniteDimensional K P]
    [Module.Finite K (LinearMap.range (f : Z →ₗ[K] P))]
    [Module.Finite K (LinearMap.ker f)] :
    Module.Basis
      ((Fin (Module.finrank K (LinearMap.range f)) ⊕
          Fin (Module.finrank K (LinearMap.ker f))) ⊕
        (Fin (Module.finrank K (LinearMap.range f)) ⊕
          Fin (Module.finrank K (a7GraphCodomainComplement f))))
      K (Z × P) :=
  FinePartition.A7Shear.graphSplitBasis_sheared_top
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
    (linearMapKernelBasisInclusion f) (FinePartition.A7.CoordinateBasis.codomainSplitBasis f)
    (linearMapRangeBasisLift_apply f)
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)

/-- Coordinates of `Z × P` in the four-block basis `axisSplitBasis`. -/
noncomputable def FinePartition.A7.CoordinateBasis.coordinateEquiv
    [FiniteDimensional K Z] [FiniteDimensional K P]
    [Module.Finite K (LinearMap.range (f : Z →ₗ[K] P))]
    [Module.Finite K (LinearMap.ker f)] :
    (Z × P) ≃ₗ[K]
      (((Fin (Module.finrank K (LinearMap.range f)) ⊕
          Fin (Module.finrank K (LinearMap.ker f))) ⊕
        (Fin (Module.finrank K (LinearMap.range f)) ⊕
          Fin (Module.finrank K (a7GraphCodomainComplement f)))) →₀ K) :=
  (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)).repr

@[simp] theorem FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_range
    [FiniteDimensional K Z] [FiniteDimensional K P]
    [Module.Finite K (LinearMap.range (f : Z →ₗ[K] P))]
    [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.range f))) :
    FinePartition.A7.CoordinateBasis.coordinateEquiv (f := f)
        (LinearMap.inl K Z P (linearMapRangeBasisLift f j)) =
      Finsupp.single (Sum.inl (Sum.inl j)) 1 := by
  rw [FinePartition.A7.CoordinateBasis.coordinateEquiv]
  rw [← FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_image
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (FinePartition.A7.CoordinateBasis.codomainSplitBasis f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f) j]
  exact (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)).repr_self _

@[simp] theorem FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_image
    [FiniteDimensional K Z] [FiniteDimensional K P]
    [Module.Finite K (LinearMap.range (f : Z →ₗ[K] P))]
    [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.range f))) :
    FinePartition.A7.CoordinateBasis.coordinateEquiv (f := f)
        (FinePartition.GraphSplits.a7GraphMap f (linearMapRangeBasisLift f j)) =
      Finsupp.single (Sum.inl (Sum.inl j)) 1 +
        Finsupp.single (Sum.inr (Sum.inl j)) 1 := by
  have hgraph :
      FinePartition.GraphSplits.a7GraphMap f (linearMapRangeBasisLift f j) =
        LinearMap.inl K Z P (linearMapRangeBasisLift f j) +
          LinearMap.inr K Z P
            (FinePartition.A7.CoordinateBasis.codomainSplitBasis f (Sum.inl j)) := by
    ext <;>
      simp [FinePartition.GraphSplits.a7GraphMap,
        FinePartition.A7.CoordinateBasis.codomainSplitBasis_apply_range,
        linearMapRangeBasisLift_apply]
  rw [hgraph, map_add,
    FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_range]
  congr 1
  rw [FinePartition.A7.CoordinateBasis.coordinateEquiv]
  rw [← FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_right
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (FinePartition.A7.CoordinateBasis.codomainSplitBasis f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f) (Sum.inl j)]
  exact (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)).repr_self _

@[simp] theorem FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_kernel
    [FiniteDimensional K Z] [FiniteDimensional K P]
    [Module.Finite K (LinearMap.range (f : Z →ₗ[K] P))]
    [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.ker f))) :
    FinePartition.A7.CoordinateBasis.coordinateEquiv (f := f)
        (FinePartition.GraphSplits.a7GraphMap f (linearMapKernelBasisInclusion f j)) =
      Finsupp.single (Sum.inl (Sum.inr j)) 1 := by
  have hkernel :
      FinePartition.GraphSplits.a7GraphMap f (linearMapKernelBasisInclusion f j) =
        LinearMap.inl K Z P (linearMapKernelBasisInclusion f j) := by
    ext
    · rfl
    · change f ((linearMapKernelFinBasis f j : LinearMap.ker f) : Z) = 0
      exact (linearMapKernelFinBasis f j).property
  rw [hkernel]
  rw [FinePartition.A7.CoordinateBasis.coordinateEquiv]
  rw [← FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_kernel
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (FinePartition.A7.CoordinateBasis.codomainSplitBasis f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f) j]
  exact (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)).repr_self _

@[simp] theorem FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_delta0
    [FiniteDimensional K Z] [FiniteDimensional K P]
    [Module.Finite K (LinearMap.range (f : Z →ₗ[K] P))]
    [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.range f)) ⊕
      Fin (Module.finrank K (a7GraphCodomainComplement f))) :
    FinePartition.A7.CoordinateBasis.coordinateEquiv (f := f)
        (LinearMap.inr K Z P (FinePartition.A7.CoordinateBasis.codomainSplitBasis f j)) =
      Finsupp.single (Sum.inr j) 1 := by
  rw [FinePartition.A7.CoordinateBasis.coordinateEquiv]
  rw [← FinePartition.A7Shear.graphSplitBasis_sheared_top_apply_right
    f (linearMapRangeFinBasis f) (linearMapRangeBasisLift f)
      (linearMapKernelBasisInclusion f) (FinePartition.A7.CoordinateBasis.codomainSplitBasis f)
      (linearMapRangeBasisLift_apply f)
      (linearMapKernelBasisInclusion_linearIndependent f)
      (linearMapKernelBasisInclusion_span f) j]
  exact (FinePartition.A7.CoordinateBasis.axisSplitBasis (f := f)).repr_self _

end Grassmann.Pseudorandom
