import Grassmann.Pseudorandom.FinePartition.A7.CoordinateBasis

/-!
# A₇ coordinates relative to a basis of the domain

Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the family A₇ = {z_k : k ∈ Ψ₇} of basis (19) along the linear
map `f : z_{Ψ₇} → p_{Δ₀}` read off its `p_{Δ₀}` components, into A₇a (`k ∈ Ψ₇a`, lifts of a basis
of `range f`) and A₇b (`k ∈ Ψ₇b`, a basis of `ker f`), with `Δ₀ = Δ₀' ∪ Δ₀''` and `Δ₀'`
spanning `range f`. For a linear map `f : Z → P` and a basis `b` of `Z` indexed by `ι`,
`FinePartition.A7.BasisWiring.coordinateEquivOfBasis` identifies `(ι →₀ K) × P` with the
four-block A₇ coordinates of `FinePartition.A7.CoordinateBasis.coordinateEquiv` (blocks `Ψ₇a`,
`Ψ₇b`, `Δ₀'`, `Δ₀''`). The simp lemmas compute it on graph vectors `(z, f z)` of range lifts, on
pure range lifts, on kernel vectors, and on pure `P` vectors. The equivalence is stated for an
arbitrary basis `b`, so these lemmas apply without unfolding the coefficient space to which it is
applied.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x

variable {K : Type u} {Z : Type v} {P : Type w} {ι : Type x}
variable [Field K] [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

/-- The A₇ coordinates of `(ι →₀ K) × P`: the coordinates of `b` on the first factor, followed
by `FinePartition.A7.CoordinateBasis.coordinateEquiv f`. -/
@[irreducible]
noncomputable def FinePartition.A7.BasisWiring.coordinateEquivOfBasis
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)] :
    ((ι →₀ K) × P) ≃ₗ[K]
      (((Fin (Module.finrank K (LinearMap.range f)) ⊕
          Fin (Module.finrank K (LinearMap.ker f))) ⊕
        (Fin (Module.finrank K (LinearMap.range f)) ⊕
          Fin (Module.finrank K
            (FinePartition.PQ.a7GraphCodomainComplement f)))) →₀ K) :=
  ((b.repr.symm).prodCongr (LinearEquiv.refl K P)).trans
    (FinePartition.A7.CoordinateBasis.coordinateEquiv (f := f))

@[simp] theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_image
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.range f))) :
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
        (b.repr (linearMapRangeBasisLift f j),
          f (linearMapRangeBasisLift f j)) =
      Finsupp.single (Sum.inl (Sum.inl j)) 1 +
        Finsupp.single (Sum.inr (Sum.inl j)) 1 := by
  rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
  exact FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_image j

@[simp] theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureRange
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.range f))) :
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
        (b.repr (linearMapRangeBasisLift f j), 0) =
      Finsupp.single (Sum.inl (Sum.inl j)) 1 := by
  rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
  exact FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_range j

@[simp] theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureKernel
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.ker f))) :
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
        (b.repr (linearMapKernelBasisInclusion f j), 0) =
      Finsupp.single (Sum.inl (Sum.inr j)) 1 := by
  rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
  have hzero : f (linearMapKernelBasisInclusion f j) = 0 := by
    change f ((linearMapKernelFinBasis f j : LinearMap.ker f) : Z) = 0
    exact (linearMapKernelFinBasis f j).property
  rw [← hzero]
  exact FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_kernel j

@[simp] theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_delta0
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (j : Fin (Module.finrank K (LinearMap.range f)) ⊕
      Fin (Module.finrank K (FinePartition.PQ.a7GraphCodomainComplement f))) :
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
        (0, FinePartition.A7.CoordinateBasis.codomainSplitBasis f j) =
      Finsupp.single (Sum.inr j) 1 := by
  rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [map_zero, LinearEquiv.refl_apply]
  exact FinePartition.A7.CoordinateBasis.coordinateEquiv_apply_delta0 j

/-- On a pure `P` vector `(0, p)`, `coordinateEquivOfBasis` gives the coordinates of `p` in
`codomainSplitBasis f`, placed in the `Δ₀` block. -/
@[simp] theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureDelta0
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (p : P) :
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p) =
      Finsupp.mapDomain Sum.inr
        ((FinePartition.A7.CoordinateBasis.codomainSplitBasis f).repr p) := by
  let pBasis := FinePartition.A7.CoordinateBasis.codomainSplitBasis f
  have hmap :
      (FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f).toLinearMap.comp
          (LinearMap.inr K (ι →₀ K) P) =
        (Finsupp.lmapDomain K K Sum.inr).comp pBasis.repr.toLinearMap := by
    apply pBasis.ext
    intro j
    change FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, pBasis j) = _
    rw [LinearMap.comp_apply]
    change FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, pBasis j) =
      (Finsupp.lmapDomain K K Sum.inr) (pBasis.repr (pBasis j))
    rw [pBasis.repr_self, Finsupp.lmapDomain_apply]
    simp only [Finsupp.mapDomain_single]
    exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_delta0 b f j
  exact LinearMap.congr_fun hmap p

end Grassmann.Pseudorandom
