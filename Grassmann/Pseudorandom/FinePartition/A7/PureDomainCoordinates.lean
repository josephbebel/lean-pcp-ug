import Grassmann.Pseudorandom.FinePartition.A7.BasisWiring

/-!
# A7 coordinates of pure domain vectors

Step 2 of Section 5.5 of Khot–Minzer–Safra (ECCC TR18-006) changes coordinates on
`Z ⊕ P = z_{Ψ₇} ⊕ p_{Δ₀}` along the A7 graph map `f : Z → P` read off the family `A₇` of
basis (19). On a pure `Z` vector `(z, 0)`, the generic form of this coordinate change,
`coordinateEquivOfBasis b f`, gives the coordinates of `z` in any basis of `Z` made of the chosen
range lifts and kernel vectors of `f`, placed in the `Ψ₇ₐ ⊕ Ψ₇b` block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x

/-- If `splitBasis` is a basis of `Z` whose `Sum.inl` vectors are the range lifts
`linearMapRangeBasisLift f` and whose `Sum.inr` vectors are the kernel vectors
`linearMapKernelBasisInclusion f`, then the A7 coordinates of `(z, 0)` are the
`splitBasis`-coordinates of the vector with `b`-coordinates `z`, placed in the `Ψ₇ₐ ⊕ Ψ₇b`
block. -/
theorem FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureDomain
    {K : Type u} {Z : Type v} {P : Type w} {ι : Type x}
    [Field K] [AddCommGroup Z] [AddCommGroup P] [Module K Z] [Module K P]
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)]
    (splitBasis : Module.Basis
      (Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (LinearMap.ker f))) K Z)
    (hrange : ∀ j, splitBasis (Sum.inl j) = linearMapRangeBasisLift f j)
    (hkernel : ∀ j, splitBasis (Sum.inr j) = linearMapKernelBasisInclusion f j)
    (z : ι →₀ K) :
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (z, 0) =
      Finsupp.mapDomain Sum.inl (splitBasis.repr (b.repr.symm z)) := by
  let RightIndex :=
    Fin (Module.finrank K (LinearMap.range f)) ⊕
      Fin (Module.finrank K (FinePartition.PQ.a7GraphCodomainComplement f))
  let OutputIndex :=
    (Fin (Module.finrank K (LinearMap.range f)) ⊕
      Fin (Module.finrank K (LinearMap.ker f))) ⊕ RightIndex
  let toShear : Z →ₗ[K] (OutputIndex →₀ K) :=
    (FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f).toLinearMap.comp
      ((LinearMap.inl K (ι →₀ K) P).comp b.repr.toLinearMap)
  let toSplit : Z →ₗ[K] (OutputIndex →₀ K) :=
    (Finsupp.lmapDomain K K Sum.inl).comp splitBasis.repr.toLinearMap
  have hmaps : toShear = toSplit := by
    apply splitBasis.ext
    intro j
    simp only [toShear, toSplit, OutputIndex, RightIndex, LinearMap.comp_apply,
      LinearMap.inl_apply, Finsupp.lmapDomain_apply]
    cases j with
    | inl j =>
        calc
          FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
              (b.repr (splitBasis (Sum.inl j)), 0) =
              FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
                (b.repr (linearMapRangeBasisLift f j), 0) :=
            congrArg (fun x : Z =>
              FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (b.repr x, 0))
              (hrange j)
          _ = Finsupp.single (Sum.inl (Sum.inl j)) 1 :=
            FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureRange b f j
          _ = Finsupp.mapDomain Sum.inl (Finsupp.single (Sum.inl j) 1) :=
            Finsupp.mapDomain_single.symm
          _ = Finsupp.mapDomain Sum.inl (splitBasis.repr (splitBasis (Sum.inl j))) :=
            congrArg (Finsupp.mapDomain Sum.inl) (splitBasis.repr_self (Sum.inl j)).symm
    | inr j =>
        calc
          FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
              (b.repr (splitBasis (Sum.inr j)), 0) =
              FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
                (b.repr (linearMapKernelBasisInclusion f j), 0) :=
            congrArg (fun x : Z =>
              FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (b.repr x, 0))
              (hkernel j)
          _ = Finsupp.single (Sum.inl (Sum.inr j)) 1 :=
            FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureKernel b f j
          _ = Finsupp.mapDomain Sum.inl (Finsupp.single (Sum.inr j) 1) :=
            Finsupp.mapDomain_single.symm
          _ = Finsupp.mapDomain Sum.inl (splitBasis.repr (splitBasis (Sum.inr j))) :=
            congrArg (Finsupp.mapDomain Sum.inl) (splitBasis.repr_self (Sum.inr j)).symm
  have h := LinearMap.congr_fun hmaps (b.repr.symm z)
  dsimp only [toShear, toSplit, OutputIndex, RightIndex, LinearMap.comp_apply,
    LinearMap.inl_apply, Finsupp.lmapDomain_apply] at h
  have hz : b.repr (b.repr.symm z) = z := b.repr.apply_symm_apply z
  calc
    FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (z, 0) =
        FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
          (b.repr (b.repr.symm z), 0) :=
      congrArg (fun coords : ι →₀ K =>
        FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (coords, 0)) hz.symm
    _ = Finsupp.mapDomain Sum.inl (splitBasis.repr (b.repr.symm z)) := h

end Grassmann.Pseudorandom
