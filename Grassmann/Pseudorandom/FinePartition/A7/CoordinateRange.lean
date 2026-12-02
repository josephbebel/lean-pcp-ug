import Grassmann.Pseudorandom.FinePartition.A7.CoefficientShear

/-!
# The A₇ coordinates of the pure `Δ₀` axis

Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the family A₇ = {z_k : k ∈ Ψ₇} of basis (19) along a graph
map `z_{Ψ₇} → p_{Δ₀}`. The A₇ coordinate change `coordinateEquivOfBasis b f` maps the pure `P`
(`p_{Δ₀}`) axis `0 × P` onto the coefficient vectors supported on its two right-hand blocks
`Δ₀' ⊕ Δ₀''` (the range of the graph map and a complement of it). Stating this for the whole axis
lets the equation-(26) row computations avoid decomposing a `Δ₀` coefficient vector into single
coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom



universe u v w x

variable {K : Type u} {Z : Type v} {P : Type w} {ι : Type x}
variable [Field K] [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

/-- The image of the pure `Δ₀` axis `0 × P` under the A₇ coordinate change is the space of
coefficient vectors supported on the `Δ₀' ⊕ Δ₀''` block. -/
theorem FinePartition.A7.CoordinateRange.coordinateEquivOfBasis_pureDelta0_range
    [FiniteDimensional K Z] [FiniteDimensional K P]
    (b : Module.Basis ι K Z) (f : Z →ₗ[K] P)
    [Module.Finite K (LinearMap.range f)] [Module.Finite K (LinearMap.ker f)] :
    LinearMap.range
        ((FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f).toLinearMap.comp
          (LinearMap.inr K (ι →₀ K) P)) =
      Finsupp.supported K K
        (Set.range (Sum.inr :
          (Fin (Module.finrank K (LinearMap.range f)) ⊕
            Fin (Module.finrank K
              (FinePartition.PQ.a7GraphCodomainComplement f))) →
          ((Fin (Module.finrank K (LinearMap.range f)) ⊕
              Fin (Module.finrank K (LinearMap.ker f))) ⊕
            (Fin (Module.finrank K (LinearMap.range f)) ⊕
              Fin (Module.finrank K
                (FinePartition.PQ.a7GraphCodomainComplement f)))))) := by
  let pBasis := FinePartition.A7.CoordinateBasis.codomainSplitBasis f
  apply le_antisymm
  · rintro y ⟨p, rfl⟩
    change FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p) ∈
      Finsupp.supported K K (Set.range Sum.inr)
    have hp : p ∈ Submodule.span K (Set.range pBasis) := by
      rw [pBasis.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro q ⟨j, rfl⟩
      rw [FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_delta0]
      exact Finsupp.single_mem_supported K 1 ⟨j, rfl⟩
    · change FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f
          (0 : (ι →₀ K) × P) ∈ _
      rw [map_zero]
      exact (Finsupp.supported K K (Set.range Sum.inr)).zero_mem
    · intro p q _ _ hp hq
      have hmap :
          FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p + q) =
            FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p) +
              FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, q) := by
        rw [← map_add]
        congr 1
        ext <;> simp
      rw [hmap]
      exact Submodule.add_mem _ hp hq
    · intro a p _ hp
      have hmap :
          FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, a • p) =
            a • FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, p) := by
        rw [← map_smul]
        congr 1
        ext <;> simp
      rw [hmap]
      exact Submodule.smul_mem _ a hp
  · rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, ⟨k, rfl⟩, rfl⟩
    refine ⟨pBasis k, ?_⟩
    change FinePartition.A7.BasisWiring.coordinateEquivOfBasis b f (0, pBasis k) =
      Finsupp.single (Sum.inr k) 1
    exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_delta0 b f k

end Grassmann.Pseudorandom
