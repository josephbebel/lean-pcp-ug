import Grassmann.Pseudorandom.FinePartition.Core.PQLift
import Grassmann.Pseudorandom.FinePartition.Coordinates

/-!
# Absorbing the `p_{Δ₁}` component with `A₈` rows

Step 2 of Section 5.5 of Khot–Minzer–Safra (ECCC TR18-006) removes the `p_{Δ₁}` component of
each row of the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19) by adding rows of the family
`A₈ = {p_i + σ(q) : i ∈ Δ₁}`, the rows of the Lemma A.3 partition whose `p`-coordinate is the
matched basis vector `p_d`, `d ∈ Δ₁`. This file performs that row operation (`absorb`) on an
arbitrary fourth-row (`M₄`) coefficient vector: it subtracts the combination of `A₈` lifts given
by the vector's own `Δ₁` coordinates. The result has the same Lemma A.2 projection
(`a2Projection_absorb`) and zero `Δ₁` coordinate (`deltaOneProjection_absorb`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.A8

/-- The Lemma A.3 partition of the core `P × Q` block of `fourthA2Kernel`, the fourth-row
coefficient vectors left after removing the Lemma A.2 blocks. -/
abbrev FourthPartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :=
  FinePartition.TriangularPartition
    (K := F2) (P := NormalForm.BlockCount.CoreP A)
    (Q := NormalForm.BlockCount.CoreQ A)
    (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
    (NormalForm.BlockCount.corePQBlock A hPairDis)

theorem deltaOnePIndex_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) :
    Function.Injective (fun d : H.delta1 => FinePartition.delta1PIndex H d) := by
  intro a b hab
  have h := congrArg H.partition hab
  simpa [FinePartition.delta1PIndex] using h

/-- The `Δ₁` coordinates of a core-`p` vector in the matched basis `H.pBasis`. -/
def deltaOneProjection
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) :
    NormalForm.BlockCount.CoreP A →ₗ[F2] (H.delta1 →₀ F2) :=
  (Finsupp.lcomapDomain
      (fun d : H.delta1 => FinePartition.delta1PIndex H d)
      (deltaOnePIndex_injective H)).comp
    H.pBasis.repr.toLinearMap

/-- The chosen lift to `fourthA2Kernel` of the `A₈` row with `p`-pivot `p_d`, `d ∈ Δ₁`. -/
noncomputable def correctionFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) :
    H.delta1 → NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  fun d => FinePartition.CorePQLift.fineCorePQLift A H
    (Sum.inl (Sum.inl (Sum.inl d)))

/-- The linear combination of the `A₈` lifts with the given `Δ₁` coefficients. -/
noncomputable def correctionMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) :
    (H.delta1 →₀ F2) →ₗ[F2] NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  Finsupp.linearCombination F2 (correctionFamily A H)

/-- The core-`p` coordinates of a vector of `fourthA2Kernel`. -/
def corePRead
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  (LinearMap.fst F2 (NormalForm.BlockCount.CoreP A)
      (NormalForm.BlockCount.CoreQ A)).comp
    (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis)

/-- Every vector of `fourthA2Kernel` has zero `p_{Δ₀}` coordinate in the matched basis. This
is the Lemma A.3 property that the `P`-projection of the kernel lies in the span of the four
blocks other than `Δ₀`. -/
theorem deltaZeroProjection_kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis)
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    FinePartition.Wiring.finePartitionDelta0Proj H
        (corePRead A (hPairDis := hPairDis) x) = 0 := by
  let pq := FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis x
  have hpq : pq ∈ NormalForm.BlockCount.corePQBlock A hPairDis := by
    exact ⟨x.1, x.property, rfl⟩
  have hp : corePRead A (hPairDis := hPairDis) x ∈
      (NormalForm.BlockCount.corePQBlock A hPairDis).map
        (LinearMap.fst F2 (NormalForm.BlockCount.CoreP A)
          (NormalForm.BlockCount.CoreQ A)) := by
    exact ⟨pq, hpq, rfl⟩
  have hspan := H.hWP_le hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro p ⟨s, rfl⟩
    rcases s with ((d | t) | o) | o <;>
      simp [FinePartition.Wiring.finePartitionDelta0Proj]
  · simp
  · intro p q _ _ hp hq
    simp [map_add, hp, hq]
  · intro a p _ hp
    simp [map_smul, hp]

/-- The core-`p` coordinate of the `A₈` lift for `d` is the matched basis vector `p_d`. -/
theorem corePRead_correctionFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) (d : H.delta1) :
    corePRead A (hPairDis := hPairDis) (correctionFamily A H d) =
      H.pBasis (FinePartition.delta1PIndex H d) := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H
        (Sum.inl (Sum.inl (Sum.inl d)))) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).1 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  exact H.a8_fst d

/-- The `Δ₁` coordinates of the matched basis vector `p_d` are `single d 1`. -/
@[simp] theorem deltaOneProjection_basis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) (d : H.delta1) :
    deltaOneProjection H (H.pBasis (FinePartition.delta1PIndex H d)) =
      Finsupp.single d 1 := by
  simp [deltaOneProjection, FinePartition.delta1PIndex]

/-- A linear combination of `A₈` lifts has `Δ₁` coordinates equal to its coefficients. -/
theorem deltaOneProjection_correctionMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) (r : H.delta1 →₀ F2) :
    deltaOneProjection H
        (corePRead A (hPairDis := hPairDis) (correctionMap A H r)) = r := by
  let read : (H.delta1 →₀ F2) →ₗ[F2] (H.delta1 →₀ F2) :=
    (deltaOneProjection H).comp
      ((corePRead A (hPairDis := hPairDis)).comp (correctionMap A H))
  change read r = r
  have hread : read =
      (LinearMap.id : (H.delta1 →₀ F2) →ₗ[F2] (H.delta1 →₀ F2)) := by
    apply Finsupp.lhom_ext
    intro d a
    simp [read, correctionMap, Finsupp.linearCombination_single,
      corePRead_correctionFamily]
  rw [hread]
  simp

/-- Subtract from `x` the combination of `A₈` lifts whose coefficients are the `Δ₁`
coordinates of `x`. -/
noncomputable def absorb
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  (LinearMap.id :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) -
    (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype.comp
      ((correctionMap A H).comp
        ((deltaOneProjection H).comp
          (NormalForm.BlockCount.corePProjOnFourth A hPairDis)))

/-- After `absorb`, the `Δ₁` coordinates of the core-`p` part are zero. -/
theorem deltaOneProjection_absorb
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis)
    (x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    deltaOneProjection H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis (absorb A H x)) = 0 := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  rw [absorb, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [map_sub]
  change deltaOneProjection H
      (NormalForm.BlockCount.corePProjOnFourth A hPairDis x -
        corePRead A (hPairDis := hPairDis)
          (correctionMap A H
            (deltaOneProjection H
              (NormalForm.BlockCount.corePProjOnFourth A hPairDis x)))) = 0
  rw [map_sub, deltaOneProjection_correctionMap, sub_self]

/-- `absorb` changes a fourth-row coefficient vector only by an element of `fourthA2Kernel`, so
its Lemma A.2 projection is unchanged. -/
theorem a2Projection_absorb
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FourthPartition A hPairDis)
    (x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (absorb A H x) =
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis x := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  rw [absorb, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have hkernel : NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
      (((NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype)
        (correctionMap A H
          (deltaOneProjection H
            (NormalForm.BlockCount.corePProjOnFourth A hPairDis x)))) = 0 :=
    (correctionMap A H
      (deltaOneProjection H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis x))).property
  rw [hkernel, sub_zero]

end FinePartition.A8

end Grassmann.Pseudorandom
