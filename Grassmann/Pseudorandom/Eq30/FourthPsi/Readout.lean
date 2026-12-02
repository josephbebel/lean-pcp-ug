import Grassmann.Pseudorandom.Eq30.FourthRange.A7SourceCoordinates

/-!
# The `Psi7b` coordinates of the fourth-row coefficient basis

This file shows that the A₇-kernel coordinates of the fourth coefficient source are the `Psi7b`
coordinates of the fourth-row live/static coefficient basis
(`Basis26.FourthRow.liveStaticCoefficientBasis`) used for basis (26) in Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), §7. Here
`A₇ = {z_k : k ∈ Ψ₇}` is the seventh family of basis (19), which §5.5 Step 2 splits into a range
part `A₇a` (indices `Ψ₇a`) and a kernel part `A₇b` (indices `Ψ₇b`, the Lean `Psi7b`). The
fourth coefficient source is the space of form-(18) coefficient vectors of `rowspan(M₄)`; the
live/static basis splits its coordinates into the live ones, Fourier-expanded in (29), and the
static ones, held fixed. After the fourth coefficient shear (the Step 2 range/kernel change of
coordinates), each A₇ range or kernel basis vector of the seventh Lemma A.2 block becomes a
single coordinate (`shearedCoordinates_a7DomainBasis`); the basis vector indexed by a `Psi7b`
or A₇ range coordinate is the corresponding coefficient lift
(`liveStaticCoefficientBasis_apply_a7Kernel`, `liveStaticCoefficientBasis_apply_a7Range`); and
an A₇-kernel vector has exactly its `Psi7b` singleton coordinate
(`liveStaticCoefficientBasis_repr_a7KernelVector`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The coordinates of a vector of the seventh Lemma A.2 block (`A₇`) in the sheared fourth
coefficient basis: the A₇ coefficient coordinates followed by `shearedCoordinateEquiv`. -/
noncomputable def Basis26.FourthRow.shearedA7Coordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.z7Submodule →ₗ[F2]
      (Basis26.FourthRow.ShearedCoefficientIndex S H →₀ F2) :=
  (Basis26.FourthRow.shearedCoordinateEquiv S H).toLinearMap.comp
    (Basis26.FourthCoefficientBasis.a7CoefficientCoordinates A S H)

/-- Each A₇ range-or-kernel basis vector `a7DomainSplitBasis H side` has, after the fourth
coefficient shear, the single coordinate `side`. -/
theorem Basis26.FourthRow.shearedCoordinates_a7DomainBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (side : S.a7DomainIndex H) :
    Basis26.FourthRow.shearedA7Coordinates A S H
        (S.a7DomainSplitBasis H side) =
      Finsupp.single (Sum.inl (Sum.inr side)) 1 := by
  have hcoords := LinearMap.congr_fun
    (Basis26.FourthCoefficientBasis.a7CoefficientCoordinates_eq_embedded
      A S H) (S.a7DomainSplitBasis H side)
  let zcoords := S.z7CoordinateBasis.repr (S.a7DomainSplitBasis H side)
  have hdomain :
      S.a7DomainCoordinateEquiv H zcoords =
        Finsupp.single side 1 := by
    exact (S.a7DomainCoordinateEquiv_repr H
      (S.a7DomainSplitBasis H side)).trans
        ((S.a7DomainSplitBasis H).repr_self side)
  unfold Basis26.FourthRow.shearedA7Coordinates
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  calc
    _ = Basis26.FourthRow.shearedCoordinateEquiv S H
        (Basis26.FourthCoefficientBasis.embeddedA7Coordinates S H
          (S.a7DomainSplitBasis H side)) := congrArg _ hcoords
    _ = _ := by
      unfold Basis26.FourthCoefficientBasis.embeddedA7Coordinates
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      change Basis26.FourthRow.shearedCoordinateEquiv S H
          (Finsupp.mapDomain
            (Basis26.FourthCoefficientBasis.a7CoefficientIndex S H)
            zcoords) = _
      have hembed :
          Finsupp.mapDomain
              (Basis26.FourthCoefficientBasis.a7CoefficientIndex S H)
              zcoords =
            Finsupp.mapDomain Sum.inl
              (Finsupp.mapDomain (fun k => Sum.inr (Sum.inr k)) zcoords) := by
        rw [← Finsupp.mapDomain_comp]
        rfl
      rw [hembed]
      unfold Basis26.FourthRow.shearedCoordinateEquiv
      simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
      have hreindex :
          (Finsupp.domLCongr
            (Basis26.FourthRow.a2IndexEquivHead
              (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
              (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)) :
            (S.a2Index →₀ F2) ≃ₗ[F2]
              ((Basis26.FourthRow.HeadIndex S ⊕ Fin S.n7) →₀ F2))
              (Finsupp.mapDomain
                (fun k => (Sum.inr (Sum.inr k) : S.a2Index)) zcoords) =
            (Finsupp.mapDomain Sum.inr zcoords :
              (Basis26.FourthRow.HeadIndex S ⊕ Fin S.n7) →₀ F2) := by
        ext j
        rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_apply]
        rcases j with head | j
        · have hleft :
              (Finsupp.mapDomain
                (fun k => (Sum.inr (Sum.inr k) : S.a2Index)) zcoords)
                  ((Basis26.FourthRow.a2IndexEquivHead
                    (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
                    (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)).symm
                      (Sum.inl head)) = 0 := by
            apply Finsupp.mapDomain_of_notMem_range
            rintro ⟨k, hk⟩
            rcases head with (((((j | j) | j) | j) | j) | j) <;>
              simp [Basis26.FourthRow.a2IndexEquivHead] at hk
          have hright :
              (Finsupp.mapDomain Sum.inr zcoords)
                  (Sum.inl head) = 0 := by
            apply Finsupp.mapDomain_of_notMem_range
            rintro ⟨k, hk⟩
            simp at hk
          rw [hleft, hright]
        · have hinverse :
              (Basis26.FourthRow.a2IndexEquivHead
                (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
                (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)).symm
                  (Sum.inr j) =
                (Sum.inr (Sum.inr j) : S.a2Index) := rfl
          rw [hinverse]
          rw [Finsupp.mapDomain_apply_of_injective
              (by
                intro x y hxy
                simpa using hxy)]
          rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      rw [hreindex]
      rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
      rw [hdomain]
      have hinner :
          (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
              ((0 : Basis26.FourthRow.HeadIndex S →₀ F2),
                (Finsupp.single side 1 :
                  S.a7DomainIndex H →₀ F2)) =
            Finsupp.single
              (Sum.inr side :
                Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H) 1 :=
        Basis26.sumFinsuppEquiv_symm_single_right side 1
      have houter :
          (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
              (Finsupp.single
                  (Sum.inr side :
                    Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H) 1,
                (0 :
                  Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2)) =
            Finsupp.single (Sum.inl (Sum.inr side)) 1 :=
        Basis26.sumFinsuppEquiv_symm_single_left
          (β := Basis26.FourthKernelBasis.FourthKernelBasisIndex A H)
          (Sum.inr side) 1
      exact
        (congrArg
          (fun x :
              (Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H) →₀ F2 =>
            (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
              (x, (0 :
                Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2)))
          hinner).trans houter

/-- Every A₇ range-or-kernel coefficient lift is the corresponding atom of the
sheared fourth coefficient basis. -/
theorem Basis26.FourthRow.shearedCoefficientBasis_apply_a7Domain
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (side : S.a7DomainIndex H) :
    Basis26.FourthRow.shearedCoefficientBasis S H
        (Sum.inl (Sum.inr side)) =
      Basis26.FourthRow.a7CoefficientLift A S H
        (S.a7DomainSplitBasis H side) := by
  let b := Basis26.FourthRow.shearedCoefficientBasis S H
  change b (Sum.inl (Sum.inr side)) = _
  have hrepr :
      b.repr
          (Basis26.FourthRow.a7CoefficientLift A S H
            (S.a7DomainSplitBasis H side)) =
        Finsupp.single (Sum.inl (Sum.inr side)) 1 := by
    change Basis26.FourthRow.shearedA7Coordinates A S H
        (S.a7DomainSplitBasis H side) =
      Finsupp.single (Sum.inl (Sum.inr side)) 1
    exact Basis26.FourthRow.shearedCoordinates_a7DomainBasis A S H side
  calc
    _ = b.repr.symm
        (Finsupp.single (Sum.inl (Sum.inr side)) 1) := by
      symm
      calc
        _ = 1 • b (Sum.inl (Sum.inr side)) :=
          b.repr_symm_single (Sum.inl (Sum.inr side)) 1
        _ = _ := one_smul _ _
    _ = b.repr.symm
        (b.repr (Basis26.FourthRow.a7CoefficientLift A S H
          (S.a7DomainSplitBasis H side))) := congrArg b.repr.symm hrepr.symm
    _ = _ := b.repr.symm_apply_apply _

set_option maxHeartbeats 5000000 in
/-- In the fourth-row live/static coefficient basis, an A₇-kernel vector has exactly its `Psi7b`
singleton coordinate. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_repr_a7KernelVector
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (psi : Fin (S.a7KernelRank H)) :
    (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr
        (Basis26.FourthRow.a7CoefficientLift A S H
          (S.a7KernelVector H psi)) =
      Finsupp.single (Sum.inr (Sum.inl psi)) 1 := by
  let b := Basis26.FourthRow.shearedCoefficientBasis S H
  let e := Basis26.FourthRow.basisSplitEquiv S H
  have hsheared :
      b.repr
          (Basis26.FourthRow.a7CoefficientLift A S H
            (S.a7KernelVector H psi)) =
        Finsupp.single (Sum.inl (Sum.inr (Sum.inr psi))) 1 := by
    change Basis26.FourthRow.shearedA7Coordinates A S H
        (S.a7KernelVector H psi) =
      Finsupp.single (Sum.inl (Sum.inr (Sum.inr psi))) 1
    exact (congrArg (Basis26.FourthRow.shearedA7Coordinates A S H)
      (S.a7DomainSplitBasis_apply_kernel H psi)).symm.trans
        (Basis26.FourthRow.shearedCoordinates_a7DomainBasis
          A S H (Sum.inr psi))
  calc
    _ = Finsupp.mapDomain e
        (b.repr (Basis26.FourthRow.a7CoefficientLift A S H
          (S.a7KernelVector H psi))) :=
      by
        unfold Basis26.FourthRow.liveStaticCoefficientBasis
        rw [Module.Basis.repr_reindex]
        rw [Finsupp.equivMapDomain_eq_mapDomain]
    _ = Finsupp.mapDomain e
        (Finsupp.single (Sum.inl (Sum.inr (Sum.inr psi))) 1) :=
      congrArg (Finsupp.mapDomain e) hsheared
    _ = _ := by
      rw [Finsupp.mapDomain_single]
      rfl

/-- The fourth-row live/static basis vector indexed by `Psi7b` is the corresponding A₇-kernel
coefficient lift. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (psi : Fin (S.a7KernelRank H)) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inl psi)) =
      Basis26.FourthRow.a7CoefficientLift A S H
        (S.a7KernelVector H psi) := by
  let b := Basis26.FourthRow.shearedCoefficientBasis S H
  let e := Basis26.FourthRow.basisSplitEquiv S H
  calc
    _ = b (e.symm (Sum.inr (Sum.inl psi))) :=
      Module.Basis.reindex_apply b e _
    _ = b (Sum.inl (Sum.inr (Sum.inr psi))) := by rfl
    _ = Basis26.FourthRow.a7CoefficientLift A S H
        (S.a7DomainSplitBasis H (Sum.inr psi)) :=
      Basis26.FourthRow.shearedCoefficientBasis_apply_a7Domain
        S H (Sum.inr psi)
    _ = _ := congrArg (Basis26.FourthRow.a7CoefficientLift A S H)
      (S.a7DomainSplitBasis_apply_kernel H psi)

/-- The fourth-row live/static basis vector indexed by an A₇ range coordinate is the
corresponding range coefficient lift. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inl (Sum.inr (Sum.inl range))) =
      Basis26.FourthRow.a7CoefficientLift A S H
        (S.a7RangeVector H range) := by
  let b := Basis26.FourthRow.shearedCoefficientBasis S H
  let e := Basis26.FourthRow.basisSplitEquiv S H
  calc
    _ = b (e.symm (Sum.inl (Sum.inr (Sum.inl range)))) :=
      Module.Basis.reindex_apply b e _
    _ = b (Sum.inl (Sum.inr (Sum.inl range))) := by rfl
    _ = Basis26.FourthRow.a7CoefficientLift A S H
        (S.a7DomainSplitBasis H (Sum.inl range)) :=
      Basis26.FourthRow.shearedCoefficientBasis_apply_a7Domain
        S H (Sum.inl range)
    _ = _ := congrArg (Basis26.FourthRow.a7CoefficientLift A S H)
      (S.a7DomainSplitBasis_apply_range H range)

end Grassmann.Pseudorandom
