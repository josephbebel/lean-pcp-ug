import Grassmann.Pseudorandom.Basis26.SecondRowZ.Split
import Grassmann.Pseudorandom.Basis26.Routing.GraphBasis

/-!
# Image of the second-row `z` space

This file writes the original `z` space (the form-(18) variables `z`, which occur only in `M₂`)
in the coordinates of basis (26) of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The `z` variables are the pivots of the
Lemma A.2 blocks `Z1 = z_{Ψ₁}`, `Z3 = z_{Ψ₃}`, `Z5 = z_{Ψ₅}` and `Z7 = z_{Ψ₇}`. Step 2 of §5.5
(the "A7 split") splits the family `A₇ = {z_k : k ∈ Ψ₇}` along the map `f : z_{Ψ₇} → p_{Δ₀}`
into `A₇a`, indexed by `Psi7a = Ψ₇a` (lifts of a basis of `range f`), and `A₇b`, indexed by
`Psi7b = Ψ₇b` (a basis of `ker f`). Accordingly the `Z7` block is replaced by the common
`Psi7a ⊕ Psi7b` basis, while `Z1`, `Z3` and `Z5` are kept. The file then identifies the image
inside the simultaneous basis-(26) coefficient space (`a7ZFullCoordinateMap_range`); a
*simultaneous* coordinate change applies the same matrix to the matched `p` and `q` bases, so
that `pᵢ + qᵢ` stays in `M₃`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index type of the `z` coordinates after the Step 2 split of `A₇`: the blocks `Z1`, `Z3`,
`Z5`, and the simultaneous `Z7` index (`Psi7a ⊕ Psi7b`). -/
abbrev FinePartition.SevenBlockData.a7ZIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  ((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ S.simultaneousZ7Index H

/-- Refine only the retained `Z7` block into its common `Psi7a ⊕ Psi7b`
coordinates, leaving `Z1`, `Z3`, and `Z5` unchanged. -/
noncomputable def FinePartition.SevenBlockData.a7ZRefinementEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    ((((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7) →₀ F2) ≃ₗ[F2]
      (S.a7ZIndex H →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
    ((LinearEquiv.refl F2 _).prodCongr (S.a7DomainCoordinateEquiv H)).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- The original `z` space written in the `Z1`, `Z3`, `Z5`, `Psi7a` and `Psi7b` coordinates of
equation (26). -/
noncomputable def FinePartition.SevenBlockData.a7ZCoordinateEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (NormalForm.BlockCount.ZIndex A →₀ F2) ≃ₗ[F2] (S.a7ZIndex H →₀ F2) :=
  (S.zCoordinateBasis A hnormal hUsup).repr.trans (S.a7ZRefinementEquiv H)

/-- The inclusion of the `z` index after the Step 2 split of `A₇` into the index type of the
full simultaneous coefficient coordinates. -/
def FinePartition.SevenBlockData.a7ZTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7ZIndex H → S.fullA7SimultaneousCoefficientIndex H
  | Sum.inl (Sum.inl (Sum.inl z1)) =>
      Sum.inl (Sum.inl (Sum.inr (cleanKAYZ_Z1Index z1)))
  | Sum.inl (Sum.inl (Sum.inr z3)) =>
      Sum.inl (Sum.inl (Sum.inr (cleanKAYZ_Z3Index z3)))
  | Sum.inl (Sum.inr z5) =>
      Sum.inl (Sum.inl (Sum.inr (cleanKAYZ_Z5Index z5)))
  | Sum.inr z7 => Sum.inr (Sum.inl z7)

/-- The original `z` space, expressed in its equation-(26) coordinates
and embedded in the complete simultaneous coefficient space. -/
noncomputable def FinePartition.SevenBlockData.a7ZFullCoordinateMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (NormalForm.BlockCount.ZIndex A →₀ F2) →ₗ[F2]
      (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 (S.a7ZTargetIndex H)).comp
    (S.a7ZCoordinateEquiv A hnormal hUsup H).toLinearMap

/-- The image of the original `z` space is the space of vectors supported on the five blocks
`Z1`, `Z3`, `Z5`, `Psi7a` and `Psi7b`. -/
theorem FinePartition.SevenBlockData.a7ZFullCoordinateMap_range
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    LinearMap.range (S.a7ZFullCoordinateMap A hnormal hUsup H) =
      Finsupp.supported F2 F2 (Set.range (S.a7ZTargetIndex H)) := by
  rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [← Submodule.map_top, ← Finsupp.supported_univ,
    Finsupp.lmapDomain_supported]
  congr 2
  exact Set.image_univ

end Grassmann.Pseudorandom
