import Grassmann.Pseudorandom.Basis26.FirstRow.FinalPureLeft

/-!
# The pure-left readout of ambient basis vectors

Two vanishing facts for the final `Γ`/`Γ̄` readout `Basis26.finalPureLeftAmbientReadout` (§5.5 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006). It reads the pure-left `u` coordinates in the final basis `u_Γ`, `u_{Γ̄}` produced by
Step 3 (where `Γ` indexes the `A₁₂` pivots), taken in the *Step-1 normalised* ambient basis
`NormalForm.step1PAmbientBasis`, the basis after the Step 1 substitution that absorbs `u` into the
`p` pivots. The readout vanishes on every Step-1 normalised ambient basis vector outside the
pure-left block, and on every `NormalForm.ambientBasis` vector outside both the pure-left and the
core-`p` block. They are used for the selected `Γ`/`Γ̄` family of the first row.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Pulling a coordinate vector `single j a` back along two nested injections gives zero when `j`
is outside the range of the composite. -/
theorem finsuppNestedLcomap_single_eq_zero
    {R M I K J : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (outer : K → I) (houter : Function.Injective outer)
    (inner : J → K) (hinner : Function.Injective inner)
    (index : I) (value : M)
    (hindex : ∀ coordinate, index ≠ outer (inner coordinate)) :
    Finsupp.lcomapDomain (R := R) (M := M) inner hinner
        (Finsupp.lcomapDomain (R := R) (M := M) outer houter
          (Finsupp.single index value)) = 0 := by
  ext coordinate
  simp [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
    hindex coordinate]

/-- A Step-1 normalised form-(18) ambient basis vector outside the pure-left block has zero
readout in the final `Γ`/`Γ̄` basis.

The same statement for `NormalForm.ambientBasis` fails at a core-`p` index: there the Step-1
normalised readout of the `p` axis vector is `FinePartition.Step1.step1PCorrection` at that index
(`Basis26.physicalPureLeftReadout_step1PAmbientBasis`). This is why the selected first-row family
uses the Step-1 normalised basis vectors. -/
theorem Basis26.finalPureLeftAmbientReadout_step1PAmbientBasis_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (index :
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))
    (hindex :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        index ≠ Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
            A U pl))) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.step1PAmbientBasis A hnormal hUsup H) index) = 0 := by
  classical
  have hpure :
      FinePartition.FourthRowRank.pureLeftProj A U
          ((Finsupp.lcomapDomain (R := F2) (M := F2)
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Function.Embedding.inl.trans Function.Embedding.inl).injective)
              ((NormalForm.step1PAmbientBasis A hnormal hUsup H).repr
                ((NormalForm.step1PAmbientBasis A hnormal hUsup H) index))) = 0 := by
    rw [(NormalForm.step1PAmbientBasis A hnormal hUsup H).repr_self]
    change Finsupp.lcomapDomain
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U)
        (FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U)
        (Finsupp.lcomapDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective
          (Finsupp.single index 1)) = 0
    exact finsuppNestedLcomap_single_eq_zero
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (Function.Embedding.inl.trans Function.Embedding.inl).injective
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U)
      (FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U)
      index 1 hindex
  simp only [Basis26.finalPureLeftAmbientReadout]
  change (Finsupp.linearEquivFunOnFinite F2 F2 _)
      (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
        A H
        (FinePartition.FourthRowRank.pureLeftProj A U
          ((Finsupp.lcomapDomain (R := F2) (M := F2)
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Function.Embedding.inl.trans Function.Embedding.inl).injective)
              ((NormalForm.step1PAmbientBasis A hnormal hUsup H).repr
                ((NormalForm.step1PAmbientBasis A hnormal hUsup H) index))))) = 0
  rw [hpure]
  rw [map_zero, map_zero]

/-- A `NormalForm.ambientBasis` vector that meets neither the pure-left block nor the core-`p`
block has zero Step-1 normalised readout: the unnormalised readout vanishes since the vector has
no pure-left component, and the Step-1 correction vanishes since it has no core-`p` component. -/
theorem Basis26.finalPureLeftAmbientReadout_ambientBasis_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (index :
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))
    (hindex :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        index ≠ Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
            A U pl)))
    (hcoreP :
      ∀ p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A,
        index ≠ Sum.inl (Sum.inl
          (FinePartition.Step1.corePVariableIncl A U p))) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup) index) = 0 := by
  classical
  have hrestrict :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
            ((NormalForm.ambientBasis A hnormal hPairDis hUsup) index)) =
        (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          (Finsupp.single index 1) :=
    congrArg
      (fun w =>
        (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective) w)
      ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self index)
  have hpure :
      FinePartition.FourthRowRank.pureLeftProj A U
          ((Finsupp.lcomapDomain (R := F2) (M := F2)
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Function.Embedding.inl.trans Function.Embedding.inl).injective)
              ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                ((NormalForm.ambientBasis A hnormal hPairDis hUsup) index))) = 0 := by
    rw [hrestrict]
    exact finsuppNestedLcomap_single_eq_zero
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (Function.Embedding.inl.trans Function.Embedding.inl).injective
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U)
      (FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U)
      index 1 hindex
  have hcore :
      NormalForm.BlockCount.corePProj A U
          ((Finsupp.lcomapDomain (R := F2) (M := F2)
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Function.Embedding.inl.trans Function.Embedding.inl).injective)
              ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                ((NormalForm.ambientBasis A hnormal hPairDis hUsup) index))) = 0 := by
    rw [hrestrict]
    ext s
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    change ((Finsupp.lcomapDomain (R := F2) (M := F2)
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (Function.Embedding.inl.trans Function.Embedding.inl).injective)
        (Finsupp.single index 1))
        (FinePartition.Step1.corePVariableIncl A U s) = 0
    rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
    rw [Finsupp.single_apply, ite_eq_right]
    intro h
    exact hcoreP s h.symm
  have hraw :
      Basis26.physicalPureLeftReadout
          (NormalForm.ambientBasis A hnormal hPairDis hUsup) H
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup) index) = 0 := by
    unfold Basis26.physicalPureLeftReadout
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hpure, map_zero, map_zero]
  show Basis26.physicalPureLeftReadout
      (NormalForm.step1PAmbientBasis A hnormal hUsup H) H
      ((NormalForm.ambientBasis A hnormal hPairDis hUsup) index) = 0
  rw [Basis26.physicalPureLeftReadout_step1PAmbientBasis A hnormal hUsup H,
    hraw, hcore, map_zero, map_zero, map_zero, add_zero]

end Grassmann.Pseudorandom
