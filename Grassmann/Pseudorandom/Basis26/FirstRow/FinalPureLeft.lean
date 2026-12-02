import Grassmann.Pseudorandom.Basis26.FirstRow.Space
import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear
import Grassmann.Pseudorandom.FinePartition.Step3.PureLeftBasis

/-!
# Final pure-left rows in the first basis-(26) factor

In §5.5 Step 3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), part of `Span(A₁₁)` (the family `A₁₁ = {q_j + σ(v, u) : j ∈ Ω₂}` of
basis (19)) is merged into `A₁₂ = {u_i + σ(v,w) : i ∈ Γ}`, enlarging `Γ`. The resulting change of
basis on the pure-left `u` variables (the form-(18) family in `M₁` and `M₃`) produces the final
`Γ`/`Γ̄` basis of the pure-left coefficient axis. Its vectors become selected rows of `M₁` that
are not form-(18) basis vectors. This file embeds them in the original ambient space
(`finalPureLeftAmbientVector`, built from `Basis26.physicalPureLeftVector`), proves that they lie
in the row space of `M₁`, and shows that the dual readout `finalPureLeftAmbientReadout` (the
readout that is the identity matrix against this family) sends each of them to its unit
coordinate.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Every pure-left coefficient vector, embedded in the original ambient space through
`NormalForm.ambientBasis`, lies in the row space of `M₁`. -/
theorem Basis26.pureLeftAxis_mem_firstRowSpace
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  classical
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  let AmbientIndex : Type :=
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  let firstRowBlock : Set AmbientIndex := {j | Sum.elim
    (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
    (fun _ => True) j}
  change _ ∈ Submodule.span F2
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup : _ → _) '' firstRowBlock)
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).mem_span_image.mpr
  rw [LinearEquiv.apply_symm_apply]
  intro j hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨fullIndex, hfullSupport, hindex⟩ := Finset.mem_map.mp hj
  subst j
  change fullIndex ∈
    (Finsupp.mapDomain
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U) x).support at hfullSupport
  have hsource := Finsupp.mapDomain_support hfullSupport
  obtain ⟨pureLeft, _, rfl⟩ := Finset.mem_image.mp hsource
  change True
  trivial

/-- A final `Γ` or `Γ̄` basis vector, embedded as an `M₁` row in the original generated ambient
space through `NormalForm.ambientBasis`. -/
noncomputable def Basis26.finalPureLeftAmbientVector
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
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  Basis26.physicalPureLeftVector
    (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index

/-- The final pure-left rows lie in the row space of `M₁`. -/
theorem Basis26.finalPureLeftAmbientVector_mem_firstRowSpace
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
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Basis26.finalPureLeftAmbientVector A hnormal hUsup H index ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  exact Basis26.pureLeftAxis_mem_firstRowSpace A hnormal hUsup
    (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis A H index)

/-- The final `Γ`/`Γ̄` coordinates of the pure-left part of an original-ambient vector.

The coordinates are read in the Step-1 `p`-pivot substituted ambient basis
`NormalForm.step1PAmbientBasis` (§5.5 Step 1), which is also the innermost factor of the
basis-(26) coordinate change `FinePartition.SevenBlockData.fullBasis26CoordinateEquiv`; the two
must use the same basis for `basis26PureLeftStaticRestriction` to identify the static pure-left
coordinates of basis (26) with this readout. The pure-left rows themselves do not depend on the
`p`-pivot substitution (`Basis26.physicalPureLeftVector_step1PAmbientBasis`), so
`finalPureLeftAmbientVector` uses `NormalForm.ambientBasis`. -/
noncomputable def Basis26.finalPureLeftAmbientReadout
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
    (H : Basis26.FinePartition A hPairDis) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      ((Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
          Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) → F2) :=
  Basis26.physicalPureLeftReadout
    (NormalForm.step1PAmbientBasis A hnormal hUsup H) H

/-- The dual readout in `NormalForm.ambientBasis` (without the Step-1 substitution) of a final
pure-left row is its unit coordinate. -/
theorem Basis26.rawPureLeftAmbientReadout_vector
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
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Basis26.physicalPureLeftReadout
        (NormalForm.ambientBasis A hnormal hPairDis hUsup) H
        (Basis26.finalPureLeftAmbientVector A hnormal hUsup H index) =
      Pi.single index 1 := by
  classical
  have hrepr :
      (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
          (Basis26.finalPureLeftAmbientVector A hnormal hUsup H index) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
              A H index)) := by
    exact LinearEquiv.apply_symm_apply _ _
  have hfull :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
            (Basis26.finalPureLeftAmbientVector A hnormal hUsup H index)) =
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
            A H index) := by
    rw [hrepr, Finsupp.embDomain_eq_mapDomain,
      Finsupp.leftInverse_lcomapDomain_mapDomain]
  funext target
  change
    FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
        A H
        (FinePartition.FourthRowRank.pureLeftProj A U
          ((Finsupp.lcomapDomain (R := F2) (M := F2)
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Function.Embedding.inl.trans Function.Embedding.inl).injective)
              ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                (Basis26.finalPureLeftAmbientVector
                  A hnormal hUsup H index)))) target =
      (Pi.single index 1 :
        (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
          Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) →
            F2) target
  rw [hfull, FinePartition.A11.AmbientShear.pureLeftProj_axisMap,
    FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv_basis]
  by_cases h : index = target
  · subst target
    simp
  · have h' : target ≠ index := fun htarget => h htarget.symm
    simp [h']

/-- The dual readout `finalPureLeftAmbientReadout` (in the Step-1 normalised basis) of a final
pure-left row is its unit coordinate: the `p`-pivot correction reads the core-`p` block, which a
pure-left row does not meet. -/
@[simp] theorem Basis26.finalPureLeftAmbientReadout_vector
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
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        (Basis26.finalPureLeftAmbientVector A hnormal hUsup H index) =
      Pi.single index 1 := by
  classical
  have hcoeff :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
            (Basis26.finalPureLeftAmbientVector A hnormal hUsup H index)) =
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
            A H index) := by
    unfold Basis26.finalPureLeftAmbientVector Basis26.physicalPureLeftVector
    rw [LinearEquiv.apply_symm_apply, Finsupp.embDomain_eq_mapDomain,
      Finsupp.leftInverse_lcomapDomain_mapDomain]
  rw [Basis26.finalPureLeftAmbientReadout,
    Basis26.physicalPureLeftReadout_step1PAmbientBasis A hnormal hUsup H,
    hcoeff, FinePartition.Step1.corePProj_pureLeftAxisMap]
  simp only [map_zero, add_zero]
  exact Basis26.rawPureLeftAmbientReadout_vector A hnormal hUsup H index

end Grassmann.Pseudorandom
