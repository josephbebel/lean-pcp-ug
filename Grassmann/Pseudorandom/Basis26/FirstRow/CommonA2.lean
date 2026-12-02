import Grassmann.Pseudorandom.Basis26.FirstRow.PrivateRange

/-!
# The common-`v` axis under the A₁₁, Lemma A.2 and Lemma A.3 coordinate changes

Part of the first row (`M₁`) of the basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5. The coordinate vectors on the
common intersection axis `v` (the form-(18) variables shared by `M₁` and `M₂`) are fixed by the
Step-3 `A₁₁` shear (for `A₁₁ = {q_j + σ(v,u) | j ∈ Ω₂}`), the complete Lemma A.2 coordinate
change on `a, y, z` and the Lemma A.3 matched-core change of basis; only their index is renamed
(`fullA2FineMatchedCoordinateEquiv_single_v`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The common-`v` axis inside the complete form-(18) coefficient index, as a named injection
of `CoreVIndex A`. -/
def Basis26.FullVIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inl (Sum.inl v))

/-- The Step-3 `A₁₁` shear fixes every singleton on the common-`v` axis. -/
theorem Basis26.ambientShear_single_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (Finsupp.single (Basis26.FullVIndex A U v) a) =
      Finsupp.single (Basis26.FullVIndex A U v) a := by
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
  ext u
  simp [FinePartition.FourthRowRank.pureLeftProj,
    FinePartition.FourthRowRank.pureLeftVariableIncl, Basis26.FullVIndex]

/-- The common-`v` axis inside the unchanged form-(18) core block. -/
def Basis26.CoreVIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A :=
  Sum.inl v

/-- Reassociating the complete form-(18) coefficient space sends a common-`v`
singleton to the core component and leaves all `a`/`y`/`z` components zero. -/
theorem Basis26.coreVariableEquiv_single_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Finsupp.single (Basis26.FullVIndex A U v) a) =
      (Finsupp.single (Basis26.CoreVIndex A v) a, 0) := by
  change
    Basis26.reassociateCoreThreeWayFinsuppEquiv
        (Finsupp.single (Sum.inr (Sum.inl (Basis26.CoreVIndex A v))) a) = _
  exact Basis26.reassociateCoreThreeWayFinsuppEquiv_single_core
    (Basis26.CoreVIndex A v) a

/-- The common-`v` axis in the full displayed Lemma A.2 coordinates. -/
def FinePartition.SevenBlockData.fullA2VIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    FinePartition.FullA2Coordinates.FullA2DisplayedIndex A S :=
  Sum.inl (Sum.inl v)

/-- The complete Lemma A.2 coordinate change leaves every common-`v` singleton
unchanged. -/
theorem FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_single_v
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
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
        (Finsupp.single (Basis26.FullVIndex A U v) a) =
      Finsupp.single (S.fullA2VIndex v) a := by
  rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.coreVariableEquiv_single_v]
  simp [FinePartition.SevenBlockData.fullA2VIndex, Basis26.CoreVIndex]

/-- The common-`v` axis after the Lemma A.3 matched-core basis
change. -/
def Basis26.MatchedCoreVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
  FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H :=
  Sum.inl v

/-- Changing the two mixed-coordinate bases leaves the common core summand
unchanged. -/
theorem FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_vAxis
    {v p u q w blocks : Type*}
    (pChange : (p →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (qChange : (q →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (x : v →₀ F2) :
    FinePartition.MatchedCoreCoordinates.changeCoreBases pChange qChange
        (Finsupp.mapDomain Sum.inl x) =
      Finsupp.mapDomain
        (fun j : v =>
          (Sum.inl j : v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w)))) x := by
  unfold FinePartition.MatchedCoreCoordinates.changeCoreBases
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  ext j
  cases j with
  | inl j =>
      simp [Finsupp.sumFinsuppLEquivProdFinsupp]
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  | inr j =>
      simp [Finsupp.sumFinsuppLEquivProdFinsupp]
      symm
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      simp at hk

/-- The Lemma A.3 matched basis change acts only on the `p/q` blocks and fixes
every common-`v` singleton. -/
theorem Basis26.matchedCoreEquiv_single_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (Finsupp.single (Basis26.CoreVIndex A v) a) =
      Finsupp.single (Basis26.MatchedCoreVIndex H v) a := by
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  unfold FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates
  have hsingle :
      Finsupp.single (Sum.inl v :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A) a =
        Finsupp.mapDomain
          (fun j : FinePartition.MatchedCoreCoordinates.CoreVIndex A =>
            (Sum.inl j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A))
          (Finsupp.single v a) := by
    exact (Finsupp.mapDomain_single
      (f := fun j : FinePartition.MatchedCoreCoordinates.CoreVIndex A =>
        (Sum.inl j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A))
      (a := v) (b := a)).symm
  simp only [Basis26.CoreVIndex]
  rw [hsingle, FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_vAxis]
  ext j
  cases j with
  | inl j => simp [Basis26.MatchedCoreVIndex]
  | inr j => simp [Basis26.MatchedCoreVIndex]

/-- The common-`v` axis in the coordinates after the Lemma A.2 and Lemma A.3 changes. -/
def FinePartition.SevenBlockData.fullA2FineMatchedVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inl (Basis26.MatchedCoreVIndex H v)

/-- The combined Lemma A.2 and Lemma A.3 coordinate change maps the common-`v` coordinate vector
`single (FullVIndex v) a` to `single (fullA2FineMatchedVIndex v) a`: the coefficient is kept and
only the index is renamed. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_single_v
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
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Finsupp.single (Basis26.FullVIndex A U v) a) =
      Finsupp.single (S.fullA2FineMatchedVIndex H v) a := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_single_v]
  rw [FinePartition.SevenBlockData.fullA2VIndex]
  rw [LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left]
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  change
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
        (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Finsupp.single (Basis26.CoreVIndex A v) a),
          (LinearEquiv.refl F2 _) 0) = _
  rw [Basis26.matchedCoreEquiv_single_v]
  simp only [map_zero]
  rw [Basis26.sumFinsuppEquiv_symm_single_left]
  rfl

end Grassmann.Pseudorandom
