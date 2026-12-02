import Grassmann.Pseudorandom.Basis26.FirstRow.SelectedFamily
import Grassmann.Pseudorandom.Basis26.FirstRow.Display

/-!
# Installing the physical first-row family

This file specializes the adapted-row constructor to the physical
`Qt ⊕ K1` families used by Lemma 7.2: the form-(18) family and the basis-(26) family.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Install the form-(18) physical `Qt ⊕ K1` family at any injective
set of M1 source rows while retaining its exact dual readout.

`Basis26.exists_normalForm` uses it for its reference record.  The final record
uses the basis-(26) family `exists_physicalFirstRow_display` below instead: form-(18) `p`-axis
rows are not basis-(26) atoms, so the private readout they induce need not be invertible
(see `Grassmann.Pseudorandom.Basis26.Genuine.QtRows`). -/
theorem Basis26.RoutingData.exists_form18FirstRow_display
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (sourceRow : data.FirstSelectedIndex → Fin i)
    (hsourceRow : Function.Injective sourceRow)
    (hfr :
      Module.finrank F2 (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace = i) :
    ∃ C0 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C0.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace ∧
        (∀ (x : Fin i → F2) (selected : data.FirstSelectedIndex),
          data.firstSelectedReadoutForm18
              ((C0 : (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) x)
              selected =
            x (sourceRow selected)) ∧
        ∀ selected,
          ((C0 : (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (sourceRow selected) 1)) =
            data.firstSelectedFamilyForm18 selected := by
  classical
  exact exists_adaptedFirstRow_display
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
    data.firstSelectedFamilyForm18 data.firstSelectedFamilyForm18_linearIndependent
    data.firstSelectedFamilyForm18_mem_firstRowSpace data.firstSelectedReadoutForm18
    data.firstSelectedReadoutForm18_family sourceRow hsourceRow hfr

/-- Install the basis-(26) physical `Qt ⊕ K1` family at any injective
set of M1 source rows while retaining its exact dual readout.  Every
non-GammaBar row is a basis-(26) atom and GammaBar is the corrected final
pure-left row, so the induced private readout is a sub-family of one basis. -/
theorem Basis26.RoutingData.exists_physicalFirstRow_display
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (sourceRow : data.FirstSelectedIndex → Fin i)
    (hsourceRow : Function.Injective sourceRow)
    (hfr :
      Module.finrank F2 (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace = i) :
    ∃ C0 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C0.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace ∧
        (∀ (x : Fin i → F2) (selected : data.FirstSelectedIndex),
          data.firstSelectedReadout
              ((C0 : (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) x)
              selected =
            x (sourceRow selected)) ∧
        ∀ selected,
          ((C0 : (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (sourceRow selected) 1)) =
            data.firstSelectedFamily selected := by
  classical
  exact exists_adaptedFirstRow_display
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
    data.firstSelectedFamily data.firstSelectedFamily_linearIndependent
    data.firstSelectedFamily_mem_firstRowSpace data.firstSelectedReadout
    data.firstSelectedReadout_family sourceRow hsourceRow hfr

end Grassmann.Pseudorandom
