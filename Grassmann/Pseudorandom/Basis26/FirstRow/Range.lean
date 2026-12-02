import Grassmann.Pseudorandom.Basis26.StaticLive
import Grassmann.Pseudorandom.Basis26.FirstRow.TargetRange

/-!
# The live coordinate map of the first row space

Defines `Basis26.Source.basis26FirstRowLiveMap`, the live basis-(26) coordinates restricted to the
row space of `M₁`, the first factor of the normal form in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5. The *live* coordinates are the
variables `K_s` of §7 on which the restrictions `λ_s` are Fourier-expanded (the others are
*static*). Its range is computed in `Basis26.Source.basis26FirstRowLiveMap_range`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The live basis-(26) coordinate map `basis26LiveCoordinateMap`, restricted to the row space of
`M₁` (`fourRowSpaceFactorMap A 0`). -/
noncomputable def
    Basis26.Source.basis26FirstRowLiveMap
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
    (source : Basis26.Source A hPairDis) :
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (source.basis26LiveCoordinateMap A hnormal hUsup).domRestrict
    (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace

end Grassmann.Pseudorandom
