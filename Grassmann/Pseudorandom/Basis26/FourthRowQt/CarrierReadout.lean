import Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedFamily
import Grassmann.Pseudorandom.Basis26.FourthRowQt.Choice

/-!
# The row-4 static `Qt` readout depends only on the counts

`Basis26.RoutingData.fourthSelectedReadout` is the row-4 static readout `theta` supplied to the
row-basis theorem `exists_fullRowRankMap_liveProjection_eq_comp_withStatic`. It is defined from a
`Basis26.RoutingData` record in a module that imports `Basis26.NormalForm`, so it cannot appear in
a field of the structure `Basis26.NormalForm`. That structure instead uses
`Basis26.fourthQtCarrierReadout`, the same readout stated at arbitrary numeric block counts (the
"carrier" counts, as in `HN.carriers`) together with the `Basis26.CountsMatch` equations that
tie them to the canonical source `Basis26.source A hPairDis`. This file proves that the two
readouts are equal (`Basis26.RoutingData.fourthSelectedReadout_eq_carrier`).

The equality holds by unfolding definitions:

* `Basis26.RoutingData` has no source field; its counts are numeric and its `countsMatch` refers
  to the canonical `Basis26.source A hPairDis`;
* `Basis26.CountsMatch` is `Prop`-valued, so it contributes only the counts;
* `Basis26.finalPureLeftAmbientReadout A hnormal hUsup H` is by definition
  `Basis26.physicalPureLeftReadout (NormalForm.ambientBasis A hnormal hPairDis hUsup) H`, the form
  used by the count-level readout.

So a field of `Basis26.NormalForm` can state the row-4 `Qt` display at the `HN.carriers` counts,
and `Basis26.exists_normalForm` proves it from `Basis26.exists_fourthRowWithBasis26LawAndQt` by
rewriting along this equation. `NormalForm.Blocks.rRows` is an `abbrev` for `n0 + n1 + n2 + n3`,
the form that `Basis26.CountsMatch.rRows_eq` provides, so no index conversion is needed.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The row-4 static `Qt` readout of a routing record equals the count-level readout
`Basis26.fourthQtCarrierReadout` at the record's counts.

Both read the same basis-(26) coordinate on the five atomic `t`-block slots
(`Basis26.fourthQtCarrierSelectedIndex` is `Basis26.RoutingData.fourthGenuineSelectedIndex` at the
record's counts) and the same final pure-left coordinate on `Γ`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_eq_carrier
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
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    data.fourthSelectedReadout =
      Basis26.fourthQtCarrierReadout A hnormal hUsup
        (n0 := data.n0) (n2 := data.n2) (n3 := data.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq data.countsMatch.gamma_eq := by
  -- Both sides are `LinearMap.pi` over the same six-slot index with definitionally equal
  -- branches. The equation is not `rfl` at reducible transparency because each `match`
  -- elaborates to its own auxiliary matcher, so we argue pointwise and let the matchers reduce
  -- on the constructor.
  ext x q
  rcases q with q | g <;> rfl

/-- Slotwise form of `fourthSelectedReadout_eq_carrier`, for rewriting under a `LinearMap.comp`
without unfolding the `LinearMap.pi`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_apply_eq_carrier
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
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    data.fourthSelectedReadout x =
      Basis26.fourthQtCarrierReadout A hnormal hUsup
        (n0 := data.n0) (n2 := data.n2) (n3 := data.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq data.countsMatch.gamma_eq x := by
  funext q
  rcases q with q | g <;> rfl

/-- The count-level `Qt` window offset `Basis26.fourthQtCarrierWindowOffset` equals the row-layout
offset `termTwoFourthRowQtWindowOffset`.

The two definitions have the same six-case body. They are separate constants because the field
`Basis26.NormalForm.fourthRowBasis26QtDisplay` states its position law in a module that
`Basis26.FourthRowQt.Choice` imports. This equation transfers the position law from one name to
the other. -/
theorem Basis26.fourthQtCarrierWindowOffset_eq
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (q : FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
      Fin gamma) :
    Basis26.fourthQtCarrierWindowOffset (gamma := gamma) q =
      termTwoFourthRowQtWindowOffset (gamma := gamma) q := by
  rcases q with ((((j | j) | j) | j) | j) | j <;> rfl

/-- The count-level selected index is the routing record's selected index at the record's own
counts. -/
theorem Basis26.RoutingData.fourthGenuineSelectedIndex_eq_carrier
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
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    data.fourthGenuineSelectedIndex =
      Basis26.fourthQtCarrierSelectedIndex
        (n0 := data.n0) (n2 := data.n2) (n3 := data.n3)
        data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        data.countsMatch.psi7b_eq :=
  rfl

end

end Grassmann.Pseudorandom
