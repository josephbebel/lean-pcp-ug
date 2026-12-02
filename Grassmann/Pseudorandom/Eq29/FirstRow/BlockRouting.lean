import Grassmann.Pseudorandom.Eq29.Carriers
import Grassmann.Pseudorandom.Section7.BlockCoordinates

/-!
# First-row block routing

The proposition `FirstRowBlockRouting`: an equivalence `e` from an index type `S` onto the
equation-(29) split index `CleanKAmbientSplitIndex` sends the seven live first-row families,
the `K₁` variables of §7, to their designated blocks: the three `p` families `P0 = p_{Δ₀'}`,
`P0'' = p_{Δ₀''}`, `P1 = p_{Δ₁}` (live `P`/`Q` copies, `CleanKPQIndex`) and the four `y`
families `Y1 = y_{Φ₁}`, `Y2 = y_{Φ₂}`, `Y5 = y_{Φ₅}`, `Y6 = y_{Φ₆}` (live `a, y, z` copies,
`CleanKAYZIndex`). It is stated for an arbitrary `S` and `e`, independently of the ambient
renaming used in the construction of basis (26) in §7 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006).
-/

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

/-- The proposition that the equation-(29) splitting `e` sends the three private `P` families
`sourceP0`, `sourceP0pp`, `sourceP1` and the four shared `Y` families `sourceY1`, `sourceY2`,
`sourceY5`, `sourceY6` to their seven designated live first-row blocks. -/
structure FirstRowBlockRouting
    {S : Type*}
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (e : S ≃ CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (sourceP0 : Fin psi7a → S) (sourceP0pp : Fin d0Right → S)
    (sourceP1 : Fin delta1 → S) (sourceY1 : Fin sigma1 → S)
    (sourceY2 : Fin sigma2 → S) (sourceY5 : Fin phi5 → S)
    (sourceY6 : Fin phi6 → S) : Prop where
  /-- The `P0` family routes to the live `P0` block. -/
  routeP0 : ∀ i, e (sourceP0 i) = Sum.inr (Sum.inr (cleanKPQ_P0Index i))
  /-- The `P0''` family routes to the live `P0''` block. -/
  routeP0pp : ∀ i, e (sourceP0pp i) = Sum.inr (Sum.inr (cleanKPQ_P0ppIndex i))
  /-- The `P1` family routes to the live `P1` block. -/
  routeP1 : ∀ i, e (sourceP1 i) = Sum.inr (Sum.inr (cleanKPQ_P1Index i))
  /-- The `Y1` family routes to the live `Y1` block. -/
  routeY1 : ∀ i, e (sourceY1 i) = Sum.inr (Sum.inl (cleanKAYZ_Y1Index i))
  /-- The `Y2` family routes to the live `Y2` block. -/
  routeY2 : ∀ i, e (sourceY2 i) = Sum.inr (Sum.inl (cleanKAYZ_Y2Index i))
  /-- The `Y5` family routes to the live `Y5` block. -/
  routeY5 : ∀ i, e (sourceY5 i) = Sum.inr (Sum.inl (cleanKAYZ_Y5Index i))
  /-- The `Y6` family routes to the live `Y6` block. -/
  routeY6 : ∀ i, e (sourceY6 i) = Sum.inr (Sum.inl (cleanKAYZ_Y6Index i))

end Grassmann.Pseudorandom
