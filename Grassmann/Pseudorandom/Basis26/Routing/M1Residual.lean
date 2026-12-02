import Grassmann.Pseudorandom.Basis26.Slot.M1Predicate
import Grassmann.Pseudorandom.Eq29.Routing.ResidualEquiv
import Grassmann.Pseudorandom.Eq29.Renaming.Copies

/-!
# The equation-(29) residual routing sends the whole `P` side into `M₁`

`Eq29.routedResidualAtomEquiv` is the explicit equivalence that routes the residual source
coordinates of equation (29) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*, Section 5.5) to the static and `P,Q` coordinates of the clean-`K` split
index `CleanKAmbientSplitIndex` (the ambient index of basis (26), split into static coordinates and
the live `K₁ … K₄` coordinates of §7, with the `σ` terms cleared). This file proves that it maps the
`M₁` part of the source into the `M₁` part of the target.

The routing maps whole variable families to whole blocks, and its `M₁` side is exactly

* the interactive core `v`,
* the whole `P` copy: `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` (live `P₀, P₀'', P₁`),
  `p_{Δtail}, p_{Ω₁}, p_{Ω₂}` (static `P` halves) and the pure-left pair `u_Γ, u_Γ̄`,
* both intersection kernels (`g` and the `r` rows).

The `Q` copy lands on `Q₀, Q₀'', Q₁`, the static `Q` halves and `w`, and the `z`-tail lands on
`Z₀` and `ψ₇b`; none of these is in `M₁`.

The `M₁` predicate on the routed source is `True` on the whole `P` copy, so no case split on
the pure-left split `Eq29.ResidualSplits.pureLeftGammaSplit` is needed: it is enough that the
coordinate stays on the `P` side.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

/-- The `M₁` side of the equation-(29) routed residual source: the core `v`,
the whole `P` copy, and the two intersection kernels.  Excluded: the whole `Q`
copy, the `z`-tail and `ψ₇b`. -/
def Eq29.routedResidualIsM1
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ) :
    Set (Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim (fun _ => True)
        (Sum.elim (fun _ => True) (fun _ => False)))
      (fun _ => False))
    (fun _ => True)

/--
The `M₁` routing table: every `M₁` coordinate of the equation-(29) routed residual source is
sent by `Eq29.routedResidualAtomEquiv`, followed by the static/live reassociation
`Eq29.staticPqAyzSwap`, to an equation-(26) `M₁` coordinate of the clean-`K` split index.

The pure-left coordinates `u_Γ` and `u_Γ̄` are both `M₁` coordinates, so the `P`-copy case
needs no information about the pure-left split.
-/
theorem Eq29.routedResidualIsM1_staticPqAyzSwap_mem
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n1 n2 n3 n4 n5 n6 : ℕ)
    (y : Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2)
    (hy : y ∈ Eq29.routedResidualIsM1 g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
          omega2 gamma gammaBar w psi7b)
        (CleanKPQCopiesIndex psi7a d0Right delta1)
        (CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
        (Sum.inl (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2 y)) ∈
      cleanKSplitIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        n1 n2 n3 n4 n5 n6 psi7a d0Right delta1 := by
  rcases y with ((vv | ((((p0 | p0pp) | (((d1 | dt) | o1) | o2)) | (ga | gb)) |
      (((q0 | q0pp) | (((e1 | et) | f1) | f2)) | ww))) | (z0 | p7b)) | (rr | gg) <;>
    first
      | trivial

/-- The static/live reassociation maps the `A,Y,Z` summand identically onto the live `A,Y,Z`
block, so an `M₁` `A,Y,Z` coordinate stays an `M₁` coordinate. -/
theorem Eq29.staticPqAyzSwap_ayz_mem_cleanKSplitIsM1
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n1 n2 n3 n4 n5 n6 : ℕ)
    (c : CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (hc : c ∈ cleanKAYZIsM1 n1 n2 n3 n4 n5 n6) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
          omega2 gamma gammaBar w psi7b)
        (CleanKPQCopiesIndex psi7a d0Right delta1)
        (CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6) (Sum.inr c) ∈
      cleanKSplitIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        n1 n2 n3 n4 n5 n6 psi7a d0Right delta1 :=
  hc

end Grassmann.Pseudorandom
