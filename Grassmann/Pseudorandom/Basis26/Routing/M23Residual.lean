import Grassmann.Pseudorandom.Basis26.Slot.M23Predicate
import Grassmann.Pseudorandom.Eq29.Routing.ResidualEquiv
import Grassmann.Pseudorandom.Eq29.Renaming.Copies

/-!
# The equation-(29) residual routing, `M₂` and `M₃` sides

The `M₂`/`M₃` analogue of `Eq29.routedResidualIsM1_staticPqAyzSwap_mem`, for the residual
routing of equation (29) in Section 5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion*. The routing `Eq29.routedResidualAtomEquiv` maps whole
variable families to whole blocks of the clean-`K` split index (basis (26) split into static
and live coordinates), so each of the three eq.-(26) row blocks corresponds to a
union of whole summands of `Eq29.RoutedResidualSourceIndex`:

```text
              core v   P copy   Q copy (incl. w)   z-tail (z₀, ψ₇b)   kernels
   M₁            ✓        ✓            ✗                  ✗              ✓
   M₂            ✓        ✗            ✓                  ✓              ✓
   M₃            ✗        ✓            ✓                  ✗              ✓
```

`M₂` excludes the whole `P` copy (`p, u ∉ M₂`) and `M₃` excludes the core `v` and the `z`-tail
(`v, z ∉ M₃`); see eq. (26) of the paper. As for `M₁`, no case split is needed on the
pure-left split `Eq29.ResidualSplits.pureLeftGammaSplit`: the pure-left summands lie inside
the `P` copy, which is uniformly `False` for `M₂` and uniformly `True` for `M₃`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

/-- The `M₂` side of the equation-(29) routed residual source: the core `v`, the
whole `Q` copy (which carries the pure-right `w`), the `z`-tail and the two
intersection kernels.  Excluded: the whole `P` copy. -/
def Eq29.routedResidualIsM2
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ) :
    Set (Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim (fun _ => True)
        (Sum.elim (fun _ => False) (fun _ => True)))
      (fun _ => True))
    (fun _ => True)

/-- The `M₃` side of the equation-(29) routed residual source: both the `P` and
the `Q` copy (this is the `(p+q)` sum of eq. (26), read as a set of ambient
coordinates), together with the two intersection kernels.  Excluded: the
interactive core `v` and the whole `z`-tail. -/
def Eq29.routedResidualIsM3
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ) :
    Set (Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2) :=
  Set.ofPred <| Sum.elim
    (Sum.elim
      (Sum.elim (fun _ => False)
        (Sum.elim (fun _ => True) (fun _ => True)))
      (fun _ => False))
    (fun _ => True)

/-- The `M₂` routing table: every `M₂` coordinate of the routed residual source is sent by
`Eq29.routedResidualAtomEquiv` followed by `Eq29.staticPqAyzSwap` to an `M₂` coordinate of the
clean-`K` split index. -/
theorem Eq29.routedResidualIsM2_staticPqAyzSwap_mem
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n1 n2 n3 n4 n5 n6 : ℕ)
    (y : Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2)
    (hy : y ∈ Eq29.routedResidualIsM2 g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
          omega2 gamma gammaBar w psi7b)
        (CleanKPQCopiesIndex psi7a d0Right delta1)
        (CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
        (Sum.inl (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2 y)) ∈
      cleanKSplitIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        n1 n2 n3 n4 n5 n6 psi7a d0Right delta1 := by
  rcases y with ((vv | ((((p0 | p0pp) | (((d1 | dt) | o1) | o2)) | (ga | gb)) |
      (((q0 | q0pp) | (((e1 | et) | f1) | f2)) | ww))) | (z0 | p7b)) | (rr | gg) <;>
    first
      | trivial

/-- The `M₃` routing table: every `M₃` coordinate of the routed residual source is sent by
`Eq29.routedResidualAtomEquiv` followed by `Eq29.staticPqAyzSwap` to an `M₃` coordinate of the
clean-`K` split index. -/
theorem Eq29.routedResidualIsM3_staticPqAyzSwap_mem
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n1 n2 n3 n4 n5 n6 : ℕ)
    (y : Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2)
    (hy : y ∈ Eq29.routedResidualIsM3 g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
          omega2 gamma gammaBar w psi7b)
        (CleanKPQCopiesIndex psi7a d0Right delta1)
        (CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
        (Sum.inl (Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b
          psi7a d0Right delta1 deltaTail omega1 omega2 y)) ∈
      cleanKSplitIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        n1 n2 n3 n4 n5 n6 psi7a d0Right delta1 := by
  rcases y with ((vv | ((((p0 | p0pp) | (((d1 | dt) | o1) | o2)) | (ga | gb)) |
      (((q0 | q0pp) | (((e1 | et) | f1) | f2)) | ww))) | (z0 | p7b)) | (rr | gg) <;>
    first
      | trivial

/-- The static/live reassociation maps the `A,Y,Z` summand identically onto the live `A,Y,Z`
block, so an `M₂` `A,Y,Z` coordinate stays an `M₂` coordinate. -/
theorem Eq29.staticPqAyzSwap_ayz_mem_cleanKSplitIsM2
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n1 n2 n3 n4 n5 n6 : ℕ)
    (c : CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (hc : c ∈ cleanKAYZIsM2 n1 n2 n3 n4 n5 n6) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
          omega2 gamma gammaBar w psi7b)
        (CleanKPQCopiesIndex psi7a d0Right delta1)
        (CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6) (Sum.inr c) ∈
      cleanKSplitIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        n1 n2 n3 n4 n5 n6 psi7a d0Right delta1 :=
  hc

/-- The static/live reassociation maps the `A,Y,Z` summand identically onto the live `A,Y,Z`
block, so an `M₃` `A,Y,Z` coordinate stays an `M₃` coordinate. -/
theorem Eq29.staticPqAyzSwap_ayz_mem_cleanKSplitIsM3
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 n1 n2 n3 n4 n5 n6 : ℕ)
    (c : CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (hc : c ∈ cleanKAYZIsM3 n1 n2 n3 n4 n5 n6) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1
          omega2 gamma gammaBar w psi7b)
        (CleanKPQCopiesIndex psi7a d0Right delta1)
        (CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6) (Sum.inr c) ∈
      cleanKSplitIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
        n1 n2 n3 n4 n5 n6 psi7a d0Right delta1 :=
  hc

end Grassmann.Pseudorandom
