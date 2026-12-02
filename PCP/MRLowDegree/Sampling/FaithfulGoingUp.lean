import PCP.MRLowDegree.Section8.Spotting.Geometry
import PCP.MRLowDegree.Section8.Spotting.Polynomial
import PCP.MRLowDegree.Section8.Spotting.CommonNeighborZero

/-!
# Going-up sampling at a single intersection point (Raz–Safra, Claim 3)

This module states the Section 8 going-up success event of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*, in the form of Claim 3 of Raz–Safra (the
sub-constant error low-degree test): the table is read at a single point common to both
hyperplanes. The Lean names call this reading *faithful*.

## Comparison with the two-point predicate

The two-point Section 8 fiber-success predicate `plowDimFixedCoreSection8FiberSuccess` reads
the table `B` at the two ambient points `Hᵢ.point x` and `Hⱼ.point x`: the same chart
coordinate `x` mapped through two different represented hyperplanes. These points need not
coincide, so a successful sample gives `B(Hᵢ.point x) = lpᵢ(x)` and `B(Hⱼ.point x) = lpⱼ(x)`
for unrelated values, and the two local views need not agree anywhere.

## The single-point reading

Raz–Safra's Claim 3 reads `T(p₃)` at the single point `x ∈ p₃ ∩ ℓ` lying in `p₁`, `p₂` and
`p₃`. Correspondingly, `FaithfulFiberSuccess` reads `B` at the ambient point `C.point a` of the
codimension-two intersection chart `C` (a point of both `Hᵢ` and `Hⱼ`) and checks both local
decoders there:

* `B (C.point a) = C.leftLocalValue lp a` and
* `B (C.point a) = C.rightLocalValue lp a`.

Since both checks compare with the same value `B (C.point a)`, a success forces
`C.leftLocalValue lp a = C.rightLocalValue lp a`, so (by `eval_discrepancyPolynomial`) the
chart discrepancy polynomial vanishes at `a`.

## Main results

* `FaithfulFiberSuccess`: the per-coordinate success predicate at the intersection point.
* `leftLocalValue_eq_rightLocalValue_of_faithfulFiberSuccess`: a success makes both local
  views equal to the common table value.
* `eval_discrepancyPolynomial_eq_zero_of_faithfulFiberSuccess`: the discrepancy vanishes at a
  successful coordinate; `faithfulFiberCover_of_faithfulFiberSuccess` restates this as the
  cover property `FaithfulFiberCover` for the identity spotting map.
* `faithfulFiberSuccess_of_commonNeighbor_of_leftReading`: a common neighbour through the
  intersection point plus agreement with the left decoder gives success.
* `faithfulFiberSuccess_eq_leftAgreement_and_rightAgreement`,
  `eventProb_faithfulFiberSuccess_le_leftAgreement`,
  `eventProb_faithfulFiberSuccess_le_rightAgreement`: the success event is the conjunction of
  the two agreement events, so its probability is at most each of theirs.
* `eventProb_faithfulSpottingZero_le_degree_div_card`: for an inconsistent pair, the
  discrepancy vanishes at the sampled point with probability at most `d / |F|`.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The per-coordinate success predicate at the intersection point.

`a : ManifoldAmbient F (k - 1)` is a coordinate of the codimension-two intersection chart `C`;
the ambient point `C.point a` lies in both represented hyperplanes (`C.point_mem_left`,
`C.point_mem_right`). The predicate says that the table value `B (C.point a)` equals both the
left and the right local decoder value at `a`. It corresponds to Raz–Safra's
`T(p₃)(x) = T(p₁)(x)` and `T(p₃)(x) = T(p₂)(x)` at the common point `x`.
-/
def FaithfulFiberSuccess
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) : Prop :=
  B (C.point a) = C.leftLocalValue localPolynomial a ∧
    B (C.point a) = C.rightLocalValue localPolynomial a

omit [DecidableEq F] [Fintype Fˣ] in
/--
A success at `a` forces the two local views to agree at `a`, since both equal
`B (C.point a)`. The two-point predicate `plowDimFixedCoreSection8FiberSuccess` reads the
table at two different ambient points and gives no such identity.
-/
theorem leftLocalValue_eq_rightLocalValue_of_faithfulFiberSuccess
    {B : ManifoldAmbient F (k + 1) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {a : ManifoldAmbient F (k - 1)}
    (hsuccess : C.FaithfulFiberSuccess B localPolynomial a) :
    C.leftLocalValue localPolynomial a = C.rightLocalValue localPolynomial a := by
  rw [← hsuccess.1, ← hsuccess.2]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The chart discrepancy polynomial vanishes at a successful coordinate. This combines
`leftLocalValue_eq_rightLocalValue_of_faithfulFiberSuccess` with
`eval_discrepancyPolynomial`.
-/
theorem eval_discrepancyPolynomial_eq_zero_of_faithfulFiberSuccess
    {B : ManifoldAmbient F (k + 1) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {a : ManifoldAmbient F (k - 1)}
    (hsuccess : C.FaithfulFiberSuccess B localPolynomial a) :
    MvPolynomial.eval a (C.discrepancyPolynomial localPolynomial) = 0 := by
  rw [C.eval_discrepancyPolynomial localPolynomial a,
    C.leftLocalValue_eq_rightLocalValue_of_faithfulFiberSuccess hsuccess, sub_self]

/--
The cover property for a spotting map `spotPoint` on chart coordinates: at every successful
coordinate `a`, the discrepancy polynomial vanishes at `spotPoint a`. For the identity
spotting map it always holds (`faithfulFiberCover_of_faithfulFiberSuccess`).
-/
def FaithfulFiberCover
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (spotPoint : ManifoldAmbient F (k - 1) → ManifoldAmbient F (k - 1)) : Prop :=
  ∀ a : ManifoldAmbient F (k - 1),
    C.FaithfulFiberSuccess B localPolynomial a →
      MvPolynomial.eval (spotPoint a) (C.discrepancyPolynomial localPolynomial) = 0

omit [DecidableEq F] [Fintype Fˣ] in
/--
The cover property holds for the identity spotting map, because a success zeroes the
discrepancy at the successful coordinate itself. Unlike the two-point case, no
`SpottingProjectionLocalViewAgree` hypothesis is needed.
-/
theorem faithfulFiberCover_of_faithfulFiberSuccess
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    C.FaithfulFiberCover B localPolynomial id := by
  intro a hsuccess
  exact C.eval_discrepancyPolynomial_eq_zero_of_faithfulFiberSuccess hsuccess

omit [DecidableEq F] [Fintype Fˣ] in
/--
The cover property for a general spotting map, from its definition: if the discrepancy
vanishes at `spotPoint a` for every successful `a`, the cover holds.
-/
theorem faithfulFiberCover_of_forall_eval_zero
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (spotPoint : ManifoldAmbient F (k - 1) → ManifoldAmbient F (k - 1))
    (hzero :
      ∀ a : ManifoldAmbient F (k - 1),
        C.FaithfulFiberSuccess B localPolynomial a →
          MvPolynomial.eval (spotPoint a) (C.discrepancyPolynomial localPolynomial) = 0) :
    C.FaithfulFiberCover B localPolynomial spotPoint :=
  hzero

/-!
## Success from a common neighbour

A common neighbour in the sense of Raz–Safra's Claim 3 is a third represented hyperplane `w`
whose carrier passes through `C.point a` and which is consistent with both `i` and `j`. Its
consistency forces the left and right local views to agree at `a`, without reading the table.
Hence a single agreement `B (C.point a) = C.leftLocalValue lp a` (Raz–Safra's
`T(p₃)(x) = T(p₁)(x)`) also gives agreement with the right decoder, and so
`FaithfulFiberSuccess`.
-/

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Success from a common neighbour.**  If `w` is a common neighbour of `(i, j)` for the
off-diagonal consistency relation (`hcommon`), its carrier contains `C.point a` (`hmemw`), and
`B (C.point a)` agrees with the left decoder at `a` (`hleft`), then `FaithfulFiberSuccess`
holds at `a`. Agreement with the right decoder comes from
`leftLocalValue_eq_rightLocalValue_of_commonNeighbor_of_point_mem_third`.
-/
theorem faithfulFiberSuccess_of_commonNeighbor_of_leftReading
    {w : PlowDimRepresentedHyperplaneIndex K F k}
    {B : ManifoldAmbient F (k + 1) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {a : ManifoldAmbient F (k - 1)}
    (hmemw :
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier)
    (hcommon :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial)
        i j w)
    (hleft : B (C.point a) = C.leftLocalValue localPolynomial a) :
    C.FaithfulFiberSuccess B localPolynomial a := by
  refine ⟨hleft, ?_⟩
  rw [hleft]
  exact
    C.leftLocalValue_eq_rightLocalValue_of_commonNeighbor_of_point_mem_third
      localPolynomial a hmemw hcommon

end PlowDimFixedCoreSection8IntersectionChart

/-!
## Success probability

At each chart coordinate, agreement with one decoder is the equality
`B (C.point a) = C.leftLocalValue lp a`; over a uniform chart coordinate its probability is an
average local agreement, as for the one-hyperplane mass
(`eventProb_plowDimFixedCoreSection8LinePointSuccess_eq_localAgreementAvg`), but read at the
intersection point. The success event is the conjunction of the two agreement events.
-/

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/-- Agreement of the table at the intersection point with the left local decoder. -/
def FaithfulLeftAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) : Prop :=
  B (C.point a) = C.leftLocalValue localPolynomial a

/-- Agreement of the table at the intersection point with the right local decoder. -/
def FaithfulRightAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) : Prop :=
  B (C.point a) = C.rightLocalValue localPolynomial a

omit [DecidableEq F] [Fintype Fˣ] in
/--
The probability, over a uniform chart coordinate, of `FaithfulFiberSuccess` is at most the
probability of agreement with the left decoder.
-/
theorem eventProb_faithfulFiberSuccess_le_leftAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    eventProb (C.FaithfulFiberSuccess B localPolynomial) ≤
      eventProb (C.FaithfulLeftAgreement B localPolynomial) := by
  apply eventProb_mono
  intro a hsuccess
  exact hsuccess.1

omit [DecidableEq F] [Fintype Fˣ] in
/-- The same bound against agreement with the right decoder. -/
theorem eventProb_faithfulFiberSuccess_le_rightAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    eventProb (C.FaithfulFiberSuccess B localPolynomial) ≤
      eventProb (C.FaithfulRightAgreement B localPolynomial) := by
  apply eventProb_mono
  intro a hsuccess
  exact hsuccess.2

omit [DecidableEq F] [Fintype Fˣ] in
/--
The success event is, by definition, the conjunction of the left and right agreement events.
-/
theorem faithfulFiberSuccess_eq_leftAgreement_and_rightAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    C.FaithfulFiberSuccess B localPolynomial =
      fun a => C.FaithfulLeftAgreement B localPolynomial a ∧
        C.FaithfulRightAgreement B localPolynomial a :=
  rfl

end PlowDimFixedCoreSection8IntersectionChart

/-!
## Schwartz–Zippel bound at the sampled point

If the pair `(i, j)` is inconsistent, the discrepancy polynomial is nonzero; when its degree is
at most `d` and the sampled point has a dominated uniform marginal (`PointMarginalDomination`),
the probability that it vanishes at the sampled point is at most `d / |F|`. Since every success
zeroes the discrepancy (`faithfulFiberCover_of_faithfulFiberSuccess`), this also bounds the
probability of success at the sampled point for an inconsistent pair.
-/

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/-- The event that the discrepancy polynomial is nonzero at the sampled point
`spotPoint ω`. -/
def FaithfulSpottingFailure
    {Ω : Type*}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (spotPoint : Ω → ManifoldAmbient F (k - 1))
    (ω : Ω) : Prop :=
  ¬ MvPolynomial.eval (spotPoint ω) (C.discrepancyPolynomial localPolynomial) = 0

omit [Fintype Fˣ] in
/--
**Schwartz–Zippel bound at the intersection point.**  If the sampled chart point has a
dominated uniform marginal (`hpoint`), the pair `(i, j)` is inconsistent (so the discrepancy is
nonzero), and the discrepancy has total degree at most `d`, then the probability that the
discrepancy vanishes at the sampled point is at most `d / |F|`.
-/
theorem eventProb_faithfulSpottingZero_le_degree_div_card
    {Ω : Type*} [Fintype Ω]
    {d : ℕ}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {spotPoint : Ω → ManifoldAmbient F (k - 1)}
    (hpoint : PointMarginalDomination spotPoint)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j)
    (hdeg : (C.discrepancyPolynomial localPolynomial).totalDegree ≤ d) :
    eventProb
        (fun ω : Ω =>
          MvPolynomial.eval (spotPoint ω) (C.discrepancyPolynomial localPolynomial) = 0)
        ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hne : C.discrepancyPolynomial localPolynomial ≠ 0 :=
    C.discrepancyPolynomial_ne_zero_of_not_consistent hnon
  exact
    eventProb_polynomial_spotting_failure_le_degree_div_card
      hpoint
      (fun ω : Ω =>
        MvPolynomial.eval (spotPoint ω)
            (C.discrepancyPolynomial localPolynomial) = 0)
      (C.discrepancyPolynomial localPolynomial) hne hdeg
      (fun ω hω => hω)

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
