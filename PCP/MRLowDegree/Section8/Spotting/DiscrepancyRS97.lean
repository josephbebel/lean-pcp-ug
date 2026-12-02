import PCP.MRLowDegree.Section8.Canonical.Bridge
import PCP.MRLowDegree.Section8.Spotting.Polynomial

/-!
# Schwartz–Zippel vanishing for the Section 8 spotting discrepancy

In the Section 8 spotting geometry (Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*), every distinct inconsistent pair of represented hyperplanes has a
*canonical common-neighbor discrepancy* polynomial `commonNeighborDiscrepancy` in
`MvPolynomial (Fin n) F`, with two facts proved in `PCP.MRLowDegree.Section8.Canonical.Bridge`:

* `commonNeighborDiscrepancy_ne_zero`: it is nonzero;
* `commonNeighborDiscrepancy_totalDegree_le`: it has total degree at most the local degree
  bound `d`.

This file proves the Schwartz–Zippel bound used by the spotting point: a nonzero
degree-`≤ d` polynomial over a finite field vanishes on at most a `d / |F|` fraction of the
ambient point space.  Combined with `PointMarginalDomination` of the sampled spotting point,
the spotting-failure event has probability at most `d / |F|`.  The same bounds are stated for
the discrepancy of a `PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract`.

In the terms of Raz–Safra (RS97) this is the polynomial-zero half of **Claim 3**
(`β(G_T) ≤ α + 1/|F|`): for an inconsistent plane pair, the local objects disagree, so their
`commonNeighborDiscrepancy` is a nonzero low-degree polynomial; Schwartz–Zippel then caps at
`d/|F|` the probability that a sampled common-neighbor plane sees them agree.  This
is the `1/|F|` contribution to `α⁺ = α + 1/|F|`, which the `3·√β(G_T)` edge-loss bound of
RS97 Lemma 2 then propagates.

The proofs apply the finite-field Schwartz–Zippel bound
`PCP.mvPolynomial_zero_eventProb_le_degree_div_card`.  The RS97 Schwartz–Zippel argument
(`PCP.RazSafra.distinct_lowdeg_agree_prob_le`) is phrased over an affine line; here the ambient
bound applies directly because the discrepancy lives over `ManifoldAmbient F n = Fin n → F`.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/-! ## Vanishing-locus bound for the canonical common-neighbor discrepancy -/

namespace Section8.DistinctNonedge.SpottingGeometry

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial)

omit [Fintype Fˣ] in
/--
**Schwartz–Zippel vanishing for the canonical common-neighbor discrepancy.**

For a uniformly random ambient point `x : Fin n → F`, the probability that the
canonical common-neighbor discrepancy vanishes at `x` is at most
`d / |F|`, where `d` bounds the total degree of every local polynomial.
-/
theorem commonNeighborDiscrepancy_zero_eventProb_le
    {d : ℕ}
    (hdegree :
      ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    eventProb
        (fun x : Fin n → F =>
          MvPolynomial.eval x (G.commonNeighborDiscrepancy hne hnon) = 0) ≤
      (d : ℝ) / (Fintype.card F : ℝ) :=
  mvPolynomial_zero_eventProb_le_degree_div_card
    (p := G.commonNeighborDiscrepancy hne hnon)
    (G.commonNeighborDiscrepancy_ne_zero hne hnon)
    (G.commonNeighborDiscrepancy_totalDegree_le hdegree hne hnon)

omit [Fintype Fˣ] in
/--
**Spotting-failure bound from a dominated marginal.**

If a bad event forces the canonical common-neighbor discrepancy to vanish at a
sampled spotting point whose marginal is dominated by the uniform ambient
distribution, then the bad event has probability at most `d / |F|`.

This is the form in which the Section 8 spotting cover enters Lemma 7.1: every successful
fiber zeroes the discrepancy, and Schwartz–Zippel bounds the resulting failure probability.
-/
theorem eventProb_commonNeighborDiscrepancy_spotting_failure_le
    {Ω : Type*} [Fintype Ω]
    {d : ℕ}
    (hdegree :
      ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    {point : Ω → Fin n → F}
    (hpoint : PointMarginalDomination point)
    (Bad : Ω → Prop)
    (hBad :
      ∀ ω : Ω, Bad ω →
        MvPolynomial.eval (point ω) (G.commonNeighborDiscrepancy hne hnon) = 0) :
    eventProb Bad ≤ (d : ℝ) / (Fintype.card F : ℝ) :=
  eventProb_polynomial_spotting_failure_le_degree_div_card
    hpoint Bad (G.commonNeighborDiscrepancy hne hnon)
    (G.commonNeighborDiscrepancy_ne_zero hne hnon)
    (G.commonNeighborDiscrepancy_totalDegree_le hdegree hne hnon)
    hBad

end Section8.DistinctNonedge.SpottingGeometry

/-! ## The same bounds for `PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract` -/

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (C :
  PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract
    (K := K) (F := F) (n := n) localPolynomial)

omit [Fintype Fˣ] in
/--
**Schwartz–Zippel vanishing for the contract discrepancy.**

The discrepancy polynomial of a
`PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract` vanishes on at most
a `d / |F|` fraction of ambient points.
-/
theorem discrepancy_zero_eventProb_le
    {d : ℕ}
    (hdegree :
      ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    eventProb
        (fun x : Fin n → F =>
          MvPolynomial.eval x (C.discrepancy i j hne hnon) = 0) ≤
      (d : ℝ) / (Fintype.card F : ℝ) :=
  mvPolynomial_zero_eventProb_le_degree_div_card
    (p := C.discrepancy i j hne hnon)
    (C.discrepancy_ne_zero i j hne hnon)
    (C.discrepancy_totalDegree_le hdegree i j hne hnon)

omit [Fintype Fˣ] in
/--
**Contract-level spotting-failure bound from a dominated marginal.**

If a bad event forces the contract discrepancy to vanish at a sampled spotting
point with dominated uniform marginal, then the bad event has probability at
most `d / |F|`.
-/
theorem eventProb_discrepancy_spotting_failure_le
    {Ω : Type*} [Fintype Ω]
    {d : ℕ}
    (hdegree :
      ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    {point : Ω → Fin n → F}
    (hpoint : PointMarginalDomination point)
    (Bad : Ω → Prop)
    (hBad :
      ∀ ω : Ω, Bad ω →
        MvPolynomial.eval (point ω) (C.discrepancy i j hne hnon) = 0) :
    eventProb Bad ≤ (d : ℝ) / (Fintype.card F : ℝ) :=
  eventProb_polynomial_spotting_failure_le_degree_div_card
    hpoint Bad (C.discrepancy i j hne hnon)
    (C.discrepancy_ne_zero i j hne hnon)
    (C.discrepancy_totalDegree_le hdegree i j hne hnon)
    hBad

end PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract

end

end
end PCP.MRLowDegree
