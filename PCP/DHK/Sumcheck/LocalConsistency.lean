import PCP.Composition.Soundness
import PCP.MRAlmostLinear.Reader.Soundness

/-!
# Local consistency in the Reed–Muller sumcheck soundness proof

This file proves the algebraic local-consistency estimate in the proof of Lemma 6.15 of
Dinur–Harsha–Kindler (distributional soundness of the Reed–Muller based dPCP).

In the paper, after the substitute proof is chosen from a good global candidate `Q_i`, the
remaining local-view failure is the event that the curve answer `a_γ` is not the restriction
`Q_i|_γ`, while the two still agree at the sampled scalar `x_1`. For a fixed curve this is a
one-variable Schwartz–Zippel event. The theorems below average the fixed-curve bound over the
curve randomness.
-/

namespace PCP.DHK
namespace ReedMuller
namespace SumcheckLocalConsistency
open Probability

open scoped BigOperators

noncomputable section

variable {K CurveIdx σ ι : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [DecidableEq ι] [DecidableEq σ]

/-- A scalar parameter in `K` outside the set `forbidden` of forced curve nodes. -/
abbrev ScalarSample (forbidden : Finset K) : Type _ :=
  PCP.MRAlmostLinear.PpcptoCurveBadScalars.NonForcedScalar (K := K) forbidden

/--
The bad scalar event for one sampled curve: the curve prover's univariate
answer differs from the chosen global candidate's curve restriction, but they
agree at the sampled scalar.
-/
def curvePairScalarAgreementBad
    (forbidden : Finset K)
    (curvePoly restriction : CurveIdx → MvPolynomial (Fin 1) K)
    (ω : CurveIdx × ScalarSample (K := K) forbidden) : Prop :=
  curvePoly ω.1 ≠ restriction ω.1 ∧
    MvPolynomial.eval ω.2.1 (curvePoly ω.1) =
      MvPolynomial.eval ω.2.1 (restriction ω.1)

/--
If the curve answers and the restrictions are univariate polynomials of total degree at most `D`,
the probability, over a uniform curve and a uniform scalar outside `forbidden`, that they differ
but agree at the scalar is at most `D / (|K| - |forbidden|)`. For each fixed curve this is
Schwartz–Zippel for two distinct polynomials; averaging over curves keeps the bound.
-/
theorem curvePairScalarAgreementBad_prob_le_degree_div_card_sub_card
    [Fintype CurveIdx] [Nonempty CurveIdx]
    (forbidden : Finset K) {D : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (curvePoly restriction : CurveIdx → MvPolynomial (Fin 1) K)
    (hcurveDeg : ∀ idx : CurveIdx, (curvePoly idx).totalDegree ≤ D)
    (hrestrictionDeg : ∀ idx : CurveIdx, (restriction idx).totalDegree ≤ D) :
    eventProb (curvePairScalarAgreementBad
      (K := K) forbidden curvePoly restriction) ≤
      (D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
  classical
  apply eventProb_prod_le_of_right_fiber_bound
    (A := CurveIdx) (B := ScalarSample (K := K) forbidden)
    (E := curvePairScalarAgreementBad (K := K) forbidden curvePoly restriction)
  intro idx
  by_cases hne : curvePoly idx ≠ restriction idx
  · have hpair :=
      PCP.MRAlmostLinear.PpcptoCurveBadScalars.curvePairAgreement_notMem_prob_le_degree_div_card_sub_card
        (K := K) forbidden hforbidden (curvePoly idx) (restriction idx) hne
        (hcurveDeg idx) (hrestrictionDeg idx)
    exact (eventProb_mono (fun x hx => hx.2)).trans hpair
  · have hevent :
        (fun x : ScalarSample (K := K) forbidden =>
          curvePairScalarAgreementBad
            (K := K) forbidden curvePoly restriction (idx, x)) =
          fun _ : ScalarSample (K := K) forbidden => False := by
      funext x
      apply propext
      constructor
      · intro hx
        exact hne hx.1
      · intro h
        exact False.elim h
    rw [hevent, eventProb_false]
    positivity

/--
Local-consistency bound for a good Reed–Muller candidate: if every outcome in the event
`LocalBad` has a curve answer `curvePoly` different from `restriction` but agreeing with it at
the sampled scalar (`hLocal`), and both have total degree at most `D`, then
`Pr[LocalBad] ≤ D / (|K| - |forbidden|)`.
-/
theorem localDisagreement_prob_le_degree_div_card_sub_card
    [Fintype CurveIdx] [Nonempty CurveIdx]
    (forbidden : Finset K) {D : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (curvePoly restriction : CurveIdx → MvPolynomial (Fin 1) K)
    (LocalBad : CurveIdx × ScalarSample (K := K) forbidden → Prop)
    (hLocal :
      ∀ ω : CurveIdx × ScalarSample (K := K) forbidden,
        LocalBad ω →
          curvePoly ω.1 ≠ restriction ω.1 ∧
            MvPolynomial.eval ω.2.1 (curvePoly ω.1) =
              MvPolynomial.eval ω.2.1 (restriction ω.1))
    (hcurveDeg : ∀ idx : CurveIdx, (curvePoly idx).totalDegree ≤ D)
    (hrestrictionDeg : ∀ idx : CurveIdx, (restriction idx).totalDegree ≤ D) :
    eventProb LocalBad ≤
      (D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
  exact (eventProb_mono hLocal).trans
    (curvePairScalarAgreementBad_prob_le_degree_div_card_sub_card
      (K := K) forbidden hforbidden curvePoly restriction hcurveDeg hrestrictionDeg)

/--
The local-consistency bound with `restriction` the restriction `Q|_γ` of a global polynomial `Q`
of total degree at most `dpoly` to each curve, for curves with `dpoly · (|nodes| - 1) ≤ dcurve`.
The conclusion is `Pr[LocalBad] ≤ dcurve / (|K| - |forbidden|)`.

This is the algebraic core of the paper's bound
`Pr[a_γ ≠ Q_i|_γ and a_γ(x_1) = Q_i(x_1)] ≤ O(dd' / |F|)`.
-/
theorem localDisagreement_curveRestriction_prob_le_degree_div_card_sub_card
    [Fintype CurveIdx] [Nonempty CurveIdx]
    (nodes : CurveIdx → Finset ι) (coord : CurveIdx → ι → K)
    (point : CurveIdx → ι → σ → K)
    (hcoord : ∀ idx : CurveIdx, Set.InjOn (coord idx) (nodes idx))
    (forbidden : Finset K) {dpoly dcurve : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (hdegreeBudget : ∀ idx : CurveIdx, dpoly * ((nodes idx).card - 1) ≤ dcurve)
    (curvePoly : CurveIdx → MvPolynomial (Fin 1) K)
    (globalPoly : MvPolynomial σ K)
    (LocalBad : CurveIdx × ScalarSample (K := K) forbidden → Prop)
    (hLocal :
      ∀ ω : CurveIdx × ScalarSample (K := K) forbidden,
        LocalBad ω →
          curvePoly ω.1 ≠
              PCP.MRAlmostLinear.ppcptoCurveRestriction (nodes ω.1) (coord ω.1) (point ω.1)
                globalPoly ∧
            MvPolynomial.eval ω.2.1 (curvePoly ω.1) =
              MvPolynomial.eval ω.2.1
                (PCP.MRAlmostLinear.ppcptoCurveRestriction (nodes ω.1) (coord ω.1) (point ω.1)
                  globalPoly))
    (hcurveDeg : ∀ idx : CurveIdx, (curvePoly idx).totalDegree ≤ dcurve)
    (hglobalDeg : globalPoly.totalDegree ≤ dpoly) :
    eventProb LocalBad ≤
      (dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
  classical
  let restriction : CurveIdx → MvPolynomial (Fin 1) K :=
    fun idx => PCP.MRAlmostLinear.ppcptoCurveRestriction (nodes idx) (coord idx) (point idx) globalPoly
  have hrestrictionDeg :
      ∀ idx : CurveIdx, (restriction idx).totalDegree ≤ dcurve := by
    intro idx
    exact
      PCP.MRAlmostLinear.PpcptoReaderSoundness.ppcptoCurveRestriction_totalDegree_le_bound
        (K := K) (nodes idx) (coord idx) (point idx) (hcoord idx)
        (hdegreeBudget idx) globalPoly hglobalDeg
  exact
    localDisagreement_prob_le_degree_div_card_sub_card
      (K := K) forbidden hforbidden curvePoly restriction LocalBad
      (by
        intro ω hω
        exact hLocal ω hω)
      hcurveDeg hrestrictionDeg

end

end SumcheckLocalConsistency
end ReedMuller
end PCP.DHK
