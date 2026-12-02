import Grassmann.Affine.Sampler.Incidence
import PCP.MRLowDegree.Section8.Spotting.Polynomial

/-!
# Polynomial spotting for affine-Grassmann incidence samples

The almost-transitivity argument of Moshkovitz–Raz applies the Schwartz–Zippel lemma to a point
sampled from the (flat, point) incidence sampler. This file proves that the incidence sampler on
affine flats has the `PointMarginalDomination` property and deduces the polynomial-spotting bound:
an event forcing a nonzero polynomial of degree at most `d` to vanish at the sampled point has
probability at most `d / |K|`.
-/

namespace Grassmann.Affine


open Probability PCP.MRLowDegree

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h : ℕ}

/--
The point of a uniform incident (affine flat, point) sample has marginal dominated by the uniform
distribution (`PointMarginalDomination`). This is the sampler hypothesis of the Moshkovitz–Raz
polynomial-spotting theorem.
-/
theorem incidence_pointMarginalDomination_ldt
    [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (basePoint : V) :
    PointMarginalDomination
      (fun R : (incidence (K := K) (V := V) h).ViewSample =>
        (incidence (K := K) (V := V) h).viewSamplePoint R) := by
  intro E
  have hdom :=
    pointMarginalDomination
      (K := K) (V := V) (d := h) basePoint (fun _ => True) E
  simpa using hdom

/--
Polynomial-spotting estimate for affine incidence samples over `Kⁿ`: an event `Bad` on which a
nonzero polynomial of total degree `≤ d` vanishes at the sampled point has probability at most
`d / |K|`.
-/
theorem eventProb_incidence_polynomial_spotting_failure_le_degree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ}
    [Nonempty (CarrierAffFlat K (Fin n → K) h)]
    [∀ x : Fin n → K, Nonempty (Through (K := K) (V := Fin n → K) x h)]
    (basePoint : Fin n → K)
    (Bad : (incidence (K := K) (V := Fin n → K) h).ViewSample → Prop)
    (P : MvPolynomial (Fin n) K)
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ d)
    (hBad :
      ∀ R : (incidence (K := K) (V := Fin n → K) h).ViewSample,
        Bad R →
          MvPolynomial.eval
            ((incidence (K := K) (V := Fin n → K) h).viewSamplePoint R) P = 0) :
    eventProb Bad ≤ (d : ℝ) / (Fintype.card K : ℝ) := by
  exact
    eventProb_polynomial_spotting_failure_le_degree_div_card
      (point :=
        fun R : (incidence (K := K) (V := Fin n → K) h).ViewSample =>
          (incidence (K := K) (V := Fin n → K) h).viewSamplePoint R)
      (incidence_pointMarginalDomination_ldt
        (K := K) (V := Fin n → K) (h := h) basePoint)
      Bad P hP_ne hP_deg hBad

/--
The polynomial-spotting estimate with the bound `P.totalDegree / |K|`.
-/
theorem eventProb_incidence_polynomial_spotting_failure_le_totalDegree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h : ℕ}
    [Nonempty (CarrierAffFlat K (Fin n → K) h)]
    [∀ x : Fin n → K, Nonempty (Through (K := K) (V := Fin n → K) x h)]
    (basePoint : Fin n → K)
    (Bad : (incidence (K := K) (V := Fin n → K) h).ViewSample → Prop)
    (P : MvPolynomial (Fin n) K)
    (hP_ne : P ≠ 0)
    (hBad :
      ∀ R : (incidence (K := K) (V := Fin n → K) h).ViewSample,
        Bad R →
          MvPolynomial.eval
            ((incidence (K := K) (V := Fin n → K) h).viewSamplePoint R) P = 0) :
    eventProb Bad ≤ (P.totalDegree : ℝ) / (Fintype.card K : ℝ) := by
  exact
    eventProb_polynomial_spotting_failure_le_totalDegree_div_card
      (point :=
        fun R : (incidence (K := K) (V := Fin n → K) h).ViewSample =>
          (incidence (K := K) (V := Fin n → K) h).viewSamplePoint R)
      (incidence_pointMarginalDomination_ldt
        (K := K) (V := Fin n → K) (h := h) basePoint)
      Bad P hP_ne hBad

end CarrierAffFlat

end

end Grassmann.Affine
