import PCP.Polynomial.SchwartzZippel

/-!
# Polynomial spotting from point-marginal domination

A recurring step in the almost-transitivity proof of Moshkovitz–Raz (Lemma 7.1 of
*Sub-constant error low degree test of almost-linear size*): a bad event forces a nonzero
low-degree discrepancy polynomial to vanish at a sampled point.  Whenever that sampled point
has marginal dominated by the uniform ambient point distribution, Schwartz–Zippel bounds the
probability of the bad event by `d / |K|`.
-/

namespace PCP.MRLowDegree
section
open Probability

noncomputable section

variable {Ω Point : Type*}

/--
A sampled point has dominated uniform marginal if every point event is no
more likely under the sampler than under the uniform distribution on `Point`.
-/
def PointMarginalDomination [Fintype Ω] [Fintype Point]
    (point : Ω → Point) : Prop :=
  ∀ E : Point → Prop, eventProb (fun ω : Ω => E (point ω)) ≤ eventProb E

/--
If an event forces a property of the sampled point, point-marginal domination
transfers its probability to the corresponding uniform point event.
-/
theorem eventProb_event_le_point_event_of_marginal_domination
    [Fintype Ω] [Fintype Point]
    {point : Ω → Point} (hpoint : PointMarginalDomination point)
    (Bad : Ω → Prop) (E : Point → Prop)
    (hBad : ∀ ω : Ω, Bad ω → E (point ω)) :
    eventProb Bad ≤ eventProb E := by
  exact (eventProb_mono hBad).trans (hpoint E)

/--
Polynomial-spotting bound.  A bad event that forces a nonzero
degree-`≤ d` polynomial to vanish at the sampled point has probability at most
`d / |K|`, provided the sampled point has dominated uniform marginal.
-/
theorem eventProb_polynomial_spotting_failure_le_degree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Ω] {n d : ℕ}
    {point : Ω → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (Bad : Ω → Prop) (P : MvPolynomial (Fin n) K)
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ d)
    (hBad : ∀ ω : Ω, Bad ω → MvPolynomial.eval (point ω) P = 0) :
    eventProb Bad ≤ (d : ℝ) / (Fintype.card K : ℝ) := by
  exact
    (eventProb_event_le_point_event_of_marginal_domination
      hpoint Bad (fun x : Fin n → K => MvPolynomial.eval x P = 0) hBad).trans
      (mvPolynomial_zero_eventProb_le_degree_div_card
        (p := P) hP_ne hP_deg)

/--
The polynomial-spotting bound with `P.totalDegree / |K|` in place of `d / |K|`.
-/
theorem eventProb_polynomial_spotting_failure_le_totalDegree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Ω] {n : ℕ}
    {point : Ω → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (Bad : Ω → Prop) (P : MvPolynomial (Fin n) K)
    (hP_ne : P ≠ 0)
    (hBad : ∀ ω : Ω, Bad ω → MvPolynomial.eval (point ω) P = 0) :
    eventProb Bad ≤ (P.totalDegree : ℝ) / (Fintype.card K : ℝ) := by
  exact
    (eventProb_event_le_point_event_of_marginal_domination
      hpoint Bad (fun x : Fin n → K => MvPolynomial.eval x P = 0) hBad).trans
      (mvPolynomial_zero_eventProb_le_totalDegree_div_card
        (p := P) hP_ne)

end

end
end PCP.MRLowDegree
