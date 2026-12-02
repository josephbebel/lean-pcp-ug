import Grassmann.Affine.Plurality.PointDecoder
import Grassmann.Affine.ReedMuller.Exactification

/-!
# Reed-Muller plurality decoder exactification

This file combines the plurality-decoding step with Reed-Muller distance exactification. The
result is the low-degree analogue of the affine plurality exactification theorem: if independent
local views over each point mostly agree, and the plurality-decoded point function is close to a
global low-degree polynomial, then most local low-degree polynomials are exactly that global
polynomial.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace ReedMullerExactification

/-- Evaluation value of a local Reed-Muller view at an ambient point. -/
def pointValue {K View : Type*} [CommSemiring K] {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K) (x : Fin n → K) (view : View) : K :=
  MvPolynomial.eval x (localPoly view)

/-- The average over points `x` of the probability that two independent uniformly random local
views give different values at `x`. -/
def pointPairDisagreementAvg {K View : Type*} [CommSemiring K] [Fintype K] [DecidableEq K]
    [Fintype View] {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K) : ℝ :=
  Probability.avg
    (fun x : Fin n → K =>
      Probability.eventProb
        (fun pair : View × View =>
          pointValue localPoly x pair.1 ≠ pointValue localPoly x pair.2))

/--
Reed-Muller plurality step: if `plurality x` is a maximum-mass local value at
every point, then the average local error against `plurality` is bounded by
the average independent pair-disagreement over the point fibers.
-/
theorem avg_plurality_error_le_pointPairDisagreementAvg
    {K View : Type*} [CommSemiring K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View]
    {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        Probability.eventProb (fun view : View => pointValue localPoly x view = a) ≤
          Probability.eventProb (fun view : View => pointValue localPoly x view = plurality x)) :
    Probability.avg
        (fun x : Fin n → K =>
          Probability.eventProb (fun view : View => pointValue localPoly x view ≠ plurality x)) ≤
      pointPairDisagreementAvg localPoly := by
  exact PluralityPointDecoder.avg_plurality_error_le_avg_pair_disagreement
    (Point := Fin n → K) (Fiber := fun _x : Fin n → K => View) (Color := K)
    (fun x view => pointValue localPoly x view) plurality hmax

/--
Uniform Fubini for the local-view/point product sampler: averaging local error
first over views or first over ambient points gives the same value.
-/
theorem avg_view_plurality_error_eq_avg_point_plurality_error
    {K View : Type*} [CommSemiring K] [Fintype K] [DecidableEq K]
    [Fintype View] {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K) :
    Probability.avg
        (fun view : View =>
          Probability.eventProb (fun x : Fin n → K => pointValue localPoly x view ≠ plurality x)) =
      Probability.avg
        (fun x : Fin n → K =>
          Probability.eventProb (fun view : View => pointValue localPoly x view ≠ plurality x)) := by
  let E : (Fin n → K) × View → Prop :=
    fun sample => pointValue localPoly sample.1 sample.2 ≠ plurality sample.1
  rw [← Probability.eventProb_prod_eq_avg_left E, Probability.eventProb_prod_eq_avg_right E]

/--
Low-degree agreement after plurality decoding: if `plurality x` is a most frequent local value at
every point, the average pair disagreement is at most `εPair`, and `plurality` differs from
`globalPoly` with probability at most `εGlobal`, then `localPoly view ≠ globalPoly` with
probability at most `(εPair + εGlobal) / (1 - d / |K|)` (all degrees at most `d`, `d / |K| < 1`).
The proof combines `avg_plurality_error_le_pointPairDisagreementAvg` with
`badView_eventProb_le_of_decoded_and_global_eval_error`.
-/
theorem badView_eventProb_le_of_pair_disagreement_and_global_eval_error
    {K View : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View]
    {n d : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (globalPoly : MvPolynomial (Fin n) K)
    {εPair εGlobal : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hglobalDeg : globalPoly.totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        Probability.eventProb (fun view : View => pointValue localPoly x view = a) ≤
          Probability.eventProb (fun view : View => pointValue localPoly x view = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hglobal :
      Probability.eventProb
          (fun x : Fin n → K => plurality x ≠ MvPolynomial.eval x globalPoly) ≤
        εGlobal) :
    Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
      (εPair + εGlobal) / (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  have hlocal :
      Probability.avg
          (fun view : View =>
            Probability.eventProb (fun x : Fin n → K => pointValue localPoly x view ≠ plurality x)) ≤
        εPair := by
    rw [avg_view_plurality_error_eq_avg_point_plurality_error localPoly plurality]
    exact (avg_plurality_error_le_pointPairDisagreementAvg localPoly plurality hmax).trans hpair
  apply badView_eventProb_le_of_decoded_and_global_eval_error
    (localPoly := localPoly) (decoded := plurality) (globalPoly := globalPoly)
    (hfield := hfield) (hlocalDeg := hlocalDeg) (hglobalDeg := hglobalDeg)
  · simpa [pointValue] using hlocal
  · exact hglobal

end ReedMullerExactification

end

end Grassmann.Affine
