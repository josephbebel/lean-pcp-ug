import Grassmann.Affine.Plurality.Basic
import PCP.Composition.PaperSoundness
import Codes.ReedMuller.Agreement

/-!
# Reed–Muller exactification from average point error

Given a global polynomial of degree at most `d`, a local polynomial of degree at most `d` that is
not equal to it disagrees with it on at least a `1 - d / |K|` fraction of points of `Kⁿ`
(Reed–Muller distance). Averaging the point error over local views therefore bounds the fraction
of local views that are not exactly the global polynomial. The file also proves the union-bound
step through a decoded point function.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace ReedMullerExactification

/--
Reed-Muller distance in disagreement form: two distinct degree-`≤ d`
polynomials disagree on at least `1 - d / |K|` of the ambient space.
-/
theorem disagreement_eventProb_ge_one_sub_degree_div_card_of_ne
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {P Q : MvPolynomial (Fin n) K}
    (hne : P ≠ Q) (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d) :
    1 - (d : ℝ) / (Fintype.card K : ℝ) ≤
      Probability.eventProb
        (fun x : Fin n → K => MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) := by
  classical
  have hagree :
      Probability.eventProb
          (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q) ≤
        (d : ℝ) / (Fintype.card K : ℝ) :=
    Codes.ReedMuller.distance_eventProb_le
      (K := K) (n := n) (d := d) (P := P) (Q := Q) hne hPdeg hQdeg
  have hcompl := Probability.eventProb_not_eq_one_sub
    (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q)
  rw [show
      (fun x : Fin n → K => MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
        (fun x : Fin n → K => ¬ MvPolynomial.eval x P = MvPolynomial.eval x Q) by
        funext x
        rfl]
  rw [hcompl]
  linarith

/-- Positivity of the Reed-Muller exactification threshold under `d / |K| < 1`. -/
theorem threshold_pos
    {K : Type*} [Fintype K] {d : ℕ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1) :
    0 < 1 - (d : ℝ) / (Fintype.card K : ℝ) := by
  linarith

/--
If the local polynomials and `globalPoly` have degree at most `d`, `d / |K| < 1`, and the average
over views of the point-disagreement probability between `localPoly view` and `globalPoly` is at
most `ε`, then `localPoly view ≠ globalPoly` with probability at most `ε / (1 - d / |K|)`.
-/
theorem badView_eventProb_le_of_average_eval_error
    {K View : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype View]
    {n d : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (globalPoly : MvPolynomial (Fin n) K)
    {ε : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hglobalDeg : globalPoly.totalDegree ≤ d)
    (havg :
      Probability.avg
          (fun view : View =>
            Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly)) ≤ ε) :
    Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
      ε / (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  classical
  apply Exactification.badView_eventProb_le_of_average_error
    (View := View) (Point := Fin n → K)
    (Bad := fun view : View => localPoly view ≠ globalPoly)
    (Err := fun view x =>
      MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly)
  · exact threshold_pos hfield
  · intro view hbad
    exact disagreement_eventProb_ge_one_sub_degree_div_card_of_ne
      hbad (hlocalDeg view) hglobalDeg
  · exact havg

/--
Triangle/union-bound step before Reed-Muller exactification: if a local
polynomial evaluation is usually equal to a decoded point function, and the
decoded point function is usually equal to the global polynomial, then the
local polynomial evaluation is usually equal to the global polynomial.
-/
theorem average_eval_error_le_decoded_add_global_error
    {K View : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View]
    {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (decoded : (Fin n → K) → K)
    (globalPoly : MvPolynomial (Fin n) K) :
    Probability.avg
        (fun view : View =>
          Probability.eventProb
            (fun x : Fin n → K =>
              MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly)) ≤
      Probability.avg
          (fun view : View =>
            Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x)) +
        Probability.eventProb
          (fun x : Fin n → K => decoded x ≠ MvPolynomial.eval x globalPoly) := by
  classical
  have hpoint :
      Probability.avg
          (fun view : View =>
            Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly)) ≤
        Probability.avg
          (fun view : View =>
            Probability.eventProb
                (fun x : Fin n → K =>
                  MvPolynomial.eval x (localPoly view) ≠ decoded x) +
            Probability.eventProb
                (fun x : Fin n → K =>
                  decoded x ≠ MvPolynomial.eval x globalPoly)) := by
    exact Probability.avg_le_avg' fun view => by
      have hsubset :
          ∀ x : Fin n → K,
            MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly →
              MvPolynomial.eval x (localPoly view) ≠ decoded x ∨
                decoded x ≠ MvPolynomial.eval x globalPoly := by
        intro x hbad
        by_cases hdecoded : MvPolynomial.eval x (localPoly view) = decoded x
        · right
          intro hglobal
          exact hbad (hdecoded.trans hglobal)
        · left
          exact hdecoded
      calc
        Probability.eventProb
            (fun x : Fin n → K =>
              MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly)
            ≤
          Probability.eventProb
            (fun x : Fin n → K =>
              MvPolynomial.eval x (localPoly view) ≠ decoded x ∨
                decoded x ≠ MvPolynomial.eval x globalPoly) :=
            Probability.eventProb_mono hsubset
        _ ≤
          Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x) +
            Probability.eventProb
              (fun x : Fin n → K => decoded x ≠ MvPolynomial.eval x globalPoly) :=
            Probability.eventProb_or_le
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x)
              (fun x : Fin n → K => decoded x ≠ MvPolynomial.eval x globalPoly)
  calc
    Probability.avg
        (fun view : View =>
          Probability.eventProb
            (fun x : Fin n → K =>
              MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly))
        ≤
      Probability.avg
        (fun view : View =>
          Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x) +
            Probability.eventProb
              (fun x : Fin n → K =>
                decoded x ≠ MvPolynomial.eval x globalPoly)) := hpoint
    _ =
      Probability.avg
          (fun view : View =>
            Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x)) +
        Probability.eventProb
          (fun x : Fin n → K => decoded x ≠ MvPolynomial.eval x globalPoly) := by
        rw [Probability.avg_add_const]

/--
Reed–Muller exactification after point decoding: if the local polynomials disagree with the decoded
point function on average with probability at most `εLocal`, and the decoded function disagrees
with `globalPoly` with probability at most `εGlobal`, then `localPoly view ≠ globalPoly` with
probability at most `(εLocal + εGlobal) / (1 - d / |K|)` (all degrees at most `d`,
`d / |K| < 1`).
-/
theorem badView_eventProb_le_of_decoded_and_global_eval_error
    {K View : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View]
    {n d : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (decoded : (Fin n → K) → K)
    (globalPoly : MvPolynomial (Fin n) K)
    {εLocal εGlobal : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hglobalDeg : globalPoly.totalDegree ≤ d)
    (hlocal :
      Probability.avg
          (fun view : View =>
            Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x)) ≤ εLocal)
    (hglobal :
      Probability.eventProb
          (fun x : Fin n → K => decoded x ≠ MvPolynomial.eval x globalPoly) ≤
        εGlobal) :
    Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
      (εLocal + εGlobal) / (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  apply badView_eventProb_le_of_average_eval_error
    (localPoly := localPoly) (globalPoly := globalPoly)
    (hfield := hfield) (hlocalDeg := hlocalDeg) (hglobalDeg := hglobalDeg)
  calc
    Probability.avg
        (fun view : View =>
          Probability.eventProb
            (fun x : Fin n → K =>
              MvPolynomial.eval x (localPoly view) ≠ MvPolynomial.eval x globalPoly))
        ≤
      Probability.avg
          (fun view : View =>
            Probability.eventProb
              (fun x : Fin n → K =>
                MvPolynomial.eval x (localPoly view) ≠ decoded x)) +
        Probability.eventProb
          (fun x : Fin n → K => decoded x ≠ MvPolynomial.eval x globalPoly) :=
        average_eval_error_le_decoded_add_global_error localPoly decoded globalPoly
    _ ≤ εLocal + εGlobal := by
        linarith

end ReedMullerExactification

end

end Grassmann.Affine
