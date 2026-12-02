import PCP.MRLowDegree.Section7.Hyperplane.Geometry
import PCP.Polynomial.SchwartzZippel
import Probability.Events.Basic

/-!
# Agreement on a hyperplane from fractional agreement (Lemma 7.3 of Moshkovitz–Raz)

In the proof of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, the large-clique conclusion is that the candidate ambient polynomial `P`
agrees with the local decoder of each clique vertex `s` on the points of the hyperplane `s`
(`plowDimFixedCoreSection8PairExplains`, the paper's `(Q ≡ A)(s)`). This is weaker than agreement
on the whole ambient space, which `largeCliquePolynomialExplains` asserts.

This file proves the final Schwartz–Zippel step:
`plowDimFixedCoreSection8PairExplains_of_carrier_fraction_agreement`. If `P` and
`localPolynomial s` both have degree at most `2d` and agree on more than a `2d/|F|` fraction of the
points of the hyperplane `s` (parametrized by `F^k`), their difference in the hyperplane's
coordinates is a polynomial of degree at most `2d` vanishing on more than a `2d/|F|` fraction of
`F^k`, hence zero, so `P` agrees with `localPolynomial s` on all of `s`.
-/

namespace PCP.MRLowDegree
section

open Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]
variable {k : ℕ}

/--
Schwartz–Zippel step of Lemma 7.3. If `localPolynomial s` and the ambient candidate `P` both have
total degree at most `2d`, and they agree on more than a `2d/|F|` fraction of the points of the
represented hyperplane `s`, then `P` explains `s`: its restriction to `s` equals
`localPolynomial s` everywhere (`plowDimFixedCoreSection8PairExplains`).

The difference `localPolynomial s − pullback_s P` has total degree at most `2d` and its zero set
is the agreement event, so by multivariate Schwartz–Zippel it vanishes.
-/
theorem plowDimFixedCoreSection8PairExplains_of_carrier_fraction_agreement
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (s : PlowDimRepresentedHyperplaneIndex K F k)
    {d : ℕ}
    (hlocal_deg : (localPolynomial s).totalDegree ≤ 2 * d)
    (hP_deg : P.totalDegree ≤ 2 * d)
    (hfrac :
      ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun x : ManifoldAmbient F k =>
          MvPolynomial.eval x (localPolynomial s) =
            MvPolynomial.eval
              ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x) P)) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k) localPolynomial P s := by
  classical
  by_cases hpoly :
      localPolynomial s =
        plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s P
  · -- If the difference vanishes, `P` agrees with `localPolynomial s` on `s`.
    intro x
    rw [hpoly, eval_plowDimRepresentedHyperplanePullbackPolynomial]
  · -- Otherwise the difference is a nonzero polynomial of degree at most `2d`, and agreement
    -- on more than a `2d/|F|` fraction contradicts multivariate Schwartz–Zippel.
    exfalso
    have hDne :
        localPolynomial s -
            plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s P ≠ 0 := by
      rwa [sub_ne_zero]
    have hDdeg :
        (localPolynomial s -
            plowDimRepresentedHyperplanePullbackPolynomial
              (K := K) (F := F) (k := k) s P).totalDegree ≤ 2 * d := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hlocal_deg ?_)
      exact (plowDimRepresentedHyperplanePullbackPolynomial_totalDegree_le
        (K := K) (F := F) (k := k) s P).trans hP_deg
    have hsz :
        eventProb (fun x : Fin k → F =>
            MvPolynomial.eval x
                (localPolynomial s -
                  plowDimRepresentedHyperplanePullbackPolynomial
                    (K := K) (F := F) (k := k) s P) = 0) ≤
          ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      mvPolynomial_zero_eventProb_le_degree_div_card (K := F) (n := k) (d := 2 * d)
        (localPolynomial s -
          plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s P)
        hDne hDdeg
    -- The zero set of the difference is the agreement event.
    have hevent :
        (fun x : Fin k → F =>
            MvPolynomial.eval x
                (localPolynomial s -
                  plowDimRepresentedHyperplanePullbackPolynomial
                    (K := K) (F := F) (k := k) s P) = 0) =
          (fun x : ManifoldAmbient F k =>
            MvPolynomial.eval x (localPolynomial s) =
              MvPolynomial.eval
                ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x) P) := by
      funext x
      rw [MvPolynomial.eval_sub, eval_plowDimRepresentedHyperplanePullbackPolynomial,
        sub_eq_zero]
    rw [hevent] at hsz
    exact absurd hfrac (not_lt.mpr hsz)

end

end
end PCP.MRLowDegree
