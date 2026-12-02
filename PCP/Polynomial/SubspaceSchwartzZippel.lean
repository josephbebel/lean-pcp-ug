import PCP.Polynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Schwartz–Zippel for the §6.1 subspace consistency check (`hSZ`)

The list-decoding step of §6.1 of Moshkovitz–Raz, *Sub-Constant Error Low Degree Test of Almost
Linear Size* (`PCP.subspaceLDT_listDecoding_of_decoding`, and its plane-point specialization
`PCP.MRLowDegree.hcover_concrete_planePoint`), takes a Schwartz–Zippel hypothesis `hSZ`
bounding, for every degree-`≤ d'` candidate `Q`, the mass of samples where `Q` does not explain
the subspace yet still matches the local oracle value at the sampled point:

  `∀ Q, totalDegree Q ≤ d' → Pr[¬ explains Q ∧ eval (pt ω) Q = localVal ω] ≤ d'/|F|`.

This file proves that bound when the subspace oracle is a global degree-`≤ d'` polynomial
`Apoly`, the explanation is polynomial equality `Q = Apoly`, the local value is
`eval x Apoly`, and the sampled point `x` is uniform over `Fin m → F`.  Then `¬ explains` is
`Q ≠ Apoly`, the match event is exactly the root event of the difference `Q − Apoly` (a nonzero
polynomial of degree `≤ d'`), and the bound is the Schwartz–Zippel estimate
`PCP.mvPolynomial_zero_eventProb_le_degree_div_card` applied to that difference.

The case of a per-subspace local polynomial `loc ω` would need a Schwartz–Zippel bound with the
query point uniform over each subspace, which is not proved here.
-/

namespace PCP
section



open scoped BigOperators
open Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Difference Schwartz–Zippel: agreement of two distinct degree-`≤ d'`
polynomials is rare.**  If `Q ≠ Apoly` and both have total degree `≤ d'`, the mass
of points `x` where `eval x Q = eval x Apoly` is at most `d'/|F|`.

This is the content of `hSZ`: agreement of `Q` with the (global) oracle
polynomial `Apoly` at a uniform point, when `Q` is *not* the oracle polynomial, is
the root event of the nonzero degree-`≤ d'` difference `Q − Apoly`. -/
theorem agreement_eventProb_le_of_ne {m d' : ℕ}
    (Apoly Q : MvPolynomial (Fin m) F)
    (hA : Apoly.totalDegree ≤ d') (hQ : Q.totalDegree ≤ d') (hQA : Q ≠ Apoly) :
    eventProb (fun x : Fin m → F =>
        MvPolynomial.eval x Q = MvPolynomial.eval x Apoly) ≤
      (d' : ℝ) / (Fintype.card F : ℝ) := by
  have hne : Q - Apoly ≠ 0 := sub_ne_zero.mpr hQA
  have hdeg : (Q - Apoly).totalDegree ≤ d' :=
    (MvPolynomial.totalDegree_sub Q Apoly).trans (max_le hQ hA)
  have hev :
      (fun x : Fin m → F => MvPolynomial.eval x Q = MvPolynomial.eval x Apoly) =
        (fun x : Fin m → F => MvPolynomial.eval x (Q - Apoly) = 0) := by
    funext x
    rw [map_sub, sub_eq_zero]
  rw [hev]
  exact mvPolynomial_zero_eventProb_le_degree_div_card (Q - Apoly) hne hdeg

/-- **`hSZ` for a globally polynomial subspace oracle.**  With the oracle a global
degree-`≤ d'` polynomial `Apoly`, the explanation `Q = Apoly`, the local value `eval ω Apoly`,
and the sampled point equal to the uniform sample `ω` itself, the §6.1 consistency-check mass
`Pr_ω[Q ≠ Apoly ∧ Q(ω) = Apoly(ω)]` is at most `d'/|F|` for every candidate `Q` of total degree
`≤ d'`.  The case `Q = Apoly` gives an empty event; otherwise this is
`agreement_eventProb_le_of_ne`.

Uniform sampling of the point matters: under an arbitrary reindexing `pt` (e.g. a constant one)
the pushforward of the uniform `ω` is not uniform and Schwartz–Zippel does not apply. -/
theorem globalPoly_subspaceLDT_hSZ {m d' : ℕ}
    (Apoly : MvPolynomial (Fin m) F) (hA : Apoly.totalDegree ≤ d') :
    ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      eventProb (fun ω : Fin m → F =>
          ¬ (Q = Apoly) ∧
            MvPolynomial.eval ω Q = MvPolynomial.eval ω Apoly) ≤
        (d' : ℝ) / (Fintype.card F : ℝ) := by
  classical
  intro Q hQ
  by_cases hQA : Q = Apoly
  · -- The explanation holds globally, so the conjunction is never satisfied.
    have hempty :
        (fun ω : Fin m → F =>
            ¬ (Q = Apoly) ∧
              MvPolynomial.eval ω Q = MvPolynomial.eval ω Apoly) =
          fun _ : Fin m → F => False := by
      funext ω
      simp [hQA]
    rw [hempty]
    have hzero : eventProb (fun _ : Fin m → F => False) = 0 := by
      simp [eventProb, Probability.avg]
    rw [hzero]
    positivity
  · -- `Q ≠ Apoly`: the first conjunct is always true, leaving the agreement event of `Q`
    -- and `Apoly` at the uniform point `ω`.
    have hev :
        (fun ω : Fin m → F =>
            ¬ (Q = Apoly) ∧
              MvPolynomial.eval ω Q = MvPolynomial.eval ω Apoly) =
          fun ω : Fin m → F => MvPolynomial.eval ω Q = MvPolynomial.eval ω Apoly := by
      funext ω
      apply propext
      exact ⟨fun h => h.2, fun h => ⟨hQA, h⟩⟩
    rw [hev]
    exact agreement_eventProb_le_of_ne Apoly Q hA hQ hQA

end
end PCP
