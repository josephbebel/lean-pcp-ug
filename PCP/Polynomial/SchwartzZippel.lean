import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Probability.Events.Card

/-!
# Schwartz–Zippel over a finite field

This file proves the univariate root-counting bound over a finite field and the univariate and
multivariate Schwartz–Zippel bounds, in the finite-average probability notation `eventProb`.
They are the base case for the low-degree distance and Schwartz–Zippel arguments of Section 5 of
Dinur–Harsha–Kindler (DHK), *Polynomially Low Error PCPs with polyloglog n Queries via Modular
Composition*.  Event-cardinality formulas come from `Probability.Events.Card`.
-/

namespace PCP
open Probability

noncomputable section

/--
A nonzero univariate polynomial over a field has at most `natDegree` distinct
roots in a finite field.
-/
theorem polynomial_rootSet_card_le_natDegree {K : Type*}
    [Field K] [Fintype K] [DecidableEq K]
    (p : Polynomial K) (hp : p ≠ 0) :
    (Finset.univ.filter fun x : K => Polynomial.eval x p = 0).card ≤ p.natDegree := by
  have hsubset : (Finset.univ.filter fun x : K => Polynomial.eval x p = 0) ⊆
      p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hp]
    exact hx
  calc
    (Finset.univ.filter fun x : K => Polynomial.eval x p = 0).card ≤
        p.roots.toFinset.card :=
      Finset.card_le_card hsubset
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p

/--
Univariate Schwartz-Zippel over a finite field: a nonzero polynomial vanishes
with probability at most `degree / |K|`.
-/
theorem polynomial_zero_eventProb_le_natDegree_div_card {K : Type*}
    [Field K] [Fintype K] [DecidableEq K]
    (p : Polynomial K) (hp : p ≠ 0) :
    eventProb (fun x : K => Polynomial.eval x p = 0) ≤
      (p.natDegree : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let rootSet : Finset K := Finset.univ.filter fun x : K => Polynomial.eval x p = 0
  have hsubset :
      ∀ x : K, Polynomial.eval x p = 0 → x ∈ rootSet := by
    intro x hx
    simp [rootSet, hx]
  have hprob :
      eventProb (fun x : K => Polynomial.eval x p = 0) ≤
        eventProb (fun x : K => x ∈ rootSet) :=
    eventProb_mono hsubset
  have hrootProb :
      eventProb (fun x : K => x ∈ rootSet) =
        (rootSet.card : ℝ) / (Fintype.card K : ℝ) :=
    eventProb_mem_finset rootSet
  have hcard : (rootSet.card : ℝ) ≤ p.natDegree := by
    exact_mod_cast polynomial_rootSet_card_le_natDegree p hp
  calc
    eventProb (fun x : K => Polynomial.eval x p = 0)
        ≤ eventProb (fun x : K => x ∈ rootSet) := hprob
    _ = (rootSet.card : ℝ) / (Fintype.card K : ℝ) := hrootProb
    _ ≤ (p.natDegree : ℝ) / (Fintype.card K : ℝ) := by
          exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

/--
Multivariate Schwartz–Zippel over a finite field: a nonzero polynomial vanishes at a uniformly
random point of `K^n` with probability at most `totalDegree / |K|`.  It is derived from
mathlib's finite-set `ℚ≥0` Schwartz–Zippel theorem.
-/
theorem mvPolynomial_zero_eventProb_le_totalDegree_div_card {K : Type*}
    [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    eventProb (fun x : Fin n → K => MvPolynomial.eval x p = 0) ≤
      (p.totalDegree : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let rootSet : Finset (Fin n → K) :=
    Finset.univ.filter fun x : Fin n → K => MvPolynomial.eval x p = 0
  have hevent :
      (fun x : Fin n → K => MvPolynomial.eval x p = 0) = fun x => x ∈ rootSet := by
    funext x
    simp [rootSet]
  have hprob :
      eventProb (fun x : Fin n → K => MvPolynomial.eval x p = 0) =
        (rootSet.card : ℝ) / (Fintype.card (Fin n → K) : ℝ) := by
    rw [hevent]
    exact eventProb_mem_finset rootSet
  have hpi :
      (Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset K)) =
        (Finset.univ : Finset (Fin n → K)) := by
    exact Fintype.piFinset_univ
  have hrootSet :
      rootSet =
        (Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset K)).filter
          (fun x : Fin n → K => MvPolynomial.eval x p = 0) := by
    rw [hpi]
  have hszQ := MvPolynomial.schwartz_zippel_totalDegree (p := p) hp
    (Finset.univ : Finset K)
  have hszR :
      (((((Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset K)).filter
        (fun f => MvPolynomial.eval f p = 0)).card : ℚ≥0) /
        ((Finset.univ : Finset K).card : ℚ≥0) ^ n : ℚ≥0) : ℝ) ≤
      (((p.totalDegree : ℚ≥0) /
        ((Finset.univ : Finset K).card : ℚ≥0) : ℚ≥0) : ℝ) := by
    exact_mod_cast hszQ
  have hcardfun : Fintype.card (Fin n → K) = Fintype.card K ^ n := by
    simp
  rw [hprob, hrootSet, hcardfun]
  norm_num at hszR ⊢
  simpa using hszR

/--
Degree-bounded multivariate Schwartz–Zippel over a finite field: a nonzero polynomial of total
degree at most `d` vanishes at a uniformly random point with probability at most `d / |K|`.
-/
theorem mvPolynomial_zero_eventProb_le_degree_div_card {K : Type*}
    [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (p : MvPolynomial (Fin n) K) (hp : p ≠ 0)
    (hdeg : p.totalDegree ≤ d) :
    eventProb (fun x : Fin n → K => MvPolynomial.eval x p = 0) ≤
      (d : ℝ) / (Fintype.card K : ℝ) := by
  have hsz := mvPolynomial_zero_eventProb_le_totalDegree_div_card (p := p) hp
  have hdegR : (p.totalDegree : ℝ) ≤ d := by
    exact_mod_cast hdeg
  exact hsz.trans (div_le_div_of_nonneg_right hdegR (Nat.cast_nonneg _))

end

end PCP
