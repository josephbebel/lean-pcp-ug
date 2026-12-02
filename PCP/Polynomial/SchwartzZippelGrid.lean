import Mathlib.Algebra.MvPolynomial.CommRing
import PCP.Polynomial.SchwartzZippel

/-!
# Schwartz–Zippel over a product grid `S^n`

`PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card` is the Schwartz–Zippel bound for a
point drawn uniformly from all of `K^n`.  Several arguments need the product-grid form, where the
point is drawn uniformly from `S^n` for a fixed `S : Finset K` (in the application `S = 𝔽 ∖ S₀`).

This is the shape used by Claim 12 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

**Paper defect.**  The paper's Schwartz Lemma (Lemma 28) is stated only for a point drawn
uniformly from `𝔽^m`.  The proof of Claim 12 applies it without comment to a point drawn uniformly
from `(𝔽 - S)^r`, and quotes the resulting bound `r k^{1/r} d / (|𝔽| - |S|)` with the grid's
side length `|𝔽| - |S|` in the denominator.  That is the grid form proved here, not the
statement of Lemma 28; the paper never states it (see `PCP/HarshaSudan/ERRATA.md`).  Since
mathlib's `MvPolynomial.schwartz_zippel_totalDegree` already carries a `Finset R` parameter,
the grid form is no harder than the full-space form.

## Main results

* `PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card_grid`: the grid analogue of
  `PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card`.
* `PCP.mvPolynomial_zero_eventProb_le_degree_div_card_grid`: the `≤ d` variant.
* `PCP.mvPolynomial_agree_eventProb_le_degree_div_card_grid`: the agreement corollary that
  Claim 12 uses: two distinct polynomials of total degree at most `d` agree on a
  uniformly random grid point with probability at most `d / |S|`.
-/

namespace PCP
open Probability

open scoped BigOperators

noncomputable section

section Grid

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

omit [Fintype K] in
/-- The grid `S^n`, as a `Finset` of root points, has the same cardinality as the set of
`Fin n → S` tuples on which `p` vanishes. -/
theorem card_grid_rootSet_eq (S : Finset K) (p : MvPolynomial (Fin n) K) :
    (Finset.univ.filter fun x : Fin n → S =>
        MvPolynomial.eval (fun i => (x i : K)) p = 0).card =
      ((Fintype.piFinset fun _ : Fin n => S).filter
        fun f : Fin n → K => MvPolynomial.eval f p = 0).card := by
  classical
  refine Finset.card_bij (fun x _ => fun i => ((x i : K))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => (x i).2, hx⟩
  · intro x _ y _ hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
    refine ⟨fun i => ⟨f i, hf.1 i⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf.2

omit [Fintype K] in
/--
**Schwartz-Zippel on a product grid.**  A nonzero polynomial vanishes at a uniformly random
point of `S^n` with probability at most `totalDegree / |S|`.
-/
theorem mvPolynomial_zero_eventProb_le_totalDegree_div_card_grid
    (S : Finset K) (hS : S.Nonempty) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    eventProb (fun x : Fin n → S => MvPolynomial.eval (fun i => (x i : K)) p = 0)
      ≤ (p.totalDegree : ℝ) / (S.card : ℝ) := by
  classical
  have hScard : 0 < S.card := Finset.card_pos.mpr hS
  set rootSet : Finset (Fin n → S) :=
    Finset.univ.filter fun x : Fin n → S =>
      MvPolynomial.eval (fun i => (x i : K)) p = 0 with hrootSet
  have hevent :
      (fun x : Fin n → S => MvPolynomial.eval (fun i => (x i : K)) p = 0) =
        fun x => x ∈ rootSet := by
    funext x
    simp [hrootSet]
  have hcardfun : Fintype.card (Fin n → S) = S.card ^ n := by
    simp
  have hprob :
      eventProb (fun x : Fin n → S => MvPolynomial.eval (fun i => (x i : K)) p = 0) =
        (rootSet.card : ℝ) / ((S.card : ℝ) ^ n) := by
    rw [hevent, eventProb_mem_finset rootSet, hcardfun]
    push_cast
    rfl
  have hszQ := MvPolynomial.schwartz_zippel_totalDegree (p := p) hp S
  have hszR :
      ((((Fintype.piFinset fun _ : Fin n => S).filter
          fun f : Fin n → K => MvPolynomial.eval f p = 0).card : ℝ) / ((S.card : ℝ) ^ n)
        ≤ (p.totalDegree : ℝ) / (S.card : ℝ)) := by
    have := hszQ
    have hcast :
        ((((((Fintype.piFinset fun _ : Fin n => S).filter
            fun f : Fin n → K => MvPolynomial.eval f p = 0).card : ℚ≥0) /
            ((S.card : ℚ≥0) ^ n) : ℚ≥0) : ℝ)) ≤
          (((p.totalDegree : ℚ≥0) / (S.card : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    exact hcast
  rw [hprob, hrootSet, card_grid_rootSet_eq S p]
  exact hszR

omit [Fintype K] in
/--
Degree-bounded Schwartz–Zippel on a product grid: a nonzero polynomial of total degree at most
`d` vanishes at a uniformly random point of `S^n` with probability at most `d / |S|`.
-/
theorem mvPolynomial_zero_eventProb_le_degree_div_card_grid
    {d : ℕ} (S : Finset K) (hS : S.Nonempty) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0)
    (hdeg : p.totalDegree ≤ d) :
    eventProb (fun x : Fin n → S => MvPolynomial.eval (fun i => (x i : K)) p = 0)
      ≤ (d : ℝ) / (S.card : ℝ) := by
  have hsz := mvPolynomial_zero_eventProb_le_totalDegree_div_card_grid S hS p hp
  have hdegR : (p.totalDegree : ℝ) ≤ d := by exact_mod_cast hdeg
  exact hsz.trans (div_le_div_of_nonneg_right hdegR (Nat.cast_nonneg _))

omit [Fintype K] in
/--
**Agreement on a product grid.**  Two distinct polynomials of total degree at most `d` agree
at a uniformly random point of `S^n` with probability at most `d / |S|`.

This is the form used in Claim 12 (Event 3) of Harsha–Sudan, where the two polynomials
are `P_i|_𝒱` and `h`, and `S` is the grid `𝔽 - S`.
-/
theorem mvPolynomial_agree_eventProb_le_degree_div_card_grid
    {d : ℕ} (S : Finset K) (hS : S.Nonempty) (p q : MvPolynomial (Fin n) K)
    (hpq : p ≠ q) (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    eventProb (fun x : Fin n → S =>
        MvPolynomial.eval (fun i => (x i : K)) p =
          MvPolynomial.eval (fun i => (x i : K)) q)
      ≤ (d : ℝ) / (S.card : ℝ) := by
  classical
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hdeg : (p - q).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)
  have hevent :
      (fun x : Fin n → S =>
          MvPolynomial.eval (fun i => (x i : K)) p =
            MvPolynomial.eval (fun i => (x i : K)) q) =
        fun x : Fin n → S => MvPolynomial.eval (fun i => (x i : K)) (p - q) = 0 := by
    funext x
    simp [sub_eq_zero]
  rw [hevent]
  exact mvPolynomial_zero_eventProb_le_degree_div_card_grid S hS (p - q) hsub hdeg

end Grid

end

end PCP
