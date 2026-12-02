import Mathlib.Algebra.MvPolynomial.CommRing
import Codes.ReedMuller.ListDecodingBound

/-!
# Reed–Muller distance and heavy-list bounds

This file derives from the multivariate Schwartz–Zippel lemma the Reed–Muller distance bound
(distinct polynomials of total degree at most `d` agree on at most a `d / |K|` fraction of points)
and the resulting bound `2 / τ²` on the number of such polynomials agreeing with a received word
on a `τ` fraction of points. Both are used in the Reed–Muller argument of
Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via
modular composition*.
-/

namespace Codes
namespace ReedMuller
open Probability PCP

open scoped BigOperators

noncomputable section

/--
Reed-Muller distance from Schwartz-Zippel: two distinct degree-`≤ d`
multivariate polynomials agree on at most a `d / |K|` fraction of points.
-/
theorem distance_eventProb_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {P Q : MvPolynomial (Fin n) K}
    (hne : P ≠ Q) (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d) :
    eventProb (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q) ≤
      (d : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let R : MvPolynomial (Fin n) K := P - Q
  have hRne : R ≠ 0 := by
    intro hzero
    apply hne
    exact sub_eq_zero.mp hzero
  have hRdeg : R.totalDegree ≤ d := by
    exact (MvPolynomial.totalDegree_sub P Q).trans (max_le hPdeg hQdeg)
  have hsz := mvPolynomial_zero_eventProb_le_degree_div_card (p := R) hRne hRdeg
  have hsubset :
      ∀ x : Fin n → K, MvPolynomial.eval x P = MvPolynomial.eval x Q →
        MvPolynomial.eval x R = 0 := by
    intro x hx
    simp [R, MvPolynomial.eval_sub, hx]
  exact (eventProb_mono hsubset).trans hsz

/--
Heavy Reed–Muller candidate list bound.

For any finite set of polynomials of total degree at most `d` which each agree with the
received word `B` with probability at least `τ > 0`, the set has size at most
`2 / τ²`, provided the Schwartz–Zippel collision rate `d / |K|` is at most
`τ² / 2`.
-/
theorem heavy_lowDegree_candidate_finset_card_le_two_div_tau_sq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (B : (Fin n → K) → K) (s : Finset (MvPolynomial (Fin n) K))
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 2)
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ s → P.totalDegree ≤ d)
    (hheavy : ∀ P : MvPolynomial (Fin n) K, P ∈ s →
      τ ≤ eventProb (fun x : Fin n → K => B x = MvPolynomial.eval x P)) :
    (s.card : ℝ) ≤ 2 / τ ^ (2 : ℕ) := by
  classical
  have hcard_bound :
      (s.card : ℝ) *
          (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) ≤ 1 :=
    Codes.reedMuller_listDecoding_card_bound
      (K := K) (m := n) (d := d) B s hdeg (le_of_lt hτ_pos) hheavy
  have hτ_sq_pos : 0 < τ ^ (2 : ℕ) := sq_pos_of_pos hτ_pos
  have hgap_lower :
      τ ^ (2 : ℕ) / 2 ≤
        τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ) := by
    nlinarith [hfield]
  have hgap_pos :
      0 < τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ) := by
    nlinarith [hτ_sq_pos, hgap_lower]
  have hcard_le_inv :
      (s.card : ℝ) ≤
        1 / (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) := by
    rw [le_div_iff₀ hgap_pos]
    exact hcard_bound
  have hinv_le :
      1 / (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) ≤
        2 / τ ^ (2 : ℕ) := by
    rw [div_le_div_iff₀ hgap_pos hτ_sq_pos]
    nlinarith [hgap_lower]
  exact hcard_le_inv.trans hinv_le

end

end ReedMuller
end Codes
