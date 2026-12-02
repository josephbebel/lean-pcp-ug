import PCP.Polynomial.SchwartzZippel
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Reed–Muller list-decoding counting bound

This file proves Proposition 3.5 of Moshkovitz–Raz, *Sub-Constant Error Low Degree Test of Almost
Linear Size*, by a Cauchy–Schwarz / second-moment count: let `S` be a finite set of polynomials of
total degree at most `d` over a finite field `K`, each agreeing with a fixed function `f` on at
least a `ρ` fraction of inputs.

* `reedMuller_listDecoding_card_bound`: if `0 ≤ ρ`, then `|S| · (ρ² − d/|K|) ≤ 1`.
* `reedMuller_listDecoding_card_le_two_div`: if `0 < ρ` and `ρ ≥ 2·√(d/|K|)`, then
  `|S| ≤ 2/ρ`, the form stated in the paper.

The hypothesis `0 ≤ ρ` in the first bound is needed: a very negative `ρ` satisfies
`ρ ≤ eventProb …` trivially while making `ρ²` arbitrarily large. The derivation squares the
lower bound `|S| · ρ · N ≤ ∑ₓ c x`, where `c x` counts the polynomials in `S` agreeing with `f`
at `x`.
-/

namespace Codes
open Probability PCP

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The pointwise indicator that `f` agrees with the polynomial `Q` at `x`.
Defined through `classical` so its `Decidable` instance matches the one used by
`eventProb`. -/
private def agreeInd {m : ℕ} (f : (Fin m → K) → K) (Q : MvPolynomial (Fin m) K)
    (x : Fin m → K) : ℝ := by
  classical
  exact if f x = MvPolynomial.eval x Q then (1 : ℝ) else 0

omit [Fintype K] in
private lemma agreeInd_le_one {m : ℕ} (f : (Fin m → K) → K)
    (Q : MvPolynomial (Fin m) K) (x : Fin m → K) : agreeInd f Q x ≤ 1 := by
  unfold agreeInd
  by_cases h : f x = MvPolynomial.eval x Q <;> simp [h]

omit [Fintype K] in
/-- The indicator is idempotent (it is `0/1`-valued). -/
private lemma agreeInd_sq {m : ℕ} (f : (Fin m → K) → K)
    (Q : MvPolynomial (Fin m) K) (x : Fin m → K) :
    agreeInd f Q x * agreeInd f Q x = agreeInd f Q x := by
  unfold agreeInd
  by_cases h : f x = MvPolynomial.eval x Q <;> simp [h]

/-- `eventProb` of agreement equals the agreement-indicator average.
The `Finset.sum_congr` reconciles the `Decidable` instance baked into
`eventProb` (`Classical.propDecidable`) with the one used by `agreeInd`. -/
private lemma eventProb_agree_eq {m : ℕ} (f : (Fin m → K) → K)
    (Q : MvPolynomial (Fin m) K) :
    eventProb (fun x : Fin m → K => f x = MvPolynomial.eval x Q) =
      (∑ x : Fin m → K, agreeInd f Q x) / (Fintype.card (Fin m → K) : ℝ) := by
  unfold eventProb Probability.avg
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  unfold agreeInd
  by_cases hx : f x = MvPolynomial.eval x Q <;> simp [hx]

omit [DecidableEq K] in
/-- The cardinality of the domain `Fin m → K` is positive (as a real). -/
private lemma card_dom_pos {m : ℕ} : 0 < (Fintype.card (Fin m → K) : ℝ) := by
  have : 0 < Fintype.card (Fin m → K) := Fintype.card_pos
  exact_mod_cast this

omit [Field K] [DecidableEq K] in
/-- `d / |K|` is nonnegative. -/
private lemma deg_div_card_nonneg {d : ℕ} :
    0 ≤ (d : ℝ) / (Fintype.card K : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Lower bound on the agreement count for a single polynomial:
`ρ · N ≤ ∑ₓ agreeInd`. -/
private lemma agree_lower {m : ℕ} (f : (Fin m → K) → K)
    (Q : MvPolynomial (Fin m) K) {ρ : ℝ}
    (hagree : ρ ≤ eventProb (fun x : Fin m → K => f x = MvPolynomial.eval x Q)) :
    ρ * (Fintype.card (Fin m → K) : ℝ) ≤ ∑ x : Fin m → K, agreeInd f Q x := by
  have hN : 0 < (Fintype.card (Fin m → K) : ℝ) := card_dom_pos
  rw [eventProb_agree_eq, le_div_iff₀ hN] at hagree
  exact hagree

/-- Upper bound on the agreement count for a single polynomial:
`∑ₓ agreeInd ≤ N`. -/
private lemma agree_upper {m : ℕ} (f : (Fin m → K) → K)
    (Q : MvPolynomial (Fin m) K) :
    (∑ x : Fin m → K, agreeInd f Q x) ≤ (Fintype.card (Fin m → K) : ℝ) := by
  calc (∑ x : Fin m → K, agreeInd f Q x)
      ≤ ∑ _x : Fin m → K, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => agreeInd_le_one f Q x)
    _ = (Fintype.card (Fin m → K) : ℝ) := by
        simp [Finset.card_univ]

/-- Off-diagonal Schwartz–Zippel bound: for distinct degree-`≤ d` polynomials
`Q`, `Q'`, the joint agreement count is at most `(d/|K|) · N`. -/
private lemma agree_offdiag {m d : ℕ} (f : (Fin m → K) → K)
    (Q Q' : MvPolynomial (Fin m) K)
    (hQ : Q.totalDegree ≤ d) (hQ' : Q'.totalDegree ≤ d) (hne : Q ≠ Q') :
    (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
      ((d : ℝ) / (Fintype.card K : ℝ)) * (Fintype.card (Fin m → K) : ℝ) := by
  classical
  set N : ℝ := (Fintype.card (Fin m → K) : ℝ) with hNdef
  have hN : 0 < N := card_dom_pos
  set p : MvPolynomial (Fin m) K := Q - Q' with hp
  have hpne : p ≠ 0 := sub_ne_zero.mpr hne
  have hpdeg : p.totalDegree ≤ d := by
    calc p.totalDegree ≤ max Q.totalDegree Q'.totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ d := max_le hQ hQ'
  -- pointwise: the product indicator is ≤ the indicator of `eval x p = 0`.
  have hRHSnonneg : ∀ x : Fin m → K,
      (0 : ℝ) ≤ (if MvPolynomial.eval x p = 0 then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : MvPolynomial.eval x p = 0 <;> simp [hx]
  have hprod : ∀ x : Fin m → K,
      agreeInd f Q x * agreeInd f Q' x ≤
        (if MvPolynomial.eval x p = 0 then (1 : ℝ) else 0) := by
    intro x
    by_cases hQx : f x = MvPolynomial.eval x Q
    · by_cases hQ'x : f x = MvPolynomial.eval x Q'
      · have hzero : MvPolynomial.eval x p = 0 := by
          rw [hp, map_sub, ← hQx, ← hQ'x, sub_self]
        have hL1 : agreeInd f Q x = 1 := by unfold agreeInd; simp [hQx]
        have hL2 : agreeInd f Q' x = 1 := by unfold agreeInd; simp [hQ'x]
        rw [hL1, hL2, ite_eq_left hzero]; norm_num
      · have hL2 : agreeInd f Q' x = 0 := by unfold agreeInd; simp [hQ'x]
        rw [hL2, mul_zero]
        exact hRHSnonneg x
    · have hL1 : agreeInd f Q x = 0 := by unfold agreeInd; simp [hQx]
      rw [hL1, zero_mul]
      exact hRHSnonneg x
  -- `eventProb` of the zero event equals the bare-indicator average
  have hEev :
      eventProb (fun x : Fin m → K => MvPolynomial.eval x p = 0) =
        (∑ x : Fin m → K, (if MvPolynomial.eval x p = 0 then (1 : ℝ) else 0)) / N := by
    unfold eventProb Probability.avg
    rw [hNdef]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : MvPolynomial.eval x p = 0 <;> simp [hx]
  have hsum_le :
      (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
        ∑ x : Fin m → K, (if MvPolynomial.eval x p = 0 then (1 : ℝ) else 0) :=
    Finset.sum_le_sum (fun x _ => hprod x)
  have hsz := mvPolynomial_zero_eventProb_le_degree_div_card (p := p) hpne hpdeg
  rw [hEev, div_le_iff₀ hN] at hsz
  exact hsum_le.trans hsz

/-- The diagonal-or-off-diagonal pairwise bound on the joint agreement count. -/
private lemma agree_pair_bound {m d : ℕ} (f : (Fin m → K) → K)
    (S : Finset (MvPolynomial (Fin m) K))
    (hdeg : ∀ Q ∈ S, Q.totalDegree ≤ d)
    (Q : MvPolynomial (Fin m) K) (Q' : MvPolynomial (Fin m) K)
    (hQ : Q ∈ S) (hQ' : Q' ∈ S) :
    (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
      ((d : ℝ) / (Fintype.card K : ℝ)) * (Fintype.card (Fin m → K) : ℝ) +
        (if Q = Q' then
          ((Fintype.card (Fin m → K) : ℝ) -
            ((d : ℝ) / (Fintype.card K : ℝ)) * (Fintype.card (Fin m → K) : ℝ))
          else 0) := by
  by_cases hQeq : Q = Q'
  · subst hQeq
    rw [ite_eq_left rfl]
    have hdiag : (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q x) =
        ∑ x : Fin m → K, agreeInd f Q x := by
      apply Finset.sum_congr rfl
      intro x _
      exact agreeInd_sq f Q x
    rw [hdiag]
    have := agree_upper f Q
    linarith
  · simp only [ite_eq_right hQeq, add_zero]
    exact agree_offdiag f Q Q' (hdeg Q hQ) (hdeg Q' hQ') hQeq

/-- First-moment lower bound:
`S.card · ρ · N ≤ ∑ₓ c x` where `c x = ∑_{Q∈S} agreeInd f Q x`. -/
private lemma first_moment_lower {m : ℕ} (f : (Fin m → K) → K)
    (S : Finset (MvPolynomial (Fin m) K)) {ρ : ℝ}
    (hagree : ∀ Q ∈ S, ρ ≤ eventProb (fun x : Fin m → K => f x = MvPolynomial.eval x Q)) :
    (S.card : ℝ) * ρ * (Fintype.card (Fin m → K) : ℝ) ≤
      ∑ x : Fin m → K, ∑ Q ∈ S, agreeInd f Q x := by
  rw [Finset.sum_comm]
  have hbound : ∀ Q ∈ S,
      ρ * (Fintype.card (Fin m → K) : ℝ) ≤ ∑ x : Fin m → K, agreeInd f Q x :=
    fun Q hQ => agree_lower f Q (hagree Q hQ)
  calc (S.card : ℝ) * ρ * (Fintype.card (Fin m → K) : ℝ)
      = ∑ _Q ∈ S, ρ * (Fintype.card (Fin m → K) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ Q ∈ S, ∑ x : Fin m → K, agreeInd f Q x :=
        Finset.sum_le_sum hbound

/-- Second-moment upper bound, with `qd = d/|K|`:
`∑ₓ (c x)² ≤ S.card² · qd · N + S.card · (N − qd · N)`. -/
private lemma second_moment_upper {m d : ℕ} (f : (Fin m → K) → K)
    (S : Finset (MvPolynomial (Fin m) K))
    (hdeg : ∀ Q ∈ S, Q.totalDegree ≤ d) :
    (∑ x : Fin m → K, (∑ Q ∈ S, agreeInd f Q x) ^ 2) ≤
      (S.card : ℝ) ^ 2 * ((d : ℝ) / (Fintype.card K : ℝ)) *
          (Fintype.card (Fin m → K) : ℝ) +
        (S.card : ℝ) *
          ((Fintype.card (Fin m → K) : ℝ) -
            ((d : ℝ) / (Fintype.card K : ℝ)) * (Fintype.card (Fin m → K) : ℝ)) := by
  classical
  set N : ℝ := (Fintype.card (Fin m → K) : ℝ) with hNdef
  set qd : ℝ := (d : ℝ) / (Fintype.card K : ℝ) with hqdef
  -- Expand the square as a double sum and swap the order of summation.
  have hexpand :
      (∑ x : Fin m → K, (∑ Q ∈ S, agreeInd f Q x) ^ 2) =
        ∑ Q ∈ S, ∑ Q' ∈ S,
          ∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x := by
    have hpt : ∀ x : Fin m → K,
        (∑ Q ∈ S, agreeInd f Q x) ^ 2 =
          ∑ Q ∈ S, ∑ Q' ∈ S, agreeInd f Q x * agreeInd f Q' x := by
      intro x
      rw [pow_two, Finset.sum_mul_sum]
    calc (∑ x : Fin m → K, (∑ Q ∈ S, agreeInd f Q x) ^ 2)
        = ∑ x : Fin m → K, ∑ Q ∈ S, ∑ Q' ∈ S,
            agreeInd f Q x * agreeInd f Q' x := by
          exact Finset.sum_congr rfl (fun x _ => hpt x)
      _ = ∑ Q ∈ S, ∑ x : Fin m → K, ∑ Q' ∈ S,
            agreeInd f Q x * agreeInd f Q' x := by
          rw [Finset.sum_comm]
      _ = ∑ Q ∈ S, ∑ Q' ∈ S, ∑ x : Fin m → K,
            agreeInd f Q x * agreeInd f Q' x := by
          apply Finset.sum_congr rfl
          intro Q _
          rw [Finset.sum_comm]
  rw [hexpand]
  -- Bound each pairwise inner sum.
  have hpair : ∀ Q ∈ S, ∀ Q' ∈ S,
      (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
        qd * N + (if Q = Q' then (N - qd * N) else 0) := by
    intro Q hQ Q' hQ'
    have := agree_pair_bound f S hdeg Q Q' hQ hQ'
    rw [hNdef, hqdef]
    exact this
  have hstep1 :
      (∑ Q ∈ S, ∑ Q' ∈ S, ∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
        ∑ Q ∈ S, ∑ Q' ∈ S, (qd * N + (if Q = Q' then (N - qd * N) else 0)) := by
    apply Finset.sum_le_sum
    intro Q hQ
    apply Finset.sum_le_sum
    intro Q' hQ'
    exact hpair Q hQ Q' hQ'
  -- Evaluate the bounding double sum.
  have heval :
      (∑ Q ∈ S, ∑ Q' ∈ S, (qd * N + (if Q = Q' then (N - qd * N) else 0))) =
        (S.card : ℝ) ^ 2 * qd * N + (S.card : ℝ) * (N - qd * N) := by
    have hinner : ∀ Q ∈ S,
        (∑ Q' ∈ S, (qd * N + (if Q = Q' then (N - qd * N) else 0))) =
          (S.card : ℝ) * (qd * N) + (N - qd * N) := by
      intro Q hQ
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_const, nsmul_eq_mul]
      · simp [Finset.sum_ite_eq, hQ]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  calc (∑ Q ∈ S, ∑ Q' ∈ S, ∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x)
      ≤ ∑ Q ∈ S, ∑ Q' ∈ S, (qd * N + (if Q = Q' then (N - qd * N) else 0)) := hstep1
    _ = (S.card : ℝ) ^ 2 * qd * N + (S.card : ℝ) * (N - qd * N) := heval

/-- Diagonal-keeping second-moment upper bound.  Unlike `second_moment_upper`,
the diagonal contribution is kept as the exact agreement count `D = ∑ₓ c x`
(rather than bounding it by `S.card · N`):
`∑ₓ (c x)² ≤ D + S.card·(S.card−1)·(d/|K|)·N`. -/
private lemma second_moment_upper_diag {m d : ℕ} (f : (Fin m → K) → K)
    (S : Finset (MvPolynomial (Fin m) K))
    (hdeg : ∀ Q ∈ S, Q.totalDegree ≤ d) :
    (∑ x : Fin m → K, (∑ Q ∈ S, agreeInd f Q x) ^ 2) ≤
      (∑ x : Fin m → K, ∑ Q ∈ S, agreeInd f Q x) +
        (S.card : ℝ) * ((S.card : ℝ) - 1) *
          ((d : ℝ) / (Fintype.card K : ℝ)) * (Fintype.card (Fin m → K) : ℝ) := by
  classical
  set N : ℝ := (Fintype.card (Fin m → K) : ℝ) with hNdef
  set qd : ℝ := (d : ℝ) / (Fintype.card K : ℝ) with hqdef
  -- Expand the square as a double sum and swap the order of summation.
  have hexpand :
      (∑ x : Fin m → K, (∑ Q ∈ S, agreeInd f Q x) ^ 2) =
        ∑ Q ∈ S, ∑ Q' ∈ S,
          ∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x := by
    have hpt : ∀ x : Fin m → K,
        (∑ Q ∈ S, agreeInd f Q x) ^ 2 =
          ∑ Q ∈ S, ∑ Q' ∈ S, agreeInd f Q x * agreeInd f Q' x := by
      intro x
      rw [pow_two, Finset.sum_mul_sum]
    calc (∑ x : Fin m → K, (∑ Q ∈ S, agreeInd f Q x) ^ 2)
        = ∑ x : Fin m → K, ∑ Q ∈ S, ∑ Q' ∈ S,
            agreeInd f Q x * agreeInd f Q' x := by
          exact Finset.sum_congr rfl (fun x _ => hpt x)
      _ = ∑ Q ∈ S, ∑ x : Fin m → K, ∑ Q' ∈ S,
            agreeInd f Q x * agreeInd f Q' x := by
          rw [Finset.sum_comm]
      _ = ∑ Q ∈ S, ∑ Q' ∈ S, ∑ x : Fin m → K,
            agreeInd f Q x * agreeInd f Q' x := by
          apply Finset.sum_congr rfl
          intro Q _
          rw [Finset.sum_comm]
  rw [hexpand]
  -- Pairwise bound keeping the diagonal exact.
  have hpair : ∀ Q ∈ S, ∀ Q' ∈ S,
      (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
        (if Q = Q' then (∑ x : Fin m → K, agreeInd f Q x) else qd * N) := by
    intro Q hQ Q' hQ'
    by_cases hQeq : Q = Q'
    · subst hQeq
      rw [ite_eq_left rfl]
      have hdiag : (∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q x) =
          ∑ x : Fin m → K, agreeInd f Q x :=
        Finset.sum_congr rfl (fun x _ => agreeInd_sq f Q x)
      rw [hdiag]
    · rw [ite_eq_right hQeq, hNdef, hqdef]
      exact agree_offdiag f Q Q' (hdeg Q hQ) (hdeg Q' hQ') hQeq
  have hstep1 :
      (∑ Q ∈ S, ∑ Q' ∈ S, ∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x) ≤
        ∑ Q ∈ S, ∑ Q' ∈ S,
          (if Q = Q' then (∑ x : Fin m → K, agreeInd f Q x) else qd * N) := by
    apply Finset.sum_le_sum
    intro Q hQ
    apply Finset.sum_le_sum
    intro Q' hQ'
    exact hpair Q hQ Q' hQ'
  -- Evaluate the bounding double sum.
  have heval :
      (∑ Q ∈ S, ∑ Q' ∈ S,
          (if Q = Q' then (∑ x : Fin m → K, agreeInd f Q x) else qd * N)) =
        (∑ Q ∈ S, ∑ x : Fin m → K, agreeInd f Q x) +
          (S.card : ℝ) * ((S.card : ℝ) - 1) * (qd * N) := by
    have hinner : ∀ Q ∈ S,
        (∑ Q' ∈ S, (if Q = Q' then (∑ x : Fin m → K, agreeInd f Q x) else qd * N)) =
          (∑ x : Fin m → K, agreeInd f Q x) + ((S.card : ℝ) - 1) * (qd * N) := by
      intro Q hQ
      -- split each term: (if Q=Q' then A else B) = B + (if Q=Q' then A−B else 0)
      have hrw : ∀ Q' : MvPolynomial (Fin m) K,
          (if Q = Q' then (∑ x : Fin m → K, agreeInd f Q x) else qd * N) =
            qd * N + (if Q = Q' then ((∑ x : Fin m → K, agreeInd f Q x) - qd * N)
              else 0) := by
        intro Q'
        by_cases h : Q = Q'
        · simp only [ite_eq_left h]; ring
        · simp only [ite_eq_right h]; ring
      rw [Finset.sum_congr rfl (fun Q' _ => hrw Q'), Finset.sum_add_distrib]
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_ite_eq S Q (fun _ => (∑ x : Fin m → K, agreeInd f Q x) - qd * N)]
      rw [ite_eq_left hQ]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  calc (∑ Q ∈ S, ∑ Q' ∈ S, ∑ x : Fin m → K, agreeInd f Q x * agreeInd f Q' x)
      ≤ ∑ Q ∈ S, ∑ Q' ∈ S,
          (if Q = Q' then (∑ x : Fin m → K, agreeInd f Q x) else qd * N) := hstep1
    _ = (∑ Q ∈ S, ∑ x : Fin m → K, agreeInd f Q x) +
          (S.card : ℝ) * ((S.card : ℝ) - 1) * (qd * N) := heval
    _ = (∑ x : Fin m → K, ∑ Q ∈ S, agreeInd f Q x) +
          (S.card : ℝ) * ((S.card : ℝ) - 1) * qd * N := by
        rw [Finset.sum_comm]; ring

/-- Final arithmetic: from the squared first moment bounded by `N` times the
second moment, divide out `N²` and `S.card` to obtain the list-decoding bound.

All quantities here are the abstract reals: `n = S.card`, `N` the domain size,
`qd = d/|K|`, with `0 ≤ ρ`, `0 < N`, `0 ≤ qd`. -/
private lemma final_arith {n ρ N qd : ℝ}
    (hn : 0 ≤ n) (hN : 0 < N) (hqd : 0 ≤ qd)
    (hCS : (n * ρ * N) ^ 2 ≤ N * (n ^ 2 * qd * N + n * (N - qd * N))) :
    n * (ρ ^ 2 - qd) ≤ 1 := by
  rcases eq_or_lt_of_le hn with hn0 | hnpos
  · -- n = 0
    rw [← hn0]; simp
  · -- n > 0
    have hN2 : 0 < N ^ 2 := pow_pos hN 2
    -- Cancel N² from hCS: n²ρ² ≤ n + (n²-n)qd
    have hCS2 : n ^ 2 * ρ ^ 2 ≤ n + (n ^ 2 - n) * qd := by
      have hrw : (n * ρ * N) ^ 2 = (n ^ 2 * ρ ^ 2) * N ^ 2 := by ring
      have hrw2 : N * (n ^ 2 * qd * N + n * (N - qd * N)) =
          (n + (n ^ 2 - n) * qd) * N ^ 2 := by ring
      rw [hrw, hrw2] at hCS
      exact le_of_mul_le_mul_right hCS hN2
    -- Cancel n: n·ρ² ≤ 1 + (n-1)·qd
    have hfact : n * (n * ρ ^ 2) ≤ n * (1 + (n - 1) * qd) := by
      have : n ^ 2 * ρ ^ 2 = n * (n * ρ ^ 2) := by ring
      have h2 : n + (n ^ 2 - n) * qd = n * (1 + (n - 1) * qd) := by ring
      rw [this, h2] at hCS2
      exact hCS2
    have hdiv : n * ρ ^ 2 ≤ 1 + (n - 1) * qd :=
      le_of_mul_le_mul_left hfact hnpos
    nlinarith [hdiv, hqd]

/-- Sharper linear final arithmetic for the `S.card ≤ 2/ρ` bound.

`n = S.card`, `N` the domain size, `β = d/|K|`, `D = ∑ₓ c x`.  The two structural
inputs are the first-moment lower bound `n·ρ·N ≤ D` and the Cauchy–Schwarz /
second-moment inequality in the form `D² − N·D ≤ n·(n−1)·β·N²` (keeping the
diagonal term as `D`).  Under `0 < ρ ≤ 1` and `4β ≤ ρ²`, this yields `n ≤ 2/ρ`. -/
private lemma final_arith_linear {n ρ N β D : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ)
    (hβ4 : 4 * β ≤ ρ ^ 2) (hβ0 : 0 ≤ β)
    (hD : n * ρ * N ≤ D)
    (hstar : D ^ 2 - N * D ≤ n * (n - 1) * β * N ^ 2) :
    n ≤ 2 / ρ := by
  have hN2 : 0 < N ^ 2 := pow_pos hN 2
  -- ρ² − β ≥ (3/4)ρ² > 0
  have hρ2pos : 0 < ρ ^ 2 := pow_pos hρ 2
  have hgap : 0 < ρ ^ 2 - β := by nlinarith [hβ4, hρ2pos]
  by_cases hcase : 1 ≤ n * ρ
  · -- Case `n·ρ ≥ 1`
    -- D ≥ nρN ≥ N, so D − N ≥ 0 and D ≥ 0.
    have hNle : N ≤ n * ρ * N := by nlinarith [hcase, hN]
    have hDN : N ≤ D := le_trans hNle hD
    have hDnn : 0 ≤ D := le_trans (le_of_lt hN) hDN
    -- D(D−N) ≥ (nρN)(nρN − N), since D ↦ D(D−N) is increasing for D ≥ N.
    have hfac1 : 0 ≤ D - n * ρ * N := sub_nonneg.mpr hD
    have hfac2 : 0 ≤ D + n * ρ * N - N := by linarith [hDN, hNle]
    have hprod : 0 ≤ (D - n * ρ * N) * (D + n * ρ * N - N) := mul_nonneg hfac1 hfac2
    have hmono : (n * ρ * N) * (n * ρ * N - N) ≤ D * (D - N) := by nlinarith [hprod]
    -- Combine with (★): nρ(nρ−1)N² ≤ n(n−1)βN².
    have hcombine : (n * ρ) * (n * ρ - 1) * N ^ 2 ≤ n * (n - 1) * β * N ^ 2 := by
      have hlhs : (n * ρ * N) * (n * ρ * N - N) = (n * ρ) * (n * ρ - 1) * N ^ 2 := by
        ring
      have hrhs : D * (D - N) = D ^ 2 - N * D := by ring
      rw [hlhs] at hmono
      rw [hrhs] at hmono
      linarith [hmono, hstar]
    -- Divide by N²: nρ(nρ−1) ≤ n(n−1)β
    have hdivN2 : (n * ρ) * (n * ρ - 1) ≤ n * (n - 1) * β :=
      le_of_mul_le_mul_right hcombine hN2
    -- n > 0 here (since nρ ≥ 1, ρ > 0)
    have hnpos : 0 < n := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hcon (le_of_lt hρ), hcase]
    -- Divide by n: ρ(nρ−1) ≤ (n−1)β
    have hdivn : n * (ρ * (n * ρ - 1)) ≤ n * ((n - 1) * β) := by nlinarith [hdivN2]
    have hcore : ρ * (n * ρ - 1) ≤ (n - 1) * β := le_of_mul_le_mul_left hdivn hnpos
    -- i.e. n(ρ²−β) ≤ ρ − β
    have hfinal : n * (ρ ^ 2 - β) ≤ ρ - β := by nlinarith [hcore]
    -- so n ≤ (ρ−β)/(ρ²−β)
    have hle1 : n ≤ (ρ - β) / (ρ ^ 2 - β) := by
      rw [le_div_iff₀ hgap]; nlinarith [hfinal]
    -- (ρ−β)/(ρ²−β) ≤ 2/ρ
    have hle2 : (ρ - β) / (ρ ^ 2 - β) ≤ 2 / ρ := by
      rw [div_le_div_iff₀ hgap hρ]
      -- (ρ−β)·ρ ≤ 2·(ρ²−β) ⟺ β(2−ρ) ≤ ρ²
      nlinarith [hβ4, hβ0, hρ2pos, mul_nonneg hβ0 (le_of_lt hρ)]
    exact le_trans hle1 hle2
  · -- Case `n·ρ < 1`: n < 1/ρ ≤ 2/ρ.
    rw [not_le] at hcase
    have h1 : n < 1 / ρ := by rw [lt_div_iff₀ hρ]; linarith [hcase]
    have h2 : (1 : ℝ) / ρ ≤ 2 / ρ := by
      apply div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (le_of_lt hρ)
    linarith [h1, h2]

/-- Quadratic Reed–Muller list-decoding bound: if `S` is a finite set of polynomials of total
degree at most `d`, each agreeing with `f` on at least a `ρ` fraction of inputs, and `0 ≤ ρ`, then
`|S| · (ρ² − d/|K|) ≤ 1`. -/
theorem reedMuller_listDecoding_card_bound
    {m d : ℕ}
    (f : (Fin m → K) → K) (S : Finset (MvPolynomial (Fin m) K))
    (hdeg : ∀ Q ∈ S, Q.totalDegree ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hagree : ∀ Q ∈ S, ρ ≤ eventProb (fun x : Fin m → K => f x = MvPolynomial.eval x Q)) :
    (S.card : ℝ) * (ρ ^ 2 - (d : ℝ) / (Fintype.card K : ℝ)) ≤ 1 := by
  classical
  set N : ℝ := (Fintype.card (Fin m → K) : ℝ) with hNdef
  set qd : ℝ := (d : ℝ) / (Fintype.card K : ℝ) with hqdef
  set n : ℝ := (S.card : ℝ) with hndef
  have hN : 0 < N := card_dom_pos
  have hqd : 0 ≤ qd := deg_div_card_nonneg
  have hn : 0 ≤ n := by rw [hndef]; exact Nat.cast_nonneg _
  set c : (Fin m → K) → ℝ := fun x => ∑ Q ∈ S, agreeInd f Q x
  -- First moment lower bound
  have hL : n * ρ * N ≤ ∑ x : Fin m → K, c x := by
    have := first_moment_lower f S hagree
    rw [hNdef, hndef]
    exact this
  have hLnn : 0 ≤ n * ρ * N := mul_nonneg (mul_nonneg hn hρ) (le_of_lt hN)
  -- Second moment upper bound
  have hM : (∑ x : Fin m → K, (c x) ^ 2) ≤ n ^ 2 * qd * N + n * (N - qd * N) := by
    have := second_moment_upper f S hdeg
    rw [hNdef, hqdef, hndef]
    exact this
  -- Cauchy–Schwarz: (∑ c)² ≤ N · ∑ c²
  have hCSraw : (∑ x : Fin m → K, c x) ^ 2 ≤
      (Finset.univ : Finset (Fin m → K)).card * ∑ x : Fin m → K, (c x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (Fin m → K)).card : ℝ) = N := by
    rw [hNdef, Finset.card_univ]
  have hCS' : (∑ x : Fin m → K, c x) ^ 2 ≤ N * ∑ x : Fin m → K, (c x) ^ 2 := by
    rw [← hcard]; exact_mod_cast hCSraw
  -- Chain: (nρN)² ≤ (∑c)² ≤ N·∑c² ≤ N·(second moment bound)
  have hchain1 : (n * ρ * N) ^ 2 ≤ (∑ x : Fin m → K, c x) ^ 2 := by
    apply sq_le_sq' <;> nlinarith [hL, hLnn]
  have hchain2 : N * ∑ x : Fin m → K, (c x) ^ 2 ≤
      N * (n ^ 2 * qd * N + n * (N - qd * N)) := by
    apply mul_le_mul_of_nonneg_left hM (le_of_lt hN)
  have hCS : (n * ρ * N) ^ 2 ≤ N * (n ^ 2 * qd * N + n * (N - qd * N)) :=
    le_trans hchain1 (le_trans hCS' hchain2)
  exact final_arith hn hN hqd hCS

/-- Proposition 3.5 of Moshkovitz–Raz, *Sub-Constant Error Low Degree Test of Almost Linear
Size*: if `S` is a finite set of polynomials of total degree at most `d`, each agreeing with `f`
on at least a `ρ` fraction of inputs, `0 < ρ`, and `ρ ≥ 2·√(d/|K|)` (encoded as
`4·(d/|K|) ≤ ρ²`), then `|S| ≤ 2/ρ`.

The derivation keeps the diagonal of the second moment exact (`D = ∑ₓ c x`)
instead of bounding it by `S.card · N`, which sharpens the quadratic
bound `|S|·(ρ² − d/|K|) ≤ 1` into the linear `|S| ≤ 2/ρ`. -/
theorem reedMuller_listDecoding_card_le_two_div
    {m d : ℕ}
    (f : (Fin m → K) → K) (S : Finset (MvPolynomial (Fin m) K))
    (hdeg : ∀ Q ∈ S, Q.totalDegree ≤ d)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hβ : 4 * ((d : ℝ) / (Fintype.card K : ℝ)) ≤ ρ ^ 2)
    (hagree : ∀ Q ∈ S, ρ ≤ eventProb (fun x : Fin m → K => f x = MvPolynomial.eval x Q)) :
    (S.card : ℝ) ≤ 2 / ρ := by
  classical
  -- Handle the empty case first.
  rcases Finset.eq_empty_or_nonempty S with hSempty | hSne
  · subst hSempty
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by norm_num) (le_of_lt hρ)
  set N : ℝ := (Fintype.card (Fin m → K) : ℝ) with hNdef
  set β : ℝ := (d : ℝ) / (Fintype.card K : ℝ) with hβdef
  set n : ℝ := (S.card : ℝ) with hndef
  have hN : 0 < N := card_dom_pos
  have hβ0 : 0 ≤ β := deg_div_card_nonneg
  have hn : 0 ≤ n := by rw [hndef]; exact Nat.cast_nonneg _
  -- `ρ ≤ 1` from any `Q ∈ S`: eventProb ≤ 1.
  have hρ1 : ρ ≤ 1 := by
    obtain ⟨Q, hQ⟩ := hSne
    refine le_trans (hagree Q hQ) ?_
    have hub := agree_upper f Q
    rw [eventProb_agree_eq]
    rw [div_le_one card_dom_pos]
    exact hub
  set c : (Fin m → K) → ℝ := fun x => ∑ Q ∈ S, agreeInd f Q x with hcdef
  set D : ℝ := ∑ x : Fin m → K, c x with hDdef
  -- First moment lower bound: n·ρ·N ≤ D.
  have hL : n * ρ * N ≤ D := by
    have := first_moment_lower f S hagree
    rw [hNdef, hndef]
    exact this
  -- Diagonal-keeping second moment: ∑ c² ≤ D + n(n−1)·β·N.
  have hM : (∑ x : Fin m → K, (c x) ^ 2) ≤ D + n * (n - 1) * β * N := by
    have := second_moment_upper_diag f S hdeg
    rw [hNdef, hβdef, hndef]
    exact this
  -- Cauchy–Schwarz: D² ≤ N · ∑ c².
  have hCSraw : (∑ x : Fin m → K, c x) ^ 2 ≤
      (Finset.univ : Finset (Fin m → K)).card * ∑ x : Fin m → K, (c x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (Fin m → K)).card : ℝ) = N := by
    rw [hNdef, Finset.card_univ]
  have hCS' : D ^ 2 ≤ N * ∑ x : Fin m → K, (c x) ^ 2 := by
    rw [hDdef, ← hcard]; exact_mod_cast hCSraw
  -- (★): D² − N·D ≤ n(n−1)·β·N².
  have hstar : D ^ 2 - N * D ≤ n * (n - 1) * β * N ^ 2 := by
    have hchain : N * ∑ x : Fin m → K, (c x) ^ 2 ≤
        N * (D + n * (n - 1) * β * N) :=
      mul_le_mul_of_nonneg_left hM (le_of_lt hN)
    have hD2 : D ^ 2 ≤ N * (D + n * (n - 1) * β * N) := le_trans hCS' hchain
    nlinarith [hD2]
  exact final_arith_linear hN hρ hβ hβ0 hL hstar

end

end Codes
