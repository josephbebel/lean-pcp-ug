import Games.FeigeKilian.McKayWormald.P1.QSComparison
import Games.FeigeKilian.McKayWormald.Forward.EndpointPositivity
import Games.FeigeKilian.McKayWormald.P1.Profile
import Games.FeigeKilian.McKayWormald.P1.ActualSource
import Games.FeigeKilian.McKayWormald.P1.FixedD

/-!
# McKay--Wormald: selector-error scale in the `P₁` weighted sum

The `P₁` term of the d-switching count in McKay--Wormald is a class average of the signed profile
`∑ᵥ r_v (d - 2 r_v)`, where `r_v` is the double-link degree of cell `v`. For each vertex `v`, the
ratios `n_r / n_0` of the fibres of Lemma 3.5 (pairings in which `v` has double-link degree `r`)
equal `Q_v(r) (1 + η(r))` with the selector error `η` controlled by Lemma 3.5. This file

* bounds the error contribution of `η` at the signed weight `r (d - 2r)`: the term `r = 1` is
  handled explicitly and the terms `r ≥ 2` by a geometric bound;
* rewrites the normalized class profile through the vertex fibres and bounds it above and below,
  eventually in `n`, uniformly over classes with `δ ≤ N₂` double links, no loops and no triple
  links;
* converts these bounds into bounds on the averaged number of forward d-switchings
  (`mckayWormaldDSwitching_cleanAveragedForwardEndpoint`), including the explicit lower bound
  `mckayWormaldRegularForwardPaperScaleEndpoint`, and into a bound on the class ratio.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The selector error at the signed `P₁` weight: `Q(r) ε(r) r (d - 2r)` is at most `0` for
`r = 0`, at most `8 δ d ε / n` for `r = 1` (`ε` the base selector error), and at most `d (8 δ / n)^r` for
`r ≥ 2`. -/
lemma mckayWormaldLemma35Q_selectorError_weight_le_geometric
    {n d δ r : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hδ : δ ≤ mckayWormaldN2 n d)
    (hscale : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hsmall : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ)) :
    mckayWormaldLemma35Q n d δ r *
        mckayWormaldLemma35SelectorError n d r *
          ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ))) ≤
      if r = 0 then 0
      else if r = 1 then
        8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ)
      else
        (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 ≤ mckayWormaldLemma35SelectorBaseError n d := by
    dsimp [mckayWormaldLemma35SelectorBaseError]
    positivity
  have hE0 : ∀ s : ℕ,
      0 ≤ mckayWormaldLemma35SelectorError n d s := by
    intro s
    simpa [mckayWormaldLemma35SelectorError] using
      (mckayWormaldLemma35SelectorError_nonneg_of_base hε0 hsmall s)
  by_cases hr0 : r = 0
  · subst r
    simp
  · by_cases hr1 : r = 1
    · subst r
      have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have hdm1pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hQone :
          mckayWormaldLemma35Q n d δ 1 = 2 * (δ : ℝ) / (n : ℝ) := by
        simp [mckayWormaldLemma35Q, hdm1]
        field_simp [ne_of_gt hnR, ne_of_gt hdm1pos]
      have hden :
          0 < 1 - mckayWormaldLemma35SelectorBaseError n d := by
        linarith
      have hratio :
          mckayWormaldLemma35SelectorBaseError n d /
              (1 - mckayWormaldLemma35SelectorBaseError n d) ≤
            2 * mckayWormaldLemma35SelectorBaseError n d := by
        apply (div_le_iff₀ hden).2
        nlinarith
      have hEone :
          mckayWormaldLemma35SelectorError n d 1 ≤
            4 * mckayWormaldLemma35SelectorBaseError n d := by
        dsimp [mckayWormaldLemma35SelectorError]
        norm_num [pow_one]
        linarith
      have hfactor :
          (1 : ℝ) * ((d : ℝ) - 2) ≤ (d : ℝ) := by
        have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hcoeff0 :
          0 ≤ (2 * (δ : ℝ) / (n : ℝ)) *
            mckayWormaldLemma35SelectorError n d 1 := by
        exact mul_nonneg (by positivity) (hE0 1)
      have hleft :
          (2 * (δ : ℝ) / (n : ℝ)) *
              mckayWormaldLemma35SelectorError n d 1 *
                ((1 : ℝ) * ((d : ℝ) - 2)) ≤
            (2 * (δ : ℝ) / (n : ℝ)) *
              (4 * mckayWormaldLemma35SelectorBaseError n d) * (d : ℝ) := by
        calc
          (2 * (δ : ℝ) / (n : ℝ)) *
                mckayWormaldLemma35SelectorError n d 1 *
                  ((1 : ℝ) * ((d : ℝ) - 2)) ≤
              (2 * (δ : ℝ) / (n : ℝ)) *
                mckayWormaldLemma35SelectorError n d 1 * (d : ℝ) := by
            exact mul_le_mul_of_nonneg_left hfactor hcoeff0
          _ = ((2 * (δ : ℝ) / (n : ℝ)) * (d : ℝ)) *
                mckayWormaldLemma35SelectorError n d 1 := by ring
          _ ≤ ((2 * (δ : ℝ) / (n : ℝ)) * (d : ℝ)) *
                (4 * mckayWormaldLemma35SelectorBaseError n d) := by
            exact mul_le_mul_of_nonneg_left hEone (by positivity)
          _ = (2 * (δ : ℝ) / (n : ℝ)) *
                (4 * mckayWormaldLemma35SelectorBaseError n d) * (d : ℝ) := by
            ring
      simp only [ite_eq_right (by omega)]
      rw [hQone]
      norm_num only [Nat.cast_one]
      calc
        (2 * (δ : ℝ) / (n : ℝ)) *
              mckayWormaldLemma35SelectorError n d 1 *
                ((1 : ℝ) * ((d : ℝ) - 2)) ≤
            (2 * (δ : ℝ) / (n : ℝ)) *
              (4 * mckayWormaldLemma35SelectorBaseError n d) * (d : ℝ) := hleft
        _ = 8 * (δ : ℝ) * (d : ℝ) *
              mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) := by
          field_simp [ne_of_gt hnR]
          ring
    · have hr2 : 2 ≤ r := by omega
      have hqE :=
        mckayWormaldLemma35Q_error_weight_le_eight_delta_over_n
          (n := n) (d := d) (δ := δ) (r := r) hn hd hδ hscale hsmall
      have hQ0 : 0 ≤ mckayWormaldLemma35Q n d δ r :=
        mckayWormaldLemma35Q_nonneg (by omega)
      have hweight :
          (r : ℝ) * ((d : ℝ) - 2 * (r : ℝ)) ≤
            (d : ℝ) * ((r : ℝ) * ((r : ℝ) - 1)) := by
        have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        have hdR : (0 : ℝ) ≤ d := by exact_mod_cast (Nat.zero_le d)
        have hrm2 : (0 : ℝ) ≤ (r : ℝ) - 2 := by linarith
        have hfactor :
            0 ≤ (r : ℝ) * ((d : ℝ) * ((r : ℝ) - 2) + 2 * (r : ℝ)) := by
          positivity
        nlinarith
      have hcoeff0 :
          0 ≤ mckayWormaldLemma35Q n d δ r *
            mckayWormaldLemma35SelectorError n d r := by
        exact mul_nonneg hQ0 (hE0 r)
      simp only [ite_eq_right hr0, ite_eq_right hr1]
      calc
        mckayWormaldLemma35Q n d δ r *
              mckayWormaldLemma35SelectorError n d r *
                ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ))) ≤
            (mckayWormaldLemma35Q n d δ r *
              mckayWormaldLemma35SelectorError n d r) *
                ((d : ℝ) * ((r : ℝ) * ((r : ℝ) - 1))) := by
          exact mul_le_mul_of_nonneg_left hweight hcoeff0
        _ = (d : ℝ) *
            (mckayWormaldLemma35Q n d δ r *
              mckayWormaldLemma35SelectorError n d r *
                ((r : ℝ) * ((r : ℝ) - 1))) := by ring
        _ ≤ (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ r := by
          exact mul_le_mul_of_nonneg_left hqE
            (by exact_mod_cast (Nat.zero_le d))

/-- Summing `mckayWormaldLemma35Q_selectorError_weight_le_geometric` over `r ≤ δ`: the total
selector error at the signed `P₁` weight is at most `8 δ d ε / n + 2 d (8 δ / n)²`. -/
lemma mckayWormaldLemma35Q_selectorError_weight_sum_le
    {n d δ : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hδ : δ ≤ mckayWormaldN2 n d)
    (hscale : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hsmall : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ)) :
    ∑ r ∈ Finset.range (δ + 1),
      mckayWormaldLemma35Q n d δ r *
          mckayWormaldLemma35SelectorError n d r *
            ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ))) ≤
      8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
        2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := by
  let ε : ℝ := mckayWormaldLemma35SelectorBaseError n d
  let b : ℝ := 8 * (δ : ℝ) / (n : ℝ)
  let c : ℝ := 8 * (δ : ℝ) * (d : ℝ) * ε / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 ≤ ε := by
    dsimp [ε, mckayWormaldLemma35SelectorBaseError]
    positivity
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hb0 : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg
      (mul_nonneg (by norm_num) (by exact_mod_cast (Nat.zero_le δ))) hnR.le
  have h16δ : 16 * δ ≤ n := by
    omega
  have hbhalf : b ≤ (1 / 2 : ℝ) := by
    dsimp [b]
    have h16δR : (16 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h16δ
    apply (div_le_iff₀ hnR).2
    nlinarith
  have hterm : ∀ r : ℕ, r ∈ Finset.range (δ + 1) →
      mckayWormaldLemma35Q n d δ r *
          mckayWormaldLemma35SelectorError n d r *
            ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ))) ≤
        if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r := by
    intro r _
    simpa [c, b] using
      (mckayWormaldLemma35Q_selectorError_weight_le_geometric
        (n := n) (d := d) (δ := δ) (r := r) hn hd hδ hscale hsmall)
  have hsum_point :
      (∑ r ∈ Finset.range (δ + 1),
        mckayWormaldLemma35Q n d δ r *
            mckayWormaldLemma35SelectorError n d r *
              ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ)))) ≤
        ∑ r ∈ Finset.range (δ + 1),
          if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r := by
    exact Finset.sum_le_sum (fun r hr => hterm r hr)
  have hpoint : ∀ r : ℕ,
      (if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r) =
        (if r = 1 then c else 0) +
          (d : ℝ) * (if 2 ≤ r then b ^ r else 0) := by
    intro r
    by_cases hr0 : r = 0
    · subst r
      simp
    · by_cases hr1 : r = 1
      · subst r
        simp
      · have hr2 : 2 ≤ r := by omega
        simp only [ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2]
        ring
  have hsum :
      (∑ r ∈ Finset.range (δ + 1),
        if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r) =
        (∑ r ∈ Finset.range (δ + 1), if r = 1 then c else 0) +
          (d : ℝ) * (∑ r ∈ Finset.range (δ + 1),
            if 2 ≤ r then b ^ r else 0) := by
    calc
      (∑ r ∈ Finset.range (δ + 1),
          if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r) =
          ∑ r ∈ Finset.range (δ + 1),
            ((if r = 1 then c else 0) +
              (d : ℝ) * (if 2 ≤ r then b ^ r else 0)) := by
                apply Finset.sum_congr rfl
                intro r _
                exact hpoint r
      _ = (∑ r ∈ Finset.range (δ + 1), if r = 1 then c else 0) +
          ∑ r ∈ Finset.range (δ + 1),
            (d : ℝ) * (if 2 ≤ r then b ^ r else 0) := by
              rw [Finset.sum_add_distrib]
      _ = (∑ r ∈ Finset.range (δ + 1), if r = 1 then c else 0) +
          (d : ℝ) * (∑ r ∈ Finset.range (δ + 1),
            if 2 ≤ r then b ^ r else 0) := by
              rw [Finset.mul_sum]
  have hsumc :
      (∑ r ∈ Finset.range (δ + 1), if r = 1 then c else 0) ≤ c := by
    rw [Finset.sum_ite_eq']
    by_cases hmem : 1 ∈ Finset.range (δ + 1)
    · simp [hmem]
    · simp [hmem, hc]
  have hdecomp :
      (∑ r ∈ Finset.range (δ + 1),
        if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r) ≤
        c + (d : ℝ) * (∑ r ∈ Finset.range (δ + 1),
          if 2 ≤ r then b ^ r else 0) := by
    rw [hsum]
    have h := add_le_add_right hsumc
      ((d : ℝ) * (∑ r ∈ Finset.range (δ + 1),
        if 2 ≤ r then b ^ r else 0))
    simpa [add_comm, add_left_comm, add_assoc] using h
  have htail :=
    mckayWormald_finite_geometric_second_tail_le_two_mul_sq
      (a := b) hb0 hbhalf δ
  have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast (Nat.zero_le d)
  calc
    (∑ r ∈ Finset.range (δ + 1),
        mckayWormaldLemma35Q n d δ r *
            mckayWormaldLemma35SelectorError n d r *
              ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ)))) ≤
        ∑ r ∈ Finset.range (δ + 1),
          if r = 0 then 0 else if r = 1 then c else (d : ℝ) * b ^ r := hsum_point
    _ ≤ c + (d : ℝ) * (∑ r ∈ Finset.range (δ + 1),
        if 2 ≤ r then b ^ r else 0) := hdecomp
    _ ≤ c + (d : ℝ) * (2 * b ^ 2) := by
      have h := add_le_add_left (mul_le_mul_of_nonneg_left htail hd0) c
      simpa [add_comm, add_left_comm, add_assoc] using h
    _ = 8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
        2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := by
      dsimp [c, b, ε]
      ring

/-- The same selector-error bound for the shifted `S` sum: after the factorial shift
`r ↦ r - 1`, the error terms `S(j) ε(j + 1)`, with the prefactor
`2 δ d^(3) / (n d (d - 1))`, sum to at most `8 δ d ε / n + 2 d (8 δ / n)²`. -/
lemma mckayWormaldLemma35_weightedS_selectorError_sum_le
    {n d δ : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hδ : δ ≤ mckayWormaldN2 n d)
    (hscale : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hsmall : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ)) :
    (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        ((d.descFactorial 3 : ℕ) : ℝ) *
          (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i *
              mckayWormaldLemma35SelectorError n d (i + 1)) ≤
      8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
        2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := by
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n d r
  let K : ℝ :=
    (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
      ((d.descFactorial 3 : ℕ) : ℝ)
  have hweight :
      (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
          mckayWormaldLemma35Q n d δ r * E r) =
        ∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r * E r *
            ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ))) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hcap : 2 * r ≤ d
    · have hcast :
          ((d - 2 * r : ℕ) : ℝ) =
            (d : ℝ) - 2 * (r : ℝ) := by
        rw [Nat.cast_sub hcap]
        norm_num
      rw [hcast]
      ring
    · have hQzero :
          mckayWormaldLemma35Q n d δ r = 0 :=
        mckayWormaldLemma35Q_eq_zero_of_not_capacity hcap
      rw [hQzero]
      ring
  have hfinite :=
    mckayWormaldLemma35Q_selectorError_weight_sum_le
      (n := n) (d := d) (δ := δ) hn hd hδ hscale hsmall
  have hwith :
      (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
          mckayWormaldLemma35Q n d δ r * (1 + E r)) =
        K * (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * (1 + E (i + 1))) := by
    simpa [K, E] using
      (mckayWormaldLemma35_weightedQ_sum_eq_shiftedS_sum
        (n := n) (d := d) (δ := δ) hn (by omega) E)
  have hzero :
      (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
          mckayWormaldLemma35Q n d δ r * (1 + (0 : ℝ))) =
        K * (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * (1 + (0 : ℝ))) := by
    simpa [K, E] using
      (mckayWormaldLemma35_weightedQ_sum_eq_shiftedS_sum
        (n := n) (d := d) (δ := δ) hn (by omega) (fun _ => 0))
  have hSdiff :
      (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * (1 + E (i + 1))) -
          (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i * (1 + (0 : ℝ))) =
        ∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * E (i + 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hQdiff :
      (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
          mckayWormaldLemma35Q n d δ r * (1 + E r)) -
          (∑ r ∈ Finset.range (δ + 1),
            ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
              mckayWormaldLemma35Q n d δ r * (1 + (0 : ℝ))) =
        ∑ r ∈ Finset.range (δ + 1),
          ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
            mckayWormaldLemma35Q n d δ r * E r := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hshift :
      K * (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * E (i + 1)) =
        ∑ r ∈ Finset.range (δ + 1),
          ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
            mckayWormaldLemma35Q n d δ r * E r := by
    calc
      K * (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * E (i + 1)) =
          K * ((∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i * (1 + E (i + 1))) -
              (∑ i ∈ Finset.range δ,
                mckayWormaldLemma35S n d δ i * (1 + (0 : ℝ)))) := by
            rw [hSdiff]
      _ = (K * (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i * (1 + E (i + 1)))) -
            (K * (∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i * (1 + (0 : ℝ)))) := by
            ring
      _ = (∑ r ∈ Finset.range (δ + 1),
            ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
              mckayWormaldLemma35Q n d δ r * (1 + E r)) -
            (∑ r ∈ Finset.range (δ + 1),
              ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
                mckayWormaldLemma35Q n d δ r * (1 + (0 : ℝ))) := by
            rw [hwith, hzero]
      _ = ∑ r ∈ Finset.range (δ + 1),
          ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
            mckayWormaldLemma35Q n d δ r * E r := hQdiff
  calc
    (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        ((d.descFactorial 3 : ℕ) : ℝ) *
          (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i *
              mckayWormaldLemma35SelectorError n d (i + 1)) =
        K * (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * E (i + 1)) := by
            rfl
    _ = ∑ r ∈ Finset.range (δ + 1),
          ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
            mckayWormaldLemma35Q n d δ r * E r := hshift
    _ = ∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r * E r *
            ((r : ℝ) * ((d : ℝ) - 2 * (r : ℝ))) := hweight
    _ ≤ 8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
        2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := hfinite

/-- If the signed `P₁` sum of the ratios `F r / F 0` equals the shifted `S` sum with errors
`1 + η (j + 1)`, where `|η r|` is at most the selector error, then it is at most the error-free
shifted `S` sum plus `8 δ d ε / n + 2 d (8 δ / n)²`. -/
lemma mckayWormaldLemma35_weightedFiber_sum_le_shiftedS_sum_of_selectorError
    {n d δ : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hδ : δ ≤ mckayWormaldN2 n d)
    (hscale : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hsmall : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ))
    (F η : ℕ → ℝ)
    (hη : ∀ r ≤ δ,
      |η r| ≤ mckayWormaldLemma35SelectorError n d r)
    (haggregate :
      (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) * (F r / F 0)) =
        (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
          ((d.descFactorial 3 : ℕ) : ℝ) *
            (∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i * (1 + η (i + 1)))) :
    (∑ r ∈ Finset.range (δ + 1),
      ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) * (F r / F 0)) ≤
      (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
          ((d.descFactorial 3 : ℕ) : ℝ) *
            (∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i) +
        8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
        2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := by
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n d r
  let K : ℝ :=
    (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
      ((d.descFactorial 3 : ℕ) : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have herror :
      K * (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * E (i + 1)) ≤
        8 * (δ : ℝ) * (d : ℝ) *
          mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
        2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := by
    simpa [K, E] using
      (mckayWormaldLemma35_weightedS_selectorError_sum_le
        (n := n) (d := d) (δ := δ) hn hd hδ hscale hsmall)
  have hsum_eta :
      (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * η (i + 1)) ≤
        ∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * E (i + 1) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i + 1 ≤ δ := by
      exact Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have heta : η (i + 1) ≤ E (i + 1) := by
      exact (le_abs_self _).trans (hη (i + 1) hi')
    have hS : 0 ≤ mckayWormaldLemma35S n d δ i :=
      mckayWormaldLemma35S_nonneg (by omega)
    exact mul_le_mul_of_nonneg_left heta hS
  have hpert :
      K * (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * η (i + 1)) ≤
        K * (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i * E (i + 1)) :=
    mul_le_mul_of_nonneg_left hsum_eta hK0
  have hsplit :
      (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) =
        (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i) +
          ∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i * η (i + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmain :
      K * (∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) ≤
        K * (∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i) +
          8 * (δ : ℝ) * (d : ℝ) *
            mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
          2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2 := by
    rw [hsplit]
    calc
      K * ((∑ i ∈ Finset.range δ,
          mckayWormaldLemma35S n d δ i) +
            ∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i * η (i + 1)) =
          K * (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i) +
            K * (∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i * η (i + 1)) := by ring
      _ ≤ K * (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i) +
            K * (∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i * E (i + 1)) := by
        have h := add_le_add_right hpert
          (K * (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i))
        simpa [add_comm, add_left_comm, add_assoc] using h
      _ ≤ K * (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i) +
          (8 * (δ : ℝ) * (d : ℝ) *
            mckayWormaldLemma35SelectorBaseError n d / (n : ℝ) +
            2 * (d : ℝ) * (8 * (δ : ℝ) / (n : ℝ)) ^ 2) := by
        have h := add_le_add_right herror
          (K * (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i))
        simpa [add_comm, add_left_comm, add_assoc] using h
      _ = _ := by ring
  rw [haggregate]
  exact hmain

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `δ ≤ N₂(n, d n)` double links, no loops and no triple links, every
vertex `v` satisfies the signed bound `∑ᵣ r (d - 2r) n_r / n_0 ≤` (shifted `S` sum)
`+ 8 δ d ε / n + 2 d (8 δ / n)²`, where `n_r` is the fibre of `v` with double-link degree `r`. -/
theorem mckayWormaldSelectors_eventually_vertexDegreeFiber_weighted_sum_le_shiftedS_sum_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∀ v : Fin n,
          (∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((r : ℕ) : ℝ) * ((d n - 2 * r : ℕ) : ℝ) *
              (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
                (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)) ≤
            (2 * (i.2.1.1 : ℝ) /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
                ((d n).descFactorial 3 : ℕ) *
                ∑ j ∈ Finset.range i.2.1.1,
                  mckayWormaldLemma35S n (d n) i.2.1.1 j +
              8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
                mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
              2 * (d n : ℝ) *
                (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2 := by
  have hEq :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_weighted_sum_eq_shiftedS_sum_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hendpoint := mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      mckayWormaldLemma35SelectorBaseError n (d n) < (1 / 2 : ℝ) := by
    simpa only [mckayWormaldLemma35SelectorBaseError] using
      (tendsto_order.1 hendpoint).2 (1 / 2 : ℝ) (by norm_num)
  filter_upwards [hEq, hbudget, hsmall, hd, eventually_gt_atTop (0 : ℕ)] with
    n hEq hbudget hsmall hdn hn
  intro i hi hiell hit v
  obtain ⟨η, hη, _, haggregate⟩ := hEq i hi hiell hit v
  let F : ℕ → ℝ := fun r =>
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
  have hbound :=
    mckayWormaldLemma35_weightedFiber_sum_le_shiftedS_sum_of_selectorError
      (n := n) (d := d n) (δ := i.2.1.1) hn hdn hi hbudget hsmall F η hη
        (by
          simpa only [F] using haggregate)
  simpa only [F] using hbound

/-- The class sum of the signed profile `∑ᵥ r_v (d - 2 r_v)` equals
`∑ᵥ ∑ᵣ |n_r(v)| r (d - 2r)`, where `n_r(v)` is the set of pairings in the class in which `v` has
double-link degree `r`. -/
theorem mckayWormaldConfigurationClass_real_weightedResidualDegree_sum_eq_vertex_degree_fiber_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v) : ℕ) : ℝ)) =
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
          ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) := by
  have hfiberNat :
      ∀ v : Fin n,
        (∑ p : mckayWormaldConfigurationClass i,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v)) =
          ∑ r ∈ Finset.range (i.2.1.1 + 1),
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card *
              (r * (d - 2 * r)) := by
    intro v
    let f : mckayWormaldConfigurationClass i → ℕ :=
      fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v
    let g : mckayWormaldConfigurationClass i → ℕ :=
      fun p => f p * (d - 2 * f p)
    have hmaps :
        ∀ p ∈ (Finset.univ : Finset (mckayWormaldConfigurationClass i)),
          f p ∈ Finset.range (i.2.1.1 + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (mckayWormaldConfigurationClass_doubleLinkCellDegree_le i p v))
    have hfiber := Finset.sum_fiberwise_of_maps_to hmaps g
    rw [show (∑ p : mckayWormaldConfigurationClass i,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v)) =
        ∑ p ∈ (Finset.univ : Finset (mckayWormaldConfigurationClass i)), g p by
      rfl]
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro r hr
    change (∑ p ∈ (Finset.univ.filter (fun p => f p = r)), g p) =
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card *
        (r * (d - 2 * r))
    have hpoint :
        ∀ p ∈ (Finset.univ.filter (fun p => f p = r)),
          g p = r * (d - 2 * r) := by
      intro p hp
      have hfr : f p = r := (Finset.mem_filter.mp hp).2
      simp [g, hfr]
    rw [Finset.sum_const_nat (fun p hp => hpoint p hp)]
    rfl
  have hsumNat :
      (∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v)) =
        ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card *
            (r * (d - 2 * r)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    exact hfiberNat v
  have hsumR := congrArg (fun x : ℕ => (x : ℝ)) hsumNat
  rw [hsumR, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.cast_mul, Nat.cast_mul]
  ring

/-- The signed fibre quotient at vertex `v`: `∑_{r ≤ δ} r (d - 2r) |n_r(v)| / |n_0(v)|`. -/
noncomputable def mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) : ℝ :=
  ∑ r ∈ Finset.range (i.2.1.1 + 1),
    ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
      (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)

/-- The zero-fibre mass at vertex `v`: the fraction `|n_0(v)| / |class|` of pairings of the class in
which `v` has double-link degree `0`. -/
noncomputable def mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) : ℝ :=
  ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)

/-- For each vertex `v`, the fibres `n_r(v)`, `r ≤ δ`, partition the class. -/
theorem mckayWormaldConfigurationClass_card_eq_sum_vertexDoubleDegreeFibers
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) :
    Fintype.card (mckayWormaldConfigurationClass i) =
      ∑ r ∈ Finset.range (i.2.1.1 + 1),
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
  let f : mckayWormaldConfigurationClass i → ℕ :=
    fun p => mckayWormaldDoubleLinkCellDegree p.1.1 v
  have hmaps :
      ∀ p ∈ (Finset.univ : Finset (mckayWormaldConfigurationClass i)),
        f p ∈ Finset.range (i.2.1.1 + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (mckayWormaldConfigurationClass_doubleLinkCellDegree_le i p v))
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1)
  rw [show Fintype.card (mckayWormaldConfigurationClass i) =
      ∑ p ∈ (Finset.univ : Finset (mckayWormaldConfigurationClass i)), (1 : ℕ) by simp]
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro r hr
  change (∑ p ∈ (Finset.univ.filter (fun p => f p = r)), (1 : ℕ)) =
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
  simp [mckayWormaldConfigurationClass_vertexDoubleDegreeFiber, f]

/-- The zero-fibre mass times the signed fibre quotient equals the signed quotient divided by
`∑ᵣ |n_r(v)| / |n_0(v)|`, assuming every zero fibre is nonempty. The denominator is kept for the
cancellation of `∑ᵣ n_r / n_0` in the `P₁` calculation. -/
theorem mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_mul_weightedResidualDegree_eq_normalizedFiber_quotient
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (v : Fin n) :
    mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v *
        mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v =
      (∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
          (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)) /
        (∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card) := by
  have hcard_sum :=
    mckayWormaldConfigurationClass_card_eq_sum_vertexDoubleDegreeFibers i v
  have hcard_sumR :
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℕ) : ℝ) =
        ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) := by
    exact_mod_cast hcard_sum
  have hdenC : (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hden0 :
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card ≠ 0 :=
    Nat.ne_of_gt (h0 v)
  have htotal :
      ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card := by
    rw [← Finset.sum_div]
    rw [hcard_sumR]
  let N : ℝ :=
    ∑ r ∈ Finset.range (i.2.1.1 + 1),
      ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
        (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
  have halg : ∀ (a c x : ℝ), a ≠ 0 → c ≠ 0 → a / c * x = x / (c / a) := by
    intro a c x ha hc
    field_simp
  dsimp [mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass,
    mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree]
  rw [htotal]
  change
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) * N =
      N /
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
  exact halg _ _ _ (by exact_mod_cast hden0) hdenC

/-- If `|n_r(v)| / |n_0(v)| = Q(r) (1 + η r)` for all `r ≤ δ`, then the zero-fibre mass times the
signed fibre quotient equals the shifted `S` sum with errors `1 + η (j + 1)`, divided by the
perturbed `Q` mass `∑ᵣ Q(r) (1 + η r)`. -/
theorem mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_mul_weightedResidualDegree_eq_shiftedS_quotient
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (v : Fin n)
    (η : ℕ → ℝ)
    (hQ : ∀ r ≤ i.2.1.1,
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
        mckayWormaldLemma35Q n d i.2.1.1 r * (1 + η r)) :
    mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v *
        mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v =
      ((2 * (i.2.1.1 : ℝ) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
          ((d.descFactorial 3 : ℕ) : ℝ) *
            (∑ j ∈ Finset.range i.2.1.1,
              mckayWormaldLemma35S n d i.2.1.1 j * (1 + η (j + 1)))) /
        (∑ r ∈ Finset.range (i.2.1.1 + 1),
          mckayWormaldLemma35Q n d i.2.1.1 r * (1 + η r)) := by
  have hnorm :=
    mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_mul_weightedResidualDegree_eq_normalizedFiber_quotient
      i hcard h0 v
  have hQsum :
      ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
        ∑ r ∈ Finset.range (i.2.1.1 + 1),
          mckayWormaldLemma35Q n d i.2.1.1 r * (1 + η r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrle : r ≤ i.2.1.1 :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    exact hQ r hrle
  have hnum :=
    mckayWormaldLemma35_weightedFiber_sum_eq_shiftedS_sum
      (n := n) (d := d) (δ := i.2.1.1) hn hd
      (fun r =>
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card) η
      (by
        intro r hr
        exact hQ r hr)
  rw [hnorm, hnum, hQsum]

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `δ ≤ N₂(n, d n)` double links, no loops and no triple links, every
vertex `v` has an error function `η` bounded by the selector error with which the identity of
`mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_mul_weightedResidualDegree_eq_shiftedS_quotient`
holds. -/
theorem mckayWormaldSelectors_eventually_vertexDegreeFiber_zeroMass_mul_weightedResidualDegree_eq_shiftedS_quotient_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∀ v : Fin n, ∃ η : ℕ → ℝ,
          (∀ r ≤ i.2.1.1,
            |η r| ≤ mckayWormaldLemma35SelectorError n (d n) r) ∧
          mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v *
              mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v =
            ((2 * (i.2.1.1 : ℝ) /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
                ((d n).descFactorial 3 : ℕ) *
                (∑ j ∈ Finset.range i.2.1.1,
                  mckayWormaldLemma35S n (d n) i.2.1.1 j * (1 + η (j + 1)))) /
              (∑ r ∈ Finset.range (i.2.1.1 + 1),
                mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + η r)) := by
  have hEq :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_weighted_sum_eq_shiftedS_sum_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hEq, hrect, hbudget, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hEq hrect hbudget hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit v
  obtain ⟨η, hη, hQ, _⟩ := hEq i hi hiell hit v
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card := by
    intro v
    exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
      i v hn hdn hpar' hi hbudget hiell hit hclass 0 (by omega) (by omega)
  refine ⟨η, hη, ?_⟩
  exact
    mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_mul_weightedResidualDegree_eq_shiftedS_quotient
      i hn (by omega) hclass h0 v η hQ

/-- If the signed fibre quotient is at most `B` at every vertex, then the normalized class profile
is at most `B` times the total zero-fibre mass. -/
theorem mckayWormaldConfigurationClass_normalizedP1Profile_le_of_vertexDegreeFiber_bound
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (B : ℝ)
    (hbound : ∀ v : Fin n,
      mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v ≤ B) :
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) / C ≤
      B * ∑ v : Fin n,
        mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v := by
  dsimp
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let G : Fin n → ℝ := fun v =>
    ∑ r ∈ Finset.range (i.2.1.1 + 1),
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hcard
  have hden :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hsource :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) =
        ∑ v : Fin n, G v := by
    change (((∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v) : ℕ) : ℝ)) = _
    simpa only [G] using
      (mckayWormaldConfigurationClass_real_weightedResidualDegree_sum_eq_vertex_degree_fiber_sum i)
  have hweight :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) / C =
        ∑ v : Fin n,
          mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v *
            mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v := by
    rw [hsource]
    calc
      (∑ v : Fin n, G v) / C =
          ∑ v : Fin n, G v / C := by
        exact Finset.sum_div (Finset.univ : Finset (Fin n)) G C
      _ = ∑ v : Fin n,
          mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v *
            mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v := by
        apply Finset.sum_congr rfl
        intro v hv
        have hCeq : C = (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := rfl
        rw [hCeq]
        simp only [G,
          mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass,
          mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree]
        have hnormalize : ∀ (a f w : ℝ), a ≠ 0 →
            (f * w) / (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
              a / (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
                (w * (f / a)) := by
          intro a f w ha
          field_simp [ha, hden]
        calc
          (∑ r ∈ Finset.range (i.2.1.1 + 1),
              ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
                ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
              ∑ r ∈ Finset.range (i.2.1.1 + 1),
                (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
                  ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) /
                (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
            exact Finset.sum_div
              (Finset.range (i.2.1.1 + 1))
              (fun r =>
                ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
                  ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) _
          _ = ∑ r ∈ Finset.range (i.2.1.1 + 1),
              ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
                (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
                (((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
                  (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
                    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hzero :
                (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card ≠ 0 :=
              Nat.ne_of_gt (h0 v)
            calc
              (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
                  ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) /
                  (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
                  ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
                    (((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) /
                    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by ring
              _ = ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
                    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
                  ((((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) *
                    (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
                      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)) :=
                hnormalize _ _ _ (by exact_mod_cast hzero)
              _ = _ := by ring
          _ = ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
                (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
              (∑ r ∈ Finset.range (i.2.1.1 + 1),
                ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
                  (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
                    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)) := by
            rw [Finset.mul_sum]
  calc
    ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) / C =
        ∑ v : Fin n,
          mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v *
            mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v := hweight
    _ ≤ ∑ v : Fin n,
        mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v * B := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (hbound v) (by
        dsimp [mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass]
        exact div_nonneg (Nat.cast_nonneg _) hC.le)
    _ = B * ∑ v : Fin n,
        mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v := by
      calc
        (∑ v : Fin n,
            mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v * B) =
            ∑ v : Fin n,
              B * mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v := by
          apply Finset.sum_congr rfl
          intro v hv
          ring
        _ = B * ∑ v : Fin n,
            mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v := by
          rw [Finset.mul_sum]

/-- The zero-fibre masses sum to at most `n`. -/
lemma mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_sum_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i)) :
    ∑ v : Fin n, mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v ≤
      (n : ℝ) := by
  have hC : (0 : ℝ) < Fintype.card (mckayWormaldConfigurationClass i) := by
    exact_mod_cast hcard
  have hpoint : ∀ v : Fin n,
      mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v ≤ (1 : ℝ) := by
    intro v
    dsimp [mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass]
    have hsubset :
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card ≤
          Fintype.card (mckayWormaldConfigurationClass i) := by
      exact Finset.card_le_card (Finset.filter_subset _ _)
    apply (div_le_iff₀ hC).2
    rw [one_mul]
    exact_mod_cast hsubset
  calc
    ∑ v : Fin n, mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v ≤
        ∑ v : Fin n, (1 : ℝ) := by
      exact Finset.sum_le_sum (fun v hv => hpoint v)
    _ = (n : ℝ) := by simp

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
normalized class profile is at most `n B`, where `B` is the shifted `S` sum plus
`8 δ d ε / n + 2 d (8 δ / n)²`. -/
theorem mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let B : ℝ :=
          (2 * (i.2.1.1 : ℝ) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
              ((d n).descFactorial 3 : ℕ) *
              ∑ j ∈ Finset.range i.2.1.1,
                mckayWormaldLemma35S n (d n) i.2.1.1 j +
            8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
              mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
            2 * (d n : ℝ) *
              (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
        ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          (n : ℝ) * B := by
  have hbound :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_weighted_sum_le_shiftedS_sum_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hbound, hrect, hbudget, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hbound hrect hbudget hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  dsimp only
  let B : ℝ :=
    (2 * (i.2.1.1 : ℝ) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
        ((d n).descFactorial 3 : ℕ) *
        ∑ j ∈ Finset.range i.2.1.1,
          mckayWormaldLemma35S n (d n) i.2.1.1 j +
      8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
      2 * (d n : ℝ) *
        (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card := by
    intro v
    exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
      i v hn hdn hpar' hi hbudget hiell hit hclass 0 (by omega) (by omega)
  have hboundB : ∀ v : Fin n,
      mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree i v ≤ B := by
    intro v
    simpa only [B,
      mckayWormaldConfigurationClass_vertexDegreeFiber_weightedResidualDegree] using
      hbound i hi hiell hit v
  have hprofile :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        B * ∑ v : Fin n,
          mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v := by
    simpa only [B] using
      (mckayWormaldConfigurationClass_normalizedP1Profile_le_of_vertexDegreeFiber_bound
        i hclass h0 B hboundB)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) ≤ d n := by linarith
  have hdm1 : (0 : ℝ) < (d n : ℝ) - 1 := by linarith
  have hsumS : 0 ≤
      ∑ j ∈ Finset.range i.2.1.1,
        mckayWormaldLemma35S n (d n) i.2.1.1 j := by
    exact Finset.sum_nonneg (fun j hj => mckayWormaldLemma35S_nonneg (by omega))
  have hδ0 : (0 : ℝ) ≤ (i.2.1.1 : ℝ) := by
    exact_mod_cast (Nat.zero_le i.2.1.1)
  have hK : 0 ≤
      (2 * (i.2.1.1 : ℝ) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
          ((d n).descFactorial 3 : ℕ) := by
    have hden0 : 0 ≤ (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) :=
      mul_nonneg (mul_nonneg hnR.le hd0) hdm1.le
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hδ0) hden0)
      (Nat.cast_nonneg _)
  have hε : 0 ≤ mckayWormaldLemma35SelectorBaseError n (d n) := by
    let S0 : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
    let A0 : ℝ := 1280 * S0 / (n : ℝ)
    let D0 : ℝ := 128 * ((d n : ℝ) + S0) / (n : ℝ)
    have hS0 : 0 ≤ S0 := by
      dsimp [S0]
      exact_mod_cast (Nat.zero_le (mckayWormaldN2 n (d n) + d n + 2))
    have hA0 : 0 ≤ A0 := by
      dsimp [A0]
      exact div_nonneg (mul_nonneg (by norm_num) hS0) hnR.le
    have hD0 : 0 ≤ D0 := by
      dsimp [D0]
      exact div_nonneg
        (mul_nonneg (by norm_num) (add_nonneg hd0 hS0)) hnR.le
    have hsum : 0 ≤ 3 * A0 + (D0 + D0 ^ 2) + 3 * A0 * (D0 + D0 ^ 2) := by
      exact add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) hA0)
          (add_nonneg hD0 (sq_nonneg D0)))
        (mul_nonneg (mul_nonneg (by norm_num) hA0)
          (add_nonneg hD0 (sq_nonneg D0)))
    simpa [mckayWormaldLemma35SelectorBaseError, S0, A0, D0] using hsum
  have herror1 : 0 ≤
      8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) := by
    apply div_nonneg
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hδ0) hd0) hε
    · exact hnR.le
  have herror2 : 0 ≤
      2 * (d n : ℝ) * (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2 := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) hd0)
      (sq_nonneg (8 * (i.2.1.1 : ℝ) / (n : ℝ)))
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg
      (add_nonneg (mul_nonneg hK hsumS) herror1) herror2
  have hmass :=
    mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass_sum_le i hclass
  change ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
    (n : ℝ) * B
  calc
    ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      B * ∑ v : Fin n,
        mckayWormaldConfigurationClass_vertexDegreeFiber_zeroMass i v := hprofile
    _ ≤ B * (n : ℝ) := mul_le_mul_of_nonneg_left hmass hB0
    _ = (n : ℝ) * B := by ring

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
normalized class profile is at most `n B`, where `B` replaces the shifted `S` sum by its
geometric bound `2 δ d^(3) / (n d (d - 1)) · (1 + 4 δ d² / (n d (d - 1)))` and keeps the selector
error terms. -/
theorem mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_geometricS_prefix
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let B : ℝ :=
          (2 * (i.2.1.1 : ℝ) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
              ((d n).descFactorial 3 : ℕ) *
              (1 + 2 * ((2 : ℝ) * (i.2.1.1 : ℝ) * (d n : ℝ) ^ 2 /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))) +
            8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
              mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
            2 * (d n : ℝ) *
              (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
        ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          (n : ℝ) * B := by
  have hP1 :=
    mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_simpleRegularGraph
      d hd hpar hdegree
  have hS :=
    mckayWormaldSelectors_eventually_S_sum_range_le_one_add_geometric_scale
      d hd hdegree
  filter_upwards [hP1, hS, hd, eventually_gt_atTop (0 : ℕ)] with
    n hP1 hS hdn hn
  intro i hi hpos hiell hit
  dsimp only
  let K : ℝ :=
    (2 * (i.2.1.1 : ℝ) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
      ((d n).descFactorial 3 : ℕ)
  let E : ℝ :=
    8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
      2 * (d n : ℝ) *
        (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
  have hP1' := hP1 i hi hiell hit
  have hS' := hS i.2.1.1 (by exact_mod_cast hpos) hi
  have hK : 0 ≤ K := by
    dsimp [K]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
    have hd0 : (0 : ℝ) ≤ d n := by linarith
    have hdm1 : (0 : ℝ) < (d n : ℝ) - 1 := by linarith
    have hden0 : 0 ≤ (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) :=
      mul_nonneg (mul_nonneg hnR.le hd0) hdm1.le
    exact mul_nonneg
      (div_nonneg
        (mul_nonneg (by norm_num)
          (by exact_mod_cast (Nat.zero_le i.2.1.1))) hden0)
      (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hS' hK
  have hbound :
      K * ∑ j ∈ Finset.range i.2.1.1,
          mckayWormaldLemma35S n (d n) i.2.1.1 j + E ≤
        K * (1 + 2 * ((2 : ℝ) * (i.2.1.1 : ℝ) * (d n : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))) + E := by
    linarith [hmul]
  have hP1change :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        (n : ℝ) *
          (K * ∑ j ∈ Finset.range i.2.1.1,
            mckayWormaldLemma35S n (d n) i.2.1.1 j + E) := by
    simpa only [K, E, add_assoc] using hP1'
  have hmuln :
      (n : ℝ) * (K * ∑ j ∈ Finset.range i.2.1.1,
          mckayWormaldLemma35S n (d n) i.2.1.1 j + E) ≤
        (n : ℝ) * (K * (1 + 2 * ((2 : ℝ) * (i.2.1.1 : ℝ) * (d n : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))) + E) := by
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hfinal := hP1change.trans hmuln
  simpa only [K, E, add_assoc] using hfinal

/-- For a class with no loops and no triple links, an upper bound `U` on the normalized profile
gives the lower bound `δ (d - 2) - U / 2` on the normalized double-link factorial moment. -/
theorem mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_ge_of_normalizedP1Profile_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (U : ℝ)
    (hP1 : ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ U) :
    (i.2.1.1 : ℝ) * ((d : ℝ) - 2) - U / 2 ≤
      (mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hidentity :=
    mckayWormaldConfigurationClass_normalizedP1Profile_eq_first_minus_factorial
      i hloop htriple hcard
  linarith

/-- An upper bound `U` on the normalized profile gives a lower bound on the averaged number of
forward d-switchings, through the factorial-moment bound `L = δ (d - 2) - U / 2`. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (U : ℝ)
    (hP1 : ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ U) :
    let L : ℝ := (i.2.1.1 : ℝ) * ((d : ℝ) - 2) - U / 2
    4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d : ℝ) - 2 * (L + 2 * (i.2.1.1 : ℝ))) ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  dsimp
  have hfactorial :=
    mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_ge_of_normalizedP1Profile_le
      i hloop htriple hcard U hP1
  have hL :
      (i.2.1.1 : ℝ) * ((d : ℝ) - 2) - U / 2 ≤
        ((↑(∑ p : mckayWormaldConfigurationClass i,
          ∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v *
              (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
    simpa only [mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum] using hfactorial
  exact mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_lowerFactorialMoment
    i hloop htriple hcard hA
      ((i.2.1.1 : ℝ) * ((d : ℝ) - 2) - U / 2) hL

/-- `192 K² N D (D - 1)(D - 2)(D - 3) / (N D (D - 1))² ≤ 192 K² / N` for `N > 0` and
`D ≥ 4`. -/
lemma mckayWormaldRegularFactorialMomentScale_le
    {N D K : ℝ} (hN : 0 < N) (hD : 4 ≤ D) :
    192 * K ^ 2 *
        (N * D * (D - 1) * (D - 2) * (D - 3)) /
          (N * D * (D - 1)) ^ 2 ≤
      192 * K ^ 2 / N := by
  have hD0 : 0 < D := by linarith
  have hDm1 : 0 < D - 1 := by linarith
  have hratio :
      (D - 2) * (D - 3) / (D * (D - 1)) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hD0 hDm1)).2
    nlinarith
  have hcoeff : 0 ≤ 192 * K ^ 2 / N := by positivity
  calc
    192 * K ^ 2 *
          (N * D * (D - 1) * (D - 2) * (D - 3)) /
            (N * D * (D - 1)) ^ 2 =
        (192 * K ^ 2 / N) *
          ((D - 2) * (D - 3) / (D * (D - 1))) := by
      field_simp [ne_of_gt hN, ne_of_gt hD0, ne_of_gt hDm1]
    _ ≤ (192 * K ^ 2 / N) * 1 :=
      mul_le_mul_of_nonneg_left hratio hcoeff
    _ = 192 * K ^ 2 / N := by ring

/-- If the fibre-weighted factorial moment is at most
`192 δ² n d (d - 1)(d - 2)(d - 3) / (n d (d - 1))²`, then the normalized double-link factorial
moment of the class is at most `192 δ² / n`. -/
lemma mckayWormaldConfigurationClass_normalizedDoubleLinkFactorialMoment_le_regularScale_of_fiber_weighted
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hfactor :
      (∑ D : SimpleGraph (Fin n),
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) *
          ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ)) ≤
        192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2)
    (hn : 0 < n)
    (hd : 4 ≤ d) :
    ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
  have hscale :=
    mckayWormaldRegularFactorialMomentScale_le
      (N := (n : ℝ)) (D := (d : ℝ))
      (K := ((i.2.1.1 : ℕ) : ℝ))
      (by exact_mod_cast hn) (by exact_mod_cast hd)
  have hmoment :=
    mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_eq_fiber_weighted
      i hclass
  have hmoment' :
      ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
        ∑ D : SimpleGraph (Fin n),
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) *
            ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
    simpa only [mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum] using hmoment
  calc
    ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
        ∑ D : SimpleGraph (Fin n),
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) *
            ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := hmoment'
    _ ≤ 192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 := hfactor
    _ ≤ 192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := hscale

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
normalized double-link factorial moment is at most `192 δ² / n`. -/
theorem mckayWormaldSelectors_eventually_normalizedDoubleLinkFactorialMoment_le_regularScale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
  have hfactor :=
    mckayWormaldSelectors_eventually_normalizedDoubleLinkDegreeFactorial_sum_le_of_adjacentRatio
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hfactor, hrect, hd, eventually_gt_atTop (0 : ℕ)] with
    n hfactor hrect hdn hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hfactor' := hfactor i hi hiell hit
  dsimp only at hfactor'
  exact
    mckayWormaldConfigurationClass_normalizedDoubleLinkFactorialMoment_le_regularScale_of_fiber_weighted
      i hclass hfactor' hn hdn

/-- For a class with no loops and no triple links, a bound `V` on the normalized factorial moment
gives the lower bound `2 δ (d - 2) - 2 V` on the normalized profile. -/
lemma mckayWormaldConfigurationClass_normalizedP1Profile_ge_of_factorialMoment_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (V : ℝ)
    (hfactor :
      ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ V) :
    2 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) - 2 * V ≤
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hidentity :=
    mckayWormaldConfigurationClass_normalizedP1Profile_eq_first_minus_factorial
      i hloop htriple hcard
  rw [hidentity]
  nlinarith

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
normalized profile is at least `2 δ (d - 2) - 384 δ² / n`. -/
theorem mckayWormaldSelectors_eventually_normalizedP1Profile_ge_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        2 * (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) -
            384 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ) ≤
          ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hfactor :=
    mckayWormaldSelectors_eventually_normalizedDoubleLinkFactorialMoment_le_regularScale
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hfactor, hrect, hd] with n hfactor hrect hdn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hfactor' := hfactor i hi hiell hit
  have hprofile :=
    mckayWormaldConfigurationClass_normalizedP1Profile_ge_of_factorialMoment_le
      i hiell hit hclass
      (192 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)) hfactor'
  convert hprofile using 1
  ring

/-- A lower bound `L` on the normalized profile gives an upper bound on the averaged number of
forward d-switchings, namely
`4 δ (n d - 4 δ)² - 44 δ d (n d - 4 δ) - 4 d (n d) (2 δ d + L)`. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_le_of_normalizedP1Profile_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (L : ℝ)
    (hP1 :
      L ≤ ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :
    ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (2 * (i.2.1.1 : ℝ) * (d : ℝ) + L) := by
  have hmain :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_div_card_eq_p1Profile
      i hloop htriple hcard hA
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hcoef : 0 ≤ 4 * (d : ℝ) * ((n : ℝ) * (d : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hd0) (mul_nonneg hn0 hd0)
  have hbracket :
      2 * (i.2.1.1 : ℝ) * (d : ℝ) + L ≤
        2 * (i.2.1.1 : ℝ) * (d : ℝ) +
          ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbracket hcoef
  calc
    ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
        4 * (i.2.1.1 : ℝ) *
            (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
          11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
          4 * (d : ℝ) * (n * d : ℝ) *
            (2 * (i.2.1.1 : ℝ) * (d : ℝ) +
              ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
                (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := hmain
    _ ≤
        4 * (i.2.1.1 : ℝ) *
            (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
          11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
          4 * (d : ℝ) * (n * d : ℝ) *
            (2 * (i.2.1.1 : ℝ) * (d : ℝ) + L) := by
      exact sub_le_sub_left hmul
        (4 * (i.2.1.1 : ℝ) *
            (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
          11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ))

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
averaged number of forward d-switchings satisfies the upper bound of
`mckayWormaldDSwitching_cleanAveragedForwardEndpoint_le_of_normalizedP1Profile_ge` with
`L = 2 δ (d - 2) - 384 δ² / n`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_le_of_normalizedP1Profile_ge_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let L : ℝ :=
          2 * (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) -
            384 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (2 * (i.2.1.1 : ℝ) * (d n : ℝ) + L) := by
  have hP1 :=
    mckayWormaldSelectors_eventually_normalizedP1Profile_ge_of_simpleRegularGraph
      d hd hpar hdegree
  have hA :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hP1, hA, hrect] with n hP1 hA hrect
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  let L : ℝ :=
    2 * (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) -
      384 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)
  have hP1' := hP1 i hi hiell hit
  have hP1'' :
      L ≤ ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    simpa only [L] using hP1'
  have hA' := hA i hi hpos hiell hit
  have hendpoint :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_le_of_normalizedP1Profile_ge
      i hiell hit hcard hA' L hP1''
  simpa only [L] using hendpoint

/-- The explicit lower bound for the averaged number of forward d-switchings in the regular case:
`4 δ (n d)² - 16 δ (n d)(d - 1)(d - 2) - 32 δ² (n d) - 80 δ (n d) d`. -/
def mckayWormaldRegularForwardPaperScaleEndpoint (n d delta : ℕ) : ℝ :=
  4 * (delta : ℝ) * ((n : ℝ) * (d : ℝ)) ^ 2 -
    16 * (delta : ℝ) * ((n : ℝ) * (d : ℝ)) *
      ((d : ℝ) - 1) * ((d : ℝ) - 2) -
    32 * (delta : ℝ) ^ 2 * ((n : ℝ) * (d : ℝ)) -
    80 * (delta : ℝ) * ((n : ℝ) * (d : ℝ)) * (d : ℝ)

/-- The upper end of the window around `mckayWormaldRegularForwardPaperScaleEndpoint`: that lower
bound plus `4 δ (n d) d + 32 δ (n d) + 176 δ² d + 64 δ³ + 1536 δ² d²`. -/
def mckayWormaldRegularForwardPaperScaleUpperEndpoint
    (n d delta : ℕ) : ℝ :=
  mckayWormaldRegularForwardPaperScaleEndpoint n d delta +
    4 * (delta : ℝ) * ((n : ℝ) * (d : ℝ)) * (d : ℝ) +
    32 * (delta : ℝ) * ((n : ℝ) * (d : ℝ)) +
    176 * (delta : ℝ) ^ 2 * (d : ℝ) +
    64 * (delta : ℝ) ^ 3 +
    1536 * (delta : ℝ) ^ 2 * (d : ℝ) ^ 2

/-- Polynomial comparison: an endpoint lower bound in the form produced by the switching count
implies the lower bound `mckayWormaldRegularForwardPaperScaleEndpoint` written with `N`, `D`,
`K` in place of `n`, `d`, `δ`. -/
lemma mckayWormaldRegularForwardPaperScaleEndpoint_le_of_endpoint_lower
    {N D K E C : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hE :
      4 * K * (N * D - 4 * K) ^ 2 -
            11 * (4 * K) * D * (N * D - 4 * K) +
          16 * K * D ^ 2 * N -
        16 * K * D ^ 3 * N ≤ E * C⁻¹) :
    4 * K * (N * D) ^ 2 -
          16 * K * (N * D) * (D - 1) * (D - 2) -
        32 * K ^ 2 * (N * D) -
      80 * K * (N * D) * D ≤ E * C⁻¹ := by
  have hK3 : 0 ≤ K ^ 3 := by positivity
  have hK2D : 0 ≤ K ^ 2 * D := by positivity
  have hKND : 0 ≤ K * N * D := by positivity
  exact (by nlinarith :
    4 * K * (N * D) ^ 2 -
          16 * K * (N * D) * (D - 1) * (D - 2) -
        32 * K ^ 2 * (N * D) -
      80 * K * (N * D) * D ≤
      4 * K * (N * D - 4 * K) ^ 2 -
            11 * (4 * K) * D * (N * D - 4 * K) +
          16 * K * D ^ 2 * N -
        16 * K * D ^ 3 * N).trans hE

/-- For a class with no loops and no triple links and `4 δ < n d`, the averaged number of forward
d-switchings is at least `mckayWormaldRegularForwardPaperScaleEndpoint n d δ`. Only the
nonnegativity of the factorial moment is used. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_regularPaperScale
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (hres : 4 * i.2.1.1 < n * d) :
    mckayWormaldRegularForwardPaperScaleEndpoint n d i.2.1.1 ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hidentity :=
    mckayWormaldConfigurationClass_normalizedP1Profile_eq_first_minus_factorial
      i hloop htriple hcard
  have hden :
      0 ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
    Nat.cast_nonneg _
  have hfac :
      0 ≤
        (mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hden
  have hP1 :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        2 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) := by
    rw [hidentity]
    linarith
  have h :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le
      i hloop htriple hcard hA
      (2 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) hP1
  dsimp only at h
  ring_nf at h
  have hx :
      (((n * d - i.2.1.1 * 4 : ℕ) : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) - (i.2.1.1 : ℝ) * 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hxy :
      (((n * d - i.2.1.1 * 4) ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) * (d : ℝ) - (i.2.1.1 : ℝ) * 4) ^ 2 := by
    rw [Nat.cast_pow, hx]
  rw [hxy, hx] at h
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hK : 0 ≤ (i.2.1.1 : ℝ) := Nat.cast_nonneg _
  have hE :
      4 * (i.2.1.1 : ℝ) *
          ((n : ℝ) * (d : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          ((n : ℝ) * (d : ℝ) - 4 * (i.2.1.1 : ℝ)) +
        16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 2 * (n : ℝ) -
        16 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 3 * (n : ℝ) ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) *
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)⁻¹ := by
    convert h using 1
    · ring
  have hpaper := mckayWormaldRegularForwardPaperScaleEndpoint_le_of_endpoint_lower
    (N := (n : ℝ)) (D := (d : ℝ)) (K := (i.2.1.1 : ℝ))
    (E := ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ))
    (C := (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) hN hD hK hE
  change mckayWormaldRegularForwardPaperScaleEndpoint n d i.2.1.1 ≤
    ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) *
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)⁻¹
  dsimp [mckayWormaldRegularForwardPaperScaleEndpoint]
  exact hpaper

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
averaged number of forward d-switchings is at least
`mckayWormaldRegularForwardPaperScaleEndpoint n d δ`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_regularPaperScale_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        mckayWormaldRegularForwardPaperScaleEndpoint n (d n) i.2.1.1 ≤
          ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hA :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hA, hrect, hbudget, hd] with n hA hrect hbudget hdn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hres : 4 * i.2.1.1 < n * d n := by
    have hsmall : 4 * mckayWormaldN2 n (d n) < n := by
      omega
    have hdelta : 4 * i.2.1.1 ≤ 4 * mckayWormaldN2 n (d n) :=
      Nat.mul_le_mul_left 4 hi
    have hnd : n ≤ n * d n := by
      calc
        n = n * 1 := by omega
        _ ≤ n * d n := Nat.mul_le_mul_left n (by omega)
    exact lt_of_lt_of_le (lt_of_le_of_lt hdelta hsmall) hnd
  have hA' := hA i hi hpos hiell hit
  exact mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_regularPaperScale
    i hiell hit hcard hA' hres

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
averaged number of forward d-switchings satisfies the lower bound of
`mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le` with the
profile bound `U = n B` of
`mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_simpleRegularGraph`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let B : ℝ :=
          (2 * (i.2.1.1 : ℝ) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
              ((d n).descFactorial 3 : ℕ) *
              ∑ j ∈ Finset.range i.2.1.1,
                mckayWormaldLemma35S n (d n) i.2.1.1 j +
            8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
              mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
            2 * (d n : ℝ) *
              (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
        let U : ℝ := (n : ℝ) * B
        let L : ℝ := (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) - U / 2
        4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
                2 * (L + 2 * (i.2.1.1 : ℝ))) ≤
          ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hP1 :=
    mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_simpleRegularGraph
      d hd hpar hdegree
  have hA :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hP1, hA, hrect] with n hP1 hA hrect
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  let B : ℝ :=
    (2 * (i.2.1.1 : ℝ) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
        ((d n).descFactorial 3 : ℕ) *
        ∑ j ∈ Finset.range i.2.1.1,
          mckayWormaldLemma35S n (d n) i.2.1.1 j +
      8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
      2 * (d n : ℝ) *
        (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
  let U : ℝ := (n : ℝ) * B
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hP1' := hP1 i hi hiell hit
  have hP1'' :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ U := by
    simpa only [B, U] using hP1'
  have hA' := hA i hi hpos hiell hit
  have hendpoint :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le
      i hiell hit hcard hA' U hP1''
  simpa only [B, U] using hendpoint

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
same lower bound on the averaged number of forward d-switchings holds with the geometric profile
bound of `mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_geometricS_prefix`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_of_geometricS_prefix
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let B : ℝ :=
          (2 * (i.2.1.1 : ℝ) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
              ((d n).descFactorial 3 : ℕ) *
              (1 + 2 * ((2 : ℝ) * (i.2.1.1 : ℝ) * (d n : ℝ) ^ 2 /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))) +
            8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
              mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
            2 * (d n : ℝ) *
              (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
        let U : ℝ := (n : ℝ) * B
        let L : ℝ := (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) - U / 2
        4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
                2 * (L + 2 * (i.2.1.1 : ℝ))) ≤
          ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hP1 :=
    mckayWormaldSelectors_eventually_normalizedP1Profile_le_of_geometricS_prefix
      d hd hpar hdegree
  have hA :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hP1, hA, hrect] with n hP1 hA hrect
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  let B : ℝ :=
    (2 * (i.2.1.1 : ℝ) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
        ((d n).descFactorial 3 : ℕ) *
        (1 + 2 * ((2 : ℝ) * (i.2.1.1 : ℝ) * (d n : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))) +
      8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
      2 * (d n : ℝ) *
        (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
  let U : ℝ := (n : ℝ) * B
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hP1' := hP1 i hi hpos hiell hit
  have hP1'' :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤ U := by
    simpa only [B, U, add_assoc] using hP1'
  have hA' := hA i hi hpos hiell hit
  have hendpoint :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le
      i hiell hit hcard hA' U hP1''
  simpa only [B, U] using hendpoint

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the ratio
`|class i| / |class (i with δ - 1)|` times the lower bound on the averaged number of forward
d-switchings (with the profile bound `U = n P`) is at most
`M₀ - (4T - 4B - 1536 (δ - 1)² (d - 2)(d - 3) - 4R²)`. The right side comes from the reverse
switching count, with the factorial-moment correction of the reverse `Y₄` term bounded by
`mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le`. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_mul_normalizedP1ProfileEndpoint_le_sharpY4_signed
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let P : ℝ :=
          (2 * (i.2.1.1 : ℝ) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
              ((d n).descFactorial 3 : ℕ) *
              ∑ j ∈ Finset.range i.2.1.1,
                mckayWormaldLemma35S n (d n) i.2.1.1 j +
            8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
              mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
            2 * (d n : ℝ) *
              (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
        let U : ℝ := (n : ℝ) * P
        let L : ℝ := (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) - U / 2
        let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i))
        let T : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2) *
          (n * d n * (d n - 1))
        let B : ℕ :=
          n * d n * (d n - 1) * (d n * (d n - 1)) +
            8 * (n * d n * (d n - 1)) * (d n) ^ 2 +
            2 * (2 * i.1.1) * (d n * (d n - 1)) *
              (n * d n * (d n - 1)) +
            6 * (2 * i.1.1) * (d n) * (n * d n * (d n - 1)) +
            8 * (i.2.1.1 - 1) *
              (n * d n * (d n - 1))
        let R : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2)
        let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (C : ℝ)) *
          (4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
                2 * (L + 2 * (i.2.1.1 : ℝ)))) ≤
          (M₀ : ℝ) -
            (4 * (T : ℝ) - 4 * (B : ℝ) -
              1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
                ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
              4 * (R : ℝ) ^ 2) := by
  have hendpoint :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_of_normalizedP1Profile_le_of_simpleRegularGraph
      d hd hpar hdegree
  have hfactor :=
    mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hforward :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hendpoint, hfactor, hrect, hforward] with
    n hendpoint hfactor hrect hforward
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  let P : ℝ :=
    (2 * (i.2.1.1 : ℝ) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
        ((d n).descFactorial 3 : ℕ) *
        ∑ j ∈ Finset.range i.2.1.1,
          mckayWormaldLemma35S n (d n) i.2.1.1 j +
      8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
      2 * (d n : ℝ) *
        (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
  let U : ℝ := (n : ℝ) * P
  let L : ℝ := (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) - U / 2
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2) *
    (n * d n * (d n - 1))
  let B : ℕ :=
    n * d n * (d n - 1) * (d n * (d n - 1)) +
      8 * (n * d n * (d n - 1)) * (d n) ^ 2 +
      2 * (2 * i.1.1) * (d n * (d n - 1)) *
        (n * d n * (d n - 1)) +
      6 * (2 * i.1.1) * (d n) * (n * d n * (d n - 1)) +
      8 * (i.2.1.1 - 1) *
        (n * d n * (d n - 1))
  let A : ℕ := Fintype.card
    (mckayWormaldDSwitchingOrderedSameCellPair n (d n))
  let M₄ : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2)
  let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
  let A₀ : ℕ := mckayWormaldDSwitching_cleanAveragedForwardEndpoint i
  let D₀ : ℝ :=
    4 * (i.2.1.1 : ℝ) *
          (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
          (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d n : ℝ) * (n * d n : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
            2 * (L + 2 * (i.2.1.1 : ℝ)))
  let Uraw : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2)
  let Uupper : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              i.2.1.1 0)) := by
      exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0 = i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, hit]
    rw [← hindex]
    exact hclassFixed
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    have hpredBound :
        ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) ≤
          mckayWormaldN2 n (d n) := by
      simp only [mckayWormaldClassIndexDoublePred]
      omega
    have hpredell :
        ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hiell
    have hpredtriple :
        ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hit
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              (i.2.1.1 - 1) 0)) := by
      exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0 =
          mckayWormaldClassIndexDoublePred i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex,
            mckayWormaldClassIndexDoublePred,
            Nat.min_eq_left
              (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex,
            mckayWormaldClassIndexDoublePred, hit]
    rw [← hindex]
    exact hclassFixed
  have hA :
      0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i :=
    hforward i hi hpos hiell hit
  have hD : D₀ ≤
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    have h := hendpoint i hi hpos hiell hit
    dsimp only at h
    change D₀ ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) at h
    exact h
  have hraw :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_mul_lowerEndpoint_le_rawY4_signed
      i hpos hcard hpred hiell hit hA L hD
  dsimp only at hraw
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) * D₀ ≤ Uraw at hraw
  have hfactor' := hfactor i hi hiell hit
  dsimp only at hfactor'
  change 8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) ≤
    1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
      ((d n : ℝ) - 2) * ((d n : ℝ) - 3) at hfactor'
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) * D₀ ≤ Uupper
  calc
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (C : ℝ)) * D₀ ≤ Uraw := hraw
    _ ≤ Uupper := by linarith

end
end
end Games.FeigeKilian
