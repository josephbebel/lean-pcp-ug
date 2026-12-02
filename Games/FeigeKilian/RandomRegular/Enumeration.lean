import Games.FeigeKilian.RandomRegular.Transfer
import Games.FeigeKilian.McKayWormald.Summation.SignedDeltaAggregate
import Games.FeigeKilian.McKayWormald.Summation.DeltaFold
import Games.FeigeKilian.McKayWormald.ClassNormalization
import Games.FeigeKilian.McKayWormald.Forward.PaperScale
import Games.FeigeKilian.McKayWormald.Truncation.CarrierScale
import Games.FeigeKilian.McKayWormald.Truncation.OutsideN123Scale
import Games.FeigeKilian.McKayWormald.Summation.OuterRatio

/-!
# Feige–Kilian: simple random regular graphs of fixed even degree

This module proves the asymptotic probability that a uniform configuration pairing is simple, and
from it the enumeration of simple regular graphs used in Section 5.1 of Feige–Kilian. For degrees
`4 ≤ d(n) = o(√n)` with `n d(n)` even,

`P(simple) = exp ((1 - d²) / 4 - d³ / (12 n) + O(d² / n))`

(`simplePairingProbability_mckayWormald_additive_remainder`). This is the regular case of
McKay–Wormald's asymptotic enumeration of graphs by degree sequence (their Lemma 5.1), in the form
quoted by Ben-Shimon–Krivelevich. For a fixed even degree `d ≥ 4` it gives
`P(simple) → exp ((1 - d²) / 4)` and the enumeration ratio
`#{simple d-regular graphs on Fin n} · (d!)^n / (nd - 1)!! → exp ((1 - d²) / 4)`
(`simpleRegularGraph_enumeration_ratio_tendsto_exp_fixed_even_degree`).

The proof follows McKay–Wormald. Pairings with restricted multiplicities are grouped into classes
by their numbers `ℓ` of loops, `δ` of double links and `t` of triple links. Switching arguments
bound the ratios of adjacent class sizes; folding these ratios through the factorial series over
`t`, `ℓ` (at fixed `δ`) and then over `δ` gives the two-sided bound of McKay–Wormald Eq. (5) for
the class mass in the cutoff rectangle `ℓ ≤ N₁`, `δ ≤ N₂`, `t ≤ N₃`
(`mckayWormaldSelectorClassRatioSum_paper_sandwich`). The mass outside the rectangle and the
excluded multiplicities cost only `O(d² / n)` in the exponent.

## Main results

* `simplePairingProbability_mckayWormald_moment_remainder`: the simplicity probability in terms
  of the regular specialization of the moment exponent of McKay–Wormald Lemma 5.1.
* `simplePairingProbability_mckayWormald_additive_remainder`: the explicit exponent
  `(1 - d²) / 4 - d³ / (12 n) + O(d² / n)`.
* `simplePairingProbability_tendsto_exp_fixed_even_degree` and
  `simpleRegularGraph_enumeration_ratio_tendsto_exp_fixed_even_degree`: the fixed-degree limits.
* `eventually_exists_expanding_simple_regular_graph_of_fixed_even_degree`: a vanishing
  configuration-model bad mass yields small-set expanding simple `d`-regular graphs.

## References

* B. D. McKay, N. C. Wormald, *Asymptotic enumeration by degree sequence of graphs with degrees
  `o(n^{1/2})`*.
* S. Ben-Shimon, M. Krivelevich, *Random regular graphs of non-constant degree: distribution of
  edges and applications*.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped BigOperators
open scoped Topology

/-- The exponent of McKay–Wormald Lemma 5.1, specialized to a `d`-regular degree sequence on `n`
vertices. With `M = n d`, `M₂ = n d (d - 1)` and `M₃ = n d (d - 1)(d - 2)` it is
`-M₂/(2M) - M₂²/(4M²) - M₂²M₃/(2M⁴) + M₂⁴/(4M⁵) + M₃²/(6M³)`. -/
def mckayWormaldRegularMomentExponent (n d : ℕ) : ℝ :=
  let M : ℝ := (n : ℝ) * (d : ℝ)
  let M2 : ℝ := M * ((d : ℝ) - 1)
  let M3 : ℝ := M * ((d : ℝ) - 1) * ((d : ℝ) - 2)
  (-M2 / (2 * M) - M2 ^ 2 / (4 * M ^ 2) -
      M2 ^ 2 * M3 / (2 * M ^ 4) + M2 ^ 4 / (4 * M ^ 5) +
      M3 ^ 2 / (6 * M ^ 3))

/-- The lower-order part `(6d³ - 10d² + 6d - 1) / (12 n d)` of the regular moment exponent, left
after extracting `(1 - d²)/4 - d³/(12 n)`. -/
def mckayWormaldRegularMomentCorrection (n d : ℕ) : ℝ :=
  (6 * (d : ℝ) ^ 3 - 10 * (d : ℝ) ^ 2 + 6 * (d : ℝ) - 1) /
    (12 * (n : ℝ) * (d : ℝ))

/-- The regular moment exponent equals `(1 - d²)/4 - d³/(12 n)` plus
`mckayWormaldRegularMomentCorrection n d`. -/
theorem mckayWormaldRegularMomentExponent_eq_target_add_correction
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    mckayWormaldRegularMomentExponent n d =
      (1 - (d : ℝ) ^ 2) / 4 - (d : ℝ) ^ 3 / (12 * (n : ℝ)) +
        mckayWormaldRegularMomentCorrection n d := by
  dsimp [mckayWormaldRegularMomentExponent,
    mckayWormaldRegularMomentCorrection]
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by
    exact_mod_cast hd
  field_simp [ne_of_gt hnR, ne_of_gt hdR]
  ring

/-- The lower-order part of the regular moment exponent is `O(d² / n)` when `d ≥ 4`. -/
theorem mckayWormaldRegularMomentCorrection_isBigO
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n) :
    (fun n : ℕ => mckayWormaldRegularMomentCorrection n (d n)) =O[atTop]
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d n := by
    exact_mod_cast hdn
  have hdp : (0 : ℝ) < d n := by
    linarith
  have hnum : 0 ≤
      6 * (d n : ℝ) ^ 3 - 10 * (d n : ℝ) ^ 2 +
        6 * (d n : ℝ) - 1 := by
    nlinarith
  have hden : (0 : ℝ) < 12 * (n : ℝ) * (d n : ℝ) := by
    positivity
  dsimp [mckayWormaldRegularMomentCorrection]
  rw [abs_div, abs_of_nonneg hnum, abs_of_pos hden,
    abs_div, abs_of_nonneg (sq_nonneg (d n : ℝ)),
    abs_of_pos hnR]
  field_simp [ne_of_gt hnR, ne_of_gt hdp]
  nlinarith

/-- The leading factor `M₂² / (4 δ M²)` of the adjacent double-link class ratio in McKay–Wormald
Lemma 4.4, specialized to a `d`-regular degree sequence; it equals `(d - 1)² / (4 δ)`
(`mckayWormaldRegularLemma44LeadingTerm_eq`). -/
def mckayWormaldRegularLemma44LeadingTerm (n d delta : ℕ) : ℝ :=
  let M : ℝ := (n : ℝ) * (d : ℝ)
  let M2 : ℝ := M * ((d : ℝ) - 1)
  M2 ^ 2 / (4 * (delta : ℝ) * M ^ 2)

theorem mckayWormaldRegularLemma44LeadingTerm_eq
    {n d delta : ℕ} (hn : 0 < n) (hd : 0 < d) (hdelta : 0 < delta) :
    mckayWormaldRegularLemma44LeadingTerm n d delta =
      ((d : ℝ) - 1) ^ 2 / (4 * (delta : ℝ)) := by
  dsimp [mckayWormaldRegularLemma44LeadingTerm]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdeltaR : (0 : ℝ) < delta := by exact_mod_cast hdelta
  field_simp [ne_of_gt hnR, ne_of_gt hdR, ne_of_gt hdeltaR]

/-- The relative correction of the adjacent double-link class ratio in McKay–Wormald Lemma 4.4,
specialized to a `d`-regular degree sequence:
`4M₃/M² + 8δ/M - M₃²/(M M₂²) - 2M₂²/M³ - 16 δ M₃/M₂²`. It is affine in `δ`. -/
def mckayWormaldRegularLemma44RelativeCorrection (n d delta : ℕ) : ℝ :=
  let M : ℝ := (n : ℝ) * (d : ℝ)
  let M2 : ℝ := M * ((d : ℝ) - 1)
  let M3 : ℝ := M * ((d : ℝ) - 1) * ((d : ℝ) - 2)
  4 * M3 / M ^ 2 + 8 * (delta : ℝ) / M -
    M3 ^ 2 / (M * M2 ^ 2) - 2 * M2 ^ 2 / M ^ 3 -
    16 * (delta : ℝ) * M3 / M2 ^ 2

theorem mckayWormaldRegularLemma44RelativeCorrection_eq_explicit
    {n d delta : ℕ} (hn : 0 < n) (hd : 1 < d) :
    mckayWormaldRegularLemma44RelativeCorrection n d delta =
      (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2 + 8 * (delta : ℝ)) /
          ((n : ℝ) * (d : ℝ))) -
        16 * (delta : ℝ) * ((d : ℝ) - 2) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by
  dsimp [mckayWormaldRegularLemma44RelativeCorrection]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  field_simp [ne_of_gt hnR, ne_of_gt hd0, ne_of_gt hdm1]
  ring

/-- The factorial series `∑_{k ≤ m} a^k / k! · (1 + R(n, d, k))`, with `R` the regular Lemma 4.4
relative correction, splits exactly into a constant multiple of `∑_{k ≤ m} a^k / k!` plus a
multiple of `a ∑_{k < m} a^k / k!`, because `R` is affine in `k`. -/
theorem mckayWormaldRegularLemma44_factorial_correction_fold
    {n d m : ℕ} (hn : 0 < n) (hd : 1 < d) (a : ℝ) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (1 + mckayWormaldRegularLemma44RelativeCorrection n d k)) =
      (1 + ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) /
          ((n : ℝ) * (d : ℝ))) *
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) +
      (8 / ((n : ℝ) * (d : ℝ)) -
          16 * ((d : ℝ) - 2) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        a *
        (∑ k ∈ Finset.range m,
          a ^ k / (Nat.factorial k : ℝ)) := by
  let A : ℝ := ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) /
      ((n : ℝ) * (d : ℝ))
  let B : ℝ := 8 / ((n : ℝ) * (d : ℝ)) -
      16 * ((d : ℝ) - 2) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
  have hpoint : ∀ k : ℕ,
      1 + mckayWormaldRegularLemma44RelativeCorrection n d k =
        1 + A + B * (k : ℝ) := by
    intro k
    rw [mckayWormaldRegularLemma44RelativeCorrection_eq_explicit hn hd]
    dsimp [A, B]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (1 : ℝ) < d := by exact_mod_cast hd
    field_simp [ne_of_gt hnR, ne_of_gt (show (0 : ℝ) < d by linarith),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) - 1 by linarith)]
    ring
  have hconstant :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) * (1 + A)) =
        (1 + A) *
          (∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)) := by
    rw [← Finset.sum_mul]
    ring
  have hlinear :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) * (B * (k : ℝ))) =
        B * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
    calc
      (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (B * (k : ℝ))) =
          ∑ k ∈ Finset.range (m + 1),
            B * ((k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = B * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
        rw [Finset.mul_sum]
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + mckayWormaldRegularLemma44RelativeCorrection n d k)) =
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (1 + A + B * (k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hpoint k]
    _ = (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (1 + A)) +
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * (B * (k : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring_nf
    _ = (1 + A) *
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) +
        B * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) * a ^ k / (Nat.factorial k : ℝ)) := by
      rw [hconstant, hlinear]
    _ = _ := by
      rw [mckayWormald_factorial_first_moment]
      dsimp [A, B]
      ring

/-- At `a = (d - 1)² / 4`, the factorial correction fold becomes
`(1 - (d - 2)² / (n d)) ∑_{k ≤ m} a^k / k!` minus an explicit multiple of the last term
`a^m / m!`, the factorial tail estimated separately. -/
theorem mckayWormaldRegularLemma44_factorial_correction_fold_main_scale
    {n d m : ℕ} (hn : 0 < n) (hd : 1 < d) :
    (∑ k ∈ Finset.range (m + 1),
      (((d : ℝ) - 1) ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) *
        (1 + mckayWormaldRegularLemma44RelativeCorrection n d k)) =
      (1 - ((d : ℝ) - 2) ^ 2 / ((n : ℝ) * (d : ℝ))) *
        (∑ k ∈ Finset.range (m + 1),
          (((d : ℝ) - 1) ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) -
      (8 / ((n : ℝ) * (d : ℝ)) -
          16 * ((d : ℝ) - 2) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        (((d : ℝ) - 1) ^ 2 / 4) *
        ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) := by
  let a : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let A : ℝ := ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) /
      ((n : ℝ) * (d : ℝ))
  let B : ℝ := 8 / ((n : ℝ) * (d : ℝ)) -
      16 * ((d : ℝ) - 2) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
  have hfold := mckayWormaldRegularLemma44_factorial_correction_fold
    (n := n) (d := d) (m := m) hn hd a
  have hsum :
      a * (∑ k ∈ Finset.range m, a ^ k / (Nat.factorial k : ℝ)) =
        a * (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) -
          a * (a ^ m / (Nat.factorial m : ℝ)) := by
    rw [Finset.sum_range_succ]
    ring
  have hcoef : 1 + A + B * a =
      1 - ((d : ℝ) - 2) ^ 2 / ((n : ℝ) * (d : ℝ)) := by
    dsimp [A, B, a]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (1 : ℝ) < d := by exact_mod_cast hd
    field_simp [ne_of_gt hnR, ne_of_gt (show (0 : ℝ) < d by linarith),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) - 1 by linarith)]
    ring
  have hrearr :
      (1 + A) * (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) +
        B * a * (∑ k ∈ Finset.range m,
          a ^ k / (Nat.factorial k : ℝ)) =
      (1 + A + B * a) * (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) -
        B * a * (a ^ m / (Nat.factorial m : ℝ)) := by
    calc
      (1 + A) * (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) +
          B * a * (∑ k ∈ Finset.range m,
            a ^ k / (Nat.factorial k : ℝ)) =
          (1 + A) * (∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)) +
            B * (a * (∑ k ∈ Finset.range m,
              a ^ k / (Nat.factorial k : ℝ))) := by ring
      _ = (1 + A) * (∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)) +
            B * (a * (∑ k ∈ Finset.range (m + 1),
              a ^ k / (Nat.factorial k : ℝ)) -
              a * (a ^ m / (Nat.factorial m : ℝ))) := by rw [hsum]
      _ = _ := by ring
  dsimp [a, A, B] at hfold hcoef hrearr ⊢
  rw [hfold, hrearr, hcoef]

/-- If `(d - 2)² ≤ n d / 2`, then `x = (d - 2)² / (n d)` satisfies
`-2 x ≤ log (1 - x) ≤ 0`. This bounds the logarithm of the main-scale factor of
`mckayWormaldRegularLemma44_factorial_correction_fold_main_scale` by `O(d² / n)`. -/
theorem mckayWormaldRegularLemma44_main_scale_log_bound
    {n d : ℕ} (hn : 0 < n) (hd : 1 < d)
    (hsmall :
      ((d : ℝ) - 2) ^ 2 ≤ ((n : ℝ) * (d : ℝ)) / 2) :
    -2 * (((d : ℝ) - 2) ^ 2 / ((n : ℝ) * (d : ℝ))) ≤
        Real.log (1 - ((d : ℝ) - 2) ^ 2 / ((n : ℝ) * (d : ℝ))) ∧
      Real.log (1 - ((d : ℝ) - 2) ^ 2 / ((n : ℝ) * (d : ℝ))) ≤ 0 := by
  let x : ℝ := ((d : ℝ) - 2) ^ 2 / ((n : ℝ) * (d : ℝ))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hden : (0 : ℝ) < (n : ℝ) * (d : ℝ) := mul_pos hnR hdR
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hxhalf : x ≤ 1 / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hden).2
    nlinarith [hsmall]
  have harg : 0 < 1 - x := by linarith
  have harg_le : 1 - x ≤ 1 := by linarith
  have hlog_upper : Real.log (1 - x) ≤ 0 :=
    Real.log_nonpos (le_of_lt harg) harg_le
  have hlog_inv := Real.log_le_sub_one_of_pos (show 0 < (1 - x)⁻¹ by positivity)
  have hinv_identity : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [ne_of_gt harg]
    ring
  rw [Real.log_inv] at hlog_inv
  rw [hinv_identity] at hlog_inv
  have hfrac : x / (1 - x) ≤ 2 * x := by
    apply (div_le_iff₀ harg).2
    nlinarith
  have hlog_lower : -2 * x ≤ Real.log (1 - x) := by
    linarith
  dsimp [x] at hlog_lower hlog_upper ⊢
  exact ⟨hlog_lower, hlog_upper⟩

/-- For `4 ≤ d(n) = o(√n)`, `log (1 - (d - 2)² / (n d))` is eventually equal to a sequence that
is `O(d² / n)`. The hypothesis `d = o(√n)` makes the smallness condition of
`mckayWormaldRegularLemma44_main_scale_log_bound` hold eventually. -/
theorem mckayWormaldRegularLemma44_main_scale_log_remainder_isBigO
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        r n = Real.log (1 - ((d n : ℝ) - 2) ^ 2 /
          ((n : ℝ) * (d n : ℝ))) := by
  have hterm : Tendsto
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hsquare := hdegree.pow (n := 2) (by norm_num)
    have hratio : Tendsto
        (fun n : ℕ =>
          (d n : ℝ) ^ 2 / (Real.sqrt (n : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using hsquare.tendsto_div_nhds_zero
    apply hratio.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [Real.sq_sqrt hn0]
  have hbound : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ 2 / (n : ℝ) ≤ 2 := by
    exact ((tendsto_order.1 hterm).2 (2 : ℝ) (by norm_num)).mono
      (fun n h => h.le)
  refine ⟨fun n => Real.log (1 - ((d n : ℝ) - 2) ^ 2 /
      ((n : ℝ) * (d n : ℝ))), ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [hd, hbound, eventually_gt_atTop (0 : ℕ)] with n hdn hb hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
    have hdpos : (0 : ℝ) < d n := by linarith
    have hsmall :
        ((d n : ℝ) - 2) ^ 2 ≤ ((n : ℝ) * (d n : ℝ)) / 2 := by
      have hbn := (div_le_iff₀ hnR).mp hb
      nlinarith
    have hd1 : 1 < d n := by omega
    have hlog := mckayWormaldRegularLemma44_main_scale_log_bound
      (n := n) (d := d n) hn hd1 hsmall
    have hxle :
        ((d n : ℝ) - 2) ^ 2 / ((n : ℝ) * (d n : ℝ)) ≤
          (d n : ℝ) ^ 2 / (n : ℝ) := by
      have hden : (0 : ℝ) < (n : ℝ) * (d n : ℝ) := mul_pos hnR hdpos
      have hnum : ((d n : ℝ) - 2) ^ 2 ≤ (d n : ℝ) ^ 3 := by
        nlinarith
      have hrewrite :
          (d n : ℝ) ^ 2 / (n : ℝ) =
            (d n : ℝ) ^ 3 / ((n : ℝ) * (d n : ℝ)) := by
        field_simp [ne_of_gt hnR, ne_of_gt hdpos]
      rw [hrewrite]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
    have hlog_nonpos : Real.log
        (1 - ((d n : ℝ) - 2) ^ 2 /
          ((n : ℝ) * (d n : ℝ))) ≤ 0 := hlog.2
    have habs :
        ‖Real.log (1 - ((d n : ℝ) - 2) ^ 2 /
          ((n : ℝ) * (d n : ℝ)))‖ ≤
          2 * ‖(d n : ℝ) ^ 2 / (n : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [hlog.1, hxle]
    exact habs
  · filter_upwards [] with n
    rfl

/-- The factorial series with a cumulative correction,
`∑_{k ≤ m} a^k / k! · (1 + ∑_{j < k} R(n, d, j + 1))`, evaluated exactly. Since `R` is affine,
the inner sum is quadratic in `k`, and the first and second factorial moments of the truncated
exponential series give the closed form. -/
theorem mckayWormaldRegularLemma44_cumulative_correction_fold
    {n d m : ℕ} (hn : 0 < n) (hd : 1 < d) (a : ℝ) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (1 + ∑ j ∈ Finset.range k,
          mckayWormaldRegularLemma44RelativeCorrection n d (j + 1))) =
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ)) +
      ((((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) /
          ((n : ℝ) * (d : ℝ))) +
        (8 / ((n : ℝ) * (d : ℝ)) -
          16 * ((d : ℝ) - 2) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) / 2) *
        a * (∑ k ∈ Finset.range m,
          a ^ k / (Nat.factorial k : ℝ)) +
      (8 / ((n : ℝ) * (d : ℝ)) -
          16 * ((d : ℝ) - 2) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) / 2 *
        (a ^ 2 * (∑ k ∈ Finset.range (m - 1),
          a ^ k / (Nat.factorial k : ℝ)) +
          a * (∑ k ∈ Finset.range m,
            a ^ k / (Nat.factorial k : ℝ))) := by
  let A : ℝ := ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) /
    ((n : ℝ) * (d : ℝ))
  let B : ℝ := 8 / ((n : ℝ) * (d : ℝ)) -
    16 * ((d : ℝ) - 2) /
      ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
  have hpoint : ∀ j : ℕ,
      mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) =
        A + B * ((j : ℝ) + 1) := by
    intro j
    rw [mckayWormaldRegularLemma44RelativeCorrection_eq_explicit hn hd]
    dsimp [A, B]
    push_cast
    ring
  have hprefix : ∀ k : ℕ,
      (∑ j ∈ Finset.range k,
        mckayWormaldRegularLemma44RelativeCorrection n d (j + 1)) =
        (A + B / 2) * (k : ℝ) + (B / 2) * (k : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, hpoint k]
        push_cast
        ring_nf
  have hquadratic :=
    mckayWormald_factorial_quadratic_correction_fold
      a (A + B / 2) (B / 2) m
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + ∑ j ∈ Finset.range k,
            mckayWormaldRegularLemma44RelativeCorrection n d (j + 1))) =
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            (1 + (A + B / 2) * (k : ℝ) +
              (B / 2) * (k : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hprefix k]
      ring
    _ = _ := by
      dsimp [A, B] at hquadratic
      exact hquadratic

/-- The algebraic identity behind the comparison of the two averaged switching counts in
McKay–Wormald Lemma 4.4: the quotient `M₂² (1 - β + ε_r) / (4 d M² (1 - α + ε_f))` equals
`M₂² / (4 d M²)` times `1 + α - β` plus an explicit residual. Here `α` and `β` are the forward
and reverse corrections and `ε_f`, `ε_r` the corresponding error terms, which are not bounded
here. -/
theorem mckayWormaldLemma44_ratio_fold_identity
    {M M2 d : ℝ} (hM : 0 < M) (hM2 : 0 < M2) (hd : 0 < d)
    (alpha beta epsilon_f epsilon_r : ℝ)
    (hden : 1 - alpha + epsilon_f ≠ 0) :
    (M2 ^ 2 * (1 - beta + epsilon_r)) /
        (4 * d * M ^ 2 * (1 - alpha + epsilon_f)) =
      M2 ^ 2 / (4 * d * M ^ 2) *
        (1 + alpha - beta +
          (alpha * (alpha - beta) + epsilon_r -
            (1 + alpha - beta) * epsilon_f) /
            (1 - alpha + epsilon_f)) := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hM20 : M2 ≠ 0 := ne_of_gt hM2
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp [hM0, hM20, hd0, hden]
  ring

/-- The quotient identity `mckayWormaldLemma44_ratio_fold_identity` applied to the reverse
numerator with the paper's error constants and the exact forward upper count
`mckayWormaldDSwitching_actualForwardUpperEndpoint`. The difference `α - β` is identified with
the regular Lemma 4.4 correction; the two error terms remain explicit. -/
theorem mckayWormaldLemma44_paperScaleLowerRatio_fold
    {n d k N2 : ℕ} (hn : 0 < n) (hd : 1 < d) (hk : 0 < k)
    (hactual :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k ≠ 0) :
    let M : ℝ := ((n * d : ℕ) : ℝ)
    let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
    let alpha : ℝ :=
      4 * (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)) /
          (((n * d : ℕ) : ℝ) ^ 2) +
        8 * (k : ℝ) / ((n * d : ℕ) : ℝ)
    let beta : ℝ :=
      (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2) /
          (((n * d : ℕ) : ℝ) *
            (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) +
        2 * (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) /
          (((n * d : ℕ) : ℝ) ^ 3) +
        16 * (k : ℝ) * (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)) /
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)
    let epsilon_f : ℝ :=
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k /
          (4 * (k : ℝ) * M ^ 2) - (1 - alpha)
    let epsilon_r : ℝ :=
      mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
          M2 ^ 2 - (1 - beta)
    mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
        mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k =
      M2 ^ 2 / (4 * (k : ℝ) * M ^ 2) *
        (1 + alpha - beta +
          (alpha * (alpha - beta) + epsilon_r -
            (1 + alpha - beta) * epsilon_f) /
            (1 - alpha + epsilon_f)) := by
  let M : ℝ := ((n * d : ℕ) : ℝ)
  let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
  let alpha : ℝ :=
    4 * (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)) /
        (((n * d : ℕ) : ℝ) ^ 2) +
      8 * (k : ℝ) / ((n * d : ℕ) : ℝ)
  let beta : ℝ :=
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2) /
        (((n * d : ℕ) : ℝ) *
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) +
      2 * (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) /
        (((n * d : ℕ) : ℝ) ^ 3) +
      16 * (k : ℝ) * (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)) /
        (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)
  let epsilon_f : ℝ :=
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k /
        (4 * (k : ℝ) * M ^ 2) - (1 - alpha)
  let epsilon_r : ℝ :=
    mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
        M2 ^ 2 - (1 - beta)
  change mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k =
    M2 ^ 2 / (4 * (k : ℝ) * M ^ 2) *
      (1 + alpha - beta +
        (alpha * (alpha - beta) + epsilon_r -
          (1 + alpha - beta) * epsilon_f) /
          (1 - alpha + epsilon_f))
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hdm1 : 0 < d - 1 := by omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hn (by omega : 0 < d)) hdm1
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlead : 0 < 4 * (k : ℝ) * M ^ 2 := by positivity
  have hrev :
      mckayWormaldDSwitching_reversePaperScaleNumerator n d k =
        M2 ^ 2 * (1 - beta + epsilon_r) := by
    change mckayWormaldDSwitching_reversePaperScaleNumerator n d k =
      M2 ^ 2 * (1 - beta +
        (mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
          M2 ^ 2 - (1 - beta)))
    field_simp [ne_of_gt hM2]
    ring
  have hfor :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k =
        4 * (k : ℝ) * M ^ 2 * (1 - alpha + epsilon_f) := by
    change mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k =
      4 * (k : ℝ) * M ^ 2 *
        (1 - alpha +
          (mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k /
            (4 * (k : ℝ) * M ^ 2) - (1 - alpha)))
    field_simp [ne_of_gt hlead]
    ring
  have hden : 1 - alpha + epsilon_f ≠ 0 := by
    intro hz
    apply hactual
    rw [hfor, hz]
    ring
  have hcorr :
      alpha - beta = mckayWormaldRegularLemma44RelativeCorrection n d k := by
    dsimp [alpha, beta]
    rw [mckayWormaldRegularLemma44RelativeCorrection_eq_explicit hn hd]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)]
    field_simp [ne_of_gt hnR, ne_of_gt hd0, ne_of_gt hdm1]
    ring
  calc
    mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
        mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 k =
      (M2 ^ 2 * (1 - beta + epsilon_r)) /
        (4 * (k : ℝ) * M ^ 2 * (1 - alpha + epsilon_f)) := by
          rw [hrev, hfor]
    _ = M2 ^ 2 / (4 * (k : ℝ) * M ^ 2) *
        (1 + alpha - beta +
          (alpha * (alpha - beta) + epsilon_r -
            (1 + alpha - beta) * epsilon_f) /
            (1 - alpha + epsilon_f)) :=
      mckayWormaldLemma44_ratio_fold_identity hM hM2 hkR
        alpha beta epsilon_f epsilon_r hden

/-- A lower bound for the normalized adjacent double-link class ratio in McKay–Wormald Lemma 4.4,
at a single class with `0 < δ ≤ N₂`, under explicit size conditions on `n` relative to `d` and
`N₂`. The forward error is used only to bound the denominator from above and the reverse error
only to bound the numerator from below. -/
theorem mckayWormaldDSwitching_paperScale_lower_ratio_normalized
    {n d N2 delta : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2)
    (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hpar : 2 ∣ n * d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hactual :
      0 < mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta) :
    let N : ℝ := n
    let D : ℝ := d
    let K : ℝ := delta
    let M : ℝ := N * D
    let M2 : ℝ := N * D * (D - 1)
    let M3 : ℝ := N * D * (D - 1) * (D - 2)
    let S : ℝ := D ^ 2 + K
    let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
    let beta : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
        16 * K * M3 / M2 ^ 2
    mckayWormaldDSwitching_reversePaperScaleNumerator n d delta /
        mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta ≥
      M2 ^ 2 / (4 * K * M ^ 2) *
        (1 + alpha - beta -
          200000000000000 * (S / M2)) := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let M : ℝ := N * D
  let M2 : ℝ := N * D * (D - 1)
  let M3 : ℝ := N * D * (D - 1) * (D - 2)
  let S : ℝ := D ^ 2 + K
  let Q : ℝ := (N2 + d + 2 : ℕ)
  let X : ℝ := (D - 1) * (D - 2)
  let T : ℝ := X / M
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let beta : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
  let epsilon_f : ℝ :=
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
        (4 * K * M ^ 2) - (1 - alpha)
  let epsilon_r : ℝ :=
    mckayWormaldDSwitching_reversePaperScaleNumerator n d delta /
        M2 ^ 2 - (1 - beta)
  dsimp only
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hD1 : 0 < D - 1 := by linarith
  have hD2 : 0 ≤ D - 2 := by linarith
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hdelta
  have hM : 0 < M := by positivity
  have hM2 : 0 < M2 := by positivity
  have hlead : 0 < 4 * K * M ^ 2 := by positivity
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have hQscale : 10240 * Q ≤ N := by
    dsimp [Q, N]
    exact_mod_cast hscale
  have hKN : 10240 * K ≤ N := by
    dsimp [N, K]
    exact_mod_cast (show 10240 * delta ≤ n by
      calc
        10240 * delta ≤ 10240 * (N2 + d + 2) := by
          exact Nat.mul_le_mul_left 10240 (by omega)
        _ ≤ n := hscale)
  have hquadR : 1024 * D ^ 2 ≤ N := by
    dsimp [N, D]
    exact hquad
  have hAlphaEq :
      alpha =
        4 * ((D - 1) * (D - 2)) / (N * D) + 8 * K / (N * D) := by
    dsimp [alpha]
    field_simp [ne_of_gt hM]
    ring
  have hSmall :=
    mckayWormaldRegularPaperScale_corrections_small
      hN hD4 hquadR hKN
  have haSmall : alpha ≤ (1 / 512 : ℝ) := by
    rw [hAlphaEq]
    exact hSmall.1
  have hAlphaSq0 :=
    mckayWormaldRegularPaperScale_alpha_sq_le_error
      hN hD4 hK hquadR hKN
  have hAlphaSq : alpha ^ 2 ≤ 4 * (S / M2) := by
    rw [hAlphaEq]
    simpa [S, M2] using hAlphaSq0
  have ha : 0 ≤ alpha := by
    rw [hAlphaEq]
    have hX : 0 ≤ (D - 1) * (D - 2) :=
      mul_nonneg (le_of_lt hD1) hD2
    exact add_nonneg
      (div_nonneg (by positivity) (by positivity))
      (div_nonneg (by positivity) (by positivity))
  have hbeta2raw :=
    mckayWormaldRegularPaperScale_beta_le_two_alpha
      hN hD4 hK
  have hbeta2 : beta ≤ 2 * alpha := by
    simpa [beta, M3, M2, M] using hbeta2raw
  have hbeta : 0 ≤ beta := by
    dsimp [beta]
    positivity
  have hTsmall0 :=
    mckayWormaldRegularPaperScale_error_fraction_le
      hN hD4 hquadR hKN
  have hTsmall : S / M2 ≤ (1 / 1024 : ℝ) := by
    simpa [S, M2] using hTsmall0
  have hnum : beta + 36 * (S / M2) ≤ (1 / 2 : ℝ) := by
    nlinarith [hbeta2, haSmall, hTsmall]
  have hab : alpha * beta ≤ 8 * (S / M2) := by
    have hmul := mul_le_mul_of_nonneg_left hbeta2 ha
    nlinarith [hAlphaSq, hmul]
  have hforward0 :=
    mckayWormaldDSwitching_actualForwardUpperEndpoint_forwardEpsilon_le
      (n := n) (d := d) (N2 := N2) (delta := delta)
      hn hd hdelta hdeltaN2 hscale hpar
  dsimp only at hforward0
  have hforward : epsilon_f ≤
      16 * K ^ 2 / M ^ 2 +
        32 * K * ((D - 1) * (D - 2)) / M ^ 2 +
        4 * (3072 * K / N ^ 2 + 104 * D / N ^ 2 +
          (((D - 1) * (D - 2)) / M) * (320 * D / N)) +
        16 * D ^ 4 / M ^ 2 * (1 + 960 * Q / N) +
        4 * D ^ 4 / M ^ 2 := by
    simpa [epsilon_f, N, D, K, Q, M, X, T, M3, alpha,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)] using hforward0
  have hforwardBound :=
    mckayWormaldRegularPaperScale_forward_epsilon_le_error
      hN hD4 hK hQ hquadR hKN hQscale
  have heps : epsilon_f ≤ 100000000000000 * (S / M2) := by
    calc
      epsilon_f ≤
          16 * K ^ 2 / M ^ 2 +
            32 * K * ((D - 1) * (D - 2)) / M ^ 2 +
            4 * (3072 * K / N ^ 2 + 104 * D / N ^ 2 +
              (((D - 1) * (D - 2)) / M) * (320 * D / N)) +
            16 * D ^ 4 / M ^ 2 *
              (1 + 960 * Q / N) +
            4 * D ^ 4 / M ^ 2 := hforward
      _ ≤ 100000000000000 * (S / M2) := by
        simpa [S, M2, M] using hforwardBound
  have hkN : delta ≤ n := by omega
  have hreverse0 :=
    mckayWormaldDSwitching_reversePaperScale_epsilon_ge
      hn hd hdelta hkN
  have hreverse : epsilon_r ≥ (-36 : ℝ) * (S / M2) := by
    dsimp [epsilon_r, N, D, K, M, M2, M3, S, beta]
    have h := hreverse0
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)] at h
    convert h using 1 <;> ring
  have hfor :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta =
        4 * K * M ^ 2 * (1 - alpha + epsilon_f) := by
    dsimp [epsilon_f]
    field_simp [ne_of_gt hlead]
    ring
  have hden : 0 < 1 - alpha + epsilon_f := by
    have hprod : 0 < (4 * K * M ^ 2) * (1 - alpha + epsilon_f) := by
      rw [← hfor]
      exact hactual
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact h.2
    · exfalso
      linarith [hlead, h.1]
  have hquot :=
    mckayWormaldSignedQuotient_lower_bound
      hbeta (by positivity : 0 ≤ S / M2) haSmall hnum hab hden heps hreverse
  have hfold :=
    mckayWormaldLemma44_paperScaleLowerRatio_fold
      (n := n) (d := d) (k := delta) (N2 := N2)
      hn (by omega) hdelta (ne_of_gt hactual)
  have hfold' :
      mckayWormaldDSwitching_reversePaperScaleNumerator n d delta /
          mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta =
        M2 ^ 2 / (4 * K * M ^ 2) *
          (1 + alpha - beta +
            (alpha * (alpha - beta) + epsilon_r -
              (1 + alpha - beta) * epsilon_f) /
              (1 - alpha + epsilon_f)) := by
    simpa [N, D, K, M, M2, M3, alpha, beta, epsilon_f, epsilon_r,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)] using hfold
  have hnormalized :
      (1 - beta + epsilon_r) / (1 - alpha + epsilon_f) =
        1 + alpha - beta +
          (alpha * (alpha - beta) + epsilon_r -
            (1 + alpha - beta) * epsilon_f) /
            (1 - alpha + epsilon_f) := by
    field_simp [ne_of_gt hden]
    ring
  have hleadRatio : 0 ≤ M2 ^ 2 / (4 * K * M ^ 2) := by positivity
  calc
    M2 ^ 2 / (4 * K * M ^ 2) *
          (1 + alpha - beta - 200000000000000 * (S / M2)) ≤
        M2 ^ 2 / (4 * K * M ^ 2) *
          ((1 - beta + epsilon_r) / (1 - alpha + epsilon_f)) := by
      exact mul_le_mul_of_nonneg_left hquot hleadRatio
    _ = mckayWormaldDSwitching_reversePaperScaleNumerator n d delta /
        mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta := by
      rw [hnormalized]
      exact hfold'.symm

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually every class with no loops, no triple
links and `0 < δ ≤ N₂` satisfies the lower bound of
`mckayWormaldDSwitching_paperScale_lower_ratio_normalized` on the ratio
`|C(0, δ, 0)| / |C(0, δ - 1, 0)|`. The forward count is positive because it bounds the positive
number of valid switchings from above. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_ge_paperScale_normalized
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
        let P := mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)
        let C : ℝ := Fintype.card P
        let M : ℝ := (n * d n : ℕ)
        let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
        let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
        let S : ℝ := (d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)
        let alpha : ℝ := 4 * M3 / M ^ 2 +
          8 * (i.2.1.1 : ℝ) / M
        let beta : ℝ :=
          M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
            16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2
        M2 ^ 2 / (4 * (i.2.1.1 : ℝ) * M ^ 2) *
            (1 + alpha - beta - 200000000000000 * (S / M2)) ≤
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C := by
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hcards :=
    mckayWormaldSelectors_eventually_reverseY234_class_cards_pos
      d hd hpar hdegree
  have hforwardEvent :=
    mckayWormaldSelectors_eventually_forwardClassAggregate_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hupper :=
    mckayWormaldSelectors_eventually_forwardValidLabelClassAggregate_div_class_le_of_scale
      d hd hpar hdegree
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  filter_upwards [hscale, hcards, hforwardEvent, hupper, hquad, hd, hpar] with
    n hscale hcards hforwardEvent hupper hquad hdn hparn
  have hn : 0 < n := by omega
  intro i hi hpos hiell hit
  rcases hcards i hi hpos hiell hit with ⟨hcard, hpred⟩
  have hforward := hforwardEvent i hi hpos hiell hit
  have hscale_i :
      10240 * (i.2.1.1 + d n + 2) ≤ n := by
    omega
  have hU := hupper i hi hpos hiell hit
  change
    (((∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
      mckayWormaldDSwitching_actualForwardUpperEndpoint
        n (d n) (mckayWormaldN2 n (d n)) i.2.1.1 at hU
  have hsum : 0 <
      ((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) := by
    exact_mod_cast hforward
  have hcardR :
      0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have havgpos : 0 <
      ((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
    div_pos hsum hcardR
  have hactual :
      0 < mckayWormaldDSwitching_actualForwardUpperEndpoint
        n (d n) (mckayWormaldN2 n (d n)) i.2.1.1 :=
    lt_of_lt_of_le havgpos hU
  have hfinite :=
    mckayWormaldDSwitching_paperScale_lower_ratio_normalized
      (n := n) (d := d n) (N2 := mckayWormaldN2 n (d n))
      (delta := i.2.1.1) hn hdn hpos hi hscale hparn
      (hquad := hquad)
      hactual
  have hratio :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_paperScale_of_forwardAverageUpperBound
      i hn hdn hpos hiell hit hscale_i hcard hpred hforward
      (mckayWormaldDSwitching_actualForwardUpperEndpoint
        n (d n) (mckayWormaldN2 n (d n)) i.2.1.1) hU
  dsimp only at hfinite
  have hchain := hfinite.trans hratio
  dsimp only at hchain ⊢
  simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d n),
    Nat.cast_sub (by omega : 2 ≤ d n), Nat.cast_one, Nat.cast_ofNat] using hchain

/-- The two-sided bound on the adjacent double-link class ratio `|C(0, δ, 0)| / |C(0, δ - 1, 0)|`,
eventually for all `0 < δ ≤ N₂`. Both sides contain the correction `α - β` and differ only in
their explicit error constants. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_bracket_paperScale_normalized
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
        let P := mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)
        let C : ℝ := Fintype.card P
        let M : ℝ := (n * d n : ℕ)
        let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
        let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
        let S : ℝ := (d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)
        let alpha : ℝ := 4 * M3 / M ^ 2 +
          8 * (i.2.1.1 : ℝ) / M
        let beta : ℝ :=
          M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
            16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2
        M2 ^ 2 / (4 * (i.2.1.1 : ℝ) * M ^ 2) *
            (1 + alpha - beta - 200000000000000 * (S / M2)) ≤
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C ∧
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C ≤
          M2 ^ 2 / (4 * (i.2.1.1 : ℝ) * M ^ 2) *
            (1 + alpha - beta + 100000000000000 * (S / M2)) := by
  have hlower :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_ge_paperScale_normalized
      d hd hpar hdegree
  have hupper :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_paperScale_normalized
      d hd hpar hdegree
  filter_upwards [hlower, hupper] with n hlower hupper
  intro i hi hpos hiell hit
  dsimp only
  exact ⟨hlower i hi hpos hiell hit, hupper i hi hpos hiell hit⟩

set_option maxHeartbeats 2400000 in
/-- Given lower and upper bounds `lower j ≤ |C(0, j + 1, 0)| / |C(0, j, 0)| ≤ upper j` for `j < D`
on a rectangle of nonempty classes, the normalized sum `∑_{m ≤ D} |C(0, m, 0)| / |C(0, 0, 0)|`
lies between `∑_{m ≤ D} ∏_{j < m} lower j` and `∑_{m ≤ D} ∏_{j < m} upper j`. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_sandwich_of_adjacent_bounds
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (lower upper : ℕ → ℝ)
    (hlower : ∀ j < D,
      lower j ≤
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ))
    (hupper : ∀ j < D,
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        upper j)
    (hlower_nonneg : ∀ j < D, 0 ≤ lower j)
    (hupper_nonneg : ∀ j < D, 0 ≤ upper j) :
    (∑ m ∈ Finset.range (D + 1),
      ∏ j ∈ Finset.range m, lower j) ≤
        ∑ delta ∈ Finset.range (D + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ∧
      (∑ delta ∈ Finset.range (D + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
        ∑ m ∈ Finset.range (D + 1),
          ∏ j ∈ Finset.range m, upper j := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  have hcard' : ∀ j ≤ D, 0 < classMass j := by
    intro j hj
    dsimp [classMass, idx]
    exact_mod_cast hcard 0 (by omega) j hj 0 (by omega)
  have hchain : ∀ m ≤ D,
      (∏ j ∈ Finset.range m, lower j) ≤ classMass m / classMass 0 ∧
        classMass m / classMass 0 ≤ ∏ j ∈ Finset.range m, upper j := by
    intro m hm
    have h :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := m) classMass lower upper
        (fun j hj => hcard' j (by omega))
        (fun j hj => by
          have hjD : j < D := by omega
          simpa [classMass, idx] using hlower j hjD)
        (fun j hj => by
          have hjD : j < D := by omega
          simpa [classMass, idx] using hupper j hjD)
        (fun j hj => by
          have hjD : j < D := by omega
          exact hlower_nonneg j hjD)
        (fun j hj => by
          have hjD : j < D := by omega
          exact hupper_nonneg j hjD)
    exact h
  constructor
  · have hsum :
        (∑ m ∈ Finset.range (D + 1),
          ∏ j ∈ Finset.range m, lower j) ≤
          ∑ m ∈ Finset.range (D + 1), classMass m / classMass 0 := by
      apply Finset.sum_le_sum
      intro m hm
      have hmle : m ≤ D := by
        have hmlt : m < D + 1 := Finset.mem_range.mp hm
        omega
      exact (hchain m hmle).1
    simpa only [classMass, idx] using hsum

  · have hsum :
        (∑ m ∈ Finset.range (D + 1), classMass m / classMass 0) ≤
          ∑ m ∈ Finset.range (D + 1),
            ∏ j ∈ Finset.range m, upper j := by
      apply Finset.sum_le_sum
      intro m hm
      have hmle : m ≤ D := by
        have hmlt : m < D + 1 := Finset.mem_range.mp hm
        omega
      exact (hchain m hmle).2
    simpa only [classMass, idx] using hsum

set_option maxHeartbeats 2400000 in
/-- The weighted version of
`mckayWormald_fixedRectangle_class_ratio_sum_sandwich_of_adjacent_bounds`: with a nonnegative
weight `w δ` on each `δ ≤ D`, the weighted normalized class sum lies between the weighted sums of
the products of the lower and the upper adjacent bounds. -/
theorem mckayWormald_fixedRectangle_weighted_class_ratio_sum_sandwich_of_adjacent_bounds
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (weight : ℕ → ℝ)
    (hweight : ∀ delta ≤ D, 0 ≤ weight delta)
    (lower upper : ℕ → ℝ)
    (hlower : ∀ j < D,
      lower j ≤
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ))
    (hupper : ∀ j < D,
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        upper j)
    (hlower_nonneg : ∀ j < D, 0 ≤ lower j)
    (hupper_nonneg : ∀ j < D, 0 ≤ upper j) :
    (∑ m ∈ Finset.range (D + 1),
      (∏ j ∈ Finset.range m, lower j) * weight m) ≤
        ∑ delta ∈ Finset.range (D + 1),
          ((Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
            weight delta ∧
      (∑ delta ∈ Finset.range (D + 1),
          ((Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
            weight delta) ≤
        ∑ m ∈ Finset.range (D + 1),
          (∏ j ∈ Finset.range m, upper j) * weight m := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  have hcard' : ∀ j ≤ D, 0 < classMass j := by
    intro j hj
    dsimp [classMass, idx]
    exact_mod_cast hcard 0 (by omega) j hj 0 (by omega)
  have hchain : ∀ m ≤ D,
      (∏ j ∈ Finset.range m, lower j) ≤ classMass m / classMass 0 ∧
        classMass m / classMass 0 ≤ ∏ j ∈ Finset.range m, upper j := by
    intro m hm
    have h :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := m) classMass lower upper
        (fun j hj => hcard' j (by omega))
        (fun j hj => by
          have hjD : j < D := by omega
          simpa [classMass, idx] using hlower j hjD)
        (fun j hj => by
          have hjD : j < D := by omega
          simpa [classMass, idx] using hupper j hjD)
        (fun j hj => by
          have hjD : j < D := by omega
          exact hlower_nonneg j hjD)
        (fun j hj => by
          have hjD : j < D := by omega
          exact hupper_nonneg j hjD)
    exact h
  constructor
  · apply Finset.sum_le_sum
    intro m hm
    have hmle : m ≤ D := by
      have hmlt : m < D + 1 := Finset.mem_range.mp hm
      omega
    exact mul_le_mul_of_nonneg_right (hchain m hmle).1 (hweight m hmle)
  · apply Finset.sum_le_sum
    intro m hm
    have hmle : m ≤ D := by
      have hmlt : m < D + 1 := Finset.mem_range.mp hm
      omega
    exact mul_le_mul_of_nonneg_right (hchain m hmle).2 (hweight m hmle)
/-- The normalized correction factor of the signed `δ` lower bound at index `j`:
`((nd)² - (nd / (d - 1)) (3d³ + 9d² - 25d + 32 + (24d - 32)(j + 1))) / (nd - 4(j + 1))²`. -/
def mckayWormaldSignedEndpointAffineCorrection (n d j : ℕ) : ℝ :=
  ((((n * d : ℕ) : ℝ)^2
    - (((n * d : ℕ) : ℝ) / ((d : ℝ) - 1)) *
      (3 * (d : ℝ)^3 + 9 * (d : ℝ)^2 - 25 * (d : ℝ) + 32
        + (24 * (d : ℝ) - 32) * ((j + 1 : ℕ) : ℝ))) /
    (((n * d : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ))^2)

/-- `mckayWormaldSignedEndpointAffineCorrection n d j - 1` in closed form, when
`4 (j + 1) < n d`. -/
theorem mckayWormaldSignedEndpointAffineCorrection_sub_one
    {n d j : ℕ} (hd : 2 ≤ d)
    (hres : 4 * (j + 1) < n * d) :
    mckayWormaldSignedEndpointAffineCorrection n d j - 1 =
      (8 * ((n * d : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) -
        16 * ((j + 1 : ℕ) : ℝ)^2 -
        (((n * d : ℕ) : ℝ) / ((d : ℝ) - 1)) *
          (3 * (d : ℝ)^3 + 9 * (d : ℝ)^2 - 25 * (d : ℝ) + 32 +
            (24 * (d : ℝ) - 32) * ((j + 1 : ℕ) : ℝ))) /
        (((n * d : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ))^2 := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 1 < d by omega)
  have hdne : (d : ℝ) - 1 ≠ 0 := by
    linarith
  have hresR : (4 : ℝ) * ((j + 1 : ℕ) : ℝ) <
      ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hres
  have hden : ((n * d : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ) ≠ 0 := by
    linarith
  have hden' : ((n * d : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) * 4 ≠ 0 := by
    intro h
    apply hden
    linarith
  dsimp [mckayWormaldSignedEndpointAffineCorrection]
  field_simp [hdne, hden']
  ring

/-- The real inequality behind `mckayWormaldSignedEndpointAffineCorrection_bound_of_budget`: if
`10240 D (K + D + 2) ≤ N` and `D ≥ 4`, the displayed correction minus one has absolute value at
most `1 / 2`. -/
theorem mckayWormald_affine_correction_sub_one_bound
    {N D K : ℝ} (hD : 4 ≤ D) (hK : 0 ≤ K)
    (hscale : 10240 * D * (K + D + 2) ≤ N) :
    |(8 * N * K - 16 * K ^ 2 -
        (N / (D - 1)) *
          (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
            (24 * D - 32) * K)) /
      (N - 4 * K) ^ 2| ≤ 1 / 2 := by
  have hD0 : 0 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hDm1 : 0 < D - 1 := by linarith
  have hN0 : 0 ≤ N := by
    have hscale0 : 0 ≤ 10240 * D * (K + D + 2) := by positivity
    linarith
  have hNpos : 0 < N := by
    have hscale_pos : 0 < 10240 * D * (K + D + 2) := by positivity
    linarith
  have hD2 : 4 * D ≤ D ^ 2 := by
    nlinarith [mul_nonneg hD0 (sub_nonneg.mpr hD)]
  have hD3 : 4 * D ^ 2 ≤ D ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hD)]
  have hQ :
      |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
          (24 * D - 32) * K| ≤
        16 * D ^ 3 + 32 * D * K := by
    have hA :
        |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32| ≤ 16 * D ^ 3 := by
      rw [abs_le]
      constructor <;> nlinarith [hD2, hD3]
    have hB : |24 * D - 32| ≤ 32 * D := by
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
          (24 * D - 32) * K| ≤
          |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32| +
            |(24 * D - 32) * K| := by
              exact abs_add_le _ _
      _ = |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32| +
            |24 * D - 32| * |K| := by rw [abs_mul]
      _ ≤ 16 * D ^ 3 + 32 * D * K := by
        rw [abs_of_nonneg hK]
        exact add_le_add hA (mul_le_mul_of_nonneg_right hB hK)
  have hratio : N / (D - 1) ≤ 2 * N / D := by
    apply (div_le_div_iff₀ hDm1 hDpos).2
    nlinarith [hN0]
  have hratio0 : 0 ≤ N / (D - 1) := div_nonneg hN0 (le_of_lt hDm1)
  have hQ0 : 0 ≤ 16 * D ^ 3 + 32 * D * K := by positivity
  have hQterm :
      N / (D - 1) * |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
          (24 * D - 32) * K| ≤
        32 * N * D ^ 2 + 64 * N * K := by
    calc
      N / (D - 1) * |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
          (24 * D - 32) * K| ≤
          N / (D - 1) * (16 * D ^ 3 + 32 * D * K) :=
        mul_le_mul_of_nonneg_left hQ hratio0
      _ ≤ (2 * N / D) * (16 * D ^ 3 + 32 * D * K) :=
        mul_le_mul_of_nonneg_right hratio hQ0
      _ = 32 * N * D ^ 2 + 64 * N * K := by
        field_simp [ne_of_gt hDpos]
        ring_nf
  have hnum :
      |8 * N * K - 16 * K ^ 2 -
          (N / (D - 1)) *
            (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
              (24 * D - 32) * K)| ≤
        72 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 := by
    calc
      |8 * N * K - 16 * K ^ 2 -
          (N / (D - 1)) *
            (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
              (24 * D - 32) * K)| ≤
          |8 * N * K - 16 * K ^ 2| +
            |(N / (D - 1)) *
              (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
                (24 * D - 32) * K)| := by
          exact abs_sub (8 * N * K - 16 * K ^ 2)
            ((N / (D - 1)) *
              (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
                (24 * D - 32) * K))
      _ ≤
          (|8 * N * K| + |16 * K ^ 2|) +
            |(N / (D - 1)) *
              (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
                (24 * D - 32) * K)| := by
          exact add_le_add_left (abs_sub (8 * N * K) (16 * K ^ 2)) _
      _ =
          8 * N * K + 16 * K ^ 2 +
            N / (D - 1) *
              |3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
                (24 * D - 32) * K| := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_mul, abs_div, abs_of_nonneg hN0, abs_of_pos hDm1]
      _ ≤ 72 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 := by
          nlinarith [hQterm]
  have hNK : 40960 * K ≤ N := by
    have hDK : 4 * K ≤ D * K := by
      exact mul_le_mul_of_nonneg_right hD hK
    nlinarith [hscale, hDK]
  have hD2scale : 10240 * D ^ 2 ≤ N := by
    have hinside : D ≤ K + D + 2 := by linarith
    have hbase' := mul_le_mul_of_nonneg_left hinside hD0
    nlinarith [hscale, hbase']
  have h8K : 8 * K ≤ N := by nlinarith [hNK]
  have hhalf : N / 2 ≤ N - 4 * K := by nlinarith [h8K]
  have hdenpos : 0 < N - 4 * K := by nlinarith [hhalf, hNpos]
  have hdenSq : N ^ 2 / 4 ≤ (N - 4 * K) ^ 2 := by
    have hsq :
        (N / 2) ^ 2 ≤ (N - 4 * K) ^ 2 :=
      (sq_le_sq₀ (by positivity) (le_of_lt hdenpos)).2 hhalf
    nlinarith [hsq]
  have h1 : 40960 * N * K ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hNK hN0
    nlinarith [h]
  have h2 : 10240 * N * D ^ 2 ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hD2scale hN0
    nlinarith [h]
  have h3 : 256 * K ^ 2 ≤ N ^ 2 := by
    have hK16 : 16 * K ≤ N := by nlinarith [hNK]
    have h := (sq_le_sq₀ (by positivity) hN0).2 hK16
    nlinarith [h]
  have hnumscale :
      72 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 ≤ N ^ 2 / 8 := by
    nlinarith [h1, h2, h3]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hdenpos)]
  apply (div_le_iff₀ (sq_pos_of_pos hdenpos)).2
  calc
    |8 * N * K - 16 * K ^ 2 -
        (N / (D - 1)) *
          (3 * D ^ 3 + 9 * D ^ 2 - 25 * D + 32 +
            (24 * D - 32) * K)| ≤
        72 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 := hnum
    _ ≤ N ^ 2 / 8 := hnumscale
    _ ≤ 1 / 2 * (N - 4 * K) ^ 2 := by nlinarith [hdenSq]

/-- If `10240 (m + d + 2) ≤ n`, `d ≥ 4` and `j < m`, then
`|mckayWormaldSignedEndpointAffineCorrection n d j - 1| ≤ 1 / 2`. -/
theorem mckayWormaldSignedEndpointAffineCorrection_bound_of_budget
    {n d m j : ℕ} (hd : 4 ≤ d)
    (hscale : 10240 * (m + d + 2) ≤ n) (hj : j < m) :
    |mckayWormaldSignedEndpointAffineCorrection n d j - 1| ≤ 1 / 2 := by
  have hjle : j + 1 ≤ m := by omega
  have h4j : 4 * (j + 1) < n := by omega
  have hnd : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
  have hres : 4 * (j + 1) < n * d := lt_of_lt_of_le h4j hnd
  rw [mckayWormaldSignedEndpointAffineCorrection_sub_one (by omega) hres]
  have hD : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
  have hscaleR :
      10240 * (d : ℝ) *
          (((j + 1 : ℕ) : ℝ) + (d : ℝ) + 2) ≤
        ((n * d : ℕ) : ℝ) := by
    have hscaleR' :
        10240 * (((j + 1 : ℕ) : ℝ) + (d : ℝ) + 2) ≤ (n : ℝ) := by
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hjle
      have hsR : (10240 : ℝ) * ((m : ℝ) + (d : ℝ) + 2) ≤ (n : ℝ) := by
        exact_mod_cast hscale
      nlinarith
    have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hscaleR' hdR
    norm_num [Nat.cast_mul] at hmul ⊢
    nlinarith [hmul]
  exact mckayWormald_affine_correction_sub_one_bound hD hK hscaleR

/-- If `|u_j| ≤ 1 / 2` for all `j ∈ s`, then
`exp (∑ (u_j - 2 u_j²)) ≤ ∏ (1 + u_j) ≤ exp (∑ u_j)`. The signed first moment `∑ u_j` is kept and
only the quadratic remainder is bounded. -/
theorem mckayWormald_finset_prod_one_add_log_linearization
    {s : Finset ℕ} {u : ℕ → ℝ}
    (hu : ∀ j ∈ s, |u j| ≤ 1 / 2) :
    Real.exp
        (∑ j ∈ s, (u j - 2 * (u j) ^ 2)) ≤
        ∏ j ∈ s, (1 + u j) ∧
      (∏ j ∈ s, (1 + u j)) ≤
        Real.exp (∑ j ∈ s, u j) := by
  have hpos : ∀ j ∈ s, 0 < 1 + u j := by
    intro j hj
    have habs := (abs_le.mp (hu j hj)).1
    linarith
  have hprodpos : 0 < ∏ j ∈ s, (1 + u j) := by
    exact Finset.prod_pos (fun j hj => hpos j hj)
  have hlog_lower_point :
      ∀ j ∈ s, u j - 2 * (u j) ^ 2 ≤
        Real.log (1 + u j) := by
    intro j hj
    have hplus := hpos j hj
    have habs := abs_le.mp (hu j hj)
    have hlog_inv := Real.log_le_sub_one_of_pos
      (show 0 < (1 + u j)⁻¹ by positivity)
    have hinv_identity :
        1 - (1 + u j)⁻¹ = u j / (1 + u j) := by
      field_simp [ne_of_gt hplus]
      ring
    rw [Real.log_inv] at hlog_inv
    have hlog_from_inv :
        1 - (1 + u j)⁻¹ ≤ Real.log (1 + u j) := by
      linarith
    rw [hinv_identity] at hlog_from_inv
    have hfactor : u j - 2 * (u j) ^ 2 ≤ u j / (1 + u j) := by
      apply (le_div_iff₀ hplus).2
      have hnonneg :
          0 ≤ (u j) ^ 2 * (1 + 2 * u j) := by
        apply mul_nonneg (sq_nonneg _)
        linarith
      nlinarith
    exact hfactor.trans hlog_from_inv
  have hlog_upper_point :
      ∀ j ∈ s, Real.log (1 + u j) ≤ u j := by
    intro j hj
    have hlog := Real.log_le_sub_one_of_pos (hpos j hj)
    linarith
  have hlogprod :
      Real.log (∏ j ∈ s, (1 + u j)) =
        ∑ j ∈ s, Real.log (1 + u j) := by
    exact Real.log_prod (fun j hj => ne_of_gt (hpos j hj))
  have hlog_lower :
      (∑ j ∈ s, (u j - 2 * (u j) ^ 2)) ≤
        Real.log (∏ j ∈ s, (1 + u j)) := by
    rw [hlogprod]
    exact Finset.sum_le_sum (fun j hj => hlog_lower_point j hj)
  have hlog_upper :
      Real.log (∏ j ∈ s, (1 + u j)) ≤
        ∑ j ∈ s, u j := by
    rw [hlogprod]
    exact Finset.sum_le_sum (fun j hj => hlog_upper_point j hj)
  constructor
  · calc
      Real.exp (∑ j ∈ s, (u j - 2 * (u j) ^ 2)) ≤
          Real.exp (Real.log (∏ j ∈ s, (1 + u j))) :=
        (Real.exp_le_exp).2 hlog_lower
      _ = ∏ j ∈ s, (1 + u j) := Real.exp_log hprodpos
  · calc
      ∏ j ∈ s, (1 + u j) =
          Real.exp (Real.log (∏ j ∈ s, (1 + u j))) :=
        (Real.exp_log hprodpos).symm
      _ ≤ Real.exp (∑ j ∈ s, u j) :=
        (Real.exp_le_exp).2 hlog_upper

/-- `mckayWormald_finset_prod_one_add_log_linearization` applied to the factors
`mckayWormaldSignedEndpointAffineCorrection n d j` for `j < m`, assuming each lies within `1 / 2`
of `1`. The signed first moment of the corrections is kept. -/
theorem mckayWormald_signedEndpoint_prefix_product_log_linearization
    {n d m : ℕ} (hd : 2 ≤ d)
    (hres : ∀ j < m, 4 * (j + 1) < n * d)
    (hu : ∀ j ∈ Finset.range m,
      |mckayWormaldSignedEndpointAffineCorrection n d j - 1| ≤ 1 / 2) :
    let u : ℕ → ℝ :=
      fun j => mckayWormaldSignedEndpointAffineCorrection n d j - 1
    Real.exp (∑ j ∈ Finset.range m, (u j - 2 * (u j) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ∧
      (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ≤
        Real.exp (∑ j ∈ Finset.range m, u j) := by
  let f : ℕ → ℝ := fun j => mckayWormaldSignedEndpointAffineCorrection n d j
  let u : ℕ → ℝ := fun j => f j - 1
  dsimp only
  have hu' : ∀ j ∈ Finset.range m, |u j| ≤ 1 / 2 := by
    intro j hj
    dsimp [u, f]
    exact hu j hj
  have hwindow :=
    mckayWormald_finset_prod_one_add_log_linearization
      (s := Finset.range m) (u := u) hu'
  have hprod :
      (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m, f j) := by
    simpa [f, mckayWormaldSignedEndpointAffineCorrection] using
      (mckayWormaldDSwitching_signedEndpoint_prefix_product_eq_factorial_mul_affine_correction
        (n := n) (d := d) (m := m) hd hres)
  have hnormal :
      (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m, (1 + u j)) := by
    rw [hprod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    dsimp [u]
    ring
  have hprefactor :
      0 < (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) := by
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast (show 1 < d by omega)
    have hfact : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    positivity
  have ha : 0 < (((d : ℝ) - 1) ^ 2 / 4) ^ m := by
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hratio :
      (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) =
        ∏ j ∈ Finset.range m, (1 + u j) := by
    rw [hnormal]
    field_simp [ne_of_gt hprefactor, ne_of_gt ha]
  rw [hratio]
  exact hwindow

/-- The product bound of `mckayWormald_signedEndpoint_prefix_product_log_linearization` under the
size condition `10240 (m + d + 2) ≤ n`, which implies its hypotheses. -/
theorem mckayWormald_signedEndpoint_prefix_product_log_linearization_of_budget
    {n d m : ℕ} (hd : 4 ≤ d)
    (hscale : 10240 * (m + d + 2) ≤ n) :
    let u : ℕ → ℝ :=
      fun j => mckayWormaldSignedEndpointAffineCorrection n d j - 1
    Real.exp (∑ j ∈ Finset.range m, (u j - 2 * (u j) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ∧
      (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ≤
        Real.exp (∑ j ∈ Finset.range m, u j) := by
  apply mckayWormald_signedEndpoint_prefix_product_log_linearization
    (hd := by omega)
  · intro j hj
    have h4j : 4 * (j + 1) < n := by omega
    have hnd : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
    exact lt_of_lt_of_le h4j hnd
  · intro j hj
    exact mckayWormaldSignedEndpointAffineCorrection_bound_of_budget
      hd hscale (Finset.mem_range.mp hj)

set_option maxHeartbeats 2400000 in
/-- The product over `j < m` of the reverse lower bounds
`mckayWormaldDSwitching_cleanReversePaperScaleEndpoint` at double-link counts `j + 1` equals
`((d - 1)² / 4)^m / m!` times the product of the normalized corrections
`mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection n d (j + 1)`. -/
theorem mckayWormald_cleanReversePaperScaleEndpoint_prefix_product_eq_factorial_mul_normalizedCorrection
    {n d m : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hcoord : ∀ j < m, (idx (j + 1)).2.1.1 = j + 1)
    (hdelta : ∀ j < m, 0 < (idx (j + 1)).2.1.1)
    (hres : ∀ j < m, 4 * (idx (j + 1)).2.1.1 < n * d) :
    (∏ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
            n d (j + 1)) := by
  let a : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let f : ℕ → ℝ := fun j =>
    mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection n d (j + 1)
  have hfactor :
      (∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j) =
        a ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, f j :=
    mckayWormald_prod_const_div_succ_mul a f m
  have hpoint : ∀ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1)) =
        a / ((j + 1 : ℕ) : ℝ) * f j := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hnorm :=
      mckayWormaldDSwitching_cleanReversePaperScaleEndpoint_normalized_eq
        (idx (j + 1)) hn hd (hdelta j hjm) (hres j hjm)
    have hcoord' := hcoord j hjm
    have hcoordR : ((idx (j + 1)).2.1.1 : ℝ) =
        ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcoord j hjm
    have hnorm' :
        mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1)) *
            (4 * ((j + 1 : ℕ) : ℝ)) / ((d : ℝ) - 1) ^ 2 =
          f j := by
      simpa [f, hcoord', hcoordR] using hnorm
    change mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1)) =
      a / ((j + 1 : ℕ) : ℝ) * f j
    rw [← hnorm']
    dsimp [a]
    field_simp [ne_of_gt (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) - 1 by
        have hd1 : (1 : ℝ) < (d : ℝ) := by
          exact_mod_cast (show 1 < d by omega)
        linarith)]
  calc
    (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) =
        ∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hpoint j hj
    _ = a ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, f j := hfactor
    _ = _ := by rfl

set_option maxHeartbeats 2400000 in
/-- The real inequality behind
`mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection_sub_one_bound_of_budget`: if
`10240 D (K + D + 2) ≤ N` and `D ≥ 4`, the normalized reverse correction (with its term affine in
`K - 1`) lies within `1 / 2` of `1`. -/
theorem mckayWormald_paperScale_normalized_correction_sub_one_bound
    {N D K : ℝ} (hD : 4 ≤ D) (hK : 0 ≤ K)
    (hscale : 10240 * D * (K + D + 2) ≤ N) :
    |(N ^ 2 -
        (N / (D - 1)) *
          (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
            16 * (K - 1) * (D - 1)) +
        4 * (K - 1) * D ^ 2) /
      (N - 4 * K) ^ 2 - 1| ≤ 1 / 2 := by
  have hD0 : 0 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hDm1 : 0 < D - 1 := by linarith
  have hDminus : 0 ≤ D - 1 := by linarith
  have hN0 : 0 ≤ N := by
    have hscale0 : 0 ≤ 10240 * D * (K + D + 2) := by positivity
    linarith
  have hNpos : 0 < N := by
    have hscale_pos : 0 < 10240 * D * (K + D + 2) := by positivity
    linarith
  have hD2 : 4 * D ≤ D ^ 2 := by
    nlinarith [mul_nonneg hD0 (sub_nonneg.mpr hD)]
  have hD3 : 4 * D ^ 2 ≤ D ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hD)]
  have hbase :
      |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4| ≤ 8 * D ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hD2, hD3]
  have hKminus : |K - 1| ≤ K + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hterm :
      |16 * (K - 1) * (D - 1)| ≤ 16 * (K + 1) * D := by
    calc
      |16 * (K - 1) * (D - 1)| =
          |16 * (K - 1)| * |D - 1| := abs_mul _ _
      _ = 16 * |K - 1| * (D - 1) := by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num),
          abs_of_nonneg hDminus]
      _ ≤ 16 * (K + 1) * (D - 1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKminus (by norm_num)) hDminus
      _ ≤ 16 * (K + 1) * D := by
        gcongr
        linarith
  have hB :
      |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
          16 * (K - 1) * (D - 1)| ≤
        16 * D ^ 3 + 32 * D * (K + 1) := by
    calc
      |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
          16 * (K - 1) * (D - 1)| ≤
          |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4| +
            |16 * (K - 1) * (D - 1)| := by
              exact abs_add_le _ _
      _ ≤ 8 * D ^ 3 + 16 * (K + 1) * D := add_le_add hbase hterm
      _ ≤ 16 * D ^ 3 + 32 * D * (K + 1) := by
        nlinarith [hD0, hK]
  have hratio : N / (D - 1) ≤ 2 * N / D := by
    apply (div_le_div_iff₀ hDm1 hDpos).2
    nlinarith [hN0]
  have hratio0 : 0 ≤ N / (D - 1) := div_nonneg hN0 (le_of_lt hDm1)
  have hB0 : 0 ≤ 16 * D ^ 3 + 32 * D * (K + 1) := by positivity
  have hQterm :
      N / (D - 1) *
          |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
            16 * (K - 1) * (D - 1)| ≤
        32 * N * D ^ 2 + 64 * N * (K + 1) := by
    calc
      N / (D - 1) *
          |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
            16 * (K - 1) * (D - 1)| ≤
          N / (D - 1) * (16 * D ^ 3 + 32 * D * (K + 1)) :=
        mul_le_mul_of_nonneg_left hB hratio0
      _ ≤ (2 * N / D) * (16 * D ^ 3 + 32 * D * (K + 1)) :=
        mul_le_mul_of_nonneg_right hratio hB0
      _ = 32 * N * D ^ 2 + 64 * N * (K + 1) := by
        field_simp [ne_of_gt hDpos]
        ring
  have hC :
      |4 * (K - 1) * D ^ 2| ≤ 4 * (K + 1) * D ^ 2 := by
    calc
      |4 * (K - 1) * D ^ 2| =
          |4 * (K - 1)| * |D ^ 2| := abs_mul _ _
      _ = 4 * |K - 1| * D ^ 2 := by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
          abs_of_nonneg (sq_nonneg D)]
      _ ≤ 4 * (K + 1) * D ^ 2 := by
        gcongr
  have hA :
      |8 * N * K - 16 * K ^ 2| ≤ 8 * N * K + 16 * K ^ 2 := by
    calc
      |8 * N * K - 16 * K ^ 2| ≤ |8 * N * K| + |16 * K ^ 2| :=
        abs_sub _ _
      _ = 8 * N * K + 16 * K ^ 2 := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hnum :
      |8 * N * K - 16 * K ^ 2 -
          (N / (D - 1)) *
            (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
              16 * (K - 1) * (D - 1)) +
          4 * (K - 1) * D ^ 2| ≤
        76 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 + 68 * N := by
    calc
      |8 * N * K - 16 * K ^ 2 -
          (N / (D - 1)) *
            (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
              16 * (K - 1) * (D - 1)) +
          4 * (K - 1) * D ^ 2| ≤
          |8 * N * K - 16 * K ^ 2 -
            (N / (D - 1)) *
              (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
                16 * (K - 1) * (D - 1))| +
            |4 * (K - 1) * D ^ 2| := by
              exact abs_add_le _ _
      _ ≤
          (|8 * N * K - 16 * K ^ 2| +
            |(N / (D - 1)) *
              (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
                16 * (K - 1) * (D - 1))|) +
            |4 * (K - 1) * D ^ 2| := by
              gcongr
              exact abs_sub _ _
      _ =
          (|8 * N * K - 16 * K ^ 2| +
            (N / (D - 1)) *
              |3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
                16 * (K - 1) * (D - 1)|) +
            |4 * (K - 1) * D ^ 2| := by
              rw [abs_mul, abs_div, abs_of_nonneg hN0, abs_of_pos hDm1]
      _ ≤
          (8 * N * K + 16 * K ^ 2 +
            (32 * N * D ^ 2 + 64 * N * (K + 1))) +
            4 * (K + 1) * D ^ 2 := by
              exact add_le_add (add_le_add hA hQterm) hC
      _ ≤ 76 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 + 68 * N := by
              have hD2N : D ^ 2 ≤ N := by
                have hinside : D ^ 2 ≤ D * (K + D + 2) := by
                  nlinarith [hD0, hK, sq_nonneg D]
                nlinarith [hscale, hinside]
              have hKD2 : K * D ^ 2 ≤ N * K := by
                have h := mul_le_mul_of_nonneg_right hD2N hK
                nlinarith
              nlinarith [hD2N, hKD2]
  have hNK : 40960 * K ≤ N := by
    have hDK : 4 * K ≤ D * K := by
      exact mul_le_mul_of_nonneg_right hD hK
    nlinarith [hscale, hDK]
  have hD2scale : 10240 * D ^ 2 ≤ N := by
    have hinside : D ≤ K + D + 2 := by linarith
    have hbase' := mul_le_mul_of_nonneg_left hinside hD0
    nlinarith [hscale, hbase']
  have h8K : 8 * K ≤ N := by nlinarith [hNK]
  have hhalf : N / 2 ≤ N - 4 * K := by nlinarith [h8K]
  have hdenpos : 0 < N - 4 * K := by nlinarith [hhalf, hNpos]
  have hdenSq : N ^ 2 / 4 ≤ (N - 4 * K) ^ 2 := by
    have hsq : (N / 2) ^ 2 ≤ (N - 4 * K) ^ 2 :=
      (sq_le_sq₀ (by positivity) (le_of_lt hdenpos)).2 hhalf
    nlinarith [hsq]
  have h1 : 40960 * N * K ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hNK hN0
    nlinarith [h]
  have h2 : 10240 * N * D ^ 2 ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hD2scale hN0
    nlinarith [h]
  have h3 : 256 * K ^ 2 ≤ N ^ 2 := by
    have hK16 : 16 * K ≤ N := by nlinarith [hNK]
    have h := (sq_le_sq₀ (by positivity) hN0).2 hK16
    nlinarith [h]
  have hNlarge : 4096 ≤ N := by
    have hDsq : 16 ≤ D ^ 2 := by nlinarith [sq_nonneg (D - 4)]
    have hprod : 24 ≤ D * (K + D + 2) := by
      nlinarith [mul_nonneg (show 0 ≤ D by linarith) hK, hDsq]
    nlinarith [hscale, hprod]
  have h4 : 4096 * N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hNlarge hN0
    nlinarith [h]
  have hnumscale :
      76 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 + 68 * N ≤ N ^ 2 / 8 := by
    nlinarith [h1, h2, h3, h4]
  have hidentity :
      (N ^ 2 -
          (N / (D - 1)) *
            (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
              16 * (K - 1) * (D - 1)) +
          4 * (K - 1) * D ^ 2) /
          (N - 4 * K) ^ 2 - 1 =
        (8 * N * K - 16 * K ^ 2 -
          (N / (D - 1)) *
            (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
              16 * (K - 1) * (D - 1)) +
          4 * (K - 1) * D ^ 2) /
          (N - 4 * K) ^ 2 := by
    field_simp [ne_of_gt hDm1, ne_of_gt hdenpos]; ring
  rw [hidentity, abs_div, abs_of_pos (sq_pos_of_pos hdenpos)]
  apply (div_le_iff₀ (sq_pos_of_pos hdenpos)).2
  calc
    |8 * N * K - 16 * K ^ 2 -
        (N / (D - 1)) *
          (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
            16 * (K - 1) * (D - 1)) +
        4 * (K - 1) * D ^ 2| ≤
        76 * N * K + 16 * K ^ 2 + 32 * N * D ^ 2 + 68 * N := hnum
    _ ≤ N ^ 2 / 8 := hnumscale
    _ ≤ 1 / 2 * (N - 4 * K) ^ 2 := by nlinarith [hdenSq]

/-- If `10240 (m + d + 2) ≤ n`, `d ≥ 4` and `j < m`, the normalized reverse correction at
`j + 1` lies within `1 / 2` of `1`. -/
theorem mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection_sub_one_bound_of_budget
    {n d m j : ℕ} (hd : 4 ≤ d)
    (hscale : 10240 * (m + d + 2) ≤ n) (hj : j < m) :
    |mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
        n d (j + 1) - 1| ≤ 1 / 2 := by
  have hjle : j + 1 ≤ m := by omega
  have hD : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
  have hscaleR :
      10240 * (d : ℝ) *
          (((j + 1 : ℕ) : ℝ) + (d : ℝ) + 2) ≤
        ((n * d : ℕ) : ℝ) := by
    have hscaleR' :
        10240 * (((j + 1 : ℕ) : ℝ) + (d : ℝ) + 2) ≤ (n : ℝ) := by
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hjle
      have hsR : (10240 : ℝ) * ((m : ℝ) + (d : ℝ) + 2) ≤ (n : ℝ) := by
        exact_mod_cast hscale
      nlinarith
    have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hscaleR' hdR
    norm_num [Nat.cast_mul] at hmul ⊢
    nlinarith [hmul]
  have hbound :=
    mckayWormald_paperScale_normalized_correction_sub_one_bound
      (N := ((n * d : ℕ) : ℝ)) (D := (d : ℝ))
      (K := ((j + 1 : ℕ) : ℝ)) hD hK hscaleR
  simpa [mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection] using hbound

set_option maxHeartbeats 2400000 in
/-- The two-sided exponential bound on the product of the reverse lower bounds over `j < m`: the
factorial main term `((d - 1)² / 4)^m / m!` is extracted, and the product of the normalized
corrections is bounded by `mckayWormald_finset_prod_one_add_log_linearization`, keeping their
signed first moment. -/
theorem mckayWormald_cleanReversePaperScaleEndpoint_prefix_product_log_linearization
    {n d m : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hcoord : ∀ j < m, (idx (j + 1)).2.1.1 = j + 1)
    (hdelta : ∀ j < m, 0 < (idx (j + 1)).2.1.1)
    (hres : ∀ j < m, 4 * (idx (j + 1)).2.1.1 < n * d)
    (hu : ∀ j ∈ Finset.range m,
      |mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
          n d (j + 1) - 1| ≤ 1 / 2) :
    let u : ℕ → ℝ :=
      fun j => mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
        n d (j + 1) - 1
    Real.exp (∑ j ∈ Finset.range m, (u j - 2 * (u j) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ∧
      (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ≤
        Real.exp (∑ j ∈ Finset.range m, u j) := by
  let f : ℕ → ℝ := fun j =>
    mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection n d (j + 1)
  let u : ℕ → ℝ := fun j => f j - 1
  dsimp only
  have hu' : ∀ j ∈ Finset.range m, |u j| ≤ 1 / 2 := by
    intro j hj
    dsimp [u, f]
    exact hu j hj
  have hwindow :=
    mckayWormald_finset_prod_one_add_log_linearization
      (s := Finset.range m) (u := u) hu'
  have hprod :
      (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m, f j) := by
    simpa [f] using
      (mckayWormald_cleanReversePaperScaleEndpoint_prefix_product_eq_factorial_mul_normalizedCorrection
        (n := n) (d := d) (m := m) hn hd idx hcoord hdelta hres)
  have hnormal :
      (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m, (1 + u j)) := by
    rw [hprod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    dsimp [u]
    ring
  have hprefactor :
      0 < (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) := by
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast (show 1 < d by omega)
    have hfact : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    positivity
  have ha : 0 < (((d : ℝ) - 1) ^ 2 / 4) ^ m := by
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hratio :
      (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) =
        ∏ j ∈ Finset.range m, (1 + u j) := by
    rw [hnormal]
    field_simp [ne_of_gt hprefactor, ne_of_gt ha]
  rw [hratio]
  exact hwindow

/-- The normalized mass of all classes, `∑_i |C_i| / |C_0|`, summed over every class index
`i = (ℓ, δ, t)` of the truncated pairings, with `C_0` the class with no loops and no double or
triple links. This is the class sum of McKay–Wormald Eq. (5) without the cutoffs. -/
noncomputable def mckayWormaldTruncatedClassRatioSum (n d : ℕ) : ℝ :=
  ∑ i : mckayWormaldClassIndex n d,
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ)

/-- The normalized class mass `∑ |C(ℓ, δ, t)| / |C(0, 0, 0)|` over the cutoff rectangle
`ℓ ≤ N₁`, `δ ≤ N₂`, `t ≤ N₃` of McKay–Wormald Eq. (5). It is written as a filtered sum, so that it
does not depend on proofs of the three bounds; its reindexing as the nested sum is
`mckayWormaldTruncatedRectangle_class_ratio_sum_eq_filtered`. -/
noncomputable def mckayWormaldSelectorClassRatioSum (n d : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter
      (fun i : mckayWormaldClassIndex n d =>
        mckayWormaldTruncatedRectangle
          (L := mckayWormaldN1 n d) (D := mckayWormaldN2 n d)
          (T := mckayWormaldN3 n d) i),
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ)

/-- If eventually `exp (-E - C x) ≤ S ≤ exp (-E + C x)` with `x ≥ 0`, then
`S = exp (-E + r)` eventually, for some `r = O(x)`. -/
theorem mckayWormald_exp_sandwich_to_log_remainder
    (S E x : ℕ → ℝ)
    (hx : ∀ᶠ n : ℕ in atTop, 0 ≤ x n)
    (hsandwich :
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n : ℕ in atTop,
          Real.exp (-E n - C * x n) ≤ S n ∧
            S n ≤ Real.exp (-E n + C * x n)) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop] (fun n : ℕ => x n) ∧
      ∀ᶠ n : ℕ in atTop,
        S n = Real.exp (-E n + r n) := by
  rcases hsandwich with ⟨C, hC, hbounds⟩
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < S n := by
    filter_upwards [hbounds] with n hn
    exact lt_of_lt_of_le (Real.exp_pos _) hn.1
  refine ⟨fun n => Real.log (S n) + E n, ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hbounds, hpos, hx] with n hn hSn hxn
    have hlog_lower : -E n - C * x n ≤ Real.log (S n) := by
      have h : Real.log (Real.exp (-E n - C * x n)) ≤ Real.log (S n) :=
        Real.strictMonoOn_log.monotoneOn
        (Real.exp_pos _) hSn hn.1
      simpa only [Real.log_exp] using h
    have hlog_upper : Real.log (S n) ≤ -E n + C * x n := by
      have h : Real.log (S n) ≤ Real.log (Real.exp (-E n + C * x n)) :=
        Real.strictMonoOn_log.monotoneOn
        hSn (Real.exp_pos _) hn.2
      simpa only [Real.log_exp] using h
    have habs : |Real.log (S n) + E n| ≤ C * x n := by
      apply (abs_le).2
      constructor <;> linarith
    simpa [Real.norm_eq_abs, abs_of_nonneg hxn] using habs
  · filter_upwards [hpos] with n hSn
    calc
      S n = Real.exp (Real.log (S n)) := (Real.exp_log hSn).symm
      _ = Real.exp (-E n + (Real.log (S n) + E n)) := by
        congr 1
        ring

/-- The factorial series with an affine cumulative correction,
`∑_{k ≤ m} a^k / k! · (1 + ∑_{j < k} (A + B (j + 1)))`, in closed form through the first and
second factorial moments of the truncated exponential series. -/
theorem mckayWormald_factorial_affine_prefix_fold
    (a A B : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (1 + ∑ j ∈ Finset.range k,
          (A + B * ((j + 1 : ℕ) : ℝ)))) =
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ)) +
      (A + B / 2) * a *
        (∑ k ∈ Finset.range m,
          a ^ k / (Nat.factorial k : ℝ)) +
      (B / 2) *
        (a ^ 2 * (∑ k ∈ Finset.range (m - 1),
          a ^ k / (Nat.factorial k : ℝ)) +
          a * (∑ k ∈ Finset.range m,
            a ^ k / (Nat.factorial k : ℝ))) := by
  have hprefix : ∀ k : ℕ,
      (∑ j ∈ Finset.range k,
        (A + B * ((j + 1 : ℕ) : ℝ))) =
        (A + B / 2) * (k : ℝ) + (B / 2) * (k : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + ∑ j ∈ Finset.range k,
            (A + B * ((j + 1 : ℕ) : ℝ)))) =
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            (1 + (A + B / 2) * (k : ℝ) +
              (B / 2) * (k : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hprefix k]
      ring
    _ = _ :=
      mckayWormald_factorial_quadratic_correction_fold
        a (A + B / 2) (B / 2) m

/-- An exact identity for the factorial series with an exponentiated quadratic correction:
`∑_{k ≤ m} a^k / k! · exp (b k + c k²)` equals `exp (-c a²)` times
`∑_{k ≤ m} q^k / k! · exp (c (k - a)²)` with `q = a exp (b + 2 c a)`. It realizes McKay–Wormald's
approximation `k² ≈ 2 a k - a²` exactly: the tangent part changes the base from `a` to `q`, and the
centered quadratic residual stays explicit. -/
theorem mckayWormald_factorial_exponential_tangent_fold
    (a b c : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
      Real.exp (-c * a ^ 2) *
        (∑ k ∈ Finset.range (m + 1),
          (a * Real.exp (b + 2 * c * a)) ^ k /
            (Nat.factorial k : ℝ) *
            Real.exp (c * ((k : ℝ) - a) ^ 2)) := by
  let q : ℝ := b + 2 * c * a
  have hpoint : ∀ k : ℕ,
      a ^ k * Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) =
        Real.exp (-c * a ^ 2) *
          (a * Real.exp q) ^ k *
          Real.exp (c * ((k : ℝ) - a) ^ 2) := by
    intro k
    have hpoly :
        b * (k : ℝ) + c * (k : ℝ) ^ 2 =
          (q * (k : ℝ) + (-c * a ^ 2)) +
            c * ((k : ℝ) - a) ^ 2 := by
      dsimp [q]
      ring
    rw [hpoly, Real.exp_add]
    rw [show q * (k : ℝ) + (-c * a ^ 2) =
        (q * (k : ℝ)) + (-c * a ^ 2) by rfl, Real.exp_add]
    rw [show q * (k : ℝ) = (k : ℝ) * q by ring, Real.exp_nat_mul]
    rw [mul_pow]
    dsimp [q]
    ring
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
      ∑ k ∈ Finset.range (m + 1),
        (a ^ k * Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2)) /
          (Nat.factorial k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ k ∈ Finset.range (m + 1),
        (Real.exp (-c * a ^ 2) *
            (a * Real.exp q) ^ k *
            Real.exp (c * ((k : ℝ) - a) ^ 2)) /
          (Nat.factorial k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hpoint k]
    _ = Real.exp (-c * a ^ 2) *
        (∑ k ∈ Finset.range (m + 1),
          (a * Real.exp (b + 2 * c * a)) ^ k /
            (Nat.factorial k : ℝ) *
            Real.exp (c * ((k : ℝ) - a) ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- Two-sided bounds for the factorial series `∑_{k ≤ m} a^k / k! · exp (b k + c k²)` when
`a ≥ 0` and `c ≤ 0`, from `mckayWormald_factorial_exponential_tangent_fold`: the upper bound drops
the residual factor `exp (c (k - a)²) ≤ 1`, and the lower bound uses `1 + x ≤ exp x` on it. In the
regular case with `d ≥ 4` the quadratic coefficient is nonpositive. -/
theorem mckayWormald_factorial_exponential_tangent_window
    (a b c : ℝ) (m : ℕ) (ha : 0 ≤ a) (hc : c ≤ 0) :
    let q : ℝ := a * Real.exp (b + 2 * c * a)
    let main : ℝ :=
      ∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ)
    let variance : ℝ :=
      ∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) *
          ((k : ℝ) - a) ^ 2
    let source : ℝ :=
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2)
    Real.exp (-c * a ^ 2) * (main + c * variance) ≤ source ∧
      source ≤ Real.exp (-c * a ^ 2) * Real.exp q := by
  dsimp
  let q : ℝ := a * Real.exp (b + 2 * c * a)
  let main : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      q ^ k / (Nat.factorial k : ℝ)
  let variance : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      q ^ k / (Nat.factorial k : ℝ) *
        ((k : ℝ) - a) ^ 2
  let residual : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      q ^ k / (Nat.factorial k : ℝ) *
        Real.exp (c * ((k : ℝ) - a) ^ 2)
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hmain_nonneg : 0 ≤ main := by
    dsimp [main]
    positivity
  have hresidual_lower : main + c * variance ≤ residual := by
    dsimp [main, variance, residual]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hcoef : 0 ≤ q ^ k / (Nat.factorial k : ℝ) := by positivity
    have hlinear := Real.add_one_le_exp (c * ((k : ℝ) - a) ^ 2)
    have hterm := mul_le_mul_of_nonneg_left hlinear hcoef
    nlinarith
  have hresidual_upper : residual ≤ Real.exp q := by
    have hpoint : ∀ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) *
            Real.exp (c * ((k : ℝ) - a) ^ 2) ≤
          q ^ k / (Nat.factorial k : ℝ) := by
      intro k hk
      have hcoef : 0 ≤ q ^ k / (Nat.factorial k : ℝ) := by positivity
      have harg : c * ((k : ℝ) - a) ^ 2 ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
      have hexp : Real.exp (c * ((k : ℝ) - a) ^ 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact (Real.exp_le_exp).2 harg
      nlinarith [mul_le_mul_of_nonneg_left hexp hcoef]
    have hsum := Finset.sum_le_sum hpoint
    exact hsum.trans (Real.sum_le_exp_of_nonneg hq (m + 1))
  have hpref : 0 ≤ Real.exp (-c * a ^ 2) := (Real.exp_pos _).le
  have htan := mckayWormald_factorial_exponential_tangent_fold a b c m
  constructor
  · rw [htan]
    exact mul_le_mul_of_nonneg_left hresidual_lower hpref
  · rw [htan]
    exact mul_le_mul_of_nonneg_left hresidual_upper hpref

/-- For `a, c ≥ 0`, `∑_{k ≤ m} a^k / k! · exp (b k + c k²) ≤ exp (a exp (b + c m))`. On
`k ≤ m` the positive quadratic is at most `c m k`, so the series is bounded by an exponential
series with a shifted base. -/
theorem mckayWormald_factorial_exponential_positive_cutoff_upper
    (a b c : ℝ) (m : ℕ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2)) ≤
      Real.exp (a * Real.exp (b + c * (m : ℝ))) := by
  let q : ℝ := b + c * (m : ℝ)
  have hpoint : ∀ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) ≤
        (a * Real.exp q) ^ k / (Nat.factorial k : ℝ) := by
    intro k hk
    have hkm : k ≤ m := by
      have hkl : k < m + 1 := Finset.mem_range.mp hk
      omega
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    have hquad : (k : ℝ) ^ 2 ≤ (m : ℝ) * (k : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hkmR hk0]
    have hexp : Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) ≤
        Real.exp (q * (k : ℝ)) := by
      apply (Real.exp_le_exp).2
      dsimp [q]
      nlinarith
    have hcoef : 0 ≤ a ^ k / (Nat.factorial k : ℝ) := by positivity
    calc
      a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) ≤
          a ^ k / (Nat.factorial k : ℝ) * Real.exp (q * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp hcoef
      _ = (a * Real.exp q) ^ k / (Nat.factorial k : ℝ) := by
        rw [show q * (k : ℝ) = (k : ℝ) * q by ring, Real.exp_nat_mul]
        rw [mul_pow]
        ring
  have hsum := Finset.sum_le_sum hpoint
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.range (m + 1),
          (a * Real.exp q) ^ k / (Nat.factorial k : ℝ) := hsum
    _ ≤ Real.exp (a * Real.exp q) := by
      apply Real.sum_le_exp_of_nonneg
      positivity
    _ = Real.exp (a * Real.exp (b + c * (m : ℝ))) := by
      rfl

/-- For `c ≤ 0 ≤ e`, the factorial series with quadratic coefficient `c + e` is at most
`exp (-c a²) exp (a exp (b + e m + 2 c a))`. The positive part `e k²` is bounded by `e m k` on the
range, while the nonpositive part `c k²` passes through the tangent identity. -/
theorem mckayWormald_factorial_exponential_split_quadratic_cutoff_upper
    (a b c e : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hc : c ≤ 0) (he : 0 ≤ e) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2)) ≤
      Real.exp (-c * a ^ 2) *
        Real.exp (a * Real.exp ((b + e * (m : ℝ)) + 2 * c * a)) := by
  let b' : ℝ := b + e * (m : ℝ)
  have hpoint : ∀ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) ≤
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b' * (k : ℝ) + c * (k : ℝ) ^ 2) := by
    intro k hk
    have hkm : k ≤ m := by
      have hkl : k < m + 1 := Finset.mem_range.mp hk
      omega
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    have hquad : (k : ℝ) ^ 2 ≤ (m : ℝ) * (k : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hkmR hk0]
    have hexp : Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) ≤
        Real.exp (b' * (k : ℝ) + c * (k : ℝ) ^ 2) := by
      apply (Real.exp_le_exp).2
      dsimp [b']
      nlinarith
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsum := Finset.sum_le_sum hpoint
  have ht := mckayWormald_factorial_exponential_tangent_window
    a b' c m ha hc
  exact hsum.trans ht.2

/-- For `c ≤ 0 ≤ e` with `e m² ≤ 1`, the factorial series with quadratic coefficient `c + e` is
at most `exp (-c a² + q + 2 e (q² + q))` with `q = a exp (b + 2 c a)`. It uses
`exp (e k²) ≤ 1 + 2 e k²` on `k ≤ m` and the first two factorial moments, so that, unlike
`mckayWormald_factorial_exponential_split_quadratic_cutoff_upper`, the base is not shifted by the
cutoff. -/
theorem mckayWormald_factorial_exponential_positive_quadratic_moment_upper
    (a b c e : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hc : c ≤ 0) (he : 0 ≤ e)
    (hecut : e * (m : ℝ) ^ 2 ≤ 1) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2)) ≤
      Real.exp (-c * a ^ 2 + a * Real.exp (b + 2 * c * a) +
        2 * e * ((a * Real.exp (b + 2 * c * a)) ^ 2 +
          a * Real.exp (b + 2 * c * a))) := by
  let q : ℝ := a * Real.exp (b + 2 * c * a)
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hpoint : ∀ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) ≤
        Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
          (1 + 2 * e * (k : ℝ) ^ 2) := by
    intro k hk
    have hkm : k ≤ m := by
      have hkl : k < m + 1 := Finset.mem_range.mp hk
      omega
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    have hkmR : (k : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hkm
    have hsq : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hprod : 0 ≤ ((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ)) := by
        exact mul_nonneg (sub_nonneg.mpr hkmR) (add_nonneg (by positivity) hk0)
      nlinarith
    have hxe : 0 ≤ e * (k : ℝ) ^ 2 := by positivity
    have hxe_le : e * (k : ℝ) ^ 2 ≤ 1 := by
      calc
        e * (k : ℝ) ^ 2 ≤ e * (m : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsq he
        _ ≤ 1 := hecut
    have hxabs : |e * (k : ℝ) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg hxe]
      exact hxe_le
    have habs := Real.abs_exp_sub_one_le hxabs
    have hsub : Real.exp (e * (k : ℝ) ^ 2) - 1 ≤
        2 * (e * (k : ℝ) ^ 2) := by
      calc
        Real.exp (e * (k : ℝ) ^ 2) - 1 ≤
            |Real.exp (e * (k : ℝ) ^ 2) - 1| := le_abs_self _
        _ ≤ 2 * |e * (k : ℝ) ^ 2| := habs
        _ = 2 * (e * (k : ℝ) ^ 2) := by
          rw [abs_of_nonneg hxe]
    have hexpslack : Real.exp (e * (k : ℝ) ^ 2) ≤
        1 + 2 * e * (k : ℝ) ^ 2 := by
      linarith
    have hearg : c * ((k : ℝ) - a) ^ 2 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    have hec : Real.exp (c * ((k : ℝ) - a) ^ 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact (Real.exp_le_exp).2 hearg
    have hres :
        Real.exp (c * ((k : ℝ) - a) ^ 2) *
            Real.exp (e * (k : ℝ) ^ 2) ≤
          1 + 2 * e * (k : ℝ) ^ 2 := by
      calc
        Real.exp (c * ((k : ℝ) - a) ^ 2) *
              Real.exp (e * (k : ℝ) ^ 2) ≤
            1 * (1 + 2 * e * (k : ℝ) ^ 2) := by
              exact mul_le_mul hec hexpslack (by positivity) (by positivity)
        _ = 1 + 2 * e * (k : ℝ) ^ 2 := by ring
    have hcore :
        a ^ k * Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) =
          Real.exp (-c * a ^ 2) * q ^ k *
            Real.exp (c * ((k : ℝ) - a) ^ 2) := by
      dsimp [q]
      rw [mul_pow, ← Real.exp_nat_mul]
      calc
        a ^ k * Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) =
            a ^ k * Real.exp
              ((-c * a ^ 2) + ((k : ℝ) * (b + 2 * c * a)) +
                c * ((k : ℝ) - a) ^ 2) := by
          congr 2
          ring
        _ = a ^ k *
            (Real.exp (-c * a ^ 2) *
              Real.exp ((k : ℝ) * (b + 2 * c * a)) *
              Real.exp (c * ((k : ℝ) - a) ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
        _ = _ := by ring
    have hidentity :
        a ^ k * Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) =
          Real.exp (-c * a ^ 2) * q ^ k *
            Real.exp (c * ((k : ℝ) - a) ^ 2) *
            Real.exp (e * (k : ℝ) ^ 2) := by
      calc
        a ^ k * Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) =
            a ^ k * Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) *
              Real.exp (e * (k : ℝ) ^ 2) := by
          rw [show b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2 =
              (b * (k : ℝ) + c * (k : ℝ) ^ 2) + e * (k : ℝ) ^ 2 by ring,
            Real.exp_add]
          ring
        _ = (Real.exp (-c * a ^ 2) * q ^ k *
              Real.exp (c * ((k : ℝ) - a) ^ 2)) *
              Real.exp (e * (k : ℝ) ^ 2) := by
          rw [hcore]
        _ = _ := by ring
    have hidentity_div :
        a ^ k / (Nat.factorial k : ℝ) *
            Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) =
          Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
            (Real.exp (c * ((k : ℝ) - a) ^ 2) *
              Real.exp (e * (k : ℝ) ^ 2)) := by
      calc
        a ^ k / (Nat.factorial k : ℝ) *
              Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) =
            (a ^ k * Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2)) /
              (Nat.factorial k : ℝ) := by ring
        _ = (Real.exp (-c * a ^ 2) * q ^ k *
              Real.exp (c * ((k : ℝ) - a) ^ 2) *
              Real.exp (e * (k : ℝ) ^ 2)) /
              (Nat.factorial k : ℝ) := by rw [hidentity]
        _ = Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
              (Real.exp (c * ((k : ℝ) - a) ^ 2) *
                Real.exp (e * (k : ℝ) ^ 2)) := by ring
    have hweighted :
        Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
            (Real.exp (c * ((k : ℝ) - a) ^ 2) *
              Real.exp (e * (k : ℝ) ^ 2)) ≤
          Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
            (1 + 2 * e * (k : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hres (by positivity)
    calc
      a ^ k / (Nat.factorial k : ℝ) *
            Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2) =
          Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
            (Real.exp (c * ((k : ℝ) - a) ^ 2) *
              Real.exp (e * (k : ℝ) ^ 2)) := hidentity_div
      _ ≤ _ := hweighted
  have hsum := Finset.sum_le_sum hpoint
  have hsecond_rewrite :
      (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2) =
        (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 * q ^ k / (Nat.factorial k : ℝ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hsecond_eq := mckayWormald_factorial_second_moment q m
  have htail1 := Real.sum_le_exp_of_nonneg hq (m - 1)
  have htail2 := Real.sum_le_exp_of_nonneg hq m
  have hterm1 := mul_le_mul_of_nonneg_left htail1 (sq_nonneg q)
  have hterm2 := mul_le_mul_of_nonneg_left htail2 hq
  have hsecond :
      (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2) ≤
        (q ^ 2 + q) * Real.exp q := by
    rw [hsecond_rewrite, hsecond_eq]
    nlinarith
  have hseries :
      (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp q :=
    Real.sum_le_exp_of_nonneg hq (m + 1)
  have hweighted_sum :
      (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) *
          (1 + 2 * e * (k : ℝ) ^ 2)) =
        (∑ k ∈ Finset.range (m + 1),
          q ^ k / (Nat.factorial k : ℝ)) +
          2 * e *
            (∑ k ∈ Finset.range (m + 1),
              q ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2) := by
    calc
      (∑ k ∈ Finset.range (m + 1),
          q ^ k / (Nat.factorial k : ℝ) *
            (1 + 2 * e * (k : ℝ) ^ 2)) =
          ∑ k ∈ Finset.range (m + 1),
            (q ^ k / (Nat.factorial k : ℝ) +
              2 * e * (q ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ =
          (∑ k ∈ Finset.range (m + 1),
            q ^ k / (Nat.factorial k : ℝ)) +
            ∑ k ∈ Finset.range (m + 1),
              2 * e * (q ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib]
      _ = _ := by
        rw [← Finset.mul_sum]
  have hweighted_bound :
      (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) *
          (1 + 2 * e * (k : ℝ) ^ 2)) ≤
        Real.exp q + 2 * e * ((q ^ 2 + q) * Real.exp q) := by
    rw [hweighted_sum]
    have hmul := mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ 2 * e)
    exact add_le_add hseries hmul
  have hscalar :
      Real.exp q + 2 * e * ((q ^ 2 + q) * Real.exp q) ≤
        Real.exp (q + 2 * e * (q ^ 2 + q)) := by
    have hone := Real.add_one_le_exp (2 * e * (q ^ 2 + q))
    have hmul := mul_le_mul_of_nonneg_left hone (Real.exp_pos q).le
    calc
      Real.exp q + 2 * e * ((q ^ 2 + q) * Real.exp q) =
          Real.exp q * (1 + 2 * e * (q ^ 2 + q)) := by ring
      _ ≤ Real.exp q * Real.exp (2 * e * (q ^ 2 + q)) := by
        simpa [add_comm] using hmul
      _ = Real.exp (q + 2 * e * (q ^ 2 + q)) := by
        rw [← Real.exp_add]
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + (c + e) * (k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.range (m + 1),
          Real.exp (-c * a ^ 2) * q ^ k / (Nat.factorial k : ℝ) *
            (1 + 2 * e * (k : ℝ) ^ 2) := hsum
    _ = Real.exp (-c * a ^ 2) *
        (∑ k ∈ Finset.range (m + 1),
          q ^ k / (Nat.factorial k : ℝ) *
            (1 + 2 * e * (k : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ Real.exp (-c * a ^ 2) *
        Real.exp (q + 2 * e * (q ^ 2 + q)) := by
      exact mul_le_mul_of_nonneg_left (hweighted_bound.trans hscalar)
        (Real.exp_pos _).le
    _ = Real.exp (-c * a ^ 2 + q + 2 * e * (q ^ 2 + q)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- A lower bound for the factorial series with exponent `b k + c k² - 2 ∑_{j < k} v_j` when
`c ≤ 0` and `v_j ≤ r` for `j < m`: the cumulative cost is at most `2 r k`, so the series is at
least the tangent lower bound of `mckayWormald_factorial_exponential_tangent_window` with `b`
replaced by `b - 2 r`. -/
theorem mckayWormald_factorial_exponential_lower_of_prefix_square_bound
    (a b c r : ℝ) (m : ℕ) (v : ℕ → ℝ)
    (ha : 0 ≤ a) (hc : c ≤ 0)
    (hvr : ∀ j < m, v j ≤ r) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2 -
          2 * ∑ j ∈ Finset.range k, v j)) ≥
      Real.exp (-c * a ^ 2) *
        ((∑ k ∈ Finset.range (m + 1),
          (a * Real.exp ((b - 2 * r) + 2 * c * a)) ^ k /
            (Nat.factorial k : ℝ)) +
        c * (∑ k ∈ Finset.range (m + 1),
          (a * Real.exp ((b - 2 * r) + 2 * c * a)) ^ k /
            (Nat.factorial k : ℝ) * ((k : ℝ) - a) ^ 2)) := by
  have hpoint : ∀ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2 -
            2 * ∑ j ∈ Finset.range k, v j) ≥
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp ((b - 2 * r) * (k : ℝ) + c * (k : ℝ) ^ 2) := by
    intro k hk
    have hkm : k ≤ m := by
      have hkl : k < m + 1 := Finset.mem_range.mp hk
      omega
    have hvsum : (∑ j ∈ Finset.range k, v j) ≤ r * (k : ℝ) := by
      calc
        (∑ j ∈ Finset.range k, v j) ≤ ∑ j ∈ Finset.range k, r := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hjm : j < m := by omega
          exact hvr j hjm
        _ = r * (k : ℝ) := by simp; ring
    have hexp :
        Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2 -
            2 * ∑ j ∈ Finset.range k, v j) ≥
          Real.exp ((b - 2 * r) * (k : ℝ) + c * (k : ℝ) ^ 2) := by
      apply (Real.exp_le_exp).2
      nlinarith
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsum := Finset.sum_le_sum hpoint
  have ht := mckayWormald_factorial_exponential_tangent_window
    a (b - 2 * r) c m ha hc
  calc
    Real.exp (-c * a ^ 2) *
          ((∑ k ∈ Finset.range (m + 1),
            (a * Real.exp ((b - 2 * r) + 2 * c * a)) ^ k /
              (Nat.factorial k : ℝ)) +
          c * (∑ k ∈ Finset.range (m + 1),
            (a * Real.exp ((b - 2 * r) + 2 * c * a)) ^ k /
              (Nat.factorial k : ℝ) * ((k : ℝ) - a) ^ 2)) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            Real.exp ((b - 2 * r) * (k : ℝ) + c * (k : ℝ) ^ 2) :=
      ht.1
    _ ≤ _ := hsum

/-- The centered second moment of the truncated exponential series:
`∑_{k ≤ m} q^k / k! · (k - a)²` in closed form. -/
theorem mckayWormald_factorial_centered_square_fold
    (a q : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      q ^ k / (Nat.factorial k : ℝ) * ((k : ℝ) - a) ^ 2) =
      q ^ 2 * (∑ k ∈ Finset.range (m - 1),
        q ^ k / (Nat.factorial k : ℝ)) +
      q * (∑ k ∈ Finset.range m,
        q ^ k / (Nat.factorial k : ℝ)) -
      2 * a * q * (∑ k ∈ Finset.range m,
        q ^ k / (Nat.factorial k : ℝ)) +
      a ^ 2 * (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ)) := by
  have hsecond := mckayWormald_factorial_second_moment q m
  have hfirst := mckayWormald_factorial_first_moment q m
  calc
    (∑ k ∈ Finset.range (m + 1),
        q ^ k / (Nat.factorial k : ℝ) * ((k : ℝ) - a) ^ 2) =
      ∑ k ∈ Finset.range (m + 1),
        ((k : ℝ) ^ 2 * q ^ k / (Nat.factorial k : ℝ) -
          2 * a * ((k : ℝ) * q ^ k / (Nat.factorial k : ℝ)) +
          a ^ 2 * (q ^ k / (Nat.factorial k : ℝ))) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 * q ^ k / (Nat.factorial k : ℝ)) -
        2 * a * (∑ k ∈ Finset.range (m + 1),
          (k : ℝ) * q ^ k / (Nat.factorial k : ℝ)) +
        a ^ 2 * (∑ k ∈ Finset.range (m + 1),
          q ^ k / (Nat.factorial k : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
      rw [hsecond, hfirst]
      ring

/-- The adjacent double-link class factor with the error constant `c`:
`M₂² / (4 K M²) · (1 + α - β + c S / M₂)` for `K = j + 1`, with the regular values of `M`, `M₂`,
`M₃`, `α`, `β` and `S = d² + K`. The two sides of the Eq. (5) bound use
`c = -200000000000000` and `c = 100000000000000`. -/
def mckayWormaldRegularPaperScaleAdjacentFactor (n d j : ℕ) (c : ℝ) : ℝ :=
  let N : ℝ := (n : ℝ)
  let D : ℝ := (d : ℝ)
  let K : ℝ := ((j + 1 : ℕ) : ℝ)
  let M : ℝ := N * D
  let M2 : ℝ := N * D * (D - 1)
  let M3 : ℝ := N * D * (D - 1) * (D - 2)
  let S : ℝ := D ^ 2 + K
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let beta : ℝ := M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
    16 * K * M3 / M2 ^ 2
  M2 ^ 2 / (4 * K * M ^ 2) * (1 + alpha - beta + c * (S / M2))

/-- The adjacent factor equals the leading term `(d - 1)² / (4 (j + 1))` times
`1 + R(n, d, j + 1) + c (d² + j + 1) / (n d (d - 1))`, with `R` the regular Lemma 4.4
correction. -/
theorem mckayWormaldRegularPaperScaleAdjacentFactor_eq_leading_mul_correction
    {n d j : ℕ} (hn : 0 < n) (hd : 1 < d) (c : ℝ) :
    mckayWormaldRegularPaperScaleAdjacentFactor n d j c =
      ((d : ℝ) - 1) ^ 2 / (4 * ((j + 1 : ℕ) : ℝ)) *
        (1 + mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
          c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))) := by
  dsimp [mckayWormaldRegularPaperScaleAdjacentFactor,
    mckayWormaldRegularLemma44RelativeCorrection]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hjR : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  field_simp [ne_of_gt hnR, ne_of_gt hd0, ne_of_gt hdm1, ne_of_gt hjR]
  ring

set_option maxHeartbeats 2400000 in
/-- The product over `j < m` of the adjacent factors equals `((d - 1)² / 4)^m / m!` times the
product of the correction factors `1 + R(n, d, j + 1) + c (d² + j + 1) / (n d (d - 1))`. -/
theorem mckayWormaldRegularPaperScale_prefix_product_eq_factorial_mul_correction
    {n d m : ℕ} (hn : 0 < n) (hd : 1 < d) (c : ℝ) :
    (∏ j ∈ Finset.range m,
      mckayWormaldRegularPaperScaleAdjacentFactor n d j c) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m,
          (1 + mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
            c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
              ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))))) := by
  let a : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let f : ℕ → ℝ := fun j =>
    1 + mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
      c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
  have hfactor :
      (∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j) =
        a ^ m / (Nat.factorial m : ℝ) * ∏ j ∈ Finset.range m, f j :=
    mckayWormald_prod_const_div_succ_mul a f m
  have hpoint : ∀ j ∈ Finset.range m,
      mckayWormaldRegularPaperScaleAdjacentFactor n d j c =
        a / ((j + 1 : ℕ) : ℝ) * f j := by
    intro j hj
    have hjR : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hnorm :=
      mckayWormaldRegularPaperScaleAdjacentFactor_eq_leading_mul_correction
        (n := n) (d := d) (j := j) hn hd c
    calc
      mckayWormaldRegularPaperScaleAdjacentFactor n d j c =
          ((d : ℝ) - 1) ^ 2 / (4 * ((j + 1 : ℕ) : ℝ)) * f j := by
            simpa [f] using hnorm
      _ = a / ((j + 1 : ℕ) : ℝ) * f j := by
        dsimp [a]
        field_simp [ne_of_gt hjR]
  calc
    (∏ j ∈ Finset.range m,
        mckayWormaldRegularPaperScaleAdjacentFactor n d j c) =
        ∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hpoint j hj
    _ = a ^ m / (Nat.factorial m : ℝ) * ∏ j ∈ Finset.range m, f j := hfactor
    _ = _ := by
      dsimp [a, f]

set_option maxHeartbeats 2400000 in
/-- A bound on the signed correction `(α - β) + c S / M₂` of one adjacent factor: under
`1024 D² ≤ N`, `10240 K ≤ N`, the window condition and `|c| ≤ 200000000000000`, it has absolute
value at most `1 / 2`. The proof bounds `α - β` using `0 ≤ α`, `0 ≤ β ≤ 2 α` and `α ≤ 1 / 512`,
and the term in `c` separately. -/
theorem mckayWormaldRegularPaperScale_signed_correction_sub_one_bound
    {N D K c : ℝ}
    (hN : 0 < N) (hD4 : 4 ≤ D) (hK : 0 < K)
    (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N)
    (hwindow :
      200000000000000 * ((D ^ 2 + K) / (N * D * (D - 1))) ≤ 1 / 4)
    (hc : |c| ≤ 200000000000000) :
    let M := N * D
    let M2 := N * D * (D - 1)
    let M3 := N * D * (D - 1) * (D - 2)
    let S := D ^ 2 + K
    let alpha := 4 * M3 / M ^ 2 + 8 * K / M
    let beta := M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
    let T := S / M2
    |alpha - beta + c * T| ≤ 1 / 2 := by
  dsimp
  let M : ℝ := N * D
  let M2 : ℝ := N * D * (D - 1)
  let M3 : ℝ := N * D * (D - 1) * (D - 2)
  let S : ℝ := D ^ 2 + K
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let beta : ℝ := M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
    16 * K * M3 / M2 ^ 2
  let T : ℝ := S / M2
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hD2 : 0 < D - 2 := by linarith
  have halpha_eq :
      alpha = 4 * ((D - 1) * (D - 2)) / (N * D) + 8 * K / (N * D) := by
    dsimp [alpha, M3, M2, M]
    field_simp [ne_of_gt hN, ne_of_gt hD]
  have halpha : alpha ≤ 1 / 512 := by
    rw [halpha_eq]
    exact (mckayWormaldRegularPaperScale_corrections_small
      hN hD4 hquad hKN).1
  have hbeta : 0 ≤ beta := by
    dsimp [beta, M3, M2, M]
    positivity
  have halpha_nonneg : 0 ≤ alpha := by
    rw [halpha_eq]
    positivity
  have hbeta_le : beta ≤ 2 * alpha := by
    simpa [alpha, beta, M3, M2, M] using
      (mckayWormaldRegularPaperScale_beta_le_two_alpha hN hD4 hK)
  have hR : |alpha - beta| ≤ 1 / 512 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hT : 0 ≤ T := by
    dsimp [T, S, M2]
    positivity
  have hct : |c * T| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hT]
    calc
      |c| * T ≤ 200000000000000 * T :=
        mul_le_mul_of_nonneg_right hc hT
      _ ≤ 1 / 4 := by
        simpa [T, S, M2] using hwindow
  change |(alpha - beta) + c * T| ≤ 1 / 2
  calc
    |(alpha - beta) + c * T| ≤ |alpha - beta| + |c * T| :=
      abs_add_le _ _
    _ ≤ 1 / 512 + 1 / 4 := add_le_add hR hct
    _ ≤ 1 / 2 := by norm_num

set_option maxHeartbeats 2400000 in
/-- The bound of `mckayWormaldRegularPaperScale_signed_correction_sub_one_bound` for the natural
parameters of one adjacent factor: `|R(n, d, j + 1) + c (d² + j + 1) / (n d (d - 1))| ≤ 1 / 2`. -/
theorem mckayWormaldRegularPaperScaleAdjacentFactor_correction_sub_one_bound
    {n d j : ℕ} {c : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hKN : 10240 * ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hwindow :
      200000000000000 *
        (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ≤ 1 / 4)
    (hc : |c| ≤ 200000000000000) :
    |mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
        c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))| ≤ 1 / 2 := by
  have hK : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have h :=
    mckayWormaldRegularPaperScale_signed_correction_sub_one_bound
      (N := (n : ℝ)) (D := (d : ℝ))
      (K := ((j + 1 : ℕ) : ℝ)) (c := c)
      (by exact_mod_cast hn) (by exact_mod_cast hd) hK
      hquad hKN hwindow hc
  dsimp only at h
  have hrewrite :
      4 * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) /
            ((n : ℝ) * (d : ℝ)) ^ 2 +
          8 * ((j + 1 : ℕ) : ℝ) / ((n : ℝ) * (d : ℝ)) -
        (((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) ^ 2 /
            (((n : ℝ) * (d : ℝ)) *
              ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) +
          2 * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 /
            ((n : ℝ) * (d : ℝ)) ^ 3 +
          16 * ((j + 1 : ℕ) : ℝ) *
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) =
        mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) := by
    rw [mckayWormaldRegularLemma44RelativeCorrection_eq_explicit hn (by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) by
        exact_mod_cast (show 0 < d by omega)),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) - 1 by
        have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
        linarith)]
    ring
  rw [hrewrite] at h
  exact h

set_option maxHeartbeats 2400000 in
/-- Two-sided exponential bounds on the product over `j < m` of the adjacent factors, after
extracting `((d - 1)² / 4)^m / m!`. The upper bound keeps the signed first moment of the
corrections; the lower bound subtracts the quadratic logarithmic remainder. -/
theorem mckayWormaldRegularPaperScale_prefix_product_log_linearization
    {n d m : ℕ} {c : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hKN : ∀ j < m, 10240 * ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hwindow : ∀ j < m,
      200000000000000 *
        (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ≤ 1 / 4)
    (hc : |c| ≤ 200000000000000) :
    let u : ℕ → ℝ :=
      fun j => mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
        c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
    Real.exp (∑ j ∈ Finset.range m, (u j - 2 * (u j) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j c) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ∧
      (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j c) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) ≤
        Real.exp (∑ j ∈ Finset.range m, u j) := by
  let u : ℕ → ℝ := fun j =>
    mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
      c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
  dsimp only
  have hu : ∀ j ∈ Finset.range m, |u j| ≤ 1 / 2 := by
    intro j hj
    exact mckayWormaldRegularPaperScaleAdjacentFactor_correction_sub_one_bound
      hn hd hquad (hKN j (Finset.mem_range.mp hj))
        (hwindow j (Finset.mem_range.mp hj)) hc
  have hwindow' :=
    mckayWormald_finset_prod_one_add_log_linearization
      (s := Finset.range m) (u := u) hu
  have hprod :
      (∏ j ∈ Finset.range m,
        mckayWormaldRegularPaperScaleAdjacentFactor n d j c) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m, (1 + u j)) := by
    rw [mckayWormaldRegularPaperScale_prefix_product_eq_factorial_mul_correction
      hn (by omega) c]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    dsimp [u]
    ring
  have hprefactor :
      0 < (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) := by
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast (show 1 < d by omega)
    have hfact : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    positivity
  have ha : 0 < (((d : ℝ) - 1) ^ 2 / 4) ^ m := by
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hratio :
      (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j c) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) =
        ∏ j ∈ Finset.range m, (1 + u j) := by
    rw [hprod]
    field_simp [ne_of_gt hprefactor, ne_of_gt ha]
  rw [hratio]
  exact hwindow'

set_option maxHeartbeats 2400000 in
/-- The cumulative correction `∑_{j < k} (R(n, d, j + 1) + γ (d² + j + 1) / (n d (d - 1)))` is an
explicit quadratic polynomial `A k + B k²` in `k`, the form required by the tangent identity
`mckayWormald_factorial_exponential_tangent_fold`. -/
theorem mckayWormaldRegularPaperScale_cumulative_correction_eq_quadratic
    {n d k : ℕ} (hn : 0 < n) (hd : 1 < d) (gamma : ℝ) :
    let A : ℝ :=
      (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) / ((n : ℝ) * (d : ℝ))) +
        gamma * ((d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
    let B : ℝ :=
      8 / ((n : ℝ) * (d : ℝ)) -
          16 * ((d : ℝ) - 2) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) +
        gamma / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (∑ j ∈ Finset.range k,
      (mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
        gamma * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))))) =
      (A + B / 2) * (k : ℝ) + (B / 2) * (k : ℝ) ^ 2 := by
  dsimp
  let A : ℝ :=
    (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) / ((n : ℝ) * (d : ℝ))) +
      gamma * ((d : ℝ) ^ 2 /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
  let B : ℝ :=
    8 / ((n : ℝ) * (d : ℝ)) -
        16 * ((d : ℝ) - 2) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) +
      gamma / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
  have hpoint : ∀ j : ℕ,
      mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
          gamma * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) =
        A + B * ((j + 1 : ℕ) : ℝ) := by
    intro j
    rw [mckayWormaldRegularLemma44RelativeCorrection_eq_explicit hn hd]
    dsimp [A, B]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) by
        exact_mod_cast (show 0 < d by omega)),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) - 1 by
        have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        linarith)]
    ring
  have hsum : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, (A + B * ((j + 1 : ℕ) : ℝ))) =
        (A + B / 2) * (k : ℝ) + (B / 2) * (k : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  change (∑ j ∈ Finset.range k,
      (mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
        gamma * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))))) =
      (A + B / 2) * (k : ℝ) + (B / 2) * (k : ℝ) ^ 2
  calc
    (∑ j ∈ Finset.range k,
        (mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
          gamma * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))))) =
        ∑ j ∈ Finset.range k, (A + B * ((j + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint j
    _ = (A + B / 2) * (k : ℝ) + (B / 2) * (k : ℝ) ^ 2 := hsum k

/-- Under the size conditions of `mckayWormaldRegularPaperScale_signed_correction_sub_one_bound`,
both adjacent factors (with the lower and the upper error constants) are positive. -/
theorem mckayWormaldRegularPaperScale_adjacent_factor_pos
    {N D K : ℝ}
    (hN : 0 < N) (hD4 : 4 ≤ D) (hK : 0 < K)
    (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N)
    (hTsmall :
      200000000000000 * ((D ^ 2 + K) / (N * D * (D - 1))) ≤ 1 / 4) :
    let M := N * D
    let M2 := N * D * (D - 1)
    let M3 := N * D * (D - 1) * (D - 2)
    let S := D ^ 2 + K
    let alpha := 4 * M3 / M ^ 2 + 8 * K / M
    let beta := M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
    let T := S / M2
    0 < M2 ^ 2 / (4 * K * M ^ 2) *
        (1 + alpha - beta - 200000000000000 * T) ∧
      0 < M2 ^ 2 / (4 * K * M ^ 2) *
        (1 + alpha - beta + 100000000000000 * T) := by
  dsimp
  let M : ℝ := N * D
  let M2 : ℝ := N * D * (D - 1)
  let M3 : ℝ := N * D * (D - 1) * (D - 2)
  let S : ℝ := D ^ 2 + K
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let beta : ℝ := M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
    16 * K * M3 / M2 ^ 2
  let T : ℝ := S / M2
  have hD : 0 < D := by nlinarith
  have hD1 : 0 < D - 1 := by nlinarith
  have hlead : 0 < M2 ^ 2 / (4 * K * M ^ 2) := by
    dsimp [M, M2]
    positivity
  have halpha_eq :
      alpha = 4 * ((D - 1) * (D - 2)) / (N * D) + 8 * K / (N * D) := by
    dsimp [alpha, M3, M2, M]
    field_simp [ne_of_gt hN, ne_of_gt hD]
  have halpha : alpha ≤ 1 / 512 := by
    rw [halpha_eq]
    exact (mckayWormaldRegularPaperScale_corrections_small hN hD4 hquad hKN).1
  have hbeta_eq :
      beta =
        (N * D * (D - 1) * (D - 2)) ^ 2 /
            ((N * D) * (N * D * (D - 1)) ^ 2) +
          2 * (N * D * (D - 1)) ^ 2 / (N * D) ^ 3 +
          16 * K * (N * D * (D - 1) * (D - 2)) /
            (N * D * (D - 1)) ^ 2 := by
    dsimp [beta, M3, M2, M]
  have halpha_beta_rhs_eq :
      2 * alpha =
        2 * (4 * (N * D * (D - 1) * (D - 2)) / (N * D) ^ 2 +
          8 * K / (N * D)) := by
    dsimp [alpha, M3, M2, M]
  have hbeta' : beta ≤ 2 * alpha := by
    rw [hbeta_eq, halpha_beta_rhs_eq]
    exact mckayWormaldRegularPaperScale_beta_le_two_alpha hN hD4 hK
  have hT : 0 ≤ T := by
    dsimp [T, S, M2]
    positivity
  have hlower :
      0 < 1 + alpha - beta - 200000000000000 * T := by
    nlinarith [halpha, hbeta', hT, hTsmall]
  have hupper :
      0 < 1 + alpha - beta + 100000000000000 * T := by
    nlinarith [halpha, hbeta', hT]
  constructor
  · exact mul_pos hlead hlower
  · exact mul_pos hlead hupper

/-- For `4 ≤ d(n) = o(√n)`, eventually every `0 < K ≤ N₂ + 1` satisfies the window condition
`200000000000000 (d² + K) / (n d (d - 1)) ≤ 1 / 4`. -/
theorem mckayWormaldSelectors_eventually_paperScale_error_window
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ K : ℝ, 0 < K →
        K ≤ ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) →
        200000000000000 *
            (((d n : ℝ) ^ 2 + K) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) ≤ 1 / 4 := by
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hsum : Tendsto
      (fun n : ℕ =>
        (d n : ℝ) ^ 2 / (n : ℝ) +
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hsq.add hN2
  have hscaled : Tendsto
      (fun n : ℕ =>
        (200000000000000 / 12 : ℝ) *
          ((d n : ℝ) ^ 2 / (n : ℝ) +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsum.const_mul (200000000000000 / 12 : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (200000000000000 / 12 : ℝ) *
          ((d n : ℝ) ^ 2 / (n : ℝ) +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) <
        1 / 4 :=
    (tendsto_order.1 hscaled).2 _ (by norm_num)
  filter_upwards [hd, hsmall, eventually_gt_atTop (0 : ℕ)] with n hdn hs hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hD4 : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
  have hDprod : 12 ≤ (d n : ℝ) * ((d n : ℝ) - 1) := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hD4) (by nlinarith : 0 ≤ (d n : ℝ) + 3)
    nlinarith
  have hden : 12 * (n : ℝ) ≤
      (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hDprod (by positivity : 0 ≤ (n : ℝ))
    nlinarith
  intro K hK hKupper
  have hnum :
      (d n : ℝ) ^ 2 + K ≤
        (d n : ℝ) ^ 2 +
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) := by
    linarith
  have hfrac :
      ((d n : ℝ) ^ 2 + K) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤
        ((d n : ℝ) ^ 2 +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)) /
          (12 * (n : ℝ)) := by
    calc
      ((d n : ℝ) ^ 2 + K) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤
          ((d n : ℝ) ^ 2 + K) / (12 * (n : ℝ)) :=
        div_le_div_of_nonneg_left
          (add_nonneg (sq_nonneg _) hK.le) (by positivity) hden
      _ ≤ ((d n : ℝ) ^ 2 +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)) /
          (12 * (n : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
  calc
    (200000000000000 : ℝ) *
          (((d n : ℝ) ^ 2 + K) /
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) ≤
        (200000000000000 : ℝ) *
          (((d n : ℝ) ^ 2 +
              ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)) /
            (12 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hfrac
        (by norm_num : (0 : ℝ) ≤ 200000000000000)
    _ = (200000000000000 / 12 : ℝ) *
          ((d n : ℝ) ^ 2 / (n : ℝ) +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      field_simp [ne_of_gt hnreal]
    _ ≤ 1 / 4 := le_of_lt hs

/-- For `4 ≤ d(n) = o(√n)`, `(N₂ + 1)² / (n d²) → 0`. This makes the squared prefix correction
small enough for the lower signed bound. -/
lemma mckayWormaldN2_plus_one_sq_div_n_degree_sq_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto (fun n : ℕ =>
      ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
        ((n : ℝ) * (d n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hdle := mckayWormald_degree_le_n_eventually d hdegree
  have hlogn2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
    have hn := h.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    change Tendsto ((fun x : ℝ => Real.log x ^ 2 / x) ∘
      (fun n : ℕ => (n : ℝ))) atTop (𝓝 0)
    exact hn
  have hlogM2 : Tendsto (fun n : ℕ =>
      Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
    have hupper : ∀ᶠ n : ℕ in atTop,
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 / (n : ℝ) ≤
          4 * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by
      filter_upwards [hd, hdle, eventually_gt_atTop (0 : ℕ)] with n hdn hd_n hn
      have hMnat : 0 < n * d n / 2 := by
        have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
        exact Nat.div_pos (by omega) (by norm_num)
      have hMle_nat : n * d n / 2 ≤ n * n := by
        exact (Nat.div_le_self (n * d n) 2).trans
          (Nat.mul_le_mul_left n hd_n)
      have hmpos : 0 < ((n * d n / 2 : ℕ) : ℝ) := by
        exact_mod_cast hMnat
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hMle : ((n * d n / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        norm_num [pow_two]
        exact_mod_cast hMle_nat
      have hlog : Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          Real.log ((n : ℝ) ^ 2) := by
        exact Real.strictMonoOn_log.monotoneOn hmpos
          (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity) hMle
      rw [Real.log_pow] at hlog
      have hlognonneg : 0 ≤ Real.log (((n * d n / 2 : ℕ) : ℝ)) := by
        have hMone : 1 ≤ n * d n / 2 := by
          have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
          omega
        exact Real.log_nonneg (by exact_mod_cast hMone)
      have hlognnonneg : 0 ≤ Real.log (n : ℝ) := by
        have hn_one : 1 ≤ n := by omega
        exact Real.log_nonneg (by exact_mod_cast hn_one)
      have hsquare : Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 ≤
          (2 * Real.log (n : ℝ)) ^ 2 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hsquare (le_of_lt hnpos)
      calc
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 / (n : ℝ) ≤
            (2 * Real.log (n : ℝ)) ^ 2 / (n : ℝ) := hdiv
        _ = 4 * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by ring
    have hlow : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 / (n : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      (by simpa using hlogn2.const_mul 4) hlow hupper
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun n : ℕ =>
      (3 / 16 : ℝ) *
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 / (n : ℝ)) +
        12 * ((d n : ℝ) ^ 2 / (n : ℝ)) +
        (3 / 4 : ℝ) * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    convert ((hlogM2.const_mul (3 / 16 : ℝ)).add
      (hsq.const_mul 12)).add (hinv.const_mul (3 / 4 : ℝ)) using 1
    all_goals ring_nf
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) ^ 2) ≤
        (3 / 16 : ℝ) *
            (Real.log (((n * d n / 2 : ℕ) : ℝ)) ^ 2 / (n : ℝ)) +
          12 * ((d n : ℝ) ^ 2 / (n : ℝ)) +
          (3 / 4 : ℝ) * ((n : ℝ))⁻¹ := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    let L : ℝ := Real.log (((n * d n / 2 : ℕ) : ℝ))
    let D : ℝ := (d n : ℝ)
    let N : ℝ := ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)
    have hMnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hN2 := mckayWormaldN2_cast_le (n := n) (d := d n) hMnat
    have hN : N ≤ L + 2 * D ^ 2 + 2 := by
      dsimp [N, L, D]
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith [hN2]
    have hD4 : (4 : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast hdn
    have hDpos : 0 < D := by linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hLnonneg : 0 ≤ L := by
      dsimp [L]
      have hMone : 1 ≤ n * d n / 2 := by
        have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
        omega
      exact Real.log_nonneg (by exact_mod_cast hMone)
    have hNnonneg : 0 ≤ N := by positivity
    have hNsq : N ^ 2 ≤ 3 * L ^ 2 + 12 * D ^ 4 + 12 := by
      nlinarith [sq_nonneg (L - 2 * D ^ 2),
        sq_nonneg (L - 2), sq_nonneg (2 * D ^ 2 - 2)]
    have hdenpos : 0 < (n : ℝ) * D ^ 2 := by positivity
    have hmain :
        N ^ 2 / ((n : ℝ) * D ^ 2) ≤
          3 * L ^ 2 / ((n : ℝ) * D ^ 2) +
          12 * D ^ 4 / ((n : ℝ) * D ^ 2) +
          12 / ((n : ℝ) * D ^ 2) := by
      exact (div_le_div_of_nonneg_right hNsq hdenpos.le).trans_eq
        (by ring)
    have hDsq : 16 ≤ D ^ 2 := by nlinarith
    have hden : 16 * (n : ℝ) ≤ (n : ℝ) * D ^ 2 := by
      have hden' := mul_le_mul_of_nonneg_left hDsq (le_of_lt hnpos)
      nlinarith
    have hLdiv :
        3 * L ^ 2 / ((n : ℝ) * D ^ 2) ≤
          (3 / 16 : ℝ) * (L ^ 2 / (n : ℝ)) := by
      have hleft : 0 ≤ 3 * L ^ 2 := by positivity
      calc
        3 * L ^ 2 / ((n : ℝ) * D ^ 2) ≤
            3 * L ^ 2 / (16 * (n : ℝ)) :=
          div_le_div_of_nonneg_left hleft (by positivity) hden
        _ = (3 / 16 : ℝ) * (L ^ 2 / (n : ℝ)) := by
          field_simp [ne_of_gt hnpos]
    have hDterm :
        12 * D ^ 4 / ((n : ℝ) * D ^ 2) = 12 * (D ^ 2 / (n : ℝ)) := by
      field_simp [ne_of_gt hnpos, ne_of_gt hDpos]
    have hinvterm :
        12 / ((n : ℝ) * D ^ 2) ≤ (3 / 4 : ℝ) * ((n : ℝ))⁻¹ := by
      calc
        12 / ((n : ℝ) * D ^ 2) ≤ 12 / (16 * (n : ℝ)) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = (3 / 4 : ℝ) * ((n : ℝ))⁻¹ := by
          field_simp [ne_of_gt hnpos]
          norm_num
    dsimp [L, D, N] at *
    calc
      ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) ^ 2) =
          N ^ 2 / ((n : ℝ) * D ^ 2) := by rfl
      _ ≤ 3 * L ^ 2 / ((n : ℝ) * D ^ 2) +
          12 * D ^ 4 / ((n : ℝ) * D ^ 2) +
          12 / ((n : ℝ) * D ^ 2) := hmain
      _ ≤ (3 / 16 : ℝ) * (L ^ 2 / (n : ℝ)) +
          12 * (D ^ 2 / (n : ℝ)) +
          (3 / 4 : ℝ) * ((n : ℝ))⁻¹ := by
        exact add_le_add (add_le_add hLdiv (le_of_eq hDterm)) hinvterm
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
        ((n : ℝ) * (d n : ℝ) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

/-- For `4 ≤ d(n) = o(√n)`, the positive part `e` of the upper quadratic coefficient eventually
satisfies `e (N₂ + 1)² ≤ 1`, the side condition of
`mckayWormald_factorial_exponential_positive_quadratic_moment_upper`. Taking the positive part
keeps the statement valid when the coefficient itself becomes nonpositive. -/
lemma mckayWormaldSelectors_eventually_positive_quadratic_slack_cutoff
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n : ℝ)
      let D : ℝ := (d n : ℝ)
      let beta : ℝ :=
        4 / (N * D) - 8 * (D - 2) / (N * D * (D - 1)) +
          50000000000000 / (N * D * (D - 1))
      let e : ℝ := max beta 0
      e * (((mckayWormaldN2 n (d n) : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have hcut :=
    mckayWormaldN2_plus_one_sq_div_n_degree_sq_tendsto_zero d hd hdegree
  have hscaled : Tendsto (fun n : ℕ =>
      (100000000000000 : ℝ) *
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) ^ 2))) atTop (𝓝 0) := by
    simpa using hcut.const_mul (100000000000000 : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (100000000000000 : ℝ) *
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) ^ 2)) ≤ 1 := by
    filter_upwards [(tendsto_order.1 hscaled).2 (1 : ℝ) (by norm_num)] with n hn
    exact hn.le
  filter_upwards [hd, hsmall, eventually_gt_atTop (0 : ℕ)] with n hdn hs hn
  dsimp
  let N : ℝ := (n : ℝ)
  let D : ℝ := (d n : ℝ)
  let M : ℝ := ((mckayWormaldN2 n (d n) : ℕ) : ℝ)
  let Mp : ℝ := ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hdn
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hMle : M ≤ Mp := by
    dsimp [M, Mp]
    exact_mod_cast (Nat.le_succ (mckayWormaldN2 n (d n)))
  have hMnonneg : 0 ≤ M := by positivity
  have hMpnonneg : 0 ≤ Mp := by positivity
  have hbeta :
      4 / (N * D) - 8 * (D - 2) / (N * D * (D - 1)) +
          50000000000000 / (N * D * (D - 1)) ≤
        50000000000000 / (N * D * (D - 1)) := by
    have hdenN : 0 < N * D := by positivity
    have hden : 0 < N * D * (D - 1) := by positivity
    field_simp [ne_of_gt hdenN, ne_of_gt hD1, ne_of_gt hden]
    nlinarith
  have hebound :
      max
          (4 / (N * D) - 8 * (D - 2) / (N * D * (D - 1)) +
            50000000000000 / (N * D * (D - 1))) 0 ≤
        50000000000000 / (N * D * (D - 1)) := by
    apply max_le hbeta
    positivity
  have hden_compare :
      50000000000000 / (N * D * (D - 1)) ≤
        100000000000000 / (N * D ^ 2) := by
    have hD0 : 0 ≤ D := by linarith
    have hD2 : 0 ≤ D - 2 := by linarith
    have hprod : 0 ≤ N * D * (D - 2) := by
      exact mul_nonneg (mul_nonneg hN.le hD0) hD2
    have hden_order : N * D ^ 2 / 2 ≤ N * D * (D - 1) := by
      nlinarith
    have hnum : (0 : ℝ) ≤ 50000000000000 := by norm_num
    calc
      50000000000000 / (N * D * (D - 1)) ≤
          50000000000000 / (N * D ^ 2 / 2) := by
        exact div_le_div_of_nonneg_left hnum (by positivity) hden_order
      _ = 100000000000000 / (N * D ^ 2) := by
        field_simp [ne_of_gt hN, ne_of_gt hD]
        norm_num
  have hmain :
      max
          (4 / (N * D) - 8 * (D - 2) / (N * D * (D - 1)) +
            50000000000000 / (N * D * (D - 1))) 0 * M ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hebound (sq_nonneg M)
    have hmul' := mul_le_mul_of_nonneg_right hden_compare (sq_nonneg Mp)
    have hM_sq : M ^ 2 ≤ Mp ^ 2 := by
      nlinarith
    have ht : 0 ≤
        50000000000000 / (N * D * (D - 1)) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hM_sq ht
    have hfrac :
        100000000000000 / (N * D ^ 2) * Mp ^ 2 =
          100000000000000 * (Mp ^ 2 / (N * D ^ 2)) := by
      field_simp [ne_of_gt hN, ne_of_gt hD]
    have hcutoff :
        100000000000000 * (Mp ^ 2 / (N * D ^ 2)) ≤ 1 := by
      dsimp [Mp, N, D]
      exact hs
    calc
      max
          (4 / (N * D) - 8 * (D - 2) / (N * D * (D - 1)) +
            50000000000000 / (N * D * (D - 1))) 0 * M ^ 2 ≤
          50000000000000 / (N * D * (D - 1)) * M ^ 2 := hmul
      _ ≤ 50000000000000 / (N * D * (D - 1)) * Mp ^ 2 := hstep
      _ ≤ 100000000000000 / (N * D ^ 2) * Mp ^ 2 := hmul'
      _ = 100000000000000 * (Mp ^ 2 / (N * D ^ 2)) := hfrac
      _ ≤ 1 := hcutoff
  exact hmain

/-- For `d ≥ 4` and `|γ| ≤ 200000000000000`, the correction of one adjacent factor satisfies
`|R(n, d, j + 1) + γ (d² + j + 1) / (n d (d - 1))| ≤ 10^15 (d / n + (j + 1) / (n d))`. -/
lemma mckayWormaldRegularPaperScale_correction_abs_le_degree_cutoff_scale
    {n d j : ℕ} {gamma : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d)
    (hgamma : |gamma| ≤ 200000000000000) :
    |mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
        gamma * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))| ≤
      1000000000000000 *
        ((d : ℝ) / (n : ℝ) +
          ((j + 1 : ℕ) : ℝ) / ((n : ℝ) * (d : ℝ))) := by
  let N : ℝ := (n : ℝ)
  let D : ℝ := (d : ℝ)
  let K : ℝ := ((j + 1 : ℕ) : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hR :
      |(D ^ 2 - 4 * D + 2 + 8 * K) / (N * D) -
          16 * K * (D - 2) / (N * D * (D - 1))| ≤
        24 * (D / N + K / (N * D)) := by
    rw [abs_le]
    constructor
    · field_simp [ne_of_gt hN, ne_of_gt hD, ne_of_gt hD1]
      nlinarith [sq_nonneg (D - 4)]
    · field_simp [ne_of_gt hN, ne_of_gt hD, ne_of_gt hD1]
      nlinarith [sq_nonneg (D - 4)]
  have hT :
      (D ^ 2 + K) / (N * D * (D - 1)) ≤
        D / N + K / (N * D) := by
    have hD1' : 1 ≤ D - 1 := by linarith
    have hden : N * D ≤ N * D * (D - 1) := by
      have hden' := mul_le_mul_of_nonneg_left hD1' (mul_nonneg hN.le hD.le)
      nlinarith
    have hnum : 0 ≤ D ^ 2 + K := by positivity
    calc
      (D ^ 2 + K) / (N * D * (D - 1)) ≤
          (D ^ 2 + K) / (N * D) := by
        exact div_le_div_of_nonneg_left hnum (by positivity) hden
      _ = D / N + K / (N * D) := by
        field_simp [ne_of_gt hN, ne_of_gt hD]
  have hTnonneg : 0 ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by positivity
  have hgammaT :
      |gamma * ((D ^ 2 + K) / (N * D * (D - 1)))| ≤
        200000000000000 * (D / N + K / (N * D)) := by
    rw [abs_mul, abs_of_nonneg hTnonneg]
    calc
      |gamma| * ((D ^ 2 + K) / (N * D * (D - 1))) ≤
          200000000000000 * ((D ^ 2 + K) / (N * D * (D - 1))) :=
        mul_le_mul_of_nonneg_right hgamma hTnonneg
      _ ≤ 200000000000000 * (D / N + K / (N * D)) :=
        mul_le_mul_of_nonneg_left hT (by norm_num)
  rw [mckayWormaldRegularLemma44RelativeCorrection_eq_explicit hn (by omega)]
  dsimp [N, D, K] at *
  calc
    |(D ^ 2 - 4 * D + 2 + 8 * K) / (N * D) -
        16 * K * (D - 2) / (N * D * (D - 1)) +
        gamma * ((D ^ 2 + K) / (N * D * (D - 1)))| ≤
        |(D ^ 2 - 4 * D + 2 + 8 * K) / (N * D) -
          16 * K * (D - 2) / (N * D * (D - 1))| +
        |gamma * ((D ^ 2 + K) / (N * D * (D - 1)))| := abs_add_le _ _
    _ ≤ 24 * (D / N + K / (N * D)) +
        200000000000000 * (D / N + K / (N * D)) :=
      add_le_add hR hgammaT
    _ ≤ 1000000000000000 * (D / N + K / (N * D)) := by
      have hQ : 0 ≤ D / N + K / (N * D) := by positivity
      nlinarith

/-- For `4 ≤ d(n) = o(√n)`, eventually
`10^30 · ((d - 1)² / 4) · (d / n + (N₂ + 1) / (n d))² ≤ d² / n`: the squared correction, weighted
by the factorial mean, is within the error scale `d² / n`. -/
lemma mckayWormaldSelectors_eventually_paperScale_prefix_square_weight_bound
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      (1000000000000000 : ℝ) ^ 2 *
          (((d n : ℝ) - 1) ^ 2 / 4) *
          ((d n : ℝ) / (n : ℝ) +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) /
              ((n : ℝ) * (d n : ℝ))) ^ 2 ≤
        (d n : ℝ) ^ 2 / (n : ℝ) := by
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hcut := mckayWormaldN2_plus_one_sq_div_n_degree_sq_tendsto_zero d hd hdegree
  have hsum : Tendsto (fun n : ℕ =>
      2 * (1000000000000000 : ℝ) ^ 2 *
        ((d n : ℝ) ^ 2 / (n : ℝ) +
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
            ((n : ℝ) * (d n : ℝ) ^ 2))) atTop (𝓝 0) := by
    convert (hsq.add hcut).const_mul
      (2 * (1000000000000000 : ℝ) ^ 2) using 1
    all_goals ring_nf
  have hsmall : ∀ᶠ n : ℕ in atTop,
      2 * (1000000000000000 : ℝ) ^ 2 *
        ((d n : ℝ) ^ 2 / (n : ℝ) +
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
            ((n : ℝ) * (d n : ℝ) ^ 2)) ≤ 1 := by
    filter_upwards [(tendsto_order.1 hsum).2 (1 : ℝ) (by norm_num)] with n hn
    exact hn.le
  filter_upwards [hd, hsmall, eventually_gt_atTop (0 : ℕ)] with n hdn hs hn
  let D : ℝ := (d n : ℝ)
  let L : ℝ := ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hdn
  have hDpos : 0 < D := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLnonneg : 0 ≤ L := by positivity
  have hQsq :
      (D / (n : ℝ) + L / ((n : ℝ) * D)) ^ 2 ≤
        2 * (D ^ 2 / (n : ℝ) ^ 2) +
          2 * (L ^ 2 / ((n : ℝ) ^ 2 * D ^ 2)) := by
    have hgeneric (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
      nlinarith [sq_nonneg (x - y)]
    have hg := hgeneric (D / (n : ℝ)) (L / ((n : ℝ) * D))
    convert hg using 1
    all_goals field_simp [ne_of_gt hnpos, ne_of_gt hDpos]
  have ha : ((D - 1) ^ 2 / 4) ≤ D ^ 2 := by
    nlinarith [sq_nonneg D, sq_nonneg (D - 1)]
  have hfirst :
      (1000000000000000 : ℝ) ^ 2 * ((D - 1) ^ 2 / 4) *
          (D / (n : ℝ) + L / ((n : ℝ) * D)) ^ 2 ≤
        (1000000000000000 : ℝ) ^ 2 * D ^ 2 *
          (2 * (D ^ 2 / (n : ℝ) ^ 2) +
            2 * (L ^ 2 / ((n : ℝ) ^ 2 * D ^ 2))) := by
    have hnonneg : 0 ≤ (1000000000000000 : ℝ) ^ 2 *
        (D / (n : ℝ) + L / ((n : ℝ) * D)) ^ 2 := by positivity
    have hfirst' := mul_le_mul_of_nonneg_right ha hnonneg
    have hsecond' := mul_le_mul_of_nonneg_left hQsq
      (by positivity : (0 : ℝ) ≤ (1000000000000000 : ℝ) ^ 2 * D ^ 2)
    nlinarith
  have hrewrite :
      (1000000000000000 : ℝ) ^ 2 * D ^ 2 *
          (2 * (D ^ 2 / (n : ℝ) ^ 2) +
            2 * (L ^ 2 / ((n : ℝ) ^ 2 * D ^ 2))) =
        (D ^ 2 / (n : ℝ)) *
          (2 * (1000000000000000 : ℝ) ^ 2 *
            (D ^ 2 / (n : ℝ) + L ^ 2 / ((n : ℝ) * D ^ 2))) := by
    field_simp [ne_of_gt hnpos, ne_of_gt hDpos]
  calc
    (1000000000000000 : ℝ) ^ 2 * ((D - 1) ^ 2 / 4) *
          (D / (n : ℝ) + L / ((n : ℝ) * D)) ^ 2 ≤
        (1000000000000000 : ℝ) ^ 2 * D ^ 2 *
          (2 * (D ^ 2 / (n : ℝ) ^ 2) +
            2 * (L ^ 2 / ((n : ℝ) ^ 2 * D ^ 2))) := hfirst
    _ = (D ^ 2 / (n : ℝ)) *
          (2 * (1000000000000000 : ℝ) ^ 2 *
            (D ^ 2 / (n : ℝ) + L ^ 2 / ((n : ℝ) * D ^ 2))) := hrewrite
    _ ≤ D ^ 2 / (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = D ^ 2 / (n : ℝ) := by ring

/-- For `d ≥ 4` and `n d` even, eventually the factorial tail at the loop cutoff satisfies
`2 ((d - 1) / 2)^(N₁ + 1) / (N₁ + 1)! ≤ d² / n`. -/
lemma mckayWormaldSelectors_eventually_loop_factorial_tail_le_degree_square_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n) :
    ∀ᶠ n : ℕ in atTop,
      2 * (((d n : ℝ) - 1) / 2) ^ (mckayWormaldN1 n (d n) + 1) /
          ((mckayWormaldN1 n (d n) + 1).factorial : ℝ) ≤
        (d n : ℝ) ^ 2 / (n : ℝ) := by
  filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hpar hn
  let M : ℝ := ((n * d n / 2 : ℕ) : ℝ)
  let r : ℕ := mckayWormaldN1 n (d n) + 1
  let a : ℝ := ((d n : ℝ) - 1) / 2
  have hMnat : 0 < n * d n / 2 := by
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact Nat.div_pos (by omega) (by norm_num)
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast hMnat
  have hr : 0 < r := by
    dsimp [r]
    omega
  have hrlower : 4 * (d n - 1) ≤ r := by
    have hmax : 4 * (d n - 1) ≤ mckayWormaldN1 n (d n) := by
      dsimp [mckayWormaldN1]
      exact Nat.le_max_right _ _
    dsimp [r]
    omega
  have hsub : 1 ≤ d n := by omega
  have hrlowerR' : ((4 * (d n - 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hrlower
  rw [Nat.cast_mul, Nat.cast_sub hsub] at hrlowerR'
  norm_num at hrlowerR' ⊢
  have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
  have ha : 0 ≤ a := by
    dsimp [a]
    linarith
  have haratio : a / (r : ℝ) ≤ 1 / 8 := by
    apply (div_le_iff₀ (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)).2
    dsimp [a]
    nlinarith [hrlowerR']
  have hbase : Real.exp 1 * a / (r : ℝ) ≤ 7 / 20 := by
    calc
      Real.exp 1 * a / (r : ℝ) = Real.exp 1 * (a / (r : ℝ)) := by ring
      _ ≤ Real.exp 1 * (1 / 8) :=
        mul_le_mul_of_nonneg_left haratio (le_of_lt (Real.exp_pos 1))
      _ ≤ 7 / 20 := by
        nlinarith [Real.exp_one_lt_d9]
  have htail0 := factorial_div_pow_le_exp_scaled_pow
    (r := r) (x := a) hr ha
  have htail : a ^ r / (r.factorial : ℝ) ≤ (7 / 20 : ℝ) ^ r := by
    exact htail0.trans (pow_le_pow_left₀ (by positivity) hbase r)
  have hebase : (7 / 20 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]
    have hdiv : (7 / 20 : ℝ) ≤ 1 / Real.exp 1 := by
      apply (le_div_iff₀ (Real.exp_pos (1 : ℝ))).2
      nlinarith [Real.exp_one_lt_d9]
    simpa [one_div] using hdiv
  have hpowbase : (7 / 20 : ℝ) ^ r ≤ (Real.exp (-1 : ℝ)) ^ r :=
    pow_le_pow_left₀ (by positivity) hebase r
  have hepow : (Real.exp (-1 : ℝ)) ^ r = Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpowbase' : (7 / 20 : ℝ) ^ r ≤ Real.exp (-(r : ℝ)) :=
    hpowbase.trans_eq hepow
  have hlog : Real.log M ≤ (r : ℝ) := by
    dsimp [M]
    have hceil :
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) ≤
          (mckayWormaldN1 n (d n) : ℝ) := by
      dsimp [mckayWormaldN1]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hplus : (mckayWormaldN1 n (d n) : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hexp_tail : Real.exp (-(r : ℝ)) ≤ 1 / M := by
    have hneg : -(r : ℝ) ≤ -Real.log M := by linarith
    have hexp : Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log M) :=
      Real.exp_le_exp.mpr hneg
    calc
      Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log M) := hexp
      _ = 1 / M := by
        rw [Real.exp_neg, Real.exp_log hMpos]
        simp [div_eq_mul_inv]
  have htailM : a ^ r / (r.factorial : ℝ) ≤ 1 / M :=
    htail.trans (hpowbase'.trans hexp_tail)
  have hMform : M = (n : ℝ) * (d n : ℝ) / 2 := by
    dsimp [M]
    rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  have htarget : 2 * (1 / M) ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by
    calc
      2 * (1 / M) = 2 / M := by ring
      _ ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by
        apply (div_le_div_iff₀ hMpos
          (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn)).2
        rw [hMform]
        field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
          ne_of_gt (show (0 : ℝ) < (d n : ℝ) by
            exact_mod_cast (show 0 < d n by omega))]
        nlinarith [sq_nonneg (d n : ℝ), hdreal]
  have htwice :=
    mul_le_mul_of_nonneg_left htailM (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    2 * (((d n : ℝ) - 1) / 2) ^
          (mckayWormaldN1 n (d n) + 1) /
        ((mckayWormaldN1 n (d n) + 1).factorial : ℝ) =
        2 * (a ^ r / (r.factorial : ℝ)) := by
          dsimp [a, r]
          ring
    _ ≤ 2 * (1 / M) := htwice
    _ ≤ (d n : ℝ) ^ 2 / (n : ℝ) := htarget

set_option maxHeartbeats 2400000 in
/-- For `4 ≤ d(n) = o(√n)`, eventually the cutoff rectangle consists of nonempty classes and the
normalized double-link sum `∑_{m ≤ N₂} |C(0, m, 0)| / |C(0, 0, 0)|` lies between the sums of
products of the lower and upper adjacent factors. This applies
`mckayWormald_fixedRectangle_class_ratio_sum_sandwich_of_adjacent_bounds` to the bounds of
`mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_bracket_paperScale_normalized`. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_paperScale_delta_chain
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        ∀ (weight : ℕ → ℝ),
          (∀ delta ≤ mckayWormaldN2 n (d n), 0 ≤ weight delta) →
          (∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            (∏ j ∈ Finset.range m,
              mckayWormaldRegularPaperScaleAdjacentFactor
                n (d n) j (-200000000000000)) * weight m) ≤
            ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
              ((Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
                weight delta ∧
          (∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
              ((Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
                weight delta) ≤
            ∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
              (∏ j ∈ Finset.range m,
                mckayWormaldRegularPaperScaleAdjacentFactor
                  n (d n) j 100000000000000) * weight m := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hpoint :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_bracket_paperScale_normalized
      d hd hpar hdegree
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  have hscale := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hwindow := mckayWormaldSelectors_eventually_paperScale_error_window d hd hdegree
  filter_upwards [hrect, hpoint, hquad, hscale, hwindow, hd,
    eventually_gt_atTop (0 : ℕ)] with n hrect hpoint hquad hscale hwindow hdn hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  let lower : ℕ → ℝ := fun j =>
    mckayWormaldRegularPaperScaleAdjacentFactor n (d n) j (-200000000000000)
  let upper : ℕ → ℝ := fun j =>
    mckayWormaldRegularPaperScaleAdjacentFactor n (d n) j 100000000000000
  have hratio : ∀ j < mckayWormaldN2 n (d n),
      lower j ≤
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ∧
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        upper j := by
    intro j hj
    have hjp1 : j + 1 ≤ mckayWormaldN2 n (d n) := by omega
    have hjle : j ≤ mckayWormaldN2 n (d n) := by omega
    let i : mckayWormaldClassIndex n (d n) :=
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0
    have hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) := by
      dsimp [i, mckayWormaldFixedRectangleClassIndex]
      exact Nat.min_le_right _ _
    have hpos : 0 < (i.2.1.1 : ℕ) := by
      dsimp [i, mckayWormaldFixedRectangleClassIndex]
      rw [Nat.min_eq_left hjp1]
      omega
    have hiell : (i.1.1 : ℕ) = 0 := by
      dsimp [i]
      simp [mckayWormaldFixedRectangleClassIndex]
    have hit : (i.2.2.1 : ℕ) = 0 := by
      dsimp [i]
      simp [mckayWormaldFixedRectangleClassIndex]
    have hpoint_i := hpoint i hi hpos hiell hit
    dsimp only at hpoint_i
    have hdoublepred :
        mckayWormaldClassIndexDoublePred i =
          mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0 := by
      apply Prod.ext
      · apply Fin.ext
        simp [i, mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left hjp1, Nat.min_eq_left hjle]
      · apply Prod.ext
        · apply Fin.ext
          simp [i, mckayWormaldClassIndexDoublePred,
            mckayWormaldFixedRectangleClassIndex,
            Nat.min_eq_left hjp1, Nat.min_eq_left hjle]
        · apply Fin.ext
          simp [i, mckayWormaldClassIndexDoublePred,
            mckayWormaldFixedRectangleClassIndex,
            Nat.min_eq_left hjp1, Nat.min_eq_left hjle]
    rw [hdoublepred] at hpoint_i
    simpa [lower, upper, mckayWormaldRegularPaperScaleAdjacentFactor, i,
      mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hjp1, Nat.min_eq_left hjle,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d n),
      Nat.cast_sub (by omega : 2 ≤ d n), sub_eq_add_neg] using hpoint_i
  have hfactor_pos : ∀ j < mckayWormaldN2 n (d n),
      0 < lower j ∧ 0 < upper j := by
    intro j hj
    have hwindow_j := hwindow ((j + 1 : ℕ) : ℝ) (by positivity)
      (by exact_mod_cast (show j + 1 ≤ mckayWormaldN2 n (d n) + 1 by omega))
    have hKscale : 10240 * (j + 1) ≤ n := by omega
    have hKscaleR : 10240 * ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hKscale
    have hposfactor :=
      mckayWormaldRegularPaperScale_adjacent_factor_pos
        (N := (n : ℝ)) (D := (d n : ℝ))
        (K := ((j + 1 : ℕ) : ℝ))
        (by exact_mod_cast hn) (by exact_mod_cast hdn) (by positivity)
        hquad hKscaleR hwindow_j
    constructor
    · simpa [lower, mckayWormaldRegularPaperScaleAdjacentFactor,
        sub_eq_add_neg] using hposfactor.1
    · simpa [upper, mckayWormaldRegularPaperScaleAdjacentFactor,
        sub_eq_add_neg] using hposfactor.2
  have hlower_nonneg : ∀ j < mckayWormaldN2 n (d n), 0 ≤ lower j := by
    intro j hj
    exact (hfactor_pos j hj).1.le
  have hupper_nonneg : ∀ j < mckayWormaldN2 n (d n), 0 ≤ upper j := by
    intro j hj
    exact (hfactor_pos j hj).2.le
  intro weight hweight
  have hchain :=
    mckayWormald_fixedRectangle_weighted_class_ratio_sum_sandwich_of_adjacent_bounds
      hL hD hT hclasses weight hweight lower upper
      (fun j hj => (hratio j hj).1)
      (fun j hj => (hratio j hj).2)
      hlower_nonneg hupper_nonneg
  simpa [lower, upper] using hchain

/-- The normalized class mass over a rectangle of nonempty classes factors at each fixed `δ`, as in
McKay–Wormald Eqs. (3)–(4): it is the sum over `δ ≤ D` of `|C(0, δ, 0)| / |C(0, 0, 0)|` times
the sum over `ℓ ≤ L` of `|C(ℓ, δ, 0)| / |C(0, δ, 0)|` times the sum over `t ≤ T` of
`|C(ℓ, δ, t)| / |C(ℓ, δ, 0)|`. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_eq_fixedDelta_folds
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hclasses : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) :
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) =
      ∑ delta ∈ Finset.range (D + 1),
        ((Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
          (∑ ell ∈ Finset.range (L + 1),
            ((Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) *
              (∑ t ∈ Finset.range (T + 1),
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ))) := by
  let mass : ℕ → ℕ → ℕ → ℝ := fun ell delta t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ)
  have hpos : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T, 0 < mass a b c := by
    intro a ha b hb c hc
    dsimp [mass]
    exact_mod_cast hclasses a ha b hb c hc
  change
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          mass ell delta t / mass 0 0 0) =
      ∑ delta ∈ Finset.range (D + 1),
        (mass 0 delta 0 / mass 0 0 0) *
          (∑ ell ∈ Finset.range (L + 1),
            (mass ell delta 0 / mass 0 delta 0) *
              (∑ t ∈ Finset.range (T + 1),
                mass ell delta t / mass ell delta 0))
  have hzero : 0 < mass 0 0 0 := hpos 0 (by omega) 0 (by omega) 0 (by omega)
  have hzero0 : mass 0 0 0 ≠ 0 := ne_of_gt hzero
  have hdelta : ∀ delta ≤ D, 0 < mass 0 delta 0 := by
    intro delta hdelta
    exact hpos 0 (by omega) delta hdelta 0 (by omega)
  have hell : ∀ ell ≤ L, ∀ delta ≤ D, 0 < mass ell delta 0 := by
    intro ell hell delta hdelta
    exact hpos ell hell delta hdelta 0 (by omega)
  calc
    (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mass ell delta t / mass 0 0 0) =
        ∑ delta ∈ Finset.range (D + 1),
          ∑ t ∈ Finset.range (T + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mass ell delta t / mass 0 0 0 := by
      rw [Finset.sum_comm]
    _ = ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (T + 1),
              mass ell delta t / mass 0 0 0 := by
      apply Finset.sum_congr rfl
      intro delta hdelta_mem
      rw [Finset.sum_comm]
    _ = ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (T + 1),
              (mass 0 delta 0 / mass 0 0 0) *
                ((mass ell delta 0 / mass 0 delta 0) *
                  (mass ell delta t / mass ell delta 0)) := by
      apply Finset.sum_congr rfl
      intro delta hdelta_mem
      apply Finset.sum_congr rfl
      intro ell hell_mem
      apply Finset.sum_congr rfl
      intro t ht_mem
      have hdelta_le : delta ≤ D := by
        have := Finset.mem_range.mp hdelta_mem
        omega
      have hell_le : ell ≤ L := by
        have := Finset.mem_range.mp hell_mem
        omega
      have hmass : 0 < mass ell delta 0 := hell ell hell_le delta hdelta_le
      have hmass_delta : 0 < mass 0 delta 0 := hdelta delta hdelta_le
      field_simp [hzero0, ne_of_gt hmass, ne_of_gt hmass_delta]
    _ = ∑ delta ∈ Finset.range (D + 1),
          (mass 0 delta 0 / mass 0 0 0) *
            (∑ ell ∈ Finset.range (L + 1),
              (mass ell delta 0 / mass 0 delta 0) *
                (∑ t ∈ Finset.range (T + 1),
                  mass ell delta t / mass ell delta 0)) := by
      apply Finset.sum_congr rfl
      intro delta hdelta_mem
      simp_rw [Finset.mul_sum]

set_option maxHeartbeats 3600000 in
/-- An upper bound on the loop-class sum at fixed `δ` along a chain of class indices: the sum of
`|C(ℓ, δ, 0)| / |C(0, δ, 0)|` over `ℓ ≤ L` is at most the factorial series with an exponential
correction that depends on the loop index `j` of each step. The correction is not replaced by
its value at the cutoff. -/
theorem mckayWormaldLSwitching_class_ratio_sum_le_exp_indexed_correction
    {n d L delta : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hpred : ∀ j < L,
      mckayWormaldClassIndexPred (idx (j + 1)) = idx j)
    (hloop_pos : ∀ j < L, 0 < (idx (j + 1)).1.1)
    (hdelta_coord : ∀ j ≤ L, (idx j).2.1.1 = delta)
    (hzero : ∀ j ≤ L, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ L,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ L,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (idx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (idx j))
    (hcoord : ∀ j ≤ L, (idx j).1.1 = j) :
    (∑ k ∈ Finset.range (L + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
      ∑ k ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k,
            (1 + 2 * (((2 * (j + 1) + 4 * delta +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
              (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)))) := by
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let q : ℕ → ℝ := fun j =>
    2 * (((2 * (j + 1) + 4 * delta +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)
  let lower : ℕ → ℝ := fun _ => 0
  let upper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) * (1 + q j)
  have hcard' : ∀ j ≤ L, 0 < classMass j := by
    intro j hj
    dsimp [classMass]
    exact_mod_cast hcard j hj
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    positivity
  have hlower' : ∀ j < L,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    dsimp [lower]
    have hnext : 0 < classMass (j + 1) := hcard' (j + 1) (by omega)
    have hcur : 0 < classMass j := hcard' j (by omega)
    exact (div_pos hnext hcur).le
  have hupper' : ∀ j < L,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := by omega
    have hstep :=
      mckayWormaldLSwitching_adjacentClass_ratio_relative_bounds
        (idx (j + 1)) (hloop_pos j hj) (hzero (j + 1) hjp1)
        (hcard (j + 1) hjp1) hd
        (hrect (j + 1) hjp1).1
    rw [hpred j hj] at hstep
    have hR : 0 < mckayWormaldLSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hrect (j + 1) hjp1).1
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hNreal :
        ((n * d : ℕ) : ℝ) ≤
          2 * (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast (hrect (j + 1) hjp1).2.1
    have hCreal : (0 : ℝ) ≤
        mckayWormaldLSwitchingCollisionCoefficient d := by
      positivity
    have hCcapReal :
        2 * (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) ≤
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast (hrect (j + 1) hjp1).2.2
    have hSreal : (0 : ℝ) ≤
        ((2 * (idx (j + 1)).1.1 + 4 * (idx (j + 1)).2.1.1 : ℕ) : ℝ) := by
      positivity
    have hupperCapacity :=
      mckayWormaldLSwitching_upperEndpoint_correction_le_of_capacity
        (N := ((n * d : ℕ) : ℝ))
        (S := ((2 * (idx (j + 1)).1.1 + 4 * (idx (j + 1)).2.1.1 : ℕ) : ℝ))
        (R := (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))
        (C := (mckayWormaldLSwitchingCollisionCoefficient d : ℝ))
        hRreal hSreal hNreal hCreal hCcapReal
    have hupperCapacity' :
        (((2 * (idx (j + 1)).1.1 + 4 * (idx (j + 1)).2.1.1 +
            mckayWormaldLSwitchingCollisionCoefficient d) *
            mckayWormaldLSwitchingResidual (idx (j + 1)) +
            2 * n * d : ℕ) : ℝ) /
            ((mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) *
              ((mckayWormaldLSwitchingResidual (idx (j + 1)) -
                mckayWormaldLSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
          2 * (((2 * (idx (j + 1)).1.1 + 4 * (idx (j + 1)).2.1.1 : ℕ) : ℝ) +
            (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) + 4) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (Nat.le_of_lt (hrect (j + 1) hjp1).1), mul_assoc] using hupperCapacity
    have hupperCorrection :
        (((2 * (idx (j + 1)).1.1 + 4 * (idx (j + 1)).2.1.1 +
            mckayWormaldLSwitchingCollisionCoefficient d) *
            mckayWormaldLSwitchingResidual (idx (j + 1)) +
            2 * n * d : ℕ) : ℝ) /
            ((mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) *
              ((mckayWormaldLSwitchingResidual (idx (j + 1)) -
                mckayWormaldLSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
          2 * (((2 * (j + 1) + 4 * delta +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℕ) : ℝ) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      calc
        _ ≤ 2 * (((2 * (idx (j + 1)).1.1 + 4 * (idx (j + 1)).2.1.1 : ℕ) : ℝ) +
            (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) + 4) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := hupperCapacity'
        _ = _ := by
          rw [hcoord (j + 1) hjp1, hdelta_coord (j + 1) hjp1]
          push_cast
          ring
    have hmain : 0 ≤
        ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 1 ≤ d by omega)
      have hell : (0 : ℝ) < ((idx (j + 1)).1.1 : ℝ) := by
        exact_mod_cast hloop_pos j hj
      positivity
    have hupper :
        (Fintype.card (mckayWormaldConfigurationClass (idx (j + 1))) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ) ≤
          ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
            (1 + q j) := by
      apply hstep.2.trans
      apply mul_le_mul_of_nonneg_left
      · dsimp [q]
        linarith [hupperCorrection]
      · exact hmain
    simpa [classMass, upper] using hupper
  have hq_one : ∀ j, 0 ≤ 1 + q j := by
    intro j
    linarith [hq j]
  have hupper_nonneg : ∀ j < L, 0 ≤ upper j := by
    intro j hj
    dsimp [upper]
    have hmain : 0 ≤
        ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 1 ≤ d by omega)
      have hell : (0 : ℝ) < ((idx (j + 1)).1.1 : ℝ) := by
        exact_mod_cast hloop_pos j hj
      positivity
    exact mul_nonneg hmain (hq_one j)
  have hterm : ∀ k ∈ Finset.range (L + 1),
      classMass k / classMass 0 ≤
        (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, (1 + q j)) := by
    intro k hk
    have hkL : k ≤ L := by
      have hk' : k < L + 1 := Finset.mem_range.mp hk
      omega
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := k) classMass lower upper
        (fun j hj => hcard' j (by omega))
        (fun j hj => hlower' j (by omega))
        (fun j hj => hupper' j (by omega))
        (fun j hj => by dsimp [lower]; exact le_rfl)
        (fun j hj => hupper_nonneg j (by omega))
    have hfactor :=
      mckayWormaldLSwitching_endpoint_product_factorial
        (m := k) idx (fun j => 1 + q j)
        (fun j hj => hcoord j (by omega))
    calc
      classMass k / classMass 0 ≤
          ∏ j ∈ Finset.range k, upper j := hchain.2
      _ = (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, (1 + q j)) := by
        simpa [upper] using hfactor
  change (∑ k ∈ Finset.range (L + 1),
      classMass k / classMass 0) ≤ _
  have hsum := Finset.sum_le_sum hterm
  calc
    (∑ k ∈ Finset.range (L + 1), classMass k / classMass 0) ≤
        ∑ k ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
            (∏ j ∈ Finset.range k, (1 + q j)) := hsum
    _ = ∑ k ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k,
            (1 + 2 * (((2 * (j + 1) + 4 * delta +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
              (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)))) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply congrArg (fun x =>
        (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) * x)
      apply Finset.prod_congr rfl
      intro j hj
      dsimp [q]
      ring

set_option maxHeartbeats 1600000 in
/-- If `200 (L + D + T + d + 1) ≤ n`, `d ≥ 3` and `n d ≤ 2 R`, then
`0 ≤ 1 - 4 (d² + 12 L d + 3 d + 72 D) / R`. The residual `R` is a parameter, so the lemma
applies at every class of the loop chain. -/
lemma mckayWormald_fixedRectangle_loop_lower_correction_nonneg_of_scale
    {n d L D T R : ℕ}
    (hd : 3 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hR : n * d ≤ 2 * R) :
    0 ≤ 1 -
      4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
        (R : ℝ) := by
  by_cases hR0 : R = 0
  · simp [hR0]
  · have hscaleR :
        (200 : ℝ) * ((L : ℝ) + (D : ℝ) + (T : ℝ) + (d : ℝ) + 1) ≤ (n : ℝ) := by
      exact_mod_cast hscale
    have hRreal : (n : ℝ) * (d : ℝ) ≤ 2 * (R : ℝ) := by
      exact_mod_cast hR
    have hdreal : (3 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hd
    have hLreal : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hDreal : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hTreal : (0 : ℝ) ≤ (T : ℝ) := by positivity
    have hdnonneg : (0 : ℝ) ≤ (d : ℝ) := by linarith
    have hscale_mul := mul_le_mul_of_nonneg_right hscaleR hdnonneg
    have hB :
        8 * ((d : ℝ) ^ 2 + 12 * (L : ℝ) * (d : ℝ) + 3 * (d : ℝ) +
          72 * (D : ℝ)) ≤ (n : ℝ) * (d : ℝ) := by
      have hLD : 0 ≤ (L : ℝ) * (d : ℝ) := mul_nonneg hLreal hdnonneg
      have hTD : 0 ≤ (T : ℝ) * (d : ℝ) := mul_nonneg hTreal hdnonneg
      have hDsq : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
      have hDeltBound : 0 ≤ (D : ℝ) * (200 * (d : ℝ) - 576) := by
        have hbound : (0 : ℝ) ≤ 200 * (d : ℝ) - 576 := by nlinarith
        exact mul_nonneg hDreal hbound
      nlinarith [hscale_mul, hLD, hTD, hDsq, hDeltBound]
    have hRpos : 0 < (R : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero hR0)
    have hcross :
        4 * ((d : ℝ) ^ 2 + 12 * (L : ℝ) * (d : ℝ) + 3 * (d : ℝ) +
          72 * (D : ℝ)) ≤ (R : ℝ) := by
      nlinarith [hRreal, hB]
    have hcross' :
        4 * ((d : ℝ) ^ 2 + 12 * (L : ℝ) * (d : ℝ) + 3 * (d : ℝ) +
          72 * (D : ℝ)) ≤ 1 * (R : ℝ) := by
      simpa using hcross
    have hratio :
        4 * ((d : ℝ) ^ 2 + 12 * (L : ℝ) * (d : ℝ) + 3 * (d : ℝ) +
          72 * (D : ℝ)) / (R : ℝ) ≤ 1 :=
      (div_le_iff₀ hRpos).2 hcross'
    have hrewrite :
        (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) =
          (d : ℝ) ^ 2 + 12 * (L : ℝ) * (d : ℝ) + 3 * (d : ℝ) +
            72 * (D : ℝ) := by
      push_cast
      ring
    rw [hrewrite]
    linarith

set_option maxHeartbeats 3600000 in
/-- A lower bound on the loop-class sum `∑_{ℓ ≤ L} |C(ℓ, δ, 0)| / |C(0, δ, 0)|` at a fixed
`δ ≤ D`, by the factorial series with base `(d - 1) / 2` times a product of correction factors
depending on the residual at each class. -/
theorem mckayWormald_fixedRectangle_loop_ratio_sum_ge_indexed_correction
    {n d L D T delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    (∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ)))) ≤
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT j delta 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx j)) : ℝ)
  let correction : ℕ → ℝ := fun j =>
    1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * correction j
  have hcard' : ∀ j ≤ L, 0 < classMass j := by
    intro j hj
    dsimp [classMass, loopIdx]
    exact_mod_cast hcard j hj delta hdelta 0 (Nat.zero_le _)
  have hloop_pred : ∀ j < L,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hjle : j ≤ L := Nat.le_of_lt hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left hjp1, Nat.min_eq_left hjle]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hloop_pos : ∀ j < L, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    dsimp [loopIdx]
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjp1]
  have hloop_zero : ∀ j ≤ L, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_coord : ∀ j ≤ L, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hloop_rect : ∀ j ≤ L,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    simpa [loopIdx] using hrect j hj delta hdelta 0 (Nat.zero_le _)
  have hcorrection_nonneg : ∀ j < L, 0 ≤ correction j := by
    intro j hj
    dsimp [correction]
    exact mckayWormald_fixedRectangle_loop_lower_correction_nonneg_of_scale
      hd hscale (hloop_rect (j + 1) (Nat.succ_le_of_lt hj)).2.1
  have hlower_nonneg : ∀ j < L, 0 ≤ lower j := by
    intro j hj
    dsimp [lower]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      linarith
    exact mul_nonneg (div_nonneg hd1 (by positivity)) (hcorrection_nonneg j hj)
  have hratio : ∀ j < L,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hloop_le : (loopIdx (j + 1)).1.1 ≤ L := by
      dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hjp1] using hjp1
    have hdelta_le : (loopIdx (j + 1)).2.1.1 ≤ D := by
      dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hdelta] using hdelta
    have hRpos : 0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hloop_rect (j + 1) hjp1).1
    have hd2 : 2 ≤ d := le_trans (by norm_num) hd
    have hstep :=
      mckayWormaldLSwitching_adjacentClass_ratio_uniform_bounds
        (loopIdx (j + 1)) (hloop_pos j hj)
        (hloop_zero (j + 1) hjp1)
        (by simpa [classMass] using hcard' (j + 1) hjp1)
        hd2 (hloop_rect (j + 1) hjp1).1 hRpos hloop_le hdelta_le
        (hloop_rect (j + 1) hjp1).2.1
        (hloop_rect (j + 1) hjp1).2.2
    rw [hloop_pred j hj] at hstep
    simpa [lower, correction, classMass] using hstep.1
  have hterm : ∀ k ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, correction j) ≤
        classMass k / classMass 0 := by
    intro k hk
    have hkL : k ≤ L := by
      have hk' : k < L + 1 := Finset.mem_range.mp hk
      omega
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := k) classMass lower
        (fun j => classMass (j + 1) / classMass j)
        (fun j hj => hcard' j (le_trans hj hkL))
        (fun j hj => hratio j (lt_of_lt_of_le hj hkL))
        (fun j hj => le_rfl)
        (fun j hj => hlower_nonneg j (lt_of_lt_of_le hj hkL))
        (fun j hj =>
          (div_pos (hcard' (j + 1)
            (le_trans (Nat.succ_le_of_lt hj) hkL))
            (hcard' j (le_trans (Nat.le_of_lt hj) hkL))).le)
    have hfactor :=
      mckayWormaldLSwitching_endpoint_product_factorial
        (m := k) loopIdx correction
        (fun j hj => hloop_coord j (le_trans hj hkL))
    have hfactor' :
        (∏ j ∈ Finset.range k, lower j) =
          (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
            (∏ j ∈ Finset.range k, correction j) := by
      simpa [lower] using hfactor
    calc
      (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, correction j) =
          ∏ j ∈ Finset.range k, lower j := hfactor'.symm
      _ ≤ classMass k / classMass 0 := hchain.1
  have hsum :
      (∑ ell ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell, correction j)) ≤
        ∑ ell ∈ Finset.range (L + 1), classMass ell / classMass 0 :=
    Finset.sum_le_sum hterm
  simpa [correction, classMass, loopIdx] using hsum

set_option maxHeartbeats 3600000 in
/-- A lower bound on the loop-class sum at fixed `δ` in which each factor carries the exact reverse
switching error `mckayWormaldLSwitchingReverseError` of its class `(j + 1, δ, 0)`. This finer
bound is needed for the error scale of the outer factorial moment. -/
theorem mckayWormald_fixedRectangle_loop_ratio_sum_ge_raw_correction
    {n d L D T delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    (∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 2 *
            (mckayWormaldLSwitchingReverseError
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) delta 0) : ℝ) ^ 2)))) ≤
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT j delta 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx j)) : ℝ)
  let correction : ℕ → ℝ := fun j =>
    1 - 2 * (mckayWormaldLSwitchingReverseError (loopIdx (j + 1)) : ℝ) /
      (((d : ℝ) - 1) *
        (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) ^ 2)
  let lower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * correction j
  have hcard' : ∀ j ≤ L, 0 < classMass j := by
    intro j hj
    dsimp [classMass, loopIdx]
    exact_mod_cast hcard j hj delta hdelta 0 (Nat.zero_le _)
  have hloop_pred : ∀ j < L,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hjle : j ≤ L := Nat.le_of_lt hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left hjp1, Nat.min_eq_left hjle]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hloop_pos : ∀ j < L, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    dsimp [loopIdx]
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjp1]
  have hloop_zero : ∀ j ≤ L, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_coord : ∀ j ≤ L, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hloop_rect : ∀ j ≤ L,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    simpa [loopIdx] using hrect j hj delta hdelta 0 (Nat.zero_le _)
  have hcorrection_nonneg : ∀ j < L, 0 ≤ correction j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hRpos : 0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hloop_rect (j + 1) hjp1).1
    have hloop_le : (loopIdx (j + 1)).1.1 ≤ L := by
      dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hjp1] using hjp1
    have hdelta_le : (loopIdx (j + 1)).2.1.1 ≤ D := by
      dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hdelta] using hdelta
    have hraw :=
      mckayWormaldLSwitching_lowerEndpoint_correction_le_of_rectangle
        (loopIdx (j + 1)) (hloop_pos j hj) (show 2 ≤ d by omega)
        hRpos hloop_le hdelta_le (hloop_rect (j + 1) hjp1).2.1
    have hcoarse :=
      mckayWormald_fixedRectangle_loop_lower_correction_nonneg_of_scale
        hd hscale (hloop_rect (j + 1) hjp1).2.1
    dsimp [correction]
    linarith
  have hlower_nonneg : ∀ j < L, 0 ≤ lower j := by
    intro j hj
    dsimp [lower]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      linarith
    exact mul_nonneg (div_nonneg hd1 (by positivity)) (hcorrection_nonneg j hj)
  have hratio : ∀ j < L,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hstep :=
      mckayWormaldLSwitching_adjacentClass_ratio_relative_bounds
        (loopIdx (j + 1)) (hloop_pos j hj)
        (hloop_zero (j + 1) hjp1)
        (by simpa [classMass] using hcard' (j + 1) hjp1)
        (show 2 ≤ d by omega) (hloop_rect (j + 1) hjp1).1
    rw [hloop_pred j hj] at hstep
    simpa [lower, correction, classMass] using hstep.1
  have hterm : ∀ k ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, correction j) ≤
        classMass k / classMass 0 := by
    intro k hk
    have hkL : k ≤ L := by
      have hk' : k < L + 1 := Finset.mem_range.mp hk
      omega
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := k) classMass lower
        (fun j => classMass (j + 1) / classMass j)
        (fun j hj => hcard' j (le_trans hj hkL))
        (fun j hj => hratio j (lt_of_lt_of_le hj hkL))
        (fun j hj => le_rfl)
        (fun j hj => hlower_nonneg j (lt_of_lt_of_le hj hkL))
        (fun j hj =>
          (div_pos (hcard' (j + 1)
            (le_trans (Nat.succ_le_of_lt hj) hkL))
            (hcard' j (le_trans (Nat.le_of_lt hj) hkL))).le)
    have hfactor :=
      mckayWormaldLSwitching_endpoint_product_factorial
        (m := k) loopIdx correction
        (fun j hj => hloop_coord j (le_trans hj hkL))
    have hfactor' :
        (∏ j ∈ Finset.range k, lower j) =
          (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
            (∏ j ∈ Finset.range k, correction j) := by
      simpa [lower] using hfactor
    calc
      (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, correction j) =
          ∏ j ∈ Finset.range k, lower j := hfactor'.symm
      _ ≤ classMass k / classMass 0 := hchain.1
  have hsum :
      (∑ ell ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell, correction j)) ≤
        ∑ ell ∈ Finset.range (L + 1), classMass ell / classMass 0 :=
    Finset.sum_le_sum hterm
  simpa [correction, classMass, loopIdx] using hsum

set_option maxHeartbeats 1200000 in
/-- The raw reverse loop error at the class `(j + 1, δ, 0)` is bounded by an expression affine in
`j` and `δ`. Applying the rectangle bound to the local rectangle `L = j + 1`, `D = δ`, rather
than to the whole cutoff rectangle, gives this affine dependence. -/
theorem mckayWormald_fixedRectangle_raw_lower_correction_le_affine
    {n d L D T delta j : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hj : j < L)
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    2 * (mckayWormaldLSwitchingReverseError
      (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) delta 0) : ℝ) /
        (((d : ℝ) - 1) *
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) delta 0) : ℝ) ^ 2) ≤
      8 * (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) /
        ((n : ℝ) * (d : ℝ)) := by
  have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
  let i : mckayWormaldClassIndex n d :=
    mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) delta 0
  have hrecti := hrect (j + 1) hjp1 delta hdelta 0 (Nat.zero_le _)
  have hRpos : 0 < mckayWormaldLSwitchingResidual i :=
    lt_of_le_of_lt (Nat.zero_le _) hrecti.1
  have hloop : i.1.1 ≤ j + 1 := by
    simp [i, mckayWormaldFixedRectangleClassIndex]
  have hdelta' : i.2.1.1 ≤ delta := by
    simp [i, mckayWormaldFixedRectangleClassIndex]
  have hlocal :=
    mckayWormaldLSwitching_lowerEndpoint_correction_le_of_rectangle
      i (by
        simp [i, mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left hjp1])
      (show 2 ≤ d by omega) hRpos hloop hdelta' hrecti.2.1
  have hn : 0 < n := by omega
  have hdn : 0 < (n : ℝ) * (d : ℝ) := by
    positivity
  have hQ : 0 ≤
      (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) := by
    positivity
  have hRreal : 0 < (mckayWormaldLSwitchingResidual i : ℝ) := by
    exact_mod_cast hRpos
  have hdenreal :
      (n : ℝ) * (d : ℝ) ≤
        2 * (mckayWormaldLSwitchingResidual i : ℝ) := by
    exact_mod_cast hrecti.2.1
  have hdiv :
      4 * (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual i : ℝ) ≤
        8 * (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ)) := by
    apply (div_le_div_iff₀ hRreal hdn).2
    nlinarith [hdenreal, hQ]
  have hleft := hlocal
  dsimp [i] at hleft
  dsimp [i] at hdiv
  exact hleft.trans hdiv

set_option maxHeartbeats 1200000 in
/-- If `0 ≤ q_i ≤ 1 / 2` on `s`, then `exp (-2 ∑ q_i) ≤ ∏ (1 - q_i)`. -/
theorem mckayWormald_finset_prod_one_sub_ge_exp_neg_two_sum
    {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (hqhalf : ∀ i ∈ s, q i ≤ 1 / 2) :
    Real.exp (-(2 * ∑ i ∈ s, q i)) ≤ ∏ i ∈ s, (1 - q i) := by
  classical
  have hscalar : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      Real.exp (-(2 * b)) ≤ 1 - b := by
    intro b hb0 hbhalf
    have hpos : (0 : ℝ) < 1 + 2 * b := by linarith
    have hexp : 1 + 2 * b ≤ Real.exp (2 * b) := by
      have h := Real.add_one_le_exp (2 * b)
      linarith
    have h1 : Real.exp (-(2 * b)) = 1 / Real.exp (2 * b) := by
      rw [Real.exp_neg]
      ring
    have h2 : Real.exp (-(2 * b)) ≤ 1 / (1 + 2 * b) := by
      rw [h1]
      apply one_div_le_one_div_of_le hpos hexp
    have h3 : 1 / (1 + 2 * b) ≤ 1 - b := by
      rw [div_le_iff₀ hpos]
      nlinarith [hb0, hbhalf]
    exact h2.trans h3
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hsingle := hscalar (q a) (hq0 a (Finset.mem_insert_self a s))
        (hqhalf a (Finset.mem_insert_self a s))
      have hrest0 : ∀ i ∈ s, 0 ≤ q i := by
        intro i hi
        exact hq0 i (Finset.mem_insert_of_mem hi)
      have hresthalf : ∀ i ∈ s, q i ≤ 1 / 2 := by
        intro i hi
        exact hqhalf i (Finset.mem_insert_of_mem hi)
      have hrest := ih hrest0 hresthalf
      have hexpsum :
          -(2 * (q a + ∑ x ∈ s, q x)) =
            -(2 * q a) + -(2 * ∑ x ∈ s, q x) := by ring
      rw [hexpsum, Real.exp_add]
      have hexp_nonneg : 0 ≤ Real.exp (-(2 * ∑ x ∈ s, q x)) :=
        (Real.exp_pos _).le
      have hqahalf : q a ≤ 1 / 2 :=
        hqhalf a (Finset.mem_insert_self a s)
      have hfactor_nonneg : 0 ≤ 1 - q a := by linarith
      exact mul_le_mul hsingle hrest hexp_nonneg hfactor_nonneg

set_option maxHeartbeats 1200000 in
/-- If `0 ≤ q_i ≤ 3 / 4` on `s`, then `exp (-4 ∑ q_i) ≤ ∏ (1 - q_i)`. The rectangle conditions
give `q ≤ 3 / 4` for the raw loop correction, and the constant `4` still yields an `O(d² / n)`
exponent. -/
theorem mckayWormald_finset_prod_one_sub_ge_exp_neg_four_sum
    {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (hqthree : ∀ i ∈ s, q i ≤ 3 / 4) :
    Real.exp (-(4 * ∑ i ∈ s, q i)) ≤ ∏ i ∈ s, (1 - q i) := by
  classical
  have hscalar : ∀ b : ℝ, 0 ≤ b → b ≤ 3 / 4 →
      Real.exp (-(4 * b)) ≤ 1 - b := by
    intro b hb0 hbthree
    have hpos : (0 : ℝ) < 1 + 4 * b := by linarith
    have hexp : 1 + 4 * b ≤ Real.exp (4 * b) := by
      have h := Real.add_one_le_exp (4 * b)
      linarith
    have h1 : Real.exp (-(4 * b)) = 1 / Real.exp (4 * b) := by
      rw [Real.exp_neg]
      ring
    have h2 : Real.exp (-(4 * b)) ≤ 1 / (1 + 4 * b) := by
      rw [h1]
      apply one_div_le_one_div_of_le hpos hexp
    have h3 : 1 / (1 + 4 * b) ≤ 1 - b := by
      rw [div_le_iff₀ hpos]
      nlinarith [hb0, hbthree]
    exact h2.trans h3
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hsingle := hscalar (q a) (hq0 a (Finset.mem_insert_self a s))
        (hqthree a (Finset.mem_insert_self a s))
      have hrest0 : ∀ i ∈ s, 0 ≤ q i := by
        intro i hi
        exact hq0 i (Finset.mem_insert_of_mem hi)
      have hrestthree : ∀ i ∈ s, q i ≤ 3 / 4 := by
        intro i hi
        exact hqthree i (Finset.mem_insert_of_mem hi)
      have hrest := ih hrest0 hrestthree
      have hexpsum :
          -(4 * (q a + ∑ x ∈ s, q x)) =
            -(4 * q a) + -(4 * ∑ x ∈ s, q x) := by ring
      rw [hexpsum, Real.exp_add]
      have hexp_nonneg : 0 ≤ Real.exp (-(4 * ∑ x ∈ s, q x)) :=
        (Real.exp_pos _).le
      have hfactor_nonneg : 0 ≤ 1 - q a := by
        linarith [hqthree a (Finset.mem_insert_self a s)]
      exact mul_le_mul hsingle hrest hexp_nonneg hfactor_nonneg

set_option maxHeartbeats 3000000 in
/-- A lower bound on the raw loop-class sum at fixed `δ` by a factorial series with an
exponential correction quadratic in `ℓ` and affine in `δ`, obtained from
`mckayWormald_fixedRectangle_loop_ratio_sum_ge_raw_correction`,
`mckayWormald_fixedRectangle_raw_lower_correction_le_affine` and
`mckayWormald_finset_prod_one_sub_ge_exp_neg_four_sum`. -/
lemma mckayWormald_fixedRectangle_loop_sum_ge_affine_exponential
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    let b : ℝ :=
      -4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
        ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ))
    let c : ℝ := -192 / (n : ℝ)
    (∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 2 *
            (mckayWormaldLSwitchingReverseError
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) delta 0) : ℝ) ^ 2)))) ≥
      ∑ ell ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          Real.exp (b * (ell : ℝ) + c * (ell : ℝ) ^ 2) := by
  dsimp
  let q : ℕ → ℝ := fun j =>
    2 * (mckayWormaldLSwitchingReverseError
      (mckayWormaldFixedRectangleClassIndex hL hD hT
        (j + 1) delta 0) : ℝ) /
      (((d : ℝ) - 1) *
        (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) ^ 2)
  let qbar : ℕ → ℝ := fun j =>
    8 * (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) /
      ((n : ℝ) * (d : ℝ))
  let b : ℝ :=
    -4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
      ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ))
  let c : ℝ := -192 / (n : ℝ)
  have hn : 0 < n := by omega
  have hq0 : ∀ j < L, 0 ≤ q j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hrectj := hrect (j + 1) hjp1 delta hdelta 0 (Nat.zero_le _)
    have hRpos : 0 <
        mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) :=
      lt_of_le_of_lt (Nat.zero_le _) hrectj.1
    have hd1 : 0 < (d : ℝ) - 1 := by
      have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hRreal : 0 <
        (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) := by
      exact_mod_cast hRpos
    dsimp [q]
    positivity
  have hqbar_le : ∀ j < L, qbar j ≤ 3 / 4 := by
    intro j hj
    have hN : (200 : ℝ) *
        ((L : ℝ) + (D : ℝ) + (T : ℝ) + (d : ℝ) + 1) ≤ (n : ℝ) := by
      exact_mod_cast hscale
    have hD : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := by positivity
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by linarith
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (show j + 1 ≤ L by omega)
    norm_num [Nat.cast_add, Nat.cast_one] at hjR
    have hdeltaR : (delta : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdelta
    have hQ :
        (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) ≤
          (d : ℝ) ^ 2 + 12 * (L : ℝ) * (d : ℝ) + 3 * (d : ℝ) +
            72 * (D : ℝ) := by
      push_cast
      have hjterm := mul_le_mul_of_nonneg_right hjR
        (show (0 : ℝ) ≤ 12 * (d : ℝ) by positivity)
      have hdelterm := mul_le_mul_of_nonneg_left hdeltaR
        (show (0 : ℝ) ≤ 72 by norm_num)
      nlinarith
    have hQscale :
        8 * (((d ^ 2 + 12 * (j + 1) * d + 3 * d + 72 * delta : ℕ) : ℝ)) ≤
          150 * (d : ℝ) *
            ((L : ℝ) + (D : ℝ) + (T : ℝ) + (d : ℝ) + 1) := by
      have hDeltterm :
          72 * (D : ℝ) ≤ 18 * (d : ℝ) * (D : ℝ) := by
        nlinarith [mul_nonneg hD0 (sub_nonneg.mpr hD)]
      nlinarith [hQ, hDeltterm, mul_nonneg hL0 hd0, mul_nonneg hT0 hd0,
        sq_nonneg (d : ℝ)]
    dsimp [qbar]
    apply (div_le_iff₀
      (show (0 : ℝ) < (n : ℝ) * (d : ℝ) by positivity)).2
    have hscale_mul := mul_le_mul_of_nonneg_right hN
      (show (0 : ℝ) ≤ (3 / 4 : ℝ) * (d : ℝ) by positivity)
    nlinarith [hQscale, hscale_mul]
  have hq_le : ∀ j < L, q j ≤ qbar j := by
    intro j hj
    have hraw :=
      mckayWormald_fixedRectangle_raw_lower_correction_le_affine
        (show 3 ≤ d by omega) hL hD hT hdelta hj hrect hscale
    simpa [q, qbar] using hraw
  have hsum_le : ∀ ell ≤ L,
      (∑ j ∈ Finset.range ell, q j) ≤
        ∑ j ∈ Finset.range ell, qbar j := by
    intro ell hell
    apply Finset.sum_le_sum
    intro j hj
    have hjell : j < ell := Finset.mem_range.mp hj
    exact hq_le j (lt_of_lt_of_le hjell hell)
  have hprod : ∀ ell ∈ Finset.range (L + 1),
      Real.exp (-(4 * ∑ j ∈ Finset.range ell, qbar j)) ≤
        ∏ j ∈ Finset.range ell, (1 - q j) := by
    intro ell hell
    have hell_le : ell ≤ L := by
      have := Finset.mem_range.mp hell
      omega
    have hcomp :
        Real.exp (-(4 * ∑ j ∈ Finset.range ell, qbar j)) ≤
          Real.exp (-(4 * ∑ j ∈ Finset.range ell, q j)) := by
      apply (Real.exp_le_exp).2
      nlinarith [hsum_le ell hell_le]
    have hprod' :=
      mckayWormald_finset_prod_one_sub_ge_exp_neg_four_sum
        (s := Finset.range ell) (q := q)
        (fun j hj => hq0 j (by
          have hjell : j < ell := Finset.mem_range.mp hj
          exact lt_of_lt_of_le hjell hell_le))
        (fun j hj => (hq_le j (by
          have hjell : j < ell := Finset.mem_range.mp hj
          exact lt_of_lt_of_le hjell hell_le)).trans
            (hqbar_le j (by
              have hjell : j < ell := Finset.mem_range.mp hj
              exact lt_of_lt_of_le hjell hell_le)))
    exact hcomp.trans hprod'
  have hprefix : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, qbar j) =
        (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
          ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ)) * (k : ℝ) +
          (48 / (n : ℝ)) * (k : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [qbar]
        push_cast
        field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
          ne_of_gt (show (0 : ℝ) < (d : ℝ) by
            exact_mod_cast (show 0 < d by omega))]
        ring
  have hprefix_exp : ∀ k : ℕ,
      -(4 * ∑ j ∈ Finset.range k, qbar j) =
        b * (k : ℝ) + c * (k : ℝ) ^ 2 := by
    intro k
    rw [hprefix k]
    dsimp [b, c]
    ring
  have hterm : ∀ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          Real.exp (b * (ell : ℝ) + c * (ell : ℝ) ^ 2) ≤
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell, (1 - q j)) := by
    intro ell hell
    rw [← hprefix_exp ell]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hcoef : 0 ≤
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) := by
      positivity
    exact mul_le_mul_of_nonneg_left (hprod ell hell) hcoef
  have hsum := Finset.sum_le_sum hterm
  calc
    ∑ ell ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          Real.exp (b * (ell : ℝ) + c * (ell : ℝ) ^ 2) ≤
        ∑ ell ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell, (1 - q j)) := hsum
    _ = ∑ ell ∈ Finset.range (L + 1),
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell,
            (1 - 2 *
              (mckayWormaldLSwitchingReverseError
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) delta 0) : ℝ) /
              (((d : ℝ) - 1) *
                (mckayWormaldLSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    (j + 1) delta 0) : ℝ) ^ 2))) := by
      apply Finset.sum_congr rfl
      intro ell hell
      apply congrArg (fun x =>
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) * x)
      apply Finset.prod_congr rfl
      intro j hj
      rfl

set_option maxHeartbeats 3000000 in
/-- A lower bound `exp (a - 2 (τ + (-b) a + (-c)(a² + a)))` for the factorial series
`∑_{k ≤ m} a^k / k! · exp (b k + c k²)` with `b, c ≤ 0`, where `τ` bounds the factorial tail and
the total correction is at most `1 / 2`. -/
lemma mckayWormald_factorial_exponential_lower_of_linear_quadratic
    (a b c tau : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0) (htau : 0 ≤ tau)
    (hscale : a / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (htail : 2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ tau)
    (hsmall : tau + (-b) * a + (-c) * (a ^ 2 + a) ≤ 1 / 2) :
    Real.exp (a - 2 * (tau + (-b) * a + (-c) * (a ^ 2 + a))) ≤
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
  let P0 : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ)
  let P1 : ℝ :=
    ∑ k ∈ Finset.range m,
      a ^ k / (Nat.factorial k : ℝ)
  let Pminus : ℝ :=
    ∑ k ∈ Finset.range (m - 1),
      a ^ k / (Nat.factorial k : ℝ)
  let P2 : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2
  have hsource :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro k hk
    have hlinear : 1 + b * (k : ℝ) + c * (k : ℝ) ^ 2 ≤
        Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
      have h := Real.add_one_le_exp
        (b * (k : ℝ) + c * (k : ℝ) ^ 2)
      linarith
    have hcoef : 0 ≤ a ^ k / (Nat.factorial k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hlinear hcoef
  have hsecond_rewrite :
      P2 =
        ∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 * a ^ k / (Nat.factorial k : ℝ) := by
    dsimp [P2]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hsecond := mckayWormald_factorial_second_moment a m
  have hP2eq :
      P2 = a ^ 2 * Pminus + a * P1 := by
    rw [hsecond_rewrite, hsecond]
  have hpartial :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail a m ha hscale
  have hP0 : Real.exp a - tau ≤ P0 := by
    dsimp [P0]
    linarith
  have hP1sum :
      P1 ≤ Real.exp a := by
    dsimp [P1]
    exact Real.sum_le_exp_of_nonneg ha m
  have hPminus :
      Pminus ≤ Real.exp a := by
    dsimp [Pminus]
    exact Real.sum_le_exp_of_nonneg ha (m - 1)
  have hP1weighted :
      a * P1 ≤ a * Real.exp a := by
    exact mul_le_mul_of_nonneg_left hP1sum ha
  have hP2 :
      P2 ≤ (a ^ 2 + a) * Real.exp a := by
    rw [hP2eq]
    have hterm1 := mul_le_mul_of_nonneg_left hPminus (sq_nonneg a)
    have hterm2 := mul_le_mul_of_nonneg_left hP1sum ha
    nlinarith
  have hbP1 :
      b * a * Real.exp a ≤ b * a * P1 := by
    have h := mul_le_mul_of_nonpos_left hP1weighted hb
    calc
      b * a * Real.exp a = b * (a * Real.exp a) := by ring
      _ ≤ b * (a * P1) := h
      _ = b * a * P1 := by ring
  have hcP2 :
      c * ((a ^ 2 + a) * Real.exp a) ≤ c * P2 := by
    have h := mul_le_mul_of_nonpos_left hP2 hc
    exact h
  have hfold := mckayWormald_factorial_quadratic_correction_fold a b c m
  have hfold' :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
        P0 + b * a * P1 + c * P2 := by
    calc
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
          (∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)) +
          b * a * (∑ k ∈ Finset.range m,
            a ^ k / (Nat.factorial k : ℝ)) +
          c * (a ^ 2 * (∑ k ∈ Finset.range (m - 1),
            a ^ k / (Nat.factorial k : ℝ)) +
            a * (∑ k ∈ Finset.range m,
              a ^ k / (Nat.factorial k : ℝ))) := hfold
      _ = P0 + b * a * P1 + c * P2 := by
        rw [← hP2eq]
  have hpoly_lower :
      Real.exp a - tau + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
    calc
      Real.exp a - tau + b * a * Real.exp a +
            c * ((a ^ 2 + a) * Real.exp a) ≤
          P0 + b * a * P1 + c * P2 := by
        nlinarith [hP0, hbP1, hcP2]
      _ =
          ∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ) *
              (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2) := hfold'.symm
      _ ≤ _ := hsource
  let X : ℝ := tau + (-b) * a + (-c) * (a ^ 2 + a)
  have hX0 : 0 ≤ X := by
    dsimp [X]
    have hba : 0 ≤ (-b) * a := mul_nonneg (neg_nonneg.mpr hb) ha
    have hca : 0 ≤ (-c) * (a ^ 2 + a) := by
      apply mul_nonneg (neg_nonneg.mpr hc)
      positivity
    linarith
  have hXhalf : X ≤ 1 / 2 := by
    dsimp [X]
    exact hsmall
  have hscalar : Real.exp (-(2 * X)) ≤ 1 - X := by
    have hpos : (0 : ℝ) < 1 + 2 * X := by linarith
    have hexp : 1 + 2 * X ≤ Real.exp (2 * X) := by
      have h := Real.add_one_le_exp (2 * X)
      linarith
    have h1 : Real.exp (-(2 * X)) = 1 / Real.exp (2 * X) := by
      rw [Real.exp_neg]
      ring
    have h2 : Real.exp (-(2 * X)) ≤ 1 / (1 + 2 * X) := by
      calc
        Real.exp (-(2 * X)) = 1 / Real.exp (2 * X) := h1
        _ ≤ 1 / (1 + 2 * X) :=
          one_div_le_one_div_of_le hpos hexp
    have h3 : 1 / (1 + 2 * X) ≤ 1 - X := by
      apply (div_le_iff₀ hpos).2
      nlinarith [hX0, hXhalf]
    exact h2.trans h3
  have hexpa : 1 ≤ Real.exp a := by
    have h := Real.add_one_le_exp a
    linarith
  have htauexp : tau ≤ Real.exp a * tau := by
    have h := mul_le_mul_of_nonneg_left hexpa htau
    simpa [mul_comm] using h
  have hfactor :
      Real.exp a * (1 - X) ≤
        Real.exp a - tau + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) := by
    calc
      Real.exp a * (1 - X) =
          Real.exp a * (1 + b * a + c * (a ^ 2 + a)) -
            Real.exp a * tau := by
        dsimp [X]
        ring
      _ ≤ Real.exp a * (1 + b * a + c * (a ^ 2 + a)) - tau := by
        linarith
      _ = Real.exp a - tau + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) := by ring
  calc
    Real.exp (a - 2 * (tau + (-b) * a + (-c) * (a ^ 2 + a))) =
        Real.exp a * Real.exp (-(2 * X)) := by
          dsimp [X]
          rw [show a - 2 * (tau + (-b) * a + (-c) * (a ^ 2 + a)) =
            a + (-(2 * X)) by ring, Real.exp_add]
    _ ≤ Real.exp a * (1 - X) :=
      mul_le_mul_of_nonneg_left hscalar (Real.exp_pos _).le
    _ ≤ Real.exp a - tau + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) := hfactor
    _ ≤ _ := hpoly_lower

set_option maxHeartbeats 3000000 in
/-- A lower bound for the factorial series with a signed linear and quadratic correction that
keeps the first-order term `b a + c (a² + a)` in the exponent rather than charging its absolute
value twice. The separate first-moment tail term is what makes this possible. -/
lemma mckayWormald_factorial_exponential_lower_of_signed_linear_quadratic
    (a b c : ℝ) (m : ℕ) (hm : 0 < m)
    (ha : 0 ≤ a) (hc : c ≤ 0)
    (hscale0 : a / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hscale1 : a / (((m - 1) + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hsmall :
      |b * a + c * (a ^ 2 + a)| +
          2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) +
          |b| * a *
            (2 * a ^ ((m - 1) + 1) /
              (Nat.factorial ((m - 1) + 1) : ℝ)) ≤ 1 / 2) :
    Real.exp
      (a + (b * a + c * (a ^ 2 + a)) -
        (|b * a + c * (a ^ 2 + a)| +
          2 * (2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) +
          |b| * a *
            (2 * (2 * a ^ ((m - 1) + 1) /
              (Nat.factorial ((m - 1) + 1) : ℝ))))) ≤
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
  let P0 : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ)
  let P1 : ℝ :=
    ∑ k ∈ Finset.range m,
      a ^ k / (Nat.factorial k : ℝ)
  let Pminus : ℝ :=
    ∑ k ∈ Finset.range (m - 1),
      a ^ k / (Nat.factorial k : ℝ)
  let P2 : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2
  have hsource :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro k hk
    have hlinear : 1 + b * (k : ℝ) + c * (k : ℝ) ^ 2 ≤
        Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
      have h := Real.add_one_le_exp
        (b * (k : ℝ) + c * (k : ℝ) ^ 2)
      linarith
    have hcoef : 0 ≤ a ^ k / (Nat.factorial k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hlinear hcoef
  have hsecond_rewrite :
      P2 =
        ∑ k ∈ Finset.range (m + 1),
          (k : ℝ) ^ 2 * a ^ k / (Nat.factorial k : ℝ) := by
    dsimp [P2]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hsecond := mckayWormald_factorial_second_moment a m
  have hP2eq :
      P2 = a ^ 2 * Pminus + a * P1 := by
    rw [hsecond_rewrite, hsecond]
  have hpartial0 :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail a m ha hscale0
  have hpartial1 :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail a (m - 1) ha hscale1
  have hP0 : Real.exp a - 2 * a ^ (m + 1) /
        (Nat.factorial (m + 1) : ℝ) ≤ P0 := by
    dsimp [P0]
    linarith
  have hmminus : (m - 1) + 1 = m := by omega
  have hP1lower :
      Real.exp a - 2 * a ^ ((m - 1) + 1) /
          (Nat.factorial ((m - 1) + 1) : ℝ) ≤ P1 := by
    dsimp [P1]
    simpa [hmminus] using hpartial1
  have hP1sum :
      P1 ≤ Real.exp a := by
    dsimp [P1]
    exact Real.sum_le_exp_of_nonneg ha m
  have hPminus :
      Pminus ≤ Real.exp a := by
    dsimp [Pminus]
    exact Real.sum_le_exp_of_nonneg ha (m - 1)
  have hP1weighted :
      a * P1 ≤ a * Real.exp a := by
    exact mul_le_mul_of_nonneg_left hP1sum ha
  have hP2 :
      P2 ≤ (a ^ 2 + a) * Real.exp a := by
    rw [hP2eq]
    have hterm1 := mul_le_mul_of_nonneg_left hPminus (sq_nonneg a)
    have hterm2 := mul_le_mul_of_nonneg_left hP1sum ha
    nlinarith
  have hbP1 :
      b * a * Real.exp a -
          |b| * a * (2 * a ^ ((m - 1) + 1) /
            (Nat.factorial ((m - 1) + 1) : ℝ)) ≤
        b * a * P1 := by
    by_cases hb : 0 ≤ b
    · have hba : 0 ≤ b * a := mul_nonneg hb ha
      have h := mul_le_mul_of_nonneg_left hP1lower hba
      rw [abs_of_nonneg hb]
      nlinarith [h]
    · have hb' : b ≤ 0 := le_of_not_ge hb
      have hba : b * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb' ha
      have h := mul_le_mul_of_nonpos_left hP1sum hba
      have hnonneg :
          0 ≤ |b| * a * (2 * a ^ ((m - 1) + 1) /
            (Nat.factorial ((m - 1) + 1) : ℝ)) := by
        positivity
      nlinarith [h]
  have hcP2 :
      c * ((a ^ 2 + a) * Real.exp a) ≤ c * P2 := by
    have h := mul_le_mul_of_nonpos_left hP2 hc
    exact h
  have hfold := mckayWormald_factorial_quadratic_correction_fold a b c m
  have hfold' :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
        P0 + b * a * P1 + c * P2 := by
    calc
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2)) =
          (∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)) +
          b * a * (∑ k ∈ Finset.range m,
            a ^ k / (Nat.factorial k : ℝ)) +
          c * (a ^ 2 * (∑ k ∈ Finset.range (m - 1),
            a ^ k / (Nat.factorial k : ℝ)) +
            a * (∑ k ∈ Finset.range m,
              a ^ k / (Nat.factorial k : ℝ))) := hfold
      _ = P0 + b * a * P1 + c * P2 := by
        rw [← hP2eq]
  have hpoly_lower :
      Real.exp a + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) -
          2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) -
          |b| * a * (2 * a ^ ((m - 1) + 1) /
            (Nat.factorial ((m - 1) + 1) : ℝ)) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) *
            Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
    calc
      Real.exp a + b * a * Real.exp a +
            c * ((a ^ 2 + a) * Real.exp a) -
            2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) -
            |b| * a * (2 * a ^ ((m - 1) + 1) /
              (Nat.factorial ((m - 1) + 1) : ℝ)) ≤
          P0 + b * a * P1 + c * P2 := by
        nlinarith [hP0, hbP1, hcP2]
      _ =
          ∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ) *
              (1 + b * (k : ℝ) + c * (k : ℝ) ^ 2) := hfold'.symm
      _ ≤ _ := hsource
  let T : ℝ :=
    2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) +
      |b| * a *
        (2 * a ^ ((m - 1) + 1) /
          (Nat.factorial ((m - 1) + 1) : ℝ))
  let z : ℝ := b * a + c * (a ^ 2 + a)
  have hT0 : 0 ≤ T := by
    dsimp [T]
    positivity
  have hzT0 : 0 ≤ |z| + T := by positivity
  have hzTsmall : |z| + T ≤ 1 / 2 := by
    dsimp [T, z]
    nlinarith [hsmall]
  have hscalar_aux : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      Real.exp (-(2 * y)) ≤ 1 - y := by
    intro y hy0 hyhalf
    have hpos : (0 : ℝ) < 1 + 2 * y := by linarith
    have hexp : 1 + 2 * y ≤ Real.exp (2 * y) := by
      have h := Real.add_one_le_exp (2 * y)
      linarith
    have hneg : Real.exp (-(2 * y)) = 1 / Real.exp (2 * y) := by
      rw [Real.exp_neg]
      simp [one_div]
    have hbound : Real.exp (-(2 * y)) ≤ 1 / (1 + 2 * y) := by
      calc
        Real.exp (-(2 * y)) = 1 / Real.exp (2 * y) := hneg
        _ ≤ 1 / (1 + 2 * y) :=
          one_div_le_one_div_of_le hpos hexp
    have hfrac : 1 / (1 + 2 * y) ≤ 1 - y := by
      apply (div_le_iff₀ hpos).2
      nlinarith [hy0, hyhalf]
    exact hbound.trans hfrac
  have hscalar :
      Real.exp (z - |z| - 2 * T) ≤ 1 + z - T := by
    by_cases hz : 0 ≤ z
    · have hzabs : |z| = z := abs_of_nonneg hz
      have haux := hscalar_aux T hT0
        (by nlinarith [hzTsmall])
      calc
        Real.exp (z - |z| - 2 * T) = Real.exp (-(2 * T)) := by
          rw [hzabs]
          congr 1
          ring
        _ ≤ 1 - T := haux
        _ ≤ 1 + z - T := by linarith
    · have hzneg : z < 0 := lt_of_not_ge hz
      have hzabs : |z| = -z := abs_of_neg hzneg
      have haux := hscalar_aux (|z| + T) hzT0
        (by exact hzTsmall)
      calc
        Real.exp (z - |z| - 2 * T) =
            Real.exp (-(2 * (-z + T))) := by
              rw [hzabs]
              congr 1
              ring
        _ ≤ 1 - (-z + T) := by
          rw [hzabs] at haux
          exact haux
        _ = 1 + z - T := by ring
  have hexpa : 1 ≤ Real.exp a := by
    have h := Real.add_one_le_exp a
    linarith
  have hTexp : T ≤ Real.exp a * T := by
    have h := mul_le_mul_of_nonneg_left hexpa hT0
    simpa [mul_comm] using h
  have hfactor :
      Real.exp a * (1 + z - T) ≤
        Real.exp a + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) -
            2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) -
              |b| * a * (2 * a ^ ((m - 1) + 1) /
                (Nat.factorial ((m - 1) + 1) : ℝ)) := by
    dsimp [z, T]
    nlinarith [hTexp]
  calc
    Real.exp
        (a + (b * a + c * (a ^ 2 + a)) -
          (|b * a + c * (a ^ 2 + a)| +
            2 * (2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) +
            |b| * a *
              (2 * (2 * a ^ ((m - 1) + 1) /
                (Nat.factorial ((m - 1) + 1) : ℝ))))) =
        Real.exp a * Real.exp (z - |z| - 2 * T) := by
          dsimp [T, z]
          rw [show
            a + (b * a + c * (a ^ 2 + a)) -
                (|b * a + c * (a ^ 2 + a)| +
                  2 * (2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) +
                  |b| * a *
                    (2 * (2 * a ^ ((m - 1) + 1) /
                      (Nat.factorial ((m - 1) + 1) : ℝ)))) =
              a + (z - |z| - 2 * T) by ring, Real.exp_add]
    _ ≤ Real.exp a * (1 + z - T) :=
      mul_le_mul_of_nonneg_left hscalar (Real.exp_pos _).le
    _ ≤ Real.exp a + b * a * Real.exp a +
          c * ((a ^ 2 + a) * Real.exp a) -
            2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) -
              |b| * a * (2 * a ^ ((m - 1) + 1) /
                (Nat.factorial ((m - 1) + 1) : ℝ)) := hfactor
    _ ≤ _ := hpoly_lower

set_option maxHeartbeats 1600000 in
/-- If `200 (L + D + T + d + 1) ≤ n`, `d ≥ 4` and `n d ≤ 2 R`, the lower triple-link factor
`1 - 2 (6 (2L + 4D + 6T) d² + 16 d³ + 4 d⁴) / ((d - 1)(d - 2) R)` is nonnegative. The residual
`R` is a parameter, so the lemma applies both at a single class and at the residual floor of the
rectangle. -/
theorem mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
    {n d L D T R : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hR : n * d ≤ 2 * R) :
    0 ≤ 1 -
      2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
        16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) * (R : ℝ)) := by
  have hscaleR :
      (200 : ℝ) * ((L + D + T + d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hscale
  have hRreal : (n : ℝ) * (d : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast hR
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hK : (0 : ℝ) ≤ ((L + D + T : ℕ) : ℝ) := by positivity
  have hscaleR' :
      200 * (((L + D + T : ℕ) : ℝ) + (d : ℝ) + 1) ≤ (n : ℝ) := by
    have hnat :
        (L + D + T + d + 1 : ℕ) = (L + D + T : ℕ) + d + 1 := by omega
    rw [hnat] at hscale
    exact_mod_cast hscale
  have hS0le :
      ((2 * L + 4 * D + 6 * T : ℕ) : ℝ) ≤
        6 * ((L + D + T : ℕ) : ℝ) := by
    have hnat : 2 * L + 4 * D + 6 * T ≤ 6 * (L + D + T) := by omega
    exact_mod_cast hnat
  have habstract := (show
      ∀ (n d K S0 R : ℝ),
        0 ≤ n → 0 ≤ K → 4 ≤ d →
        200 * (K + d + 1) ≤ n →
        S0 ≤ 6 * K → n * d ≤ 2 * R →
        0 ≤ 1 - 2 * (6 * S0 * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4) /
          ((d - 1) * (d - 2) * R) by
    intro n d K S0 R hn0 hK hd hscale hS0le hR
    have hn : 0 < n := by nlinarith
    have hdpos : 0 < d := by nlinarith
    have hRpos : 0 < R := by
      have hnd : 0 < n * d := mul_pos hn hdpos
      nlinarith
    have hden : 0 < (d - 1) * (d - 2) * R := by
      have h1 : 0 < d - 1 := by nlinarith
      have h2 : 0 < d - 2 := by nlinarith
      positivity
    have hKbound : 200 * K ≤ n := by nlinarith
    have hn800 : 800 ≤ n := by nlinarith
    have htermS :
        12 * S0 * d ^ 2 ≤ (9 / 100 : ℝ) * (n * d ^ 3) := by
      have h1 : 12 * S0 * d ^ 2 ≤ 72 * K * d ^ 2 := by nlinarith
      have h2 : 72 * K * d ^ 2 ≤ 18 * K * d ^ 3 := by
        have hmul : 72 * K * d ^ 2 ≤ 18 * K * d ^ 3 := by
          nlinarith [mul_nonneg (show 0 ≤ K by exact hK)
            (mul_nonneg (show 0 ≤ d ^ 2 by positivity)
              (show 0 ≤ d - 4 by nlinarith))]
        exact hmul
      have h3 := mul_le_mul_of_nonneg_right hKbound (by positivity : 0 ≤ d ^ 3)
      nlinarith [h1, h2, h3]
    have hterm32 :
        32 * d ^ 3 ≤ (1 / 25 : ℝ) * (n * d ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_right hn800 (by positivity : 0 ≤ d ^ 3)
      nlinarith
    have hterm8 :
        8 * d ^ 4 ≤ (1 / 25 : ℝ) * (n * d ^ 3) := by
      have hnd : 40 * d ≤ n := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hnd (by positivity : 0 ≤ d ^ 3)
      nlinarith
    have hnum :
        2 * (6 * S0 * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4) ≤
          (17 / 100 : ℝ) * (n * d ^ 3) := by
      nlinarith [htermS, hterm32, hterm8]
    have hquad : (3 / 8 : ℝ) * d ^ 2 ≤ (d - 1) * (d - 2) := by
      have hprod : 0 ≤ (d - 4) * (5 * d - 4) :=
        mul_nonneg (by nlinarith) (by nlinarith)
      nlinarith [hprod]
    have hquad_mul :
        (3 / 8 : ℝ) * (n * d ^ 3) ≤
          (d - 1) * (d - 2) * (n * d) := by
      have hmul := mul_le_mul_of_nonneg_left hquad (mul_nonneg hn0 (le_of_lt hdpos))
      nlinarith
    have hR_mul :
        (d - 1) * (d - 2) * (n * d) ≤
          2 * ((d - 1) * (d - 2) * R) := by
      have hmul := mul_le_mul_of_nonneg_left hR
        (mul_nonneg (by nlinarith : 0 ≤ d - 1) (by nlinarith : 0 ≤ d - 2))
      nlinarith
    have hden_lower :
        (3 / 16 : ℝ) * (n * d ^ 3) ≤
          (d - 1) * (d - 2) * R := by
      nlinarith [hquad_mul, hR_mul]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hden).2
    nlinarith [hnum, hden_lower]) (n : ℝ) (d : ℝ)
      (((L + D + T : ℕ) : ℝ))
      (((2 * L + 4 * D + 6 * T : ℕ) : ℝ)) (R : ℝ)
      hn0 hK (by exact_mod_cast hd) hscaleR' hS0le hRreal
  convert habstract using 1
  push_cast
  ring

/-- Under the same size condition, `1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T`
is nonnegative. -/
theorem mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale
    {n d L D T : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T := by
  have hsmall : 2 * (2 * L + 4 * D + 6 * T) ≤ n * d := by
    have hK : 200 * (L + D + T) ≤ n := by omega
    have hmul : 200 * (L + D + T) * d ≤ n * d :=
      Nat.mul_le_mul_right d hK
    have hd4 : 12 ≤ 200 * d := by omega
    have hKmul : 12 * (L + D + T) ≤
        200 * (L + D + T) * d := by
      have hmul' := Nat.mul_le_mul_left (L + D + T) hd4
      calc
        12 * (L + D + T) = (L + D + T) * 12 := by omega
        _ ≤ (L + D + T) * (200 * d) := hmul'
        _ = 200 * (L + D + T) * d := by ring
    have hsmall' : 2 * (2 * L + 4 * D + 6 * T) ≤
        12 * (L + D + T) := by omega
    exact hsmall'.trans (hKmul.trans hmul)
  have hR : n * d ≤
      2 * (n * d - (2 * L + 4 * D + 6 * T)) := by omega
  have hfloor :
      mckayWormaldFixedRectangleResidualFloor n d L D T =
        n * d - (2 * L + 4 * D + 6 * T) := by
    dsimp [mckayWormaldFixedRectangleResidualFloor]
    omega
  dsimp [mckayWormaldFixedRectangleTripleLowerCorrection]
  rw [hfloor]
  exact mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
    (R := n * d - (2 * L + 4 * D + 6 * T)) hd hscale hR

set_option maxHeartbeats 3600000 in
/-- An upper bound on the triple-link sum `∑_{t ≤ T} |C(ℓ, δ, t)| / |C(ℓ, δ, 0)|` at a fixed
class `(ℓ, δ)` of the rectangle: it is at most `exp (a₃ + 100 d² / n)`, with `a₃` the triple main
scale, under the size conditions `200 (L + D + T + d + 1) ≤ n` and `d² ≤ n`. -/
theorem mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate_of_scale
    {n d L D T ell delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrect : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤
          2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hdegree : d ^ 2 ≤ n) :
    (∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ)) ≤
      Real.exp (mckayWormaldTripleMainScale n d +
        100 * ((d : ℝ) ^ 2 / (n : ℝ))) := by
  have hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)) := by
    intro j hj
    exact mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
      hd hscale (hrect (j + 1) (by omega)).2
  have hlower_correction :=
    mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale hd hscale
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate
      (show 3 ≤ d by omega) hL hD hT hell hdelta hcard hrect hC
      hlower_factor hlower_correction
  have hrate :=
    mckayWormald_fixedRectangle_triple_upper_rate_error_le
      hd hscale hdegree hC
  calc
    _ ≤ Real.exp
        (mckayWormaldTripleMainScale n d +
          mckayWormaldFixedRectangleTripleUpperRateError n d L D T) := hfinite
    _ ≤ Real.exp (mckayWormaldTripleMainScale n d +
        100 * ((d : ℝ) ^ 2 / (n : ℝ))) := by
      apply (Real.exp_le_exp).2
      calc
        mckayWormaldTripleMainScale n d +
              mckayWormaldFixedRectangleTripleUpperRateError n d L D T ≤
            mckayWormaldTripleMainScale n d +
              100 * ((d : ℝ) ^ 2 / (n : ℝ)) := by
          calc
            _ ≤ mckayWormaldTripleMainScale n d +
                100 * (d : ℝ) ^ 2 / (n : ℝ) :=
              by
                simpa [add_comm] using
                  (add_le_add_left hrate (mckayWormaldTripleMainScale n d))
            _ = _ := by ring

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the upper triple-link bound of
`mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate_of_scale` holds at every
class `(ℓ, δ)` of the cutoff rectangle. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ ell ≤ mckayWormaldN1 n (d n), ∀ delta ≤ mckayWormaldN2 n (d n),
          (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ)) ≤
            Real.exp (mckayWormaldTripleMainScale n (d n) +
              100 * ((d n : ℝ) ^ 2 / (n : ℝ))) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  filter_upwards [hrectangle, hadm, hscale, hquad, hd] with
    n hrectangle hadm hscale hquad hdn
  have hdegreeReal : (d n : ℝ) ^ 2 ≤ (n : ℝ) := by
    nlinarith
  have hdegreeNat : d n ^ 2 ≤ n := by
    exact_mod_cast hdegreeReal
  rcases hrectangle with ⟨hL₁, hD₁, hT₁, hclasses⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL₂, hD₂, hT₂, ?_⟩
  intro ell hell delta hdelta
  have hcard : ∀ j ≤ mckayWormaldN3 n (d n),
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j)) := by
    intro j hj
    have hj' := hclasses ell (by omega) delta (by omega) j hj
    simpa using hj'
  have hrect : ∀ j ≤ mckayWormaldN3 n (d n),
      mckayWormaldTSwitchingCollisionCoefficient (d n) <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j) ∧
        n * d n ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j) := by
    intro j hj
    have hcond := hconditions ell (by omega) delta (by omega) j hj
    exact ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
  exact mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate_of_scale
    hdn hL₂ hD₂ hT₂ hell hdelta hcard hrect hC hscale hdegreeNat

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually at every class `(ℓ, δ)` of the cutoff
rectangle the triple-link sum is at least the truncated factorial series with the signed
collision correction. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_t_class_ratio_sum_ge_factorial_lower
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ ell ≤ mckayWormaldN1 n (d n), ∀ delta ≤ mckayWormaldN2 n (d n),
          (1 - (∑ _ ∈ Finset.range (mckayWormaldN3 n (d n)),
              mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
                (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
                (mckayWormaldN3 n (d n))) ) *
              (∑ m ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                (mckayWormaldTripleMainScale n (d n)) ^ m /
                  (Nat.factorial m : ℝ)) ≤
            ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  filter_upwards [hrectangle, hadm, hscale, hd] with
    n hrectangle hadm hscale hdn
  rcases hrectangle with ⟨hL₁, hD₁, hT₁, hclasses⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL₂, hD₂, hT₂, ?_⟩
  intro ell hell delta hdelta
  have hcard : ∀ j ≤ mckayWormaldN3 n (d n),
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j)) := by
    intro j hj
    have hj' := hclasses ell (by omega) delta (by omega) j hj
    simpa using hj'
  have hrect : ∀ j ≤ mckayWormaldN3 n (d n),
      mckayWormaldTSwitchingCollisionCoefficient (d n) <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j) ∧
        n * d n ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j) := by
    intro j hj
    have hcond := hconditions ell (by omega) delta (by omega) j hj
    exact ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
  have hlower_factor : ∀ j < mckayWormaldN3 n (d n),
      0 ≤ 1 -
        2 * (((6 * (2 * mckayWormaldN1 n (d n) +
            4 * mckayWormaldN2 n (d n) +
            6 * mckayWormaldN3 n (d n)) * (d n) ^ 2 +
          16 * (d n) ^ 3 + 4 * (d n) ^ 4 : ℕ) : ℝ)) /
          (((d n : ℝ) - 1) * ((d n : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂
                ell delta (j + 1)) : ℝ)) := by
    intro j hj
    exact mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
      hdn hscale (hrect (j + 1) (by omega)).2
  have hlower_correction :=
    mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale
      hdn hscale
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_bounds
      (show 3 ≤ d n by omega) hL₂ hD₂ hT₂ hell hdelta hcard hrect hC
      hlower_factor hlower_correction
  simpa using hfinite.1

/-- For `d ≥ 4` and `n d` even, `mckayWormaldTripleMainScale n d / (N₃ + 2) ≤ 1 / 2`. One of the
terms defining `N₃` is `96` times the triple main scale. -/
lemma mckayWormaldSelectors_triple_main_scale_div_N3_add_two_le_half
    {n d : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hN : 2 ∣ n * d) :
    mckayWormaldTripleMainScale n d /
        ((mckayWormaldN3 n d + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
  have hn1 : 1 ≤ n := by omega
  have hprod : 1 * 4 ≤ n * d := Nat.mul_le_mul hn1 hd
  have hmnat : 0 < n * d / 2 := Nat.div_pos (by omega) (by norm_num)
  have hmreal : (0 : ℝ) < ((n * d / 2 : ℕ) : ℝ) := by
    exact_mod_cast hmnat
  let B : ℝ :=
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
      (((n * d / 2 : ℕ) : ℝ) : ℝ) ^ 3)
  have hB : B ≤ (mckayWormaldN3 n d : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil _
    have hmax : (Nat.ceil B : ℝ) ≤ (mckayWormaldN3 n d : ℝ) := by
      dsimp [B, mckayWormaldN3]
      rw [Nat.cast_max]
      exact le_max_right _ _
    exact hceil.trans hmax
  have hB_eq :
      B = 96 * mckayWormaldTripleMainScale n d := by
    dsimp [B, mckayWormaldTripleMainScale]
    rw [Nat.cast_div hN (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    have hd1 : 1 ≤ d := by omega
    have hd2 : 2 ≤ d := by omega
    rw [Nat.cast_sub hd1, Nat.cast_sub hd2]
    field_simp [ne_of_gt hmreal,
      ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
      ne_of_gt (show (0 : ℝ) < (d : ℝ) by
        exact_mod_cast (show 0 < d by omega))]
    ring
  have hmain : 96 * mckayWormaldTripleMainScale n d ≤
      (mckayWormaldN3 n d : ℝ) := by
    rw [← hB_eq]
    exact hB
  have hden : (0 : ℝ) < ((mckayWormaldN3 n d + 2 : ℕ) : ℝ) := by
    positivity
  apply (div_le_iff₀ hden).2
  have hmain' : mckayWormaldTripleMainScale n d ≤
      (mckayWormaldN3 n d : ℝ) / 96 := by
    nlinarith
  have hN3nonneg : (0 : ℝ) ≤ (mckayWormaldN3 n d : ℝ) := by
    positivity
  norm_num [Nat.cast_add]
  nlinarith

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually at every class `(ℓ, δ)` of the cutoff
rectangle the triple-link sum is at least the exponential of the corrected triple main scale
minus twice the factorial tail at `N₃ + 1`. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_t_class_ratio_sum_ge_exp_inner_correction_sub_tail
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ ell ≤ mckayWormaldN1 n (d n), ∀ delta ≤ mckayWormaldN2 n (d n),
          Real.exp (mckayWormaldTripleMainScale n (d n) *
              (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
                (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
                (mckayWormaldN3 n (d n)))) -
              2 * (mckayWormaldTripleMainScale n (d n) *
                (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
                  (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
                  (mckayWormaldN3 n (d n)))) ^
                (mckayWormaldN3 n (d n) + 1) /
                (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ) ≤
            ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have htriple_scale : ∀ᶠ n : ℕ in atTop,
      mckayWormaldTripleMainScale n (d n) /
        ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    exact mckayWormaldSelectors_triple_main_scale_div_N3_add_two_le_half
      hn hdn hNn
  filter_upwards [hrectangle, hadm, hscale, htriple_scale, hd] with
    n hrectangle hadm hscale htriple_scale hdn
  rcases hrectangle with ⟨hL₁, hD₁, hT₁, hclasses⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL₂, hD₂, hT₂, ?_⟩
  intro ell hell delta hdelta
  have hcard : ∀ j ≤ mckayWormaldN3 n (d n),
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j)) := by
    intro j hj
    have hj' := hclasses ell (by omega) delta (by omega) j hj
    simpa using hj'
  have hrect : ∀ j ≤ mckayWormaldN3 n (d n),
      mckayWormaldTSwitchingCollisionCoefficient (d n) <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j) ∧
        n * d n ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ ell delta j) := by
    intro j hj
    have hcond := hconditions ell (by omega) delta (by omega) j hj
    exact ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
  have hlower_factor : ∀ j < mckayWormaldN3 n (d n),
      0 ≤ 1 -
        2 * (((6 * (2 * mckayWormaldN1 n (d n) +
            4 * mckayWormaldN2 n (d n) +
            6 * mckayWormaldN3 n (d n)) * (d n) ^ 2 +
          16 * (d n) ^ 3 + 4 * (d n) ^ 4 : ℕ) : ℝ)) /
          (((d n : ℝ) - 1) * ((d n : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂
                ell delta (j + 1)) : ℝ)) := by
    intro j hj
    exact mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
      hdn hscale (hrect (j + 1) (by omega)).2
  have hlower_correction :=
    mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale
      hdn hscale
  have hkappa : 0 ≤ mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
      (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
      (mckayWormaldN3 n (d n)) := by
    have hfloor : 0 < mckayWormaldFixedRectangleResidualFloor n (d n)
        (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
        (mckayWormaldN3 n (d n)) :=
      lt_of_le_of_lt (Nat.zero_le _) hC
    have hfloor_real : (0 : ℝ) <
        (mckayWormaldFixedRectangleResidualFloor n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) : ℝ) := by
      exact_mod_cast hfloor
    have hd1 : (0 : ℝ) < (d n : ℝ) - 1 := by
      have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    have hd2 : (0 : ℝ) < (d n : ℝ) - 2 := by
      have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    dsimp [mckayWormaldFixedRectangleTripleLowerCorrection]
    positivity
  have hfactor_le :
      1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) ≤ 1 := by
    linarith
  have hmain_nonneg : 0 ≤ mckayWormaldTripleMainScale n (d n) := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have hprod :
      mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n))) ≤
        mckayWormaldTripleMainScale n (d n) := by
    calc
      _ ≤ mckayWormaldTripleMainScale n (d n) * 1 :=
        mul_le_mul_of_nonneg_left hfactor_le hmain_nonneg
      _ = _ := by ring
  have hden : (0 : ℝ) <
      ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) := by positivity
  have hquot :
      (mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)))) /
          ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤
        mckayWormaldTripleMainScale n (d n) /
          ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hprod hden.le
  have hcorrected_scale := hquot.trans htriple_scale
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_ge_exp_inner_correction_sub_tail
      (show 3 ≤ d n by omega) hL₂ hD₂ hT₂ hell hdelta hcard hrect hC hlower_factor
      hlower_correction hcorrected_scale
  simpa using hfinite

set_option maxHeartbeats 2400000 in
/-- The lower triple-link bound at a single class `(ℓ, δ)` of the rectangle under the size
condition `200 (L + D + T + d + 1) ≤ n`. -/
lemma mckayWormald_fixedRectangle_t_lower_endpoint_of_scale
    {n d L D T ell delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrectT : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    (1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
        (∑ t ∈ Finset.range (T + 1),
          (mckayWormaldTripleMainScale n d) ^ t /
            (Nat.factorial t : ℝ)) ≤
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) := by
  have hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)) := by
    intro j hj
    exact mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
      hd hscale (hrectT (j + 1) (by omega)).2
  have hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T :=
    mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale hd hscale
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_bounds
      (show 3 ≤ d by omega) hL hD hT hell hdelta hcard hrectT hC
        hlower_factor hlower_correction
  exact hfinite.1

set_option maxHeartbeats 1800000 in
/-- Under the size condition, the lower bound on the loop-class sum at fixed `δ` (the factorial
series times the product of correction factors) is nonnegative. -/
lemma mckayWormald_fixedRectangle_loop_lower_sum_nonneg_of_scale
    {n d L D T delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    0 ≤ ∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ))) := by
  have hcorrection_nonneg : ∀ j < L,
      0 ≤ 1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
        (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) := by
    intro j hj
    exact mckayWormald_fixedRectangle_loop_lower_correction_nonneg_of_scale
      hd hscale
      (hrectL (j + 1) (Nat.succ_le_of_lt hj) delta hdelta 0 (Nat.zero_le _)).2.1
  apply Finset.sum_nonneg
  intro ell hell
  have hell_le : ell ≤ L := by
    have := Finset.mem_range.mp hell
    omega
  apply mul_nonneg
  · have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 1 ≤ d by omega)
      linarith
    positivity
  · apply Finset.prod_nonneg
    intro j hj
    have hjell : j < ell := Finset.mem_range.mp hj
    exact hcorrection_nonneg j (lt_of_lt_of_le hjell hell_le)

set_option maxHeartbeats 1800000 in
/-- Common-denominator algebra for the double sum over `ℓ` and `t` at fixed `δ`: lower bounds on
the inner `t` sums and on the `ℓ` sum combine into a lower bound on
`∑_ℓ ∑_t card ℓ t / card 0 0`. The sign of the `t` bound is split into cases, since it is not
assumed nonnegative. -/
lemma mckayWormald_fixedRectangle_normalized_lower_mul_loop_lower
    {L T : ℕ} (tLower loopLower : ℝ) (card : ℕ → ℕ → ℝ)
    (hcard00 : 0 < card 0 0)
    (hcard0 : ∀ a ≤ L, 0 < card a 0)
    (hcard_nonneg : ∀ a t, 0 ≤ card a t)
    (ht_bound : ∀ a ≤ L,
      tLower ≤ ∑ t ∈ Finset.range (T + 1), card a t / card a 0)
    (hloop_bound : loopLower ≤
      ∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0)
    (hloop_nonneg : 0 ≤ loopLower) :
    tLower * loopLower ≤
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0 := by
  have hterm : ∀ a ≤ L,
      tLower * (card a 0 / card 0 0) ≤
        ∑ t ∈ Finset.range (T + 1), card a t / card 0 0 := by
    intro a ha
    have hzero : 0 < card a 0 := hcard0 a ha
    have hden : 0 ≤ card 0 0 := (le_of_lt hcard00)
    have hfactor : ∀ t, card a t / card 0 0 =
        (card a t / card a 0) * (card a 0 / card 0 0) := by
      intro t
      exact (div_mul_div_cancel₀ (a := card a t) (b := card a 0)
        (c := card 0 0) (ne_of_gt hzero)).symm
    calc
      tLower * (card a 0 / card 0 0) ≤
          (∑ t ∈ Finset.range (T + 1), card a t / card a 0) *
            (card a 0 / card 0 0) := by
        exact mul_le_mul_of_nonneg_right (ht_bound a ha)
          (div_nonneg (le_of_lt hzero) hden)
      _ = ∑ t ∈ Finset.range (T + 1),
          (card a t / card a 0) * (card a 0 / card 0 0) := by
        rw [Finset.sum_mul]
      _ = ∑ t ∈ Finset.range (T + 1), card a t / card 0 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hfactor t]
  have hsum :
      tLower * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) ≤
        ∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0 := by
    calc
      tLower * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) =
          ∑ ell ∈ Finset.range (L + 1),
            tLower * (card ell 0 / card 0 0) := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro ell hell
        have hell' : ell ≤ L := by
          have := Finset.mem_range.mp hell
          omega
        exact hterm ell hell'
  have hsource_nonneg :
      0 ≤ ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0 := by
    have hden : 0 ≤ card 0 0 := le_of_lt hcard00
    apply Finset.sum_nonneg
    intro ell hell
    apply Finset.sum_nonneg
    intro t ht
    exact div_nonneg (hcard_nonneg ell t) hden
  by_cases htLower : 0 ≤ tLower
  · calc
      tLower * loopLower ≤
          tLower * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) :=
        mul_le_mul_of_nonneg_left hloop_bound htLower
      _ ≤ _ := hsum
  · have htLower' : tLower ≤ 0 := le_of_not_ge htLower
    exact (mul_nonpos_of_nonpos_of_nonneg htLower' hloop_nonneg).trans hsource_nonneg

set_option maxHeartbeats 3600000 in
/-- A lower bound on the `(ℓ, t)` class sum at fixed `δ`, combining the triple-link lower bound
with the loop-class lower bound `mckayWormald_fixedRectangle_loop_ratio_sum_ge_indexed_correction`.
The sign split keeps the statement valid without assuming the `t` bound nonnegative. -/
theorem mckayWormald_fixedRectangle_ell_t_class_ratio_sum_ge_indexed_correction
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hrectT : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    ((1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
        (∑ t ∈ Finset.range (T + 1),
          (mckayWormaldTripleMainScale n d) ^ t /
            (Nat.factorial t : ℝ))) *
        (∑ ell ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell,
              (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
                (mckayWormaldLSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    (j + 1) delta 0) : ℝ)))) ≤
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  let card : ℕ → ℕ → ℝ := fun a t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT a delta t)) : ℝ)
  let tLower : ℝ :=
    (1 - (∑ _ ∈ Finset.range T,
      mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
      (∑ t ∈ Finset.range (T + 1),
        (mckayWormaldTripleMainScale n d) ^ t /
          (Nat.factorial t : ℝ))
  let loopLower : ℝ :=
    ∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ)))
  change tLower * loopLower ≤
    ∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0
  have hloop :=
    mckayWormald_fixedRectangle_loop_ratio_sum_ge_indexed_correction
      (show 3 ≤ d by omega) hL hD hT hdelta hcard hrectL hscale
  have hloop_bound : loopLower ≤
      ∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0 := by
    simpa [loopLower, card] using hloop
  have hloop_nonneg :=
    mckayWormald_fixedRectangle_loop_lower_sum_nonneg_of_scale
      (show 3 ≤ d by omega) hL hD hT hdelta hrectL hscale
  have ht_bound : ∀ a ≤ L,
      tLower ≤ ∑ t ∈ Finset.range (T + 1), card a t / card a 0 := by
    intro a ha
    have hcard_a : ∀ j ≤ T,
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j)) := by
      intro j hj
      exact hcard a ha delta hdelta j hj
    have hrectT_a : ∀ j ≤ T,
        mckayWormaldTSwitchingCollisionCoefficient d <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) ∧
          n * d ≤ 2 *
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) := by
      intro j hj
      exact hrectT a ha delta hdelta j hj
    have h := mckayWormald_fixedRectangle_t_lower_endpoint_of_scale
      hd hL hD hT ha hdelta hcard_a hrectT_a hC hscale
    simpa [card, tLower] using h
  have hcard0 : ∀ a ≤ L, 0 < card a 0 := by
    intro a ha
    dsimp [card]
    exact_mod_cast hcard a ha delta hdelta 0 (Nat.zero_le _)
  have hcard_nonneg : ∀ a t, 0 ≤ card a t := by
    intro a t
    dsimp [card]
    positivity
  have hfinal := mckayWormald_fixedRectangle_normalized_lower_mul_loop_lower
    tLower loopLower card (hcard0 0 (Nat.zero_le _)) hcard0 hcard_nonneg
      ht_bound hloop_bound hloop_nonneg
  exact hfinal

set_option maxHeartbeats 3600000 in
/-- An upper bound on the `(ℓ, t)` class sum at fixed `δ`, combining the upper triple-link bound
with the upper loop-class bound whose correction depends on each loop index. -/
theorem mckayWormald_fixedRectangle_ell_t_class_ratio_sum_le_prefix_correction
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hrectT : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hdegree : d ^ 2 ≤ n) :
    (∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) ≤
      Real.exp (mckayWormaldTripleMainScale n d +
        100 * ((d : ℝ) ^ 2 / (n : ℝ))) *
        (∑ ell ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell,
              (1 + 2 * (((2 * (j + 1) + 4 * delta +
                mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
                (mckayWormaldLSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    (j + 1) delta 0) : ℝ))))) := by
  let card : ℕ → ℕ → ℝ := fun ell t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ)
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT j delta 0
  let classMass : ℕ → ℝ := fun j => card j 0
  let q : ℕ → ℝ := fun j =>
    2 * (((2 * (j + 1) + 4 * delta +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
      (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ))
  let tUpper : ℝ := Real.exp (mckayWormaldTripleMainScale n d +
    100 * ((d : ℝ) ^ 2 / (n : ℝ)))
  let loopUpper : ℝ :=
    ∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell, (1 + q j))
  change (∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) ≤
    tUpper * loopUpper
  have hcard' : ∀ j ≤ L, 0 < classMass j := by
    intro j hj
    dsimp [classMass, card]
    exact_mod_cast hcard j hj delta hdelta 0 (Nat.zero_le _)
  have hloop_pred : ∀ j < L,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    have hjle : j ≤ L := Nat.le_of_lt hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left hjp1, Nat.min_eq_left hjle]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hloop_pos : ∀ j < L, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    have hjp1 : j + 1 ≤ L := Nat.succ_le_of_lt hj
    dsimp [loopIdx]
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjp1]
  have hdelta_coord : ∀ j ≤ L, (loopIdx j).2.1.1 = delta := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hdelta]
  have hzero : ∀ j ≤ L, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hcoord : ∀ j ≤ L, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hcard_loop : ∀ j ≤ L,
      0 < Fintype.card
        (mckayWormaldConfigurationClass (loopIdx j)) := by
    intro j hj
    dsimp [loopIdx]
    exact hcard j hj delta hdelta 0 (Nat.zero_le _)
  have hrect_loop : ∀ j ≤ L,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    simpa [loopIdx] using hrectL j hj delta hdelta 0 (Nat.zero_le _)
  have hloop :=
    mckayWormaldLSwitching_class_ratio_sum_le_exp_indexed_correction
      loopIdx (show 2 ≤ d by omega) hloop_pred hloop_pos hdelta_coord hzero
      hcard_loop hrect_loop hcoord
  have hloop_bound :
      (∑ ell ∈ Finset.range (L + 1), classMass ell / classMass 0) ≤
        loopUpper := by
    simpa [classMass, loopUpper, q] using hloop
  have hcard0 : ∀ ell ≤ L, 0 < card ell 0 := by
    intro ell hell
    dsimp [card]
    exact_mod_cast hcard ell hell delta hdelta 0 (Nat.zero_le _)
  have ht_bound : ∀ ell ≤ L,
      (∑ t ∈ Finset.range (T + 1), card ell t / card ell 0) ≤ tUpper := by
    intro ell hell
    have hcard_ell : ∀ j ≤ T,
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)) := by
      intro j hj
      exact hcard ell hell delta hdelta j hj
    have hrectT_ell : ∀ j ≤ T,
        mckayWormaldTSwitchingCollisionCoefficient d <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
          n * d ≤ 2 *
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) := by
      intro j hj
      simpa using hrectT ell hell delta hdelta j hj
    have h := mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate_of_scale
      hd hL hD hT hell hdelta hcard_ell hrectT_ell hC hscale hdegree
    simpa [card, tUpper] using h
  have hterm_eq : ∀ ell ≤ L, ∀ t ≤ T,
      card ell t / card 0 0 =
        (card ell 0 / card 0 0) * (card ell t / card ell 0) := by
    intro ell hell t ht
    have hbase : 0 < card 0 0 := hcard0 0 (Nat.zero_le _)
    have hell0 : 0 < card ell 0 := hcard0 ell hell
    field_simp [ne_of_gt hbase, ne_of_gt hell0]
  have hfactor :
      (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) =
        ∑ ell ∈ Finset.range (L + 1),
          (card ell 0 / card 0 0) *
            (∑ t ∈ Finset.range (T + 1), card ell t / card ell 0) := by
    calc
      (∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) =
          ∑ ell ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (T + 1),
              (card ell 0 / card 0 0) * (card ell t / card ell 0) := by
        apply Finset.sum_congr rfl
        intro ell hell_mem
        apply Finset.sum_congr rfl
        intro t ht_mem
        have hell : ell ≤ L := by
          have := Finset.mem_range.mp hell_mem
          omega
        have ht : t ≤ T := by
          have := Finset.mem_range.mp ht_mem
          omega
        exact hterm_eq ell hell t ht
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ell hell_mem
        rw [Finset.mul_sum]
  have hmass_nonneg : ∀ ell ≤ L, 0 ≤ card ell 0 / card 0 0 := by
    intro ell hell
    exact div_nonneg (le_of_lt (hcard0 ell hell)) (le_of_lt (hcard0 0 (Nat.zero_le _)))
  have hscaled :
      (∑ ell ∈ Finset.range (L + 1),
        (card ell 0 / card 0 0) *
          (∑ t ∈ Finset.range (T + 1), card ell t / card ell 0)) ≤
        ∑ ell ∈ Finset.range (L + 1),
          (card ell 0 / card 0 0) * tUpper := by
    apply Finset.sum_le_sum
    intro ell hell_mem
    have hell : ell ≤ L := by
      have := Finset.mem_range.mp hell_mem
      omega
    exact mul_le_mul_of_nonneg_left (ht_bound ell hell) (hmass_nonneg ell hell)
  have htUpper_nonneg : 0 ≤ tUpper := by
    dsimp [tUpper]
    exact (Real.exp_pos _).le
  calc
    (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) =
        ∑ ell ∈ Finset.range (L + 1),
          (card ell 0 / card 0 0) *
            (∑ t ∈ Finset.range (T + 1), card ell t / card ell 0) := hfactor
    _ ≤ ∑ ell ∈ Finset.range (L + 1),
          (card ell 0 / card 0 0) * tUpper := hscaled
    _ = tUpper * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ell hell
      ring
    _ ≤ tUpper * loopUpper :=
      mul_le_mul_of_nonneg_left hloop_bound htUpper_nonneg

set_option maxHeartbeats 3600000 in
/-- A lower bound on the `(ℓ, t)` class sum at fixed `δ`, combining the exponential triple-link
lower bound with the loop-class lower bound that carries the exact reverse switching error at
each step. -/
theorem mckayWormald_fixedRectangle_ell_t_class_ratio_sum_ge_raw_correction
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hrectT : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hcorrected_scale :
      (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) /
          ((T + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    (Real.exp (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
        2 * (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
            (T + 1) /
          (Nat.factorial (T + 1) : ℝ)) *
        (∑ ell ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell,
              (1 - 2 *
                (mckayWormaldLSwitchingReverseError
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    (j + 1) delta 0) : ℝ) /
                (((d : ℝ) - 1) *
                  (mckayWormaldLSwitchingResidual
                    (mckayWormaldFixedRectangleClassIndex hL hD hT
                      (j + 1) delta 0) : ℝ) ^ 2)))) ≤
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  let card : ℕ → ℕ → ℝ := fun a t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT a delta t)) : ℝ)
  let tLower : ℝ :=
    Real.exp (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
      2 * (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
          (T + 1) /
        (Nat.factorial (T + 1) : ℝ)
  let loopCorrection : ℕ → ℝ := fun j =>
    1 - 2 *
      (mckayWormaldLSwitchingReverseError
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          (j + 1) delta 0) : ℝ) /
      (((d : ℝ) - 1) *
        (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) ^ 2)
  let loopLower : ℝ :=
    ∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell, loopCorrection j)
  change tLower * loopLower ≤
    ∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0
  have hloop :=
    mckayWormald_fixedRectangle_loop_ratio_sum_ge_raw_correction
      (show 3 ≤ d by omega) hL hD hT hdelta hcard hrectL hscale
  have hloop_bound : loopLower ≤
      ∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0 := by
    simpa [loopLower, loopCorrection, card] using hloop
  have hloop_nonneg : 0 ≤ loopLower := by
    dsimp [loopLower]
    apply Finset.sum_nonneg
    intro ell hell
    have hell_le : ell ≤ L := by
      have := Finset.mem_range.mp hell
      omega
    apply mul_nonneg
    · have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have hd1' : (1 : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (show 1 ≤ d by omega)
        linarith
      positivity
    · apply Finset.prod_nonneg
      intro j hj
      have hjell : j < ell := Finset.mem_range.mp hj
      have hjL : j + 1 ≤ L := by omega
      let hidx := mckayWormaldFixedRectangleClassIndex hL hD hT
        (j + 1) delta 0
      have hrect := hrectL (j + 1) hjL delta hdelta 0 (Nat.zero_le _)
      have hRpos : 0 < mckayWormaldLSwitchingResidual hidx :=
        by
          dsimp [hidx]
          exact lt_of_le_of_lt (Nat.zero_le _) hrect.1
      have hloop_le : hidx.1.1 ≤ L := by
        dsimp [hidx, mckayWormaldFixedRectangleClassIndex]
        simpa [Nat.min_eq_left hjL] using hjL
      have hdelta_le : hidx.2.1.1 ≤ D := by
        dsimp [hidx, mckayWormaldFixedRectangleClassIndex]
        simpa [Nat.min_eq_left hdelta] using hdelta
      have hraw :=
        mckayWormaldLSwitching_lowerEndpoint_correction_le_of_rectangle
          hidx (by simp [hidx, mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjL])
          (show 2 ≤ d by omega) hRpos hloop_le hdelta_le hrect.2.1
      dsimp [hidx] at hraw
      have hcoarse :=
        mckayWormald_fixedRectangle_loop_lower_correction_nonneg_of_scale
          (show 3 ≤ d by omega) hscale hrect.2.1
      change 0 ≤ loopCorrection j
      dsimp [loopCorrection]
      linarith
  have ht_bound : ∀ a ≤ L,
      tLower ≤ ∑ t ∈ Finset.range (T + 1), card a t / card a 0 := by
    intro a ha
    have hcard_a : ∀ j ≤ T,
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j)) := by
      intro j hj
      exact hcard a ha delta hdelta j hj
    have hrectT_a : ∀ j ≤ T,
        mckayWormaldTSwitchingCollisionCoefficient d <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) ∧
          n * d ≤ 2 *
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) := by
      intro j hj
      exact hrectT a ha delta hdelta j hj
    have hlower_correction :
        0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T :=
      mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale hd hscale
    have hlower_factor : ∀ j < T,
        0 ≤ 1 -
          2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  a delta (j + 1)) : ℝ)) := by
      intro j hj
      exact mckayWormald_fixedRectangle_triple_lower_factor_nonneg_of_scale
        hd hscale (hrectT_a (j + 1) (by omega)).2
    have h := mckayWormald_fixedRectangle_t_class_ratio_sum_ge_exp_inner_correction_sub_tail
      (show 3 ≤ d by omega) hL hD hT ha hdelta hcard_a hrectT_a hC
        hlower_factor hlower_correction hcorrected_scale
    simpa [card, tLower] using h
  have hcard0 : ∀ a ≤ L, 0 < card a 0 := by
    intro a ha
    dsimp [card]
    exact_mod_cast hcard a ha delta hdelta 0 (Nat.zero_le _)
  have hcard_nonneg : ∀ a t, 0 ≤ card a t := by
    intro a t
    dsimp [card]
    positivity
  have hfinal := mckayWormald_fixedRectangle_normalized_lower_mul_loop_lower
    tLower loopLower card (hcard0 0 (Nat.zero_le _)) hcard0 hcard_nonneg
      ht_bound hloop_bound hloop_nonneg
  exact hfinal

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the loop-class lower bound of
`mckayWormald_fixedRectangle_loop_ratio_sum_ge_indexed_correction` holds at every `δ ≤ N₂` of the
cutoff rectangle. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_loop_ratio_sum_ge_indexed_correction
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ delta ≤ mckayWormaldN2 n (d n),
          (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
            (((d n : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
              (∏ j ∈ Finset.range ell,
                (1 - 4 *
                  ((d n : ℝ) ^ 2 +
                    12 * (mckayWormaldN1 n (d n) : ℝ) * (d n : ℝ) +
                    3 * (d n : ℝ) + 72 * (mckayWormaldN2 n (d n) : ℝ)) /
                  (mckayWormaldLSwitchingResidual
                    (mckayWormaldFixedRectangleClassIndex hL hD hT
                      (j + 1) delta 0) : ℝ)))) ≤
            ∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  filter_upwards [hrectangle, hadm, hscale, hd] with
    n hrectangle hadm hscale hdn
  rcases hrectangle with ⟨hL₁, hD₁, hT₁, hclasses⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL₂, hD₂, hT₂, ?_⟩
  intro delta hdelta
  have hcard : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c)) := by
    intro a ha b hb c hc
    have h := hclasses a (by omega) b (by omega) c (by omega)
    simpa using h
  have hrect : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldLSwitchingCollisionCoefficient (d n) <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  have hfinite :=
    mckayWormald_fixedRectangle_loop_ratio_sum_ge_indexed_correction
      (show 3 ≤ d n by omega) hL₂ hD₂ hT₂ hdelta hcard hrect hscale
  simpa using hfinite

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the lower bound of
`mckayWormald_fixedRectangle_ell_t_class_ratio_sum_ge_indexed_correction` holds at every
`δ ≤ N₂` of the cutoff rectangle. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_ell_t_class_ratio_sum_ge_indexed_correction
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ delta ≤ mckayWormaldN2 n (d n),
          ((1 - (∑ _ ∈ Finset.range (mckayWormaldN3 n (d n)),
              mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
                (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
                (mckayWormaldN3 n (d n)))) *
              (∑ m ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                (mckayWormaldTripleMainScale n (d n)) ^ m /
                  (Nat.factorial m : ℝ))) *
            (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              (((d n : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
                (∏ j ∈ Finset.range ell,
                  (1 - 4 *
                    (((d n) ^ 2 +
                      12 * mckayWormaldN1 n (d n) * (d n) +
                      3 * (d n) + 72 * mckayWormaldN2 n (d n) : ℕ) : ℝ) /
                    (mckayWormaldLSwitchingResidual
                      (mckayWormaldFixedRectangleClassIndex hL hD hT
                        (j + 1) delta 0) : ℝ)))) ≤
              ∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
                ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldFixedRectangleClassIndex hL hD hT
                        ell delta t)) : ℝ) /
                    (Fintype.card
                      (mckayWormaldConfigurationClass
                        (mckayWormaldFixedRectangleClassIndex hL hD hT
                          0 delta 0)) : ℝ) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  filter_upwards [hrectangle, hadm, hscale, hd] with
    n hrectangle hadm hscale hdn
  rcases hrectangle with ⟨hL₁, hD₁, hT₁, hclasses⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL₂, hD₂, hT₂, ?_⟩
  intro delta hdelta
  have hcard : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c)) := by
    intro a ha b hb c hc
    have h := hclasses a (by omega) b (by omega) c (by omega)
    simpa using h
  have hrectL : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldLSwitchingCollisionCoefficient (d n) <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  have hrectT : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldTSwitchingCollisionCoefficient (d n) <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    exact ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
  have hfinite :=
    mckayWormald_fixedRectangle_ell_t_class_ratio_sum_ge_indexed_correction
      (show 4 ≤ d n by omega) hL₂ hD₂ hT₂ hdelta hcard hrectL hrectT hC hscale
  simpa using hfinite

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the upper bound of
`mckayWormald_fixedRectangle_ell_t_class_ratio_sum_le_prefix_correction` holds at every
`δ ≤ N₂` of the cutoff rectangle. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_ell_t_class_ratio_sum_le_prefix_correction
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ delta ≤ mckayWormaldN2 n (d n),
          (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
            ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) ≤
            Real.exp (mckayWormaldTripleMainScale n (d n) +
              100 * ((d n : ℝ) ^ 2 / (n : ℝ))) *
              (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
                (((d n : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
                  (∏ j ∈ Finset.range ell,
                    (1 + 2 * (((2 * (j + 1) + 4 * delta +
                      mckayWormaldLSwitchingCollisionCoefficient (d n) + 4 : ℕ) : ℝ) /
                      (mckayWormaldLSwitchingResidual
                        (mckayWormaldFixedRectangleClassIndex hL hD hT
                          (j + 1) delta 0) : ℝ))))) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  filter_upwards [hrectangle, hadm, hscale, hquad, hd] with
    n hrectangle hadm hscale hquad hdn
  have hdegreeReal : (d n : ℝ) ^ 2 ≤ (n : ℝ) := by
    nlinarith
  have hdegreeNat : d n ^ 2 ≤ n := by
    exact_mod_cast hdegreeReal
  rcases hrectangle with ⟨hL₁, hD₁, hT₁, hclasses⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL₂, hD₂, hT₂, ?_⟩
  intro delta hdelta
  have hcard : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c)) := by
    intro a ha b hb c hc
    have h := hclasses a (by omega) b (by omega) c (by omega)
    simpa using h
  have hrectL : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldLSwitchingCollisionCoefficient (d n) <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  have hrectT : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldTSwitchingCollisionCoefficient (d n) <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL₂ hD₂ hT₂ a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    exact ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
  have hfinite :=
    mckayWormald_fixedRectangle_ell_t_class_ratio_sum_le_prefix_correction
      (show 4 ≤ d n by omega) hL₂ hD₂ hT₂ hdelta hcard hrectL hrectT hC hscale
        hdegreeNat
  simpa using hfinite

set_option maxHeartbeats 1200000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the cutoff class mass
`mckayWormaldSelectorClassRatioSum` equals the nested sum of
`mckayWormald_fixedRectangle_class_ratio_sum_eq_fixedDelta_folds` (outer sum over `δ`, then `ℓ`,
then `t`), with the same denominator `|C(0, 0, 0)|`. -/
theorem mckayWormaldSelectors_eventually_selectorClassRatioSum_eq_fixedDelta_folds
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        mckayWormaldSelectorClassRatioSum n (d n) =
          ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            ((Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
            (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              ((Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) *
                (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                    (Fintype.card
                      (mckayWormaldConfigurationClass
                        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ))) := by
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  filter_upwards [hrectangle] with n hrectangle
  rcases hrectangle with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  have hreindex :=
    mckayWormaldTruncatedRectangle_class_ratio_sum_eq_filtered hL hD hT
  have hfactor :=
    mckayWormald_fixedRectangle_class_ratio_sum_eq_fixedDelta_folds
      hL hD hT hclasses
  dsimp [mckayWormaldSelectorClassRatioSum]
  calc
    (∑ i ∈ Finset.univ.filter
        (fun i : mckayWormaldClassIndex n (d n) =>
          mckayWormaldTruncatedRectangle
            (L := mckayWormaldN1 n (d n)) (D := mckayWormaldN2 n (d n))
            (T := mckayWormaldN3 n (d n)) i),
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldZeroClassIndex n (d n))) : ℝ)) =
      ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
        ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          ∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldZeroClassIndex n (d n))) : ℝ) :=
      hreindex.symm
    _ = _ := hfactor

set_option maxHeartbeats 3600000 in
/-- Under the size condition and an explicit weighted bound on `T`, the sum over `t < T` of the
lower triple corrections is at most `1`, so the signed lower triple factor is nonnegative. This
is what lets the lower fixed-`δ` bound serve as a nonnegative weight in the outer chain. -/
lemma mckayWormald_fixedRectangle_triple_lower_sum_nonneg_of_weighted_scale
    {n d L D T : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hDcast :
      (D : ℝ) ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 2 * (d : ℝ) ^ 2)
    (hweighted :
      (T : ℝ) *
        ((L : ℝ) + Real.log (((n * d / 2 : ℕ) : ℝ)) + (d : ℝ) +
          (T : ℝ) + 1) ≤ (n : ℝ) / 10000) :
    0 ≤ 1 - ∑ _ ∈ Finset.range T,
      mckayWormaldFixedRectangleTripleLowerCorrection n d L D T := by
  let A : ℕ := 2 * L + 4 * D + 6 * T
  let Q : ℕ := 6 * A * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4
  have hn : 0 < n := by
    have hpos : 0 < 200 * (L + D + T + d + 1) := by omega
    exact lt_of_lt_of_le hpos hscale
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hfour : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hMnat : 0 < n * d / 2 := by
    have hn1 : 1 ≤ n := by omega
    have hnd_ge_d : d ≤ n * d := by
      simpa using Nat.mul_le_mul_right d hn1
    exact Nat.div_pos (by omega) (by norm_num)
  have hlognonneg :
      0 ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n * d / 2 by omega)
  have hA2_le_n : 2 * A ≤ n := by
    dsimp [A]
    omega
  have hn_le_nd : n ≤ n * d := by
    calc
      n = n * 1 := by omega
      _ ≤ n * d := Nat.mul_le_mul_left n (by omega)
  have hA_le_nd : 2 * A ≤ n * d := hA2_le_n.trans hn_le_nd
  have hA_lt_nd : A < n * d := by omega
  have hresidual_pos : 0 < n * d - A := Nat.sub_pos_of_lt hA_lt_nd
  have hresidual_half : (n * d : ℝ) / 2 ≤
      ((n * d - A : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hA_lt_nd)]
    push_cast
    have hcast : 2 * (A : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
      exact_mod_cast hA_le_nd
    nlinarith
  have hquad : (3 / 8 : ℝ) * (d : ℝ) ^ 2 ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
    have h1 : 0 ≤ (d : ℝ) - 4 := by linarith
    have h2 : 0 ≤ 5 * (d : ℝ) - 4 := by linarith
    nlinarith [mul_nonneg h1 h2]
  have hden_lower :
      (3 / 16 : ℝ) * (n : ℝ) * (d : ℝ) ^ 3 ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          ((n * d - A : ℕ) : ℝ) := by
    have hquad' := mul_le_mul_of_nonneg_right hquad
      (mul_nonneg hnreal.le hdreal.le)
    have hresidual_half' := mul_le_mul_of_nonneg_left hresidual_half
      (mul_nonneg (by linarith [hfour] : 0 ≤ (d : ℝ) - 1)
        (by linarith [hfour] : 0 ≤ (d : ℝ) - 2))
    nlinarith [hquad', hresidual_half']
  have hq_bound :
      2 * (Q : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            ((n * d - A : ℕ) : ℝ)) ≤
        300 * ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
          1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) := by
    have hden_pos :
        0 < ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          ((n * d - A : ℕ) : ℝ) := by
      have hresreal : (0 : ℝ) < ((n * d - A : ℕ) : ℝ) := by
        exact_mod_cast hresidual_pos
      exact mul_pos (mul_pos (by linarith [hfour]) (by linarith [hfour])) hresreal
    have hpoly :
        2 * (Q : ℝ) =
          12 * (A : ℝ) * (d : ℝ) ^ 2 + 32 * (d : ℝ) ^ 3 +
            8 * (d : ℝ) ^ 4 := by
      dsimp [Q]
      push_cast
      ring
    have hnum :
        2 * (Q : ℝ) ≤
          300 * ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
            1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) *
            ((3 / 16 : ℝ) * (n : ℝ) * (d : ℝ) ^ 3) := by
      field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
      rw [hpoly]
      nlinarith [show 0 ≤ (A : ℝ) by positivity]
    have hprod := mul_le_mul_of_nonneg_left hden_lower
      (by positivity :
        0 ≤ 300 * ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
          1 / (n : ℝ) + (d : ℝ) / (n : ℝ)))
    have hnum' :
        2 * (Q : ℝ) ≤
          300 * ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
            1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) *
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              ((n * d - A : ℕ) : ℝ)) := by
      nlinarith [hnum, hprod]
    exact (div_le_iff₀ hden_pos).2 hnum'
  have hD4 :
      4 * (D : ℝ) / ((n : ℝ) * (d : ℝ)) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
          1 / (n : ℝ) + 8 * (d : ℝ) / (n : ℝ) := by
    have hfrac :
        4 / ((n : ℝ) * (d : ℝ)) ≤ 1 / (n : ℝ) := by
      apply (div_le_div_iff₀ (mul_pos hnreal hdreal) hnreal).2
      nlinarith [hfour]
    have hDdiv :
        (D : ℝ) * (4 / ((n : ℝ) * (d : ℝ))) ≤
          (Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 2 * (d : ℝ) ^ 2) *
            (4 / ((n : ℝ) * (d : ℝ))) := by
      exact mul_le_mul_of_nonneg_right hDcast (by positivity)
    have hlogpart :
        4 * Real.log (((n * d / 2 : ℕ) : ℝ)) /
            ((n : ℝ) * (d : ℝ)) ≤
          Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hfrac hlognonneg
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
    have hdpart :
        8 * (d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ)) =
          8 * (d : ℝ) / (n : ℝ) := by
      field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
    calc
      4 * (D : ℝ) / ((n : ℝ) * (d : ℝ)) =
          (D : ℝ) * (4 / ((n : ℝ) * (d : ℝ))) := by ring
      _ ≤ (Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 2 * (d : ℝ) ^ 2) *
            (4 / ((n : ℝ) * (d : ℝ))) := hDdiv
      _ = 4 * Real.log (((n * d / 2 : ℕ) : ℝ)) /
            ((n : ℝ) * (d : ℝ)) + 4 / ((n : ℝ) * (d : ℝ)) +
            8 * (d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ)) := by ring
      _ ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
            1 / (n : ℝ) + 8 * (d : ℝ) / (n : ℝ) := by
        rw [hdpart]
        linarith [hlogpart, hfrac]
  have hAquot :
      (A : ℝ) / ((n : ℝ) * (d : ℝ)) ≤
        (L : ℝ) / (2 * (n : ℝ)) +
          Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
          1 / (n : ℝ) + 8 * (d : ℝ) / (n : ℝ) +
          3 * (T : ℝ) / (2 * (n : ℝ)) := by
    have hLpart :
        2 * (L : ℝ) / ((n : ℝ) * (d : ℝ)) ≤
          (L : ℝ) / (2 * (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hfour
        (show 0 ≤ (L : ℝ) / (2 * (n : ℝ)) by positivity)
      field_simp [ne_of_gt hnreal, ne_of_gt hdreal] at hmul ⊢
      nlinarith
    have hTpart :
        6 * (T : ℝ) / ((n : ℝ) * (d : ℝ)) ≤
          3 * (T : ℝ) / (2 * (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hfour
        (show 0 ≤ 3 * (T : ℝ) / (2 * (n : ℝ)) by positivity)
      field_simp [ne_of_gt hnreal, ne_of_gt hdreal] at hmul ⊢
      nlinarith
    have hsum :
        2 * (L : ℝ) / ((n : ℝ) * (d : ℝ)) +
            4 * (D : ℝ) / ((n : ℝ) * (d : ℝ)) +
            6 * (T : ℝ) / ((n : ℝ) * (d : ℝ)) ≤
          (L : ℝ) / (2 * (n : ℝ)) +
            (Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
              1 / (n : ℝ) + 8 * (d : ℝ) / (n : ℝ)) +
            3 * (T : ℝ) / (2 * (n : ℝ)) := by
      nlinarith [hLpart, hTpart, hD4]
    have hAeq :
        (A : ℝ) = 2 * (L : ℝ) + 4 * (D : ℝ) + 6 * (T : ℝ) := by
      dsimp [A]
      push_cast
      ring
    calc
      (A : ℝ) / ((n : ℝ) * (d : ℝ)) =
          2 * (L : ℝ) / ((n : ℝ) * (d : ℝ)) +
            4 * (D : ℝ) / ((n : ℝ) * (d : ℝ)) +
            6 * (T : ℝ) / ((n : ℝ) * (d : ℝ)) := by
              rw [hAeq]
              ring
      _ ≤ _ := by
        simpa only [add_assoc] using hsum
  have hbase_weight :
      (T : ℝ) *
          ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
            1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) ≤ 1 / 500 := by
    have hL0 : 0 ≤ (L : ℝ) := by positivity
    have hT0 : 0 ≤ (T : ℝ) := by positivity
    have hweighted_expanded :
        (T : ℝ) * (L : ℝ) +
            (T : ℝ) * Real.log (((n * d / 2 : ℕ) : ℝ)) +
            (T : ℝ) * (d : ℝ) + (T : ℝ) * (T : ℝ) +
            (T : ℝ) ≤ (n : ℝ) / 10000 := by
      calc
        _ = (T : ℝ) *
            ((L : ℝ) + Real.log (((n * d / 2 : ℕ) : ℝ)) +
              (d : ℝ) + (T : ℝ) + 1) := by ring
        _ ≤ _ := hweighted
    have hTL : (T : ℝ) * (L : ℝ) / (n : ℝ) ≤ 1 / 10000 := by
      apply (div_le_iff₀ hnreal).2
      nlinarith [hweighted_expanded, hlognonneg, hdreal]
    have hTlog : (T : ℝ) *
        Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) ≤ 1 / 10000 := by
      apply (div_le_iff₀ hnreal).2
      nlinarith [hweighted_expanded, hL0, hdreal, hT0]
    have hTd : (T : ℝ) * (d : ℝ) / (n : ℝ) ≤ 1 / 10000 := by
      apply (div_le_iff₀ hnreal).2
      nlinarith [hweighted_expanded, hL0, hlognonneg, hT0]
    have hTT : (T : ℝ) * (T : ℝ) / (n : ℝ) ≤ 1 / 10000 := by
      apply (div_le_iff₀ hnreal).2
      nlinarith [hweighted_expanded, hL0, hlognonneg, hdreal]
    have hT : (T : ℝ) / (n : ℝ) ≤ 1 / 10000 := by
      apply (div_le_iff₀ hnreal).2
      nlinarith [hweighted_expanded, hL0, hlognonneg, hdreal, hT0]
    have hA' := mul_le_mul_of_nonneg_left hAquot hT0
    have hA'' :
        (T : ℝ) *
            ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
              1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) ≤
          (T : ℝ) *
            ((L : ℝ) / (2 * (n : ℝ)) +
              Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
              1 / (n : ℝ) + 8 * (d : ℝ) / (n : ℝ) +
              3 * (T : ℝ) / (2 * (n : ℝ)) +
              1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) := by
      calc
        _ = (T : ℝ) * ((A : ℝ) / ((n : ℝ) * (d : ℝ))) +
            (T : ℝ) * (1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) := by ring
        _ ≤ (T : ℝ) *
              ((L : ℝ) / (2 * (n : ℝ)) +
                Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
                1 / (n : ℝ) + 8 * (d : ℝ) / (n : ℝ) +
                3 * (T : ℝ) / (2 * (n : ℝ))) +
            (T : ℝ) * (1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) := by
              exact add_le_add hA' (le_refl _)
        _ = _ := by ring
    have hTLhalf :
        (T : ℝ) * (L : ℝ) / (2 * (n : ℝ)) ≤ 1 / 20000 := by
      calc
        (T : ℝ) * (L : ℝ) / (2 * (n : ℝ)) =
            ((T : ℝ) * (L : ℝ) / (n : ℝ)) / 2 := by ring
        _ ≤ (1 / 10000 : ℝ) / 2 := by nlinarith [hTL]
        _ = 1 / 20000 := by norm_num
    have hTinv :
        (T : ℝ) * (1 / (n : ℝ)) ≤ 1 / 10000 := by
      calc
        (T : ℝ) * (1 / (n : ℝ)) = (T : ℝ) / (n : ℝ) := by ring
        _ ≤ _ := hT
    have hTThalf :
        (T : ℝ) * (T : ℝ) / (2 * (n : ℝ)) ≤ 1 / 20000 := by
      calc
        (T : ℝ) * (T : ℝ) / (2 * (n : ℝ)) =
            ((T : ℝ) * (T : ℝ) / (n : ℝ)) / 2 := by ring
        _ ≤ (1 / 10000 : ℝ) / 2 := by nlinarith [hTT]
        _ = 1 / 20000 := by norm_num
    calc
      (T : ℝ) *
            ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
              1 / (n : ℝ) + (d : ℝ) / (n : ℝ)) ≤ _ := hA''
      _ = (T : ℝ) * (L : ℝ) / (2 * (n : ℝ)) +
            (T : ℝ) * Real.log (((n * d / 2 : ℕ) : ℝ)) / (n : ℝ) +
            2 * ((T : ℝ) * (1 / (n : ℝ))) +
            9 * ((T : ℝ) * (d : ℝ) / (n : ℝ)) +
            3 * ((T : ℝ) * (T : ℝ) / (2 * (n : ℝ))) := by ring
      _ ≤ 1 / 500 := by
        nlinarith [hTLhalf, hTlog, hTinv, hTd, hTThalf]
  have hqT :
      (T : ℝ) *
        ((2 * (Q : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            ((n * d - A : ℕ) : ℝ))) ≤ 3 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hq_bound
      (show 0 ≤ (T : ℝ) by positivity)
    calc
      (T : ℝ) *
          ((2 * (Q : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              ((n * d - A : ℕ) : ℝ))) ≤
          (T : ℝ) *
            (300 * ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
              1 / (n : ℝ) + (d : ℝ) / (n : ℝ))) := hmul
      _ = 300 * ((T : ℝ) *
          ((A : ℝ) / ((n : ℝ) * (d : ℝ)) +
            1 / (n : ℝ) + (d : ℝ) / (n : ℝ))) := by ring
      _ ≤ 3 / 5 := by nlinarith [hbase_weight]
  have hfloor :
      mckayWormaldFixedRectangleResidualFloor n d L D T = n * d - A := by
    dsimp [mckayWormaldFixedRectangleResidualFloor, A]
    omega
  have hqdef :
      mckayWormaldFixedRectangleTripleLowerCorrection n d L D T =
        2 * (Q : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            ((n * d - A : ℕ) : ℝ)) := by
    dsimp [A, Q]
    rw [mckayWormaldFixedRectangleTripleLowerCorrection, hfloor]
  calc
    0 ≤ 1 - (T : ℝ) *
        ((2 * (Q : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            ((n * d - A : ℕ) : ℝ))) := by nlinarith [hqT]
    _ = 1 - ∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T := by
      rw [hqdef]
      simp [Finset.sum_const]

/-- For `4 ≤ d(n) = o(√n)`, `log (n d / 2) / √n → 0`. -/
lemma mckayWormald_log_halfCarrier_div_sqrt_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
  have hdle := mckayWormald_degree_le_n_eventually d hdegree
  have hlittle :
      (fun n : ℕ => Real.log (n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).comp_tendsto
        tendsto_natCast_atTop_atTop
  have hlogsqrt :
      Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using hlittle.tendsto_div_nhds_zero
  have hupper : ∀ᶠ n : ℕ in atTop,
      Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) ≤
        2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    filter_upwards [hd, hdle, eventually_gt_atTop (0 : ℕ)] with n hdn hd_n hn
    have hMnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hMle_nat : n * d n / 2 ≤ n * n := by
      exact (Nat.div_le_self (n * d n) 2).trans
        (Nat.mul_le_mul_left n hd_n)
    have hmpos : 0 < ((n * d n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hMnat
    have hMle : ((n * d n / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      norm_num [pow_two]
      exact_mod_cast hMle_nat
    have hlog :
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          Real.log ((n : ℝ) ^ 2) := by
      exact Real.strictMonoOn_log.monotoneOn hmpos
        (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity) hMle
    rw [Real.log_pow] at hlog
    have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    calc
      Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) ≤
          (2 * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num at hlog ⊢; exact hlog) hsqrt
      _ = 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hMone : 1 ≤ n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      omega
    have hmone : (1 : ℝ) ≤ ((n * d n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hMone
    exact div_nonneg (Real.log_nonneg hmone) (Real.sqrt_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    (by simpa using hlogsqrt.const_mul 2) hlow hupper

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, the triple-link moment `M₃² / M³`, divided by `√n`,
tends to zero. -/
lemma mckayWormaldTripleMoment_div_sqrt_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
  have hratio : Tendsto
      (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hdegree.tendsto_div_nhds_zero
  have hcube : Tendsto
      (fun n : ℕ => ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 3)
      atTop (𝓝 0) := by
    simpa using hratio.pow 3
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ) ≤
        8 * ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 3 := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hmoment := mckayWormaldTripleMoment_div_n_le hn hdn hNn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
    have hsqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt hnreal.le
    have hmul := mul_le_mul_of_nonneg_right hmoment
      (Real.sqrt_nonneg (n : ℝ))
    calc
      (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ) =
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ)) *
            Real.sqrt (n : ℝ) := by
              field_simp [ne_of_gt hnreal, ne_of_gt hsqrtpos]
              nlinarith [hsqrt]
      _ ≤ (8 * (d n : ℝ) ^ 3 / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) := hmul
      _ = 8 * ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 3 := by
        field_simp [ne_of_gt hnreal, ne_of_gt hsqrtpos]
        nlinarith [hsqrt]
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ) := by
    filter_upwards [hN, eventually_gt_atTop (0 : ℕ)] with n hNn hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    (by simpa using hcube.const_mul 8) hlow hupper

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, `(N₃ + 1) / √n → 0`. -/
lemma mckayWormaldN3_plus_one_div_sqrt_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
  have hlog := mckayWormald_log_halfCarrier_div_sqrt_n_tendsto_zero d hd hdegree
  have hmoment := mckayWormaldTripleMoment_div_sqrt_n_tendsto_zero d hd hN hdegree
  have hinv : Tendsto
      (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ)) +
          3 * (Real.sqrt (n : ℝ))⁻¹ := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hn1 : 1 ≤ n := by omega
    have hnd_ge : d n ≤ n * d n := by
      calc
        d n = 1 * d n := by simp
        _ ≤ n * d n := Nat.mul_le_mul_right (d n) hn1
    have hMnat : 0 < n * d n / 2 := by
      exact Nat.div_pos (le_trans (by omega) hnd_ge) (by norm_num)
    have hN3 := mckayWormaldN3_cast_le (n := n) (d := d n) hMnat
    have hN3plus :
        (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ)) ≤
          Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3 := by
      calc
        (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ)) =
            (mckayWormaldN3 n (d n) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
        _ ≤ (Real.log (((n * d n / 2 : ℕ) : ℝ)) + 1 +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 1) + 1 := by
          simpa [add_comm] using (add_le_add_right hN3 (1 : ℝ))
        _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3 := by ring
    calc
      (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hN3plus (Real.sqrt_nonneg _)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ)) +
          3 * (Real.sqrt (n : ℝ))⁻¹ := by
            field_simp [ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < n by exact_mod_cast hn))]
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / Real.sqrt (n : ℝ)) +
          3 * (Real.sqrt (n : ℝ))⁻¹)
      atTop (𝓝 0) := by
    convert (hlog.add hmoment).add (by simpa using hinv.const_mul 3) using 1
    simp
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

/-- For `4 ≤ d(n) = o(√n)`, `(N₁ + 1) / √n → 0`. -/
lemma mckayWormaldN1_plus_one_div_sqrt_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
  have hlog := mckayWormald_log_halfCarrier_div_sqrt_n_tendsto_zero d hd hdegree
  have hdn : Tendsto
      (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hdegree.tendsto_div_nhds_zero
  have hinv : Tendsto
      (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) +
          4 * ((d n : ℝ) / Real.sqrt (n : ℝ)) +
          2 * (Real.sqrt (n : ℝ))⁻¹ := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hMnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hN1 := mckayWormaldN1_cast_le (n := n) (d := d n) hMnat
    have hN1plus :
        (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ)) ≤
          Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2 := by
      calc
        (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ)) =
            (mckayWormaldN1 n (d n) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
        _ ≤ (Real.log (((n * d n / 2 : ℕ) : ℝ)) + 1 +
            4 * (d n : ℝ)) + 1 := by
          simpa using (add_le_add_right hN1 (1 : ℝ))
        _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2 := by ring
    calc
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hN1plus (Real.sqrt_nonneg _)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) +
          4 * ((d n : ℝ) / Real.sqrt (n : ℝ)) +
          2 * (Real.sqrt (n : ℝ))⁻¹ := by
            field_simp [ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < n by exact_mod_cast hn))]
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) +
          4 * ((d n : ℝ) / Real.sqrt (n : ℝ)) +
          2 * (Real.sqrt (n : ℝ))⁻¹)
      atTop (𝓝 0) := by
    convert (hlog.add (by simpa using hdn.const_mul 4)).add
      (by simpa using hinv.const_mul 2) using 1
    simp
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually
`0 ≤ 1 - ∑_{t < N₃} mckayWormaldFixedRectangleTripleLowerCorrection n d N₁ N₂ N₃`, the sign
condition needed for the lower fixed-`δ` bound. -/
theorem mckayWormaldSelectors_eventually_triple_lower_correction_sum_nonneg
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ 1 - ∑ _ ∈ Finset.range (mckayWormaldN3 n (d n)),
        mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) := by
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hTplus := mckayWormaldN3_plus_one_div_sqrt_n_tendsto_zero d hd hN hdegree
  have hLplus := mckayWormaldN1_plus_one_div_sqrt_n_tendsto_zero d hd hdegree
  have hlog := mckayWormald_log_halfCarrier_div_sqrt_n_tendsto_zero d hd hdegree
  have hdn : Tendsto
      (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hdegree.tendsto_div_nhds_zero
  have hinv : Tendsto
      (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hDcast : ∀ᶠ n : ℕ in atTop,
      (mckayWormaldN2 n (d n) : ℝ) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) + 1 + 2 * (d n : ℝ) ^ 2 := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn4 hn
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn4
    have hMnat : 0 < n * d n / 2 := by
      exact Nat.div_pos (by omega) (by norm_num)
    exact mckayWormaldN2_cast_le hMnat
  have hTsmallPlus : ∀ᶠ n : ℕ in atTop,
      ((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) ≤
        1 / 1000 := by
    have hlt := (tendsto_order.1 hTplus).2 _
      (by norm_num : (0 : ℝ) < 1 / 1000)
    exact hlt.mono fun n hn => hn.le
  have hLsmallPlus : ∀ᶠ n : ℕ in atTop,
      ((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) ≤
        1 / 1000 := by
    have hlt := (tendsto_order.1 hLplus).2 _
      (by norm_num : (0 : ℝ) < 1 / 1000)
    exact hlt.mono fun n hn => hn.le
  have hlogsmall : ∀ᶠ n : ℕ in atTop,
      Real.log (((n * d n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) ≤
        1 / 1000 := by
    have hlt := (tendsto_order.1 hlog).2 _
      (by norm_num : (0 : ℝ) < 1 / 1000)
    exact hlt.mono fun n hn => hn.le
  have hdsmall : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 1000 := by
    have hlt := (tendsto_order.1 hdn).2 _
      (by norm_num : (0 : ℝ) < 1 / 1000)
    exact hlt.mono fun n hn => hn.le
  have hinvsmall : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (n : ℝ))⁻¹ ≤ 1 / 1000 := by
    have hlt := (tendsto_order.1 hinv).2 _
      (by norm_num : (0 : ℝ) < 1 / 1000)
    exact hlt.mono fun n hn => hn.le
  have hprod_bound {n : ℕ} (x y : ℝ) (hn : 0 < n) (hy : 0 ≤ y)
      (hxr : x / Real.sqrt (n : ℝ) ≤ 1 / 1000)
      (hyr : y / Real.sqrt (n : ℝ) ≤ 1 / 1000) :
      x * y / (n : ℝ) ≤ 1 / 1000000 := by
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
    have hsquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt hnreal.le
    have hmul := mul_le_mul hxr hyr
      (div_nonneg hy hsqrtpos.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    calc
      x * y / (n : ℝ) =
          (x / Real.sqrt (n : ℝ)) * (y / Real.sqrt (n : ℝ)) := by
        field_simp [ne_of_gt hnreal, ne_of_gt hsqrtpos]
        rw [hsquare]
      _ ≤ (1 / 1000 : ℝ) * (1 / 1000 : ℝ) := hmul
      _ = 1 / 1000000 := by norm_num
  have hweighted : ∀ᶠ n : ℕ in atTop,
      (mckayWormaldN3 n (d n) : ℝ) *
          ((mckayWormaldN1 n (d n) : ℝ) +
            Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (d n : ℝ) + (mckayWormaldN3 n (d n) : ℝ) + 1) ≤
        (n : ℝ) / 10000 := by
    filter_upwards [hTsmallPlus, hLsmallPlus, hlogsmall, hdsmall, hinvsmall,
        hd, eventually_gt_atTop (0 : ℕ)] with n hT hL hlogn hdn hinvn hdn4 hn
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hTsmall :
        (mckayWormaldN3 n (d n) : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 1000 := by
      calc
        (mckayWormaldN3 n (d n) : ℝ) / Real.sqrt (n : ℝ) ≤
            ((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) /
              Real.sqrt (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hsqrtpos.le
          exact_mod_cast Nat.le_succ _
        _ ≤ _ := hT
    have hLsmall :
        (mckayWormaldN1 n (d n) : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 1000 := by
      calc
        (mckayWormaldN1 n (d n) : ℝ) / Real.sqrt (n : ℝ) ≤
            ((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) /
              Real.sqrt (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hsqrtpos.le
          exact_mod_cast Nat.le_succ _
        _ ≤ _ := hL
    have hlognonneg :
        0 ≤ Real.log (((n * d n / 2 : ℕ) : ℝ)) := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn4
      have hMone : 1 ≤ n * d n / 2 := by omega
      exact Real.log_nonneg (by exact_mod_cast hMone)
    have hTL := hprod_bound
      (mckayWormaldN3 n (d n) : ℝ)
      (mckayWormaldN1 n (d n) : ℝ) hn (by positivity) hTsmall hLsmall
    have hTlog := hprod_bound
      (mckayWormaldN3 n (d n) : ℝ)
      (Real.log (((n * d n / 2 : ℕ) : ℝ))) hn hlognonneg hTsmall hlogn
    have hTd := hprod_bound
      (mckayWormaldN3 n (d n) : ℝ) (d n : ℝ) hn
      (by positivity) hTsmall hdn
    have hTT := hprod_bound
      (mckayWormaldN3 n (d n) : ℝ)
      (mckayWormaldN3 n (d n) : ℝ) hn (by positivity) hTsmall hTsmall
    have hT1 := hprod_bound
      (mckayWormaldN3 n (d n) : ℝ) 1 hn (by positivity) hTsmall
      (by simpa using hinvn)
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hTL' := (div_le_iff₀ hnreal).mp hTL
    have hTlog' := (div_le_iff₀ hnreal).mp hTlog
    have hTd' := (div_le_iff₀ hnreal).mp hTd
    have hTT' := (div_le_iff₀ hnreal).mp hTT
    have hT1' := (div_le_iff₀ hnreal).mp hT1
    have hsum :
        (mckayWormaldN3 n (d n) : ℝ) *
            ((mckayWormaldN1 n (d n) : ℝ) +
              Real.log (((n * d n / 2 : ℕ) : ℝ)) +
              (d n : ℝ) + (mckayWormaldN3 n (d n) : ℝ) + 1) ≤
          5 * ((n : ℝ) / 1000000) := by
      nlinarith [hTL', hTlog', hTd', hTT', hT1']
    nlinarith [hsum, hnreal]
  filter_upwards [hd, hscale, hDcast, hweighted] with n hdn hscale hDcast hweighted
  exact mckayWormald_fixedRectangle_triple_lower_sum_nonneg_of_weighted_scale
    (n := n) (d := d n)
    (L := mckayWormaldN1 n (d n))
    (D := mckayWormaldN2 n (d n))
    (T := mckayWormaldN3 n (d n))
    hdn hscale hDcast hweighted

/-- The lower bound on the `(ℓ, t)` class sum at fixed `δ`: the corrected triple-link term
`exp (a') - 2 a'^(T + 1) / (T + 1)!` (with `a'` the triple main scale times
`1 - mckayWormaldFixedRectangleTripleLowerCorrection`) times the loop factorial series with base
`(d - 1) / 2` and the reverse loop errors in each factor. -/
def mckayWormald_fixedRectangle_lowerInnerEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
  (delta : ℕ) : ℝ :=
  (Real.exp (mckayWormaldTripleMainScale n d *
      (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
      2 * (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
          (T + 1) /
        (Nat.factorial (T + 1) : ℝ)) *
    (∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 2 *
            (mckayWormaldLSwitchingReverseError
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) delta 0) : ℝ) ^ 2))))

set_option maxHeartbeats 2400000 in
/-- Under the size conditions and the sign condition on the triple correction,
`mckayWormald_fixedRectangle_lowerInnerEnvelope` is nonnegative, so it can serve as a weight in
the outer factorial chain. -/
lemma mckayWormald_fixedRectangle_lowerInnerEnvelope_nonneg
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hcorrected_scale :
      (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) /
          ((T + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    0 ≤ mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta := by
  have hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T :=
    mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale hd hscale
  have hbase_nonneg : 0 ≤ mckayWormaldTripleMainScale n d := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have hcorrected_nonneg : 0 ≤
      mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) :=
    mul_nonneg hbase_nonneg hlower_correction
  have ht_nonneg : 0 ≤
      Real.exp (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
        2 * (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
            (T + 1) /
          (Nat.factorial (T + 1) : ℝ) :=
    mckayWormald_factorial_exp_tail_nonneg _ T hcorrected_nonneg hcorrected_scale
  unfold mckayWormald_fixedRectangle_lowerInnerEnvelope
  apply mul_nonneg
  · exact ht_nonneg
  · apply Finset.sum_nonneg
    intro ell hell
    apply mul_nonneg
    · have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have hd1' : (1 : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (show 1 ≤ d by omega)
        linarith
      positivity
    · apply Finset.prod_nonneg
      intro j hj
      have hjell : j < ell := Finset.mem_range.mp hj
      have hjL : j + 1 ≤ L := by
        have hell_le : ell ≤ L := by
          have := Finset.mem_range.mp hell
          omega
        omega
      let hidx := mckayWormaldFixedRectangleClassIndex hL hD hT
        (j + 1) delta 0
      have hrect := hrectL (j + 1) hjL delta hdelta 0 (Nat.zero_le _)
      have hRpos : 0 < mckayWormaldLSwitchingResidual hidx := by
        dsimp [hidx]
        exact lt_of_le_of_lt (Nat.zero_le _) hrect.1
      have hloop_le : hidx.1.1 ≤ L := by
        dsimp [hidx, mckayWormaldFixedRectangleClassIndex]
        simpa [Nat.min_eq_left hjL] using hjL
      have hdelta_le : hidx.2.1.1 ≤ D := by
        dsimp [hidx, mckayWormaldFixedRectangleClassIndex]
        simpa [Nat.min_eq_left hdelta] using hdelta
      have hraw :=
        mckayWormaldLSwitching_lowerEndpoint_correction_le_of_rectangle
          hidx (by
            simp [hidx, mckayWormaldFixedRectangleClassIndex,
              Nat.min_eq_left hjL])
          (show 2 ≤ d by omega) hRpos hloop_le hdelta_le hrect.2.1
      dsimp [hidx] at hraw
      have hcoarse :=
        mckayWormald_fixedRectangle_loop_lower_correction_nonneg_of_scale
          (show 3 ≤ d by omega) hscale hrect.2.1
      change 0 ≤ 1 - 2 *
        (mckayWormaldLSwitchingReverseError
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ) ^ 2)
      linarith

set_option maxHeartbeats 3600000 in
/-- A lower bound on `mckayWormald_fixedRectangle_lowerInnerEnvelope` at fixed `δ` in which the
loop product is replaced by its exponential with affine and quadratic correction, evaluated by
its factorial moments; the corrected triple-link term is kept. -/
lemma mckayWormald_fixedRectangle_lowerInnerEnvelope_ge_loop_exponential
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hcorrected_scale :
      (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) /
          ((T + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hloop_scale :
      (((d : ℝ) - 1) / 2) / ((L + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (tau : ℝ)
    (htau : 0 ≤ tau)
    (htail :
      2 * (((d : ℝ) - 1) / 2) ^ (L + 1) /
          (Nat.factorial (L + 1) : ℝ) ≤ tau)
    (hsmall :
      tau +
          4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
            ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ)) * (((d : ℝ) - 1) / 2) +
          (192 / (n : ℝ)) * ((((d : ℝ) - 1) / 2) ^ 2 +
            (((d : ℝ) - 1) / 2)) ≤ 1 / 2) :
    let a : ℝ := ((d : ℝ) - 1) / 2
    let b : ℝ :=
      -4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
        ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ))
    let c : ℝ := -192 / (n : ℝ)
    (Real.exp (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
        2 * (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
            (T + 1) /
          (Nat.factorial (T + 1) : ℝ)) *
        Real.exp (a - 2 * (tau + (-b) * a + (-c) * (a ^ 2 + a))) ≤
      mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta := by
  dsimp
  let a : ℝ := ((d : ℝ) - 1) / 2
  let b : ℝ :=
    -4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
      ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ))
  let c : ℝ := -192 / (n : ℝ)
  let rawLoop : ℝ :=
    ∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 - 2 *
            (mckayWormaldLSwitchingReverseError
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) delta 0) : ℝ) ^ 2)))
  have ha : 0 ≤ a := by
    dsimp [a]
    have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hb : b ≤ 0 := by
    dsimp [b]
    have hnonneg :
        0 ≤ 4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
          ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ)) := by
      positivity
    rw [show -4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
          ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ)) =
        -(4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
          ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ))) by ring]
    exact neg_nonpos.mpr hnonneg
  have hc : c ≤ 0 := by
    dsimp [c]
    have hnonneg : 0 ≤ 192 / (n : ℝ) := by positivity
    rw [show -192 / (n : ℝ) = -(192 / (n : ℝ)) by ring]
    exact neg_nonpos.mpr hnonneg
  have hloop_exp :
      Real.exp (a - 2 * (tau + (-b) * a + (-c) * (a ^ 2 + a))) ≤ rawLoop := by
    have hsmall' :
        tau + (-b) * a + (-c) * (a ^ 2 + a) ≤ 1 / 2 := by
      calc
        tau + (-b) * a + (-c) * (a ^ 2 + a) =
            tau +
                4 * (8 * (((d : ℝ) ^ 2 + 3 * (d : ℝ) + 72 * (delta : ℝ)) /
                  ((n : ℝ) * (d : ℝ))) + 48 / (n : ℝ)) * (((d : ℝ) - 1) / 2) +
              (192 / (n : ℝ)) * ((((d : ℝ) - 1) / 2) ^ 2 +
                (((d : ℝ) - 1) / 2)) := by
          dsimp [a, b, c]
          ring
        _ ≤ 1 / 2 := hsmall
    have hfactorial :=
      mckayWormald_factorial_exponential_lower_of_linear_quadratic
        a b c tau L ha hb hc htau hloop_scale htail hsmall'
    have hraw :=
      mckayWormald_fixedRectangle_loop_sum_ge_affine_exponential
        hd hL hD hT hdelta hrect hscale
    calc
      Real.exp (a - 2 * (tau + (-b) * a + (-c) * (a ^ 2 + a))) ≤
          ∑ ell ∈ Finset.range (L + 1),
            a ^ ell / (Nat.factorial ell : ℝ) *
              Real.exp (b * (ell : ℝ) + c * (ell : ℝ) ^ 2) := by
        exact hfactorial
      _ ≤ rawLoop := by
        simpa [a, b, c, rawLoop] using hraw
  have hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T :=
    mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale hd hscale
  have hmain_nonneg : 0 ≤ mckayWormaldTripleMainScale n d := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have hcorrected_nonneg :
      0 ≤ mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) :=
    mul_nonneg hmain_nonneg hlower_correction
  have ht_nonneg :
      0 ≤ Real.exp (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
        2 * (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
            (T + 1) /
          (Nat.factorial (T + 1) : ℝ) :=
    mckayWormald_factorial_exp_tail_nonneg _ T hcorrected_nonneg hcorrected_scale
  have hproduct := mul_le_mul_of_nonneg_left hloop_exp ht_nonneg
  simpa [a, b, c, rawLoop, mckayWormald_fixedRectangle_lowerInnerEnvelope] using hproduct

/-- The lower bound for the cutoff class mass after the fixed-`δ` folds: the sum over `δ ≤ D` of
`|C(0, δ, 0)| / |C(0, 0, 0)|` times `mckayWormald_fixedRectangle_lowerInnerEnvelope` at `δ`. -/
def mckayWormald_fixedRectangle_lowerOuterEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) : ℝ :=
  ∑ delta ∈ Finset.range (D + 1),
    ((Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
      mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta

/-- The upper bound on the `(ℓ, t)` class sum at fixed `δ`: `exp (a₃ + 100 d² / n)`, with `a₃` the
triple main scale, times the loop factorial series with base `(d - 1) / 2` and upper correction
factors `1 + 2 (2(j + 1) + 4 δ + c_d + 4) / R_j`, where `c_d` is
`mckayWormaldLSwitchingCollisionCoefficient d` and `R_j` is the switching residual
`mckayWormaldLSwitchingResidual` of the class `(j + 1, δ, 0)`. -/
def mckayWormald_fixedRectangle_upperInnerEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (delta : ℕ) : ℝ :=
  Real.exp (mckayWormaldTripleMainScale n d +
    100 * ((d : ℝ) ^ 2 / (n : ℝ))) *
    (∑ ell ∈ Finset.range (L + 1),
      (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell,
          (1 + 2 * (((2 * (j + 1) + 4 * delta +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ)))))

/-- The upper bound for the cutoff class mass after the fixed-`δ` folds: the sum over `δ ≤ D` of
`|C(0, δ, 0)| / |C(0, 0, 0)|` times `mckayWormald_fixedRectangle_upperInnerEnvelope` at `δ`. -/
def mckayWormald_fixedRectangle_upperOuterEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) : ℝ :=
  ∑ delta ∈ Finset.range (D + 1),
    ((Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
      mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT delta

/-- The upper bound for the cutoff class mass: the sum over `m ≤ D` of the product of the upper
adjacent double-link factors (error constant `100000000000000`) times the upper fixed-`δ` bound
`mckayWormald_fixedRectangle_upperInnerEnvelope` at `m`. It is evaluated in the upper half of
Eq. (5). -/
def mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) : ℝ :=
  ∑ m ∈ Finset.range (D + 1),
    (∏ j ∈ Finset.range m,
      mckayWormaldRegularPaperScaleAdjacentFactor n d j 100000000000000) *
      mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT m

/-- The lower bound for the cutoff class mass: the sum over `m ≤ D` of the product of the lower
adjacent double-link factors (error constant `-200000000000000`) times the signed lower
fixed-`δ` bound `mckayWormald_fixedRectangle_lowerInnerEnvelope` at `m`. -/
def mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1) : ℝ :=
  ∑ m ∈ Finset.range (D + 1),
    (∏ j ∈ Finset.range m,
      mckayWormaldRegularPaperScaleAdjacentFactor n d j (-200000000000000)) *
      mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m

set_option maxHeartbeats 2400000 in
/-- A lower bound `exp (∑ (u_j - 2 u_j²))` on the product of the adjacent factor corrections over
`j < m`, after extracting `((d - 1)² / 4)^m / m!`, with the signed first moment and the squared
remainder explicit. -/
lemma mckayWormaldRegularPaperScale_prefix_product_ge_exp_signed_correction
    {n d m : ℕ} {c : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hKN : ∀ j < m, 10240 * ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hwindow : ∀ j < m,
      200000000000000 *
        (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ≤ 1 / 4)
    (hc : |c| ≤ 200000000000000) :
    let u : ℕ → ℝ :=
      fun j => mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
        c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
    let A : ℝ :=
      (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) / ((n : ℝ) * (d : ℝ))) +
        c * ((d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
    let B : ℝ :=
      8 / ((n : ℝ) * (d : ℝ)) -
          16 * ((d : ℝ) - 2) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) +
        c / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    Real.exp
        ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
          2 * ∑ j ∈ Finset.range m, (u j) ^ 2) ≤
      (∏ j ∈ Finset.range m,
        mckayWormaldRegularPaperScaleAdjacentFactor n d j c) /
        ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) := by
  dsimp
  let u : ℕ → ℝ := fun j =>
    mckayWormaldRegularLemma44RelativeCorrection n d (j + 1) +
      c * (((d : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
  let A : ℝ :=
    (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) / ((n : ℝ) * (d : ℝ))) +
      c * ((d : ℝ) ^ 2 /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)))
  let B : ℝ :=
    8 / ((n : ℝ) * (d : ℝ)) -
        16 * ((d : ℝ) - 2) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) +
      c / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
  have hlog :=
    mckayWormaldRegularPaperScale_prefix_product_log_linearization
      (n := n) (d := d) (m := m) (c := c) hn hd hquad hKN hwindow hc
  have hsum :=
    mckayWormaldRegularPaperScale_cumulative_correction_eq_quadratic
      (n := n) (d := d) (k := m) hn (by omega) c
  have hlog_lower :
      Real.exp (∑ j ∈ Finset.range m, (u j - 2 * (u j) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j c) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) := by
    simpa [u] using hlog.1
  have hsum' : ∑ j ∈ Finset.range m, u j =
      (A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 := by
    simpa [u, A, B] using hsum
  calc
    Real.exp
        ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
          2 * ∑ j ∈ Finset.range m, (u j) ^ 2) =
        Real.exp (∑ j ∈ Finset.range m, (u j - 2 * (u j) ^ 2)) := by
      congr 1
      rw [Finset.sum_sub_distrib, hsum']
      rw [Finset.mul_sum]
    _ ≤
      (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j c) /
          ((((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) := hlog_lower

/-- For `d ≥ 4` and `n d` even, eventually
`2 a₃^(N₃ + 1) / (N₃ + 1)! ≤ d² / n` for the triple main scale `a₃`. Of the two terms defining
`N₃`, the moment term controls the ratio of the factorial base to the cutoff, and the logarithmic
term turns the exponential tail into a reciprocal of `n d / 2`. -/
lemma mckayWormaldSelectors_eventually_triple_factorial_tail_le_degree_square_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n) :
    ∀ᶠ n : ℕ in atTop,
      2 * (mckayWormaldTripleMainScale n (d n)) ^
          (mckayWormaldN3 n (d n) + 1) /
          (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ) ≤
        (d n : ℝ) ^ 2 / (n : ℝ) := by
  filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hpar hn
  let M : ℝ := ((n * d n / 2 : ℕ) : ℝ)
  let r : ℕ := mckayWormaldN3 n (d n) + 1
  let a : ℝ := mckayWormaldTripleMainScale n (d n)
  have hMnat : 0 < n * d n / 2 := by
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact Nat.div_pos (by omega) (by norm_num)
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast hMnat
  have hr : 0 < r := by
    dsimp [r]
    omega
  have hmain_nonneg : 0 ≤ a := by
    dsimp [a, mckayWormaldTripleMainScale]
    positivity
  let B : ℝ :=
    (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
      (((n * d n / 2 : ℕ) : ℝ) ^ 3))
  have hB_le : B ≤ (mckayWormaldN3 n (d n) : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil _
    have hmax : (Nat.ceil B : ℝ) ≤ (mckayWormaldN3 n (d n) : ℝ) := by
      dsimp [B, mckayWormaldN3]
      rw [Nat.cast_max]
      exact le_max_right _ _
    exact hceil.trans hmax
  have hB_eq : B = 96 * a := by
    dsimp [B, a, mckayWormaldTripleMainScale]
    rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    have hd1 : 1 ≤ d n := by omega
    have hd2 : 2 ≤ d n := by omega
    rw [Nat.cast_sub hd1, Nat.cast_sub hd2]
    field_simp [ne_of_gt hMpos,
      ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
      ne_of_gt (show (0 : ℝ) < (d n : ℝ) by
        exact_mod_cast (show 0 < d n by omega))]
    ring
  have hmain : 96 * a ≤ (mckayWormaldN3 n (d n) : ℝ) := by
    rw [← hB_eq]
    exact hB_le
  have hratio : a / (r : ℝ) ≤ 1 / 96 := by
    apply (div_le_iff₀ (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)).2
    have hrge : (mckayWormaldN3 n (d n) : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      norm_num [Nat.cast_add]
    nlinarith [hmain, hrge]
  have hbase : Real.exp 1 * a / (r : ℝ) ≤ 7 / 20 := by
    calc
      Real.exp 1 * a / (r : ℝ) = Real.exp 1 * (a / (r : ℝ)) := by ring
      _ ≤ Real.exp 1 * (1 / 96) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt (Real.exp_pos 1))
      _ ≤ 7 / 20 := by
        nlinarith [Real.exp_one_lt_d9]
  have htail0 := factorial_div_pow_le_exp_scaled_pow
    (r := r) (x := a) hr hmain_nonneg
  have htail : a ^ r / (r.factorial : ℝ) ≤ (7 / 20 : ℝ) ^ r := by
    exact htail0.trans (pow_le_pow_left₀ (by positivity) hbase r)
  have hebase : (7 / 20 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]
    have hdiv : (7 / 20 : ℝ) ≤ 1 / Real.exp 1 := by
      apply (le_div_iff₀ (Real.exp_pos (1 : ℝ))).2
      nlinarith [Real.exp_one_lt_d9]
    simpa [one_div] using hdiv
  have hpowbase : (7 / 20 : ℝ) ^ r ≤ (Real.exp (-1 : ℝ)) ^ r :=
    pow_le_pow_left₀ (by positivity) hebase r
  have hepow : (Real.exp (-1 : ℝ)) ^ r = Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpowbase' : (7 / 20 : ℝ) ^ r ≤ Real.exp (-(r : ℝ)) :=
    hpowbase.trans_eq hepow
  have hlog : Real.log M ≤ (r : ℝ) := by
    dsimp [M]
    have hceil :
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) ≤
          (mckayWormaldN3 n (d n) : ℝ) := by
      dsimp [mckayWormaldN3]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hplus : (mckayWormaldN3 n (d n) : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hexp_tail : Real.exp (-(r : ℝ)) ≤ 1 / M := by
    have hneg : -(r : ℝ) ≤ -Real.log M := by linarith
    have hexp : Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log M) :=
      Real.exp_le_exp.mpr hneg
    calc
      Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log M) := hexp
      _ = 1 / M := by
        rw [Real.exp_neg, Real.exp_log hMpos]
        simp [div_eq_mul_inv]
  have htailM : a ^ r / (r.factorial : ℝ) ≤ 1 / M :=
    htail.trans (hpowbase'.trans hexp_tail)
  have hMform : M = (n : ℝ) * (d n : ℝ) / 2 := by
    dsimp [M]
    rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  have htarget : 2 * (1 / M) ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by
    calc
      2 * (1 / M) = 2 / M := by ring
      _ ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by
        apply (div_le_div_iff₀ hMpos
          (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn)).2
        rw [hMform]
        field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
          ne_of_gt (show (0 : ℝ) < (d n : ℝ) by
            exact_mod_cast (show 0 < d n by omega))]
        nlinarith [sq_nonneg (d n : ℝ), show (4 : ℝ) ≤ (d n : ℝ) by
          exact_mod_cast hdn]
  have htwice :=
    mul_le_mul_of_nonneg_left htailM (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    2 * (mckayWormaldTripleMainScale n (d n)) ^
          (mckayWormaldN3 n (d n) + 1) /
        (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ) =
        2 * (a ^ r / (r.factorial : ℝ)) := by
          dsimp [a, r]
          ring
    _ ≤ 2 * (1 / M) := htwice
    _ ≤ (d n : ℝ) ^ 2 / (n : ℝ) := htarget

/-- If `0 ≤ a`, `0 ≤ τ ≤ 1 / 2` and `2 a^(m + 1) / (m + 1)! ≤ τ`, then
`exp (a - 2 τ) ≤ exp a - 2 a^(m + 1) / (m + 1)!`. -/
lemma mckayWormald_factorial_exp_tail_ge_exp_sub_two_budget
    (a tau : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (htau : 0 ≤ tau)
    (htail : 2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ tau)
    (hsmall : tau ≤ 1 / 2) :
    Real.exp (a - 2 * tau) ≤
      Real.exp a - 2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  have hpos : (0 : ℝ) < 1 + 2 * tau := by linarith
  have hexp : 1 + 2 * tau ≤ Real.exp (2 * tau) := by
    have h := Real.add_one_le_exp (2 * tau)
    linarith
  have hscalar : Real.exp (-(2 * tau)) ≤ 1 - tau := by
    have h1 : Real.exp (-(2 * tau)) = 1 / Real.exp (2 * tau) := by
      rw [Real.exp_neg]
      ring
    have h2 : Real.exp (-(2 * tau)) ≤ 1 / (1 + 2 * tau) := by
      rw [h1]
      exact one_div_le_one_div_of_le hpos hexp
    have h3 : 1 / (1 + 2 * tau) ≤ 1 - tau := by
      apply (div_le_iff₀ hpos).2
      nlinarith [htau, hsmall]
    exact h2.trans h3
  have hexpa : 1 ≤ Real.exp a := by
    have h := Real.add_one_le_exp a
    linarith
  have htauexp : tau ≤ Real.exp a * tau := by
    have h := mul_le_mul_of_nonneg_right hexpa htau
    simpa [mul_comm] using h
  have htail_exp :
      2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ Real.exp a * tau := by
    exact htail.trans htauexp
  calc
    Real.exp (a - 2 * tau) = Real.exp a * Real.exp (-(2 * tau)) := by
      rw [show a - 2 * tau = a + (-(2 * tau)) by ring, Real.exp_add]
    _ ≤ Real.exp a * (1 - tau) :=
      mul_le_mul_of_nonneg_left hscalar (Real.exp_pos _).le
    _ = Real.exp a - Real.exp a * tau := by ring
    _ ≤ Real.exp a - 2 * a ^ (m + 1) /
        (Nat.factorial (m + 1) : ℝ) := by
      exact sub_le_sub_left htail_exp _

/-- If `e q / K ≤ 7 / 20` and `log M ≤ K`, then `q^K / K! ≤ 1 / M`. It gives the factorial tail
of a shifted base one index earlier than the `N₂ + 1` tail, as needed for the centered first
moment of the outer tangent fold. -/
lemma mckayWormald_factorial_shifted_base_tail_le_inv
    {q M : ℝ} {K : ℕ} (hK : 0 < K) (hq : 0 ≤ q)
    (hbase : Real.exp 1 * q / (K : ℝ) ≤ 7 / 20)
    (hM : 0 < M) (hlog : Real.log M ≤ (K : ℝ)) :
    q ^ K / (Nat.factorial K : ℝ) ≤ 1 / M := by
  have htail0 := factorial_div_pow_le_exp_scaled_pow
    (r := K) (x := q) hK hq
  have htail : q ^ K / (K.factorial : ℝ) ≤ (7 / 20 : ℝ) ^ K := by
    exact htail0.trans (pow_le_pow_left₀ (by positivity) hbase K)
  have hebase : (7 / 20 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]
    have hdiv : (7 / 20 : ℝ) ≤ 1 / Real.exp 1 := by
      apply (le_div_iff₀ (Real.exp_pos (1 : ℝ))).2
      nlinarith [Real.exp_one_lt_d9]
    simpa [one_div] using hdiv
  have hpowbase : (7 / 20 : ℝ) ^ K ≤ (Real.exp (-1 : ℝ)) ^ K :=
    pow_le_pow_left₀ (by positivity) hebase K
  have hepow : (Real.exp (-1 : ℝ)) ^ K = Real.exp (-(K : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpowbase' : (7 / 20 : ℝ) ^ K ≤ Real.exp (-(K : ℝ)) :=
    hpowbase.trans_eq hepow
  have hexp_tail : Real.exp (-(K : ℝ)) ≤ 1 / M := by
    have hneg : -(K : ℝ) ≤ -Real.log M := by linarith
    have hexp : Real.exp (-(K : ℝ)) ≤ Real.exp (-Real.log M) :=
      Real.exp_le_exp.mpr hneg
    calc
      Real.exp (-(K : ℝ)) ≤ Real.exp (-Real.log M) := hexp
      _ = 1 / M := by
        rw [Real.exp_neg, Real.exp_log hM]
        simp [div_eq_mul_inv]
  exact htail.trans (hpowbase'.trans hexp_tail)

/-- From a tail bound `q^K / K! ≤ 1 / M` and `q / (K + 1) ≤ 1 / 2`, the next tail satisfies
`2 q^(K + 1) / (K + 1)! ≤ x` whenever `2 / M ≤ x`. -/
lemma mckayWormald_factorial_shifted_base_next_tail_le_degree_square_scale
    {q M x : ℝ} {K : ℕ}
    (hK : 0 < K) (hq : 0 ≤ q)
    (htail : q ^ K / (Nat.factorial K : ℝ) ≤ 1 / M)
    (hscale : q / ((K + 1 : ℕ) : ℝ) ≤ 1 / 2)
    (hM : 0 < M)
    (htarget : 2 * (1 / M) ≤ x) :
    2 * q ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) ≤ x := by
  have hfactor :
      q ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) =
        (q ^ K / (Nat.factorial K : ℝ)) *
          (q / ((K + 1 : ℕ) : ℝ)) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp [show (0 : ℝ) < (K : ℝ) by exact_mod_cast hK]
    ring
  have hprod :
      q ^ K / (Nat.factorial K : ℝ) *
          (q / ((K + 1 : ℕ) : ℝ)) ≤ (1 / M) * (1 / 2) := by
    exact mul_le_mul htail hscale (by positivity) (by positivity)
  calc
    2 * q ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) =
        2 * (q ^ (K + 1) / (Nat.factorial (K + 1) : ℝ)) := by ring
    _ = 2 * (q ^ K / (Nat.factorial K : ℝ) *
          (q / ((K + 1 : ℕ) : ℝ))) :=
      congrArg (fun z : ℝ => 2 * z) hfactor
    _ ≤ 2 * ((1 / M) * (1 / 2)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 1 / M := by ring
    _ ≤ 2 * (1 / M) := by
      have hM_inv_nonneg : 0 ≤ 1 / M := by positivity
      calc
        1 / M = 1 * (1 / M) := by ring
        _ ≤ 2 * (1 / M) :=
          mul_le_mul_of_nonneg_right (by norm_num) hM_inv_nonneg
    _ ≤ x := htarget

/-- A bound by `10^37 D² / N` on the centered-square remainder of the shifted outer factorial
fold, under the hypotheses `|s| ≤ 10^15 D / N`, `D / N ≤ 10^(-20)` and the listed bounds on `a`,
`q`, `c`, `t`. -/
lemma mckayWormald_centered_square_budget_le_degree_square_scale
    (N D a q c s t x : ℝ)
    (hN : 1 ≤ N) (hD : 4 ≤ D)
    (ha : 0 ≤ a) (ha_le : a ≤ D ^ 2 / 4)
    (hq : 0 ≤ q) (hq_le : q ≤ 2 * a)
    (hs_le : |s| ≤ 1000000000000000 * (D / N))
    (hqa : |q - a| ≤ 2 * a * |s|)
    (hc : 0 ≤ |c|)
    (hc_le : |c| ≤ 1000000000000000 / (N * D))
    (ht : 0 ≤ t) (ht_le : t ≤ 4 / (N * D))
    (hx : x = D ^ 2 / N)
    (hDover : D / N ≤ 1 / (10 ^ 20 : ℝ))
    (hxsmall : x ≤ 1 / (10 ^ 40 : ℝ)) :
    |c| * ((q - a) ^ 2 + q + 2 * a * q * t) ≤
      10 ^ 37 * x := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hDpos : 0 < D := by linarith
  have ha_sq : a ^ 2 ≤ (D ^ 2 / 4) ^ 2 := by
    nlinarith [sq_nonneg (D ^ 2 / 4 - a)]
  have hs_nonneg : 0 ≤ |s| := abs_nonneg _
  have hs_upper_nonneg : 0 ≤ 1000000000000000 * (D / N) := by positivity
  have hs_sq :
      |s| ^ 2 ≤ (1000000000000000 * (D / N)) ^ 2 :=
    (sq_le_sq₀ hs_nonneg hs_upper_nonneg).2 hs_le
  have hqa_sq : (q - a) ^ 2 ≤ (2 * a * |s|) ^ 2 := by
    have hright : 0 ≤ 2 * a * |s| := by positivity
    have hleft : 0 ≤ |q - a| := abs_nonneg _
    have hsq := (sq_le_sq₀ hleft hright).2 hqa
    rw [sq_abs] at hsq
    exact hsq
  have hqa_bound :
      (q - a) ^ 2 ≤
        4 * (D ^ 2 / 4) ^ 2 *
          (1000000000000000 * (D / N)) ^ 2 := by
    calc
      (q - a) ^ 2 ≤ (2 * a * |s|) ^ 2 := hqa_sq
      _ = 4 * (a ^ 2) * (|s| ^ 2) := by ring
      _ ≤ 4 * (D ^ 2 / 4) ^ 2 * (|s| ^ 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_sq (by norm_num))
          (sq_nonneg _)
      _ ≤ 4 * (D ^ 2 / 4) ^ 2 *
          (1000000000000000 * (D / N)) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hs_sq (by positivity)
  have hq_bound : q ≤ D ^ 2 / 2 := by nlinarith
  have hqt_bound : 2 * a * q * t ≤ D ^ 3 / N := by
    have h1 : 2 * a ≤ D ^ 2 / 2 := by nlinarith
    have h2 : (2 * a) * q ≤ (D ^ 2 / 2) * (D ^ 2 / 2) :=
      mul_le_mul h1 hq_bound (by positivity) (by positivity)
    have h3 :
        ((2 * a) * q) * t ≤
          ((D ^ 2 / 2) * (D ^ 2 / 2)) * (4 / (N * D)) :=
      mul_le_mul h2 ht_le (by positivity) (by positivity)
    calc
      2 * a * q * t = ((2 * a) * q) * t := by ring
      _ ≤ ((D ^ 2 / 2) * (D ^ 2 / 2)) * (4 / (N * D)) := h3
      _ = D ^ 3 / N := by
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
        norm_num
  have hsmall_prod :
      (D / N) * (D ^ 2 / N) ≤ 1 / (10 ^ 60 : ℝ) := by
    have hDnonneg : 0 ≤ D / N := by positivity
    have hxnonneg : 0 ≤ x := by rw [hx]; positivity
    have h := mul_le_mul hDover hxsmall hxnonneg (by positivity)
    calc
      (D / N) * (D ^ 2 / N) = (D / N) * x := by rw [hx]
      _ ≤ (1 / (10 ^ 20 : ℝ)) * (1 / (10 ^ 40 : ℝ)) := h
      _ = 1 / (10 ^ 60 : ℝ) := by norm_num
  have hterm1 : |c| * (q - a) ^ 2 ≤ 10 ^ 36 * x := by
    have hupper :
        |c| * (q - a) ^ 2 ≤
          (1000000000000000 / (N * D)) *
            (4 * (D ^ 2 / 4) ^ 2 *
              (1000000000000000 * (D / N)) ^ 2) := by
      calc
        |c| * (q - a) ^ 2 ≤
            |c| * (4 * (D ^ 2 / 4) ^ 2 *
              (1000000000000000 * (D / N)) ^ 2) :=
          mul_le_mul_of_nonneg_left hqa_bound hc
        _ ≤ _ := mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hid :
        (1000000000000000 / (N * D)) *
            (4 * (D ^ 2 / 4) ^ 2 *
              (1000000000000000 * (D / N)) ^ 2) =
          (1000000000000000 : ℝ) ^ 3 / 4 *
            (D ^ 2 / N) * ((D / N) * (D ^ 2 / N)) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
    have hmul := mul_le_mul_of_nonneg_left hsmall_prod
      (by positivity : 0 ≤ (1000000000000000 : ℝ) ^ 3 / 4 *
        (D ^ 2 / N))
    have hconst : (1000000000000000 : ℝ) ^ 3 / 4 *
        (1 / (10 ^ 60 : ℝ)) ≤ 10 ^ 36 := by norm_num
    have hnonneg : 0 ≤ D ^ 2 / N := by positivity
    calc
      |c| * (q - a) ^ 2 ≤
          (1000000000000000 / (N * D)) *
            (4 * (D ^ 2 / 4) ^ 2 *
              (1000000000000000 * (D / N)) ^ 2) := hupper
      _ = (1000000000000000 : ℝ) ^ 3 / 4 *
            (D ^ 2 / N) * ((D / N) * (D ^ 2 / N)) := hid
      _ ≤ (1000000000000000 : ℝ) ^ 3 / 4 *
            (D ^ 2 / N) * (1 / (10 ^ 60 : ℝ)) := hmul
      _ ≤ 10 ^ 36 * (D ^ 2 / N) := by
        calc
          (1000000000000000 : ℝ) ^ 3 / 4 * (D ^ 2 / N) *
              (1 / (10 ^ 60 : ℝ)) =
              (D ^ 2 / N) *
                ((1000000000000000 : ℝ) ^ 3 / 4 *
                  (1 / (10 ^ 60 : ℝ))) := by ring
          _ ≤ (D ^ 2 / N) * (10 ^ 36) :=
            mul_le_mul_of_nonneg_left hconst hnonneg
          _ = 10 ^ 36 * (D ^ 2 / N) := by ring
      _ = 10 ^ 36 * x := by rw [hx]
  have hterm2 : |c| * q ≤ 10 ^ 36 * x := by
    have hupper :
        |c| * q ≤
          (1000000000000000 / (N * D)) * (D ^ 2 / 2) := by
      calc
        |c| * q ≤ |c| * (D ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hq_bound hc
        _ ≤ _ := mul_le_mul_of_nonneg_right hc_le (by positivity)
    calc
      |c| * q ≤
          (1000000000000000 / (N * D)) * (D ^ 2 / 2) := hupper
      _ = (1000000000000000 / (2 * D)) * (D ^ 2 / N) := by
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
      _ ≤ 10 ^ 36 * (D ^ 2 / N) := by
        have hDlower : (1000000000000000 / (2 * D)) ≤ 10 ^ 36 := by
          apply (div_le_iff₀ (by positivity)).2
          nlinarith [hD]
        exact mul_le_mul_of_nonneg_right hDlower (by positivity)
      _ = 10 ^ 36 * x := by rw [hx]
  have hterm3 : |c| * (2 * a * q * t) ≤ 10 ^ 36 * x := by
    have hupper :
        |c| * (2 * a * q * t) ≤
          (1000000000000000 / (N * D)) * (D ^ 3 / N) := by
      calc
        |c| * (2 * a * q * t) ≤ |c| * (D ^ 3 / N) :=
          mul_le_mul_of_nonneg_left hqt_bound hc
        _ ≤ _ := mul_le_mul_of_nonneg_right hc_le (by positivity)
    calc
      |c| * (2 * a * q * t) ≤
          (1000000000000000 / (N * D)) * (D ^ 3 / N) := hupper
      _ = (1000000000000000 / N) * (D ^ 2 / N) := by
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
      _ ≤ 10 ^ 36 * (D ^ 2 / N) := by
        have hNbound : (1000000000000000 / N) ≤ 1000000000000000 := by
          apply (div_le_iff₀ hNpos).2
          nlinarith [hN]
        have hnonneg : 0 ≤ D ^ 2 / N := by positivity
        calc
          (1000000000000000 / N) * (D ^ 2 / N) ≤
              1000000000000000 * (D ^ 2 / N) :=
            mul_le_mul_of_nonneg_right hNbound hnonneg
          _ ≤ 10 ^ 36 * (D ^ 2 / N) := by
            exact mul_le_mul_of_nonneg_right (by norm_num) hnonneg
      _ = 10 ^ 36 * x := by rw [hx]
  have hxnonneg : 0 ≤ x := by rw [hx]; positivity
  rw [show |c| * ((q - a) ^ 2 + q + 2 * a * q * t) =
      |c| * (q - a) ^ 2 + |c| * q + |c| * (2 * a * q * t) by ring]
  nlinarith [hterm1, hterm2, hterm3]

/-- For `d ≥ 4` and `n d` even, eventually the outer factorial tail at the double-link cutoff
satisfies `2 ((d - 1)² / 4)^(N₂ + 1) / (N₂ + 1)! ≤ d² / n`. -/
lemma mckayWormaldSelectors_eventually_outer_factorial_tail_le_degree_square_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((((d n : ℝ) - 1) ^ 2 / 4) ^
          (mckayWormaldN2 n (d n) + 1)) /
          (Nat.factorial (mckayWormaldN2 n (d n) + 1) : ℝ) ≤
        (d n : ℝ) ^ 2 / (n : ℝ) := by
  filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hpar hn
  let M : ℝ := ((n * d n / 2 : ℕ) : ℝ)
  let r : ℕ := mckayWormaldN2 n (d n) + 1
  let a : ℝ := ((d n : ℝ) - 1) ^ 2 / 4
  have hMnat : 0 < n * d n / 2 := by
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact Nat.div_pos (by omega) (by norm_num)
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast hMnat
  have hr : 0 < r := by
    dsimp [r]
    omega
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hrlower : 2 * (d n - 1) ^ 2 ≤ mckayWormaldN2 n (d n) := by
    dsimp [mckayWormaldN2]
    exact Nat.le_max_right _ _
  have hrlowerR :
      2 * ((d n - 1 : ℕ) : ℝ) ^ 2 ≤
        (mckayWormaldN2 n (d n) : ℝ) := by
    exact_mod_cast hrlower
  have hrlowerR' :
      2 * ((d n : ℝ) - 1) ^ 2 ≤
        (mckayWormaldN2 n (d n) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d n)] at hrlowerR
    norm_num at hrlowerR
    exact hrlowerR
  have hratio : a / (r : ℝ) ≤ 1 / 8 := by
    apply (div_le_iff₀ (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)).2
    have hrge : (mckayWormaldN2 n (d n) : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      norm_num [Nat.cast_add]
    dsimp [a]
    nlinarith [hrlowerR', hrge]
  have hbase : Real.exp 1 * a / (r : ℝ) ≤ 7 / 20 := by
    calc
      Real.exp 1 * a / (r : ℝ) = Real.exp 1 * (a / (r : ℝ)) := by ring
      _ ≤ Real.exp 1 * (1 / 8) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt (Real.exp_pos 1))
      _ ≤ 7 / 20 := by
        nlinarith [Real.exp_one_lt_d9]
  have htail0 := factorial_div_pow_le_exp_scaled_pow
    (r := r) (x := a) hr ha
  have htail : a ^ r / (r.factorial : ℝ) ≤ (7 / 20 : ℝ) ^ r := by
    exact htail0.trans (pow_le_pow_left₀ (by positivity) hbase r)
  have hebase : (7 / 20 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]
    have hdiv : (7 / 20 : ℝ) ≤ 1 / Real.exp 1 := by
      apply (le_div_iff₀ (Real.exp_pos (1 : ℝ))).2
      nlinarith [Real.exp_one_lt_d9]
    simpa [one_div] using hdiv
  have hpowbase : (7 / 20 : ℝ) ^ r ≤ (Real.exp (-1 : ℝ)) ^ r :=
    pow_le_pow_left₀ (by positivity) hebase r
  have hepow : (Real.exp (-1 : ℝ)) ^ r = Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpowbase' : (7 / 20 : ℝ) ^ r ≤ Real.exp (-(r : ℝ)) :=
    hpowbase.trans_eq hepow
  have hlog : Real.log M ≤ (r : ℝ) := by
    dsimp [M]
    have hceil :
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) ≤
          (mckayWormaldN2 n (d n) : ℝ) := by
      dsimp [mckayWormaldN2]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hplus : (mckayWormaldN2 n (d n) : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hexp_tail : Real.exp (-(r : ℝ)) ≤ 1 / M := by
    have hneg : -(r : ℝ) ≤ -Real.log M := by linarith
    have hexp : Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log M) :=
      Real.exp_le_exp.mpr hneg
    calc
      Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log M) := hexp
      _ = 1 / M := by
        rw [Real.exp_neg, Real.exp_log hMpos]
        simp [div_eq_mul_inv]
  have htailM : a ^ r / (r.factorial : ℝ) ≤ 1 / M :=
    htail.trans (hpowbase'.trans hexp_tail)
  have hMform : M = (n : ℝ) * (d n : ℝ) / 2 := by
    dsimp [M]
    rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  have htarget : 2 * (1 / M) ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by
    calc
      2 * (1 / M) = 2 / M := by ring
      _ ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by
        apply (div_le_div_iff₀ hMpos
          (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn)).2
        rw [hMform]
        field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
          ne_of_gt (show (0 : ℝ) < (d n : ℝ) by
            exact_mod_cast (show 0 < d n by omega))]
        nlinarith [sq_nonneg (d n : ℝ), show (4 : ℝ) ≤ (d n : ℝ) by
          exact_mod_cast hdn]
  have htwice :=
    mul_le_mul_of_nonneg_left htailM (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    2 * ((((d n : ℝ) - 1) ^ 2 / 4) ^
          (mckayWormaldN2 n (d n) + 1)) /
        (Nat.factorial (mckayWormaldN2 n (d n) + 1) : ℝ) =
        2 * (a ^ r / (r.factorial : ℝ)) := by
          dsimp [a, r]
          ring
    _ ≤ 2 * (1 / M) := htwice
    _ ≤ (d n : ℝ) ^ 2 / (n : ℝ) := htarget

/-- A lower bound for the factorial series with exponential quadratic correction through the
tangent identity, valid when the first-order correction is large: the centered-square
remainder `η` is measured relative to the shifted base `a exp (b + 2 c a)`, and the first-moment
tail `τ` is a separate term, with `η + τ ≤ 1 / 2`. -/
lemma mckayWormald_factorial_exponential_tangent_lower_of_centered_budget
    (a b c tau eta : ℝ) (m : ℕ) (hm : 0 < m)
    (ha : 0 ≤ a) (hc : c ≤ 0) (htau : 0 ≤ tau) (heta : 0 ≤ eta)
    (hscale0 :
      (a * Real.exp (b + 2 * c * a)) / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hscale1 :
      (a * Real.exp (b + 2 * c * a)) /
          (((m - 1) + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (htail :
      2 * (a * Real.exp (b + 2 * c * a)) ^ (m + 1) /
          (Nat.factorial (m + 1) : ℝ) ≤ tau)
    (hsmall : eta + tau ≤ 1 / 2)
    (hcenter :
      |c| * ((a * Real.exp (b + 2 * c * a) - a) ^ 2 +
        a * Real.exp (b + 2 * c * a) +
        2 * a * (a * Real.exp (b + 2 * c * a)) *
          (2 * (a * Real.exp (b + 2 * c * a)) ^ m /
            (Nat.factorial m : ℝ))) ≤ eta) :
    Real.exp (-c * a ^ 2 + a * Real.exp (b + 2 * c * a) -
        2 * (eta + tau)) ≤
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
  let q : ℝ := a * Real.exp (b + 2 * c * a)
  let P0 : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      q ^ k / (Nat.factorial k : ℝ)
  let P1 : ℝ :=
    ∑ k ∈ Finset.range m,
      q ^ k / (Nat.factorial k : ℝ)
  let Pminus : ℝ :=
    ∑ k ∈ Finset.range (m - 1),
      q ^ k / (Nat.factorial k : ℝ)
  let V : ℝ :=
    ∑ k ∈ Finset.range (m + 1),
      q ^ k / (Nat.factorial k : ℝ) * ((k : ℝ) - a) ^ 2
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hscale0' : q / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    simpa [q] using hscale0
  have hscale1' : q / (((m - 1) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    simpa [q] using hscale1
  have htail' :
      2 * q ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ tau := by
    simpa [q] using htail
  have hpartial0 :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail q m hq hscale0'
  have hpartial1 :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail q (m - 1) hq hscale1'
  have hmminus : (m - 1) + 1 = m := by omega
  let tail0 : ℝ := 2 * q ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
  let tail1 : ℝ := 2 * q ^ m / (Nat.factorial m : ℝ)
  have hP0lower : Real.exp q - tail0 ≤ P0 := by
    simpa [P0, tail0] using hpartial0
  have hP1lower : Real.exp q - tail1 ≤ P1 := by
    simpa [P1, tail1, hmminus] using hpartial1
  have hP0upper : P0 ≤ Real.exp q := by
    dsimp [P0]
    exact Real.sum_le_exp_of_nonneg hq (m + 1)
  have hP1upper : P1 ≤ Real.exp q := by
    dsimp [P1]
    exact Real.sum_le_exp_of_nonneg hq m
  have hPminusupper : Pminus ≤ Real.exp q := by
    dsimp [Pminus]
    exact Real.sum_le_exp_of_nonneg hq (m - 1)
  have hVfold :
      V = q ^ 2 * Pminus + q * P1 - 2 * a * q * P1 + a ^ 2 * P0 := by
    simpa [V, P0, P1, Pminus] using
      (mckayWormald_factorial_centered_square_fold a q m)
  have hVupper :
      V ≤ Real.exp q * ((q - a) ^ 2 + q) + 2 * a * q * tail1 := by
    rw [hVfold]
    have hminus := mul_le_mul_of_nonneg_left hPminusupper (sq_nonneg q)
    have hfirst := mul_le_mul_of_nonneg_left hP1upper hq
    have hsecond := mul_le_mul_of_nonneg_left hP0upper (sq_nonneg a)
    have hnegative := mul_le_mul_of_nonpos_left hP1lower
      (by nlinarith [mul_nonneg ha hq] : -2 * a * q ≤ 0)
    dsimp [tail1]
    nlinarith
  have hcenter' :
      |c| * (Real.exp q * ((q - a) ^ 2 + q) + 2 * a * q * tail1) ≤
        Real.exp q * eta := by
    have hexpq1 : 1 ≤ Real.exp q := by
      have h := Real.add_one_le_exp q
      linarith
    have htail1nonneg : 0 ≤ 2 * a * q * tail1 := by
      dsimp [tail1]
      positivity
    have habsc : 0 ≤ |c| := abs_nonneg c
    have hcenter0 :
        |c| * ((q - a) ^ 2 + q + 2 * a * q * tail1) ≤ eta := by
      simpa [q, tail1, mul_assoc] using hcenter
    have hmul := mul_le_mul_of_nonneg_right hcenter0
      (Real.exp_pos q).le
    have htail1scale :
        |c| * (2 * a * q * tail1) ≤
          Real.exp q * (|c| * (2 * a * q * tail1)) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hexpq1
          (mul_nonneg habsc htail1nonneg))
    calc
      |c| * (Real.exp q * ((q - a) ^ 2 + q) + 2 * a * q * tail1) =
          Real.exp q * (|c| * ((q - a) ^ 2 + q)) +
            |c| * (2 * a * q * tail1) := by ring
      _ ≤ Real.exp q * (|c| * ((q - a) ^ 2 + q)) +
            Real.exp q * (|c| * (2 * a * q * tail1)) :=
        add_le_add (le_refl _) htail1scale
      _ = Real.exp q *
          (|c| * ((q - a) ^ 2 + q + 2 * a * q * tail1)) := by ring
      _ = (|c| * ((q - a) ^ 2 + q + 2 * a * q * tail1)) *
          Real.exp q := by ring
      _ ≤ eta * Real.exp q := hmul
      _ = Real.exp q * eta := by ring
  have hcv :
      c * (Real.exp q * ((q - a) ^ 2 + q) + 2 * a * q * tail1) ≤ c * V :=
    mul_le_mul_of_nonpos_left hVupper hc
  have habsc : |c| = -c := abs_of_nonpos hc
  have hcv_lower :
      -(Real.exp q * eta) ≤ c * V := by
    have hbound :
        -(Real.exp q * eta) ≤
          c * (Real.exp q * ((q - a) ^ 2 + q) + 2 * a * q * tail1) := by
      rw [habsc] at hcenter'
      nlinarith
    exact hbound.trans hcv
  have htauexp : tau ≤ Real.exp q * tau := by
    have hexpq1 : 1 ≤ Real.exp q := by
      have h := Real.add_one_le_exp q
      linarith
    have h := mul_le_mul_of_nonneg_right hexpq1 htau
    simpa [mul_comm] using h
  have hp0 : Real.exp q - tau ≤ P0 := by
    exact (sub_le_sub_left htail' _).trans hP0lower
  have hbase :
      Real.exp q * (1 - eta - tau) ≤ P0 + c * V := by
    nlinarith [hp0, hcv_lower, htauexp]
  have hs0 : 0 ≤ eta + tau := add_nonneg heta htau
  have hshalf : eta + tau ≤ 1 / 2 := hsmall
  have hscalar :
      Real.exp (q - 2 * (eta + tau)) ≤
        Real.exp q * (1 - eta - tau) := by
    have hpos : (0 : ℝ) < 1 + 2 * (eta + tau) := by linarith
    have hexp : 1 + 2 * (eta + tau) ≤ Real.exp (2 * (eta + tau)) := by
      have h := Real.add_one_le_exp (2 * (eta + tau))
      linarith
    have h1 : Real.exp (-(2 * (eta + tau))) =
        1 / Real.exp (2 * (eta + tau)) := by
      rw [Real.exp_neg]
      ring
    have h2 : Real.exp (-(2 * (eta + tau))) ≤
        1 / (1 + 2 * (eta + tau)) := by
      rw [h1]
      exact one_div_le_one_div_of_le hpos hexp
    have h3 : 1 / (1 + 2 * (eta + tau)) ≤ 1 - (eta + tau) := by
      apply (div_le_iff₀ hpos).2
      have hnonneg : 0 ≤ 1 - 2 * (eta + tau) := by linarith
      have hprod := mul_nonneg hs0 hnonneg
      nlinarith only [hprod]
    calc
      Real.exp (q - 2 * (eta + tau)) =
          Real.exp q * Real.exp (-(2 * (eta + tau))) := by
        rw [show q - 2 * (eta + tau) = q + (-(2 * (eta + tau))) by ring,
          Real.exp_add]
      _ ≤ Real.exp q * (1 - (eta + tau)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos q).le
      _ = Real.exp q * (1 - eta - tau) := by ring
  have hresidual :
      P0 + c * V ≤
        ∑ k ∈ Finset.range (m + 1),
          q ^ k / (Nat.factorial k : ℝ) *
            Real.exp (c * ((k : ℝ) - a) ^ 2) := by
    dsimp [P0, V]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hcoef : 0 ≤ q ^ k / (Nat.factorial k : ℝ) := by positivity
    have h := Real.add_one_le_exp (c * ((k : ℝ) - a) ^ 2)
    calc
      q ^ k / (Nat.factorial k : ℝ) +
          c * (q ^ k / (Nat.factorial k : ℝ) * ((k : ℝ) - a) ^ 2) ≤
            q ^ k / (Nat.factorial k : ℝ) *
            (1 + c * ((k : ℝ) - a) ^ 2) := by
        ring_nf
        exact le_rfl
      _ ≤ q ^ k / (Nat.factorial k : ℝ) *
          Real.exp (c * ((k : ℝ) - a) ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using h) hcoef
  have htan := mckayWormald_factorial_exponential_tangent_fold a b c m
  calc
    Real.exp (-c * a ^ 2 + q - 2 * (eta + tau)) ≤
        Real.exp (-c * a ^ 2) *
          (Real.exp q * (1 - eta - tau)) := by
      rw [show -c * a ^ 2 + q - 2 * (eta + tau) =
        (-c * a ^ 2) + (q - 2 * (eta + tau)) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hscalar (Real.exp_pos _).le
    _ ≤ Real.exp (-c * a ^ 2) * (P0 + c * V) := by
      exact mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
    _ ≤ Real.exp (-c * a ^ 2) *
        (∑ k ∈ Finset.range (m + 1),
          q ^ k / (Nat.factorial k : ℝ) *
            Real.exp (c * ((k : ℝ) - a) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hresidual (Real.exp_pos _).le
    _ = ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          Real.exp (b * (k : ℝ) + c * (k : ℝ) ^ 2) := by
      simpa [q, P0, V] using htan.symm

lemma mckayWormald_component_B0_mul_lower
    (N D a B0 : ℝ) (hN : 0 < N) (hD : 0 < D) (ha : 0 < a)
    (ha_le : a ≤ D ^ 2 / 4)
    (hB0 : -(24 : ℝ) / (N * D) ≤ B0) :
    -(6 * (D / N)) ≤ B0 * a := by
  have hcoef : 0 ≤ (24 : ℝ) / (N * D) :=
    div_nonneg (by norm_num) (mul_pos hN hD).le
  have hupper : (24 : ℝ) / (N * D) * a ≤
      (24 : ℝ) / (N * D) * (D ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left ha_le hcoef
  have hbase : (-(24 : ℝ) / (N * D)) * a ≤ B0 * a :=
    mul_le_mul_of_nonneg_right hB0 ha.le
  calc
    -(6 * (D / N)) =
        -((24 : ℝ) / (N * D) * (D ^ 2 / 4)) := by
          field_simp [ne_of_gt hN, ne_of_gt hD]
          ring
    _ ≤ -((24 : ℝ) / (N * D) * a) := neg_le_neg hupper
    _ = (-(24 : ℝ) / (N * D)) * a := by ring
    _ ≤ B0 * a := hbase

lemma mckayWormald_component_Bc_mul_lower
    (N D a C : ℝ) (ha_den : a / (N * D * (D - 1)) ≤ 1 / N)
    (hC : 0 ≤ C) :
    -(C / N) ≤ (-C / (N * D * (D - 1))) * a := by
  have hmul := mul_le_mul_of_nonneg_left ha_den hC
  have hneg := neg_le_neg hmul
  calc
    -(C / N) = -(C * (1 / N)) := by ring
    _ ≤ -(C * (a / (N * D * (D - 1)))) := hneg
    _ = (-C / (N * D * (D - 1))) * a := by ring

lemma mckayWormald_large_constant_nonneg :
    (0 : ℝ) ≤ 200000000000000 := by norm_num

lemma mckayWormald_tiny_fraction_le_one_hundred :
    (1 : ℝ) / (10 ^ 20 : ℝ) ≤ 1 / 100 := by norm_num

lemma mckayWormald_component_B1_lower (N D : ℝ) (hN : 0 < N)
    (hD : 0 < D) :
    -(2304 / N) ≤
      2 * (-(2304 : ℝ) / (N * D)) * ((D - 1) / 2) := by
  have hratio : (D - 1) / (N * D) ≤ 1 / N := by
    calc
      (D - 1) / (N * D) ≤ D / (N * D) := by
        exact div_le_div_of_nonneg_right (by linarith)
          (mul_pos hN hD).le
      _ = 1 / N := by
        field_simp [ne_of_gt hN, ne_of_gt hD]
  have hmul := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ (2304 : ℝ) by norm_num)
  have hneg := neg_le_neg hmul
  calc
    -(2304 / N) = -(2304 * (1 / N)) := by ring
    _ ≤ -(2304 * ((D - 1) / (N * D))) := hneg
    _ = 2 * (-(2304 : ℝ) / (N * D)) * ((D - 1) / 2) := by ring

lemma mckayWormald_component_B1_nonpos (N D : ℝ) (hN : 0 < N)
    (hD : 0 < D) (hDm1 : 0 < D - 1) :
    2 * (-(2304 : ℝ) / (N * D)) * ((D - 1) / 2) ≤ 0 := by
  have hb1 : -(2304 : ℝ) / (N * D) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_pos hN hD).le
  have ha : 0 ≤ (D - 1) / 2 :=
    div_nonneg hDm1.le (by norm_num)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hb1) ha

lemma mckayWormald_inv_mul_factor_le_inv (X Y : ℝ) (hX : 0 < X)
    (hY : 1 ≤ Y) : 1 / (X * Y) ≤ 1 / X := by
  have hYpos : 0 < Y := by linarith
  apply (div_le_div_iff₀ (mul_pos hX hYpos) hX).2
  nlinarith [hX, hY]

lemma mckayWormald_lower_of_inv_factor
    (X Y C z : ℝ) (hInv : 1 / (X * Y) ≤ 1 / X)
    (hC : 0 ≤ C) (hz : -C / (X * Y) ≤ z) :
    -(C / X) ≤ z := by
  have hmul := mul_le_mul_of_nonneg_left hInv hC
  have hneg := neg_le_neg hmul
  calc
    -(C / X) = -(C * (1 / X)) := by ring
    _ ≤ -(C * (1 / (X * Y))) := hneg
    _ = -C / (X * Y) := by ring
    _ ≤ z := hz

lemma mckayWormald_lower_of_inv_two_factors
    (N D C z : ℝ) (hInv : 1 / (N * D * (D - 1)) ≤ 1 / N)
    (hC : 0 ≤ C) (hz : -C / (N * D * (D - 1)) ≤ z) :
    -(C / N) ≤ z := by
  have hmul := mul_le_mul_of_nonneg_left hInv hC
  have hneg := neg_le_neg hmul
  calc
    -(C / N) = -(C * (1 / N)) := by ring
    _ ≤ -(C * (1 / (N * D * (D - 1)))) := hneg
    _ = -C / (N * D * (D - 1)) := by ring
    _ ≤ z := hz

lemma mckayWormald_affine_quadratic_split
    (A0 Ac B0 Bc R b1 aLoop a0 : ℝ) :
    (A0 + Ac + (B0 + Bc) / 2 - 2 * R + 2 * b1 * aLoop) +
        2 * ((B0 + Bc) / 2) * a0 =
      A0 + Ac + B0 / 2 + Bc / 2 - 2 * R +
        2 * b1 * aLoop + (B0 + Bc) * a0 := by
  ring

lemma mckayWormald_affine_quadratic_product_split
    (B0 Bc a0 : ℝ) : (B0 + Bc) * a0 = B0 * a0 + Bc * a0 := by
  ring

lemma mckayWormald_affine_quadratic_upper
    (A0 Ac B0 Bc R p a0 eps : ℝ)
    (hA0 : A0 ≤ eps) (hAc : Ac ≤ 0) (hB0 : B0 ≤ 0)
    (hBc : Bc ≤ 0) (hR : 0 ≤ R) (hp : p ≤ 0)
    (hprod : (B0 + Bc) * a0 ≤ 0) :
    A0 + Ac + B0 / 2 + Bc / 2 - 2 * R + p +
        (B0 + Bc) * a0 ≤ eps := by
  linarith

lemma mckayWormald_affine_quadratic_lower
    (A0 Ac B0 Bc R p a0 alpha beta gamma rho pCost qCost rCost eps : ℝ)
    (hA0 : 0 ≤ A0) (hAc : -alpha ≤ Ac) (hB0 : -beta ≤ B0)
    (hBc : -gamma ≤ Bc) (hR : R ≤ rho) (hp : -pCost ≤ p)
    (hB0a : -qCost ≤ B0 * a0) (hBca : -rCost ≤ Bc * a0)
    (hbudget : alpha + beta / 2 + gamma / 2 + 2 * rho + pCost +
        qCost + rCost ≤ eps) :
    -eps ≤ A0 + Ac + B0 / 2 + Bc / 2 - 2 * R + p +
        (B0 + Bc) * a0 := by
  rw [mckayWormald_affine_quadratic_product_split]
  linarith

lemma mckayWormald_outer_lower_budget
    (u v w : ℝ) (hu : u ≤ 1 / (10 ^ 20 : ℝ))
    (hv : v ≤ 1 / (10 ^ 30 : ℝ))
    (hw : w ≤ 1 / (10 ^ 40 : ℝ)) :
    200000000000000 * u + 24 / 2 * v +
        200000000000000 / 2 * v + 2 * w + 2304 * v +
        6 * u + 200000000000000 * v ≤ 1 / 100 := by
  linarith

/-- A numerical inequality: if `1 / N ≤ D / N`, the listed error terms of the lower outer
correction sum to at most `10^15 D / N`. -/
lemma mckayWormald_outer_signed_scale_budget
    (N D : ℝ) (hInv : 1 / N ≤ D / N) (hDover : 0 ≤ D / N) :
    200000000000000 * (D / N) + 24 / N / 2 +
          200000000000000 / N / 2 + 2 * (8 / N) + 2304 / N +
          6 * (D / N) + 200000000000000 / N ≤
        1000000000000000 * (D / N) := by
  have hv :
      (300000000002332 : ℝ) * (1 / N) ≤
        300000000002332 * (D / N) :=
    mul_le_mul_of_nonneg_left hInv (by norm_num)
  calc
    200000000000000 * (D / N) + 24 / N / 2 +
          200000000000000 / N / 2 + 2 * (8 / N) + 2304 / N +
          6 * (D / N) + 200000000000000 / N =
        200000000000006 * (D / N) +
          300000000002332 * (1 / N) := by ring
    _ ≤ 200000000000006 * (D / N) +
          300000000002332 * (D / N) :=
      add_le_add_right hv (200000000000006 * (D / N))
    _ = 500000000002338 * (D / N) := by ring
    _ ≤ 1000000000000000 * (D / N) :=
      mul_le_mul_of_nonneg_right (by norm_num) hDover
lemma mckayWormald_nonneg_scale_le_scale_mul_div_four
    (N D : ℝ) (hN : 0 ≤ N) (hD : 4 ≤ D) :
    N ≤ N * D / 4 := by
  exact (le_div_iff₀ (show (0 : ℝ) < 4 by norm_num)).2
    (mul_le_mul_of_nonneg_left hD hN)

lemma mckayWormald_one_div_ten_pow_le_one (k : ℕ) :
    (1 : ℝ) / (10 ^ k : ℝ) ≤ 1 := by
  have hpow : (1 : ℝ) ≤ 10 ^ k :=
    one_le_pow₀ (by norm_num)
  exact (div_le_iff₀ (by positivity)).2 (by simpa using hpow)

lemma mckayWormaldFixedRectangleResidualFloor_eq_sub
    {n d L D T : ℕ}
    (h : 2 * L + 4 * D + 6 * T ≤ n * d) :
    mckayWormaldFixedRectangleResidualFloor n d L D T =
      n * d - (2 * L + 4 * D + 6 * T) := by
  dsimp [mckayWormaldFixedRectangleResidualFloor]
  omega

/-- The lower triple correction times the triple main scale
`(D - 1)²(D - 2)² / (12 N D)` is at most `1000 D² / N`, for a total cutoff deficit `S ≤ N` and
residual floor `F ≥ N D / 2`. -/
lemma mckayWormald_triple_main_scale_mul_lower_correction_le_degree_square_scale
    (N D S F : ℝ)
    (hN : 0 < N) (hD : 4 ≤ D) (hS : 0 ≤ S) (hS_le : S ≤ N)
    (hF : N * D / 2 ≤ F) (hdegree : D / N ≤ 1)
    (hsquare : D ^ 2 / N ≤ 1) :
    ((D - 1) ^ 2 * (D - 2) ^ 2 / (12 * N * D)) *
        (2 * (6 * S * D ^ 2 + 16 * D ^ 3 + 4 * D ^ 4) /
          ((D - 1) * (D - 2) * F)) ≤
      1000 * (D ^ 2 / N) := by
  have hDpos : 0 < D := by linarith
  have hDm1 : 0 < D - 1 := by linarith
  have hDm2 : 0 < D - 2 := by linarith
  have hFpos : 0 < F := by
    have : 0 < N * D / 2 := by positivity
    linarith
  have hidentity :
      ((D - 1) ^ 2 * (D - 2) ^ 2 / (12 * N * D)) *
          (2 * (6 * S * D ^ 2 + 16 * D ^ 3 + 4 * D ^ 4) /
            ((D - 1) * (D - 2) * F)) =
        ((D - 1) * (D - 2) * (6 * S * D ^ 2 + 16 * D ^ 3 + 4 * D ^ 4)) /
          (6 * N * D * F) := by
    field_simp [ne_of_gt hN, ne_of_gt hDpos, ne_of_gt hDm1, ne_of_gt hDm2,
      ne_of_gt hFpos]
    ring
  rw [hidentity]
  have hden : 0 < 6 * N * D * F := by positivity
  apply (div_le_iff₀ hden).2
  let U : ℝ := 6 * S * D ^ 2 + 16 * D ^ 3 + 4 * D ^ 4
  let U₀ : ℝ := 6 * N * D ^ 2 + 16 * D ^ 3 + 4 * D ^ 4
  have hfac : 0 ≤ (D - 1) * (D - 2) := by positivity
  have hfac_le : (D - 1) * (D - 2) ≤ D ^ 2 := by
    nlinarith [hD]
  have hU : 0 ≤ U := by
    dsimp [U]
    positivity
  have hU_le : U ≤ U₀ := by
    dsimp [U, U₀]
    have hterm := mul_le_mul_of_nonneg_right hS_le
      (show 0 ≤ 6 * D ^ 2 by positivity)
    nlinarith
  have hnum :
      (D - 1) * (D - 2) * U ≤ D ^ 2 * U₀ := by
    calc
      (D - 1) * (D - 2) * U ≤ D ^ 2 * U := by
        exact mul_le_mul_of_nonneg_right hfac_le hU
      _ ≤ D ^ 2 * U₀ := by
        exact mul_le_mul_of_nonneg_left hU_le (sq_nonneg D)
  have hDleN : D ≤ N := by
    have h := (div_le_iff₀ hN).mp hdegree
    nlinarith
  have hD2leN : D ^ 2 ≤ N := by
    have h := (div_le_iff₀ hN).mp hsquare
    nlinarith
  have hD3 : D ^ 3 ≤ N * D ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hDleN (sq_nonneg D)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have hD4 : D ^ 4 ≤ N * D ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hD2leN (sq_nonneg D)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have hpoly :
      6 * N * D ^ 2 + 16 * D ^ 3 + 4 * D ^ 4 ≤
        3000 * N * D ^ 2 := by
    nlinarith [hD3, hD4]
  have hnum_upper : D ^ 2 * U₀ ≤ 3000 * N * D ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hpoly (sq_nonneg D)
    nlinarith [h]
  have hden_lower : 3 * N ^ 2 * D ^ 2 ≤ 6 * N * D * F := by
    have h := mul_le_mul_of_nonneg_left hF
      (show 0 ≤ 6 * N * D by positivity)
    nlinarith [h]
  have hmiddle :
      D ^ 2 * U₀ ≤ (1000 * (D ^ 2 / N)) * (3 * N ^ 2 * D ^ 2) := by
    calc
      D ^ 2 * U₀ ≤ 3000 * N * D ^ 4 := hnum_upper
      _ = (1000 * (D ^ 2 / N)) * (3 * N ^ 2 * D ^ 2) := by
        field_simp [ne_of_gt hN]
        ring
  calc
    (D - 1) * (D - 2) * U ≤ D ^ 2 * U₀ := hnum
    _ ≤ (1000 * (D ^ 2 / N)) * (3 * N ^ 2 * D ^ 2) := hmiddle
    _ ≤ (1000 * (D ^ 2 / N)) * (6 * N * D * F) :=
      mul_le_mul_of_nonneg_left hden_lower (by positivity)

/-- One term of the lower outer sum: the product over `j < K` of the lower adjacent factors times
the lower fixed-`δ` bound at `K` is at least the product of their separate lower bounds. -/
lemma mckayWormald_lower_outer_product_term
    {n d L D T K : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (a0 Texp K0 bTotal cTotal A B R b1 aLoop cOuter : ℝ)
    (u : ℕ → ℝ)
    (ha0 : 0 < a0)
    (hBTotal : bTotal = A + B / 2 - 2 * R + 2 * b1 * aLoop)
    (hCTotal : cTotal = B / 2)
    (hprefix : ∀ m ≤ K,
      Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
          2 * ∑ j ∈ Finset.range m, (u j) ^ 2) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j cOuter) /
          (a0 ^ m / (Nat.factorial m : ℝ)))
    (hsum_sq : ∀ m ≤ K,
      (∑ j ∈ Finset.range m, (u j) ^ 2) ≤ (m : ℝ) * R)
    (hTexp_nonneg : 0 ≤ Texp)
    (hinner_lower : ∀ m ≤ K,
      Texp * Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ)) ≤
        mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m) :
    ∀ m ≤ K,
      (a0 ^ m / (Nat.factorial m : ℝ)) *
          (Texp * Real.exp (K0 + bTotal * (m : ℝ) +
            cTotal * (m : ℝ) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n d j cOuter) *
          mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m := by
  intro m hm
  let W : ℝ := a0 ^ m / (Nat.factorial m : ℝ)
  let P : ℝ := ∏ j ∈ Finset.range m,
    mckayWormaldRegularPaperScaleAdjacentFactor n d j cOuter
  have hWpos : 0 < W := by
    dsimp [W]
    positivity
  have hPbase : W * Real.exp
      ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
        2 * ∑ j ∈ Finset.range m, (u j) ^ 2) ≤ P := by
    have h := (le_div_iff₀ hWpos).mp (hprefix m hm)
    dsimp [W, P] at h ⊢
    simpa [mul_comm] using h
  have hPnonneg : 0 ≤ P := by
    have hleft : 0 ≤ W * Real.exp
        ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
          2 * ∑ j ∈ Finset.range m, (u j) ^ 2) := by positivity
    exact hleft.trans hPbase
  have hE : K0 + bTotal * (m : ℝ) + cTotal * (m : ℝ) ^ 2 ≤
      ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
        2 * ∑ j ∈ Finset.range m, (u j) ^ 2) +
        (K0 + 2 * b1 * aLoop * (m : ℝ)) := by
    rw [hBTotal, hCTotal]
    nlinarith [hsum_sq m hm]
  have hEexp : Real.exp (K0 + bTotal * (m : ℝ) +
        cTotal * (m : ℝ) ^ 2) ≤
      Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
        2 * ∑ j ∈ Finset.range m, (u j) ^ 2) *
        Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hE
  have hXnonneg : 0 ≤ Texp * Real.exp
      (K0 + 2 * b1 * aLoop * (m : ℝ)) := by positivity
  have hcombined : W *
      (Texp * Real.exp (K0 + bTotal * (m : ℝ) + cTotal * (m : ℝ) ^ 2)) ≤
      P * mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m := by
    calc
      W * (Texp * Real.exp (K0 + bTotal * (m : ℝ) +
          cTotal * (m : ℝ) ^ 2)) =
          (W * Texp) * Real.exp (K0 + bTotal * (m : ℝ) +
            cTotal * (m : ℝ) ^ 2) := by ring
      _ ≤ (W * Texp) *
          (Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
            2 * ∑ j ∈ Finset.range m, (u j) ^ 2) *
            Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hEexp
          (mul_nonneg (by positivity) hTexp_nonneg)
      _ = (W * Real.exp
          ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
            2 * ∑ j ∈ Finset.range m, (u j) ^ 2)) *
          (Texp * Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ))) := by ring
      _ ≤ P * (Texp * Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hPbase hXnonneg
      _ ≤ P * mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m :=
        mul_le_mul_of_nonneg_left (hinner_lower m hm) hPnonneg
  simpa [W, P] using hcombined

set_option maxHeartbeats 1800000 in
/-- The outer factorial fold of the lower bound over `δ`, McKay–Wormald Eq. (5): after the
adjacent-factor products and the fixed-`δ` bounds are multiplied termwise, the outer factorial
series is evaluated with its base shifted, and the centered quadratic remainder is bounded after
the sum is formed. -/
lemma mckayWormald_lower_outer_shifted_base_factorial_fold
    (a0 Texp K0 b c eta tau target : ℝ) (K : ℕ)
    (P inner : ℕ → ℝ)
    (ha0 : 0 ≤ a0) (hc : c ≤ 0) (hTexp : 0 ≤ Texp)
    (hm : 0 < K)
    (htau : 0 ≤ tau) (heta : 0 ≤ eta)
    (hscale0 :
      (a0 * Real.exp (b + 2 * c * a0)) / ((K + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hscale1 :
      (a0 * Real.exp (b + 2 * c * a0)) /
          (((K - 1) + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (htail :
      2 * (a0 * Real.exp (b + 2 * c * a0)) ^ (K + 1) /
          (Nat.factorial (K + 1) : ℝ) ≤ tau)
    (hsmall : eta + tau ≤ 1 / 2)
    (hcenter :
      |c| * ((a0 * Real.exp (b + 2 * c * a0) - a0) ^ 2 +
        a0 * Real.exp (b + 2 * c * a0) +
        2 * a0 * (a0 * Real.exp (b + 2 * c * a0)) *
          (2 * (a0 * Real.exp (b + 2 * c * a0)) ^ K /
            (Nat.factorial K : ℝ))) ≤ eta)
    (hproduct : ∀ m ≤ K,
      (a0 ^ m / (Nat.factorial m : ℝ)) *
          (Texp * Real.exp (K0 + b * (m : ℝ) + c * (m : ℝ) ^ 2)) ≤
        P m * inner m)
    (htotal :
      Real.exp target ≤
        Texp * Real.exp K0 *
          Real.exp (-c * a0 ^ 2 +
            a0 * Real.exp (b + 2 * c * a0) - 2 * (eta + tau))) :
    Real.exp target ≤
      ∑ m ∈ Finset.range (K + 1), P m * inner m := by
  let q : ℝ := a0 * Real.exp (b + 2 * c * a0)
  have hseries :=
    mckayWormald_factorial_exponential_tangent_lower_of_centered_budget
      a0 b c tau eta K hm ha0 hc htau heta
      (by simpa [q] using hscale0)
      (by simpa [q] using hscale1)
      (by simpa [q] using htail) hsmall
      (by simpa [q] using hcenter)
  have hfactor_nonneg : 0 ≤ Texp * Real.exp K0 := by positivity
  have hsum :
      (∑ m ∈ Finset.range (K + 1),
        (a0 ^ m / (Nat.factorial m : ℝ)) *
          (Texp * Real.exp (K0 + b * (m : ℝ) + c * (m : ℝ) ^ 2))) ≤
        ∑ m ∈ Finset.range (K + 1), P m * inner m := by
    apply Finset.sum_le_sum
    intro m hm'
    have hmle : m ≤ K := by
      have := Finset.mem_range.mp hm'
      omega
    exact hproduct m hmle
  have hfactor :
      Texp * Real.exp K0 *
          (∑ m ∈ Finset.range (K + 1),
            a0 ^ m / (Nat.factorial m : ℝ) *
              Real.exp (b * (m : ℝ) + c * (m : ℝ) ^ 2)) =
        ∑ m ∈ Finset.range (K + 1),
          (a0 ^ m / (Nat.factorial m : ℝ)) *
            (Texp * Real.exp (K0 + b * (m : ℝ) +
              c * (m : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm'
    calc
      Texp * Real.exp K0 *
          (a0 ^ m / (Nat.factorial m : ℝ) *
            Real.exp (b * (m : ℝ) + c * (m : ℝ) ^ 2)) =
          (a0 ^ m / (Nat.factorial m : ℝ)) *
            (Texp * (Real.exp K0 *
              Real.exp (b * (m : ℝ) + c * (m : ℝ) ^ 2))) := by ring
      _ = (a0 ^ m / (Nat.factorial m : ℝ)) *
            (Texp * Real.exp (K0 + b * (m : ℝ) +
              c * (m : ℝ) ^ 2)) := by
        rw [← Real.exp_add]
        congr 2
        ring_nf
  calc
    Real.exp target ≤
        Texp * Real.exp K0 *
          Real.exp (-c * a0 ^ 2 + q - 2 * (eta + tau)) := by
      simpa [q] using htotal
    _ ≤ Texp * Real.exp K0 *
        (∑ m ∈ Finset.range (K + 1),
          a0 ^ m / (Nat.factorial m : ℝ) *
            Real.exp (b * (m : ℝ) + c * (m : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hseries hfactor_nonneg
    _ = _ := hfactor
    _ ≤ _ := hsum

/-- The error budget of the lower Eq. (5) fold: the outer coefficient, the `B` term, the loop and
the prefix-square corrections together are `O(d² / n)`, with explicit constants. -/
lemma mckayWormald_lower_outer_correction_budget
    (N D R : ℝ)
    (hN : 0 < N) (hD4 : 4 ≤ D)
    (hprefix : ((D - 1) ^ 2 / 4) * R ≤ D ^ 2 / N) :
    -(10000000000000000 : ℝ) * (D ^ 2 / N) ≤
      -2 * (D ^ 2 / N) +
        (-(200000000000000 : ℝ)) * (D ^ 2 / (N * D * (D - 1))) *
            ((D - 1) ^ 2 / 4) +
        ((-(200000000000000 : ℝ) / (N * D * (D - 1))) / 2) *
            ((D - 1) ^ 2 / 4) +
        ((-(200000000000000 : ℝ) / (N * D * (D - 1))) / 2) *
            (((D - 1) ^ 2 / 4) ^ 2) -
        2 * R * ((D - 1) ^ 2 / 4) +
        2 * (-(2304 : ℝ) / (N * D)) * ((D - 1) / 2) *
            ((D - 1) ^ 2 / 4) +
        2 * (-4 * (8 * ((D ^ 2 + 3 * D) / (N * D)) + 48 / N)) *
            ((D - 1) / 2) +
        2 * (-192 / N) * (((D - 1) / 2) ^ 2 + (D - 1) / 2) := by
  let x : ℝ := D ^ 2 / N
  let a0 : ℝ := (D - 1) ^ 2 / 4
  let aLoop : ℝ := (D - 1) / 2
  let Ac : ℝ := -(200000000000000 : ℝ) *
    (D ^ 2 / (N * D * (D - 1)))
  let Bc : ℝ := -(200000000000000 : ℝ) /
    (N * D * (D - 1))
  let b1 : ℝ := -(2304 : ℝ) / (N * D)
  let b0 : ℝ := -4 * (8 * ((D ^ 2 + 3 * D) / (N * D)) + 48 / N)
  let cLoop : ℝ := -192 / N
  change -(10000000000000000 : ℝ) * x ≤
    -2 * x + Ac * a0 + (Bc / 2) * a0 + (Bc / 2) * a0 ^ 2 -
      2 * R * a0 + 2 * b1 * aLoop * a0 + 2 * b0 * aLoop +
      2 * cLoop * (aLoop ^ 2 + aLoop)
  have hDpos : 0 < D := by linarith only [hD4]
  have hDm1 : 0 < D - 1 := by linarith only [hD4]
  have hNDpos : 0 < N * D := mul_pos hN hDpos
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hprefix' : a0 * R ≤ x := by
    dsimp [a0, x]
    exact hprefix
  have hDprod_frac : D * (D - 1) / N ≤ x := by
    have hprod : D * (D - 1) ≤ D ^ 2 := by
      nlinarith only [hD4]
    dsimp [x]
    exact div_le_div_of_nonneg_right hprod hN.le
  have hInv_x : 1 / N ≤ x := by
    have hD_one : (1 : ℝ) ≤ D := by linarith only [hD4]
    have hDsq_ge : D ≤ D ^ 2 := by nlinarith only [hD4]
    have hnum : (1 : ℝ) ≤ D ^ 2 := hD_one.trans hDsq_ge
    dsimp [x]
    exact div_le_div_of_nonneg_right hnum hN.le
  have hAc_a0 :
      Ac * a0 = -((50000000000000 : ℝ) * (D * (D - 1) / N)) := by
    dsimp [Ac, a0]
    field_simp [ne_of_gt hN, ne_of_gt hDpos, ne_of_gt hDm1]; ring
  have hAc_a0_lower : -(1000000000000000 : ℝ) * x ≤ Ac * a0 := by
    have hmul :
        (50000000000000 : ℝ) * (D * (D - 1) / N) ≤
          (50000000000000 : ℝ) * x :=
      mul_le_mul_of_nonneg_left hDprod_frac
        (by norm_num : (0 : ℝ) ≤ 50000000000000)
    have hneg :
        -((50000000000000 : ℝ) * x) ≤
          -((50000000000000 : ℝ) * (D * (D - 1) / N)) := neg_le_neg hmul
    calc
      -(1000000000000000 : ℝ) * x ≤ -((50000000000000 : ℝ) * x) := by
        nlinarith only [hx]
      _ ≤ -((50000000000000 : ℝ) * (D * (D - 1) / N)) := hneg
      _ = Ac * a0 := hAc_a0.symm
  have hBc_a0_half :
      (Bc / 2) * a0 =
        -((25000000000000 : ℝ) * ((D - 1) / (N * D))) := by
    dsimp [Bc, a0]
    field_simp [ne_of_gt hN, ne_of_gt hDpos, ne_of_gt hDm1]; ring
  have hBc_frac : (D - 1) / (N * D) ≤ 1 / N := by
    have hnum : D - 1 ≤ D := by linarith only [hD4]
    calc
      (D - 1) / (N * D) ≤ D / (N * D) :=
        div_le_div_of_nonneg_right hnum hNDpos.le
      _ = 1 / N := by
        field_simp [ne_of_gt hN, ne_of_gt hDpos]
  have hBc_a0_half_lower :
      -(1000000000000000 : ℝ) * x ≤ (Bc / 2) * a0 := by
    have hmul :
        (25000000000000 : ℝ) * ((D - 1) / (N * D)) ≤
          (25000000000000 : ℝ) * (1 / N) :=
      mul_le_mul_of_nonneg_left hBc_frac
        (by norm_num : (0 : ℝ) ≤ 25000000000000)
    have hneg :
        -((25000000000000 : ℝ) * (1 / N)) ≤
          -((25000000000000 : ℝ) * ((D - 1) / (N * D))) := neg_le_neg hmul
    have hmulx :
        (25000000000000 : ℝ) * (1 / N) ≤
          (25000000000000 : ℝ) * x :=
      mul_le_mul_of_nonneg_left hInv_x
        (by norm_num : (0 : ℝ) ≤ 25000000000000)
    have hnegx :
        -((25000000000000 : ℝ) * x) ≤
          -((25000000000000 : ℝ) * (1 / N)) := neg_le_neg hmulx
    calc
      -(1000000000000000 : ℝ) * x ≤ -((25000000000000 : ℝ) * x) := by
        nlinarith only [hx]
      _ ≤ -((25000000000000 : ℝ) * (1 / N)) := hnegx
      _ ≤ -((25000000000000 : ℝ) * ((D - 1) / (N * D))) := hneg
      _ = (Bc / 2) * a0 := hBc_a0_half.symm
  have hDm1_cube : (D - 1) ^ 3 ≤ D ^ 3 := by
    have hsq : (D - 1) ^ 2 ≤ D ^ 2 := by
      exact (sq_le_sq₀ (by linarith only [hD4]) (by positivity)).2
        (by linarith only [hD4])
    have hmul := mul_le_mul hsq (show D - 1 ≤ D by linarith only [hD4])
      (by positivity) (by positivity)
    simpa only [pow_succ] using hmul
  have hcube_frac : (D - 1) ^ 3 / (N * D) ≤ x := by
    dsimp [x]
    calc
      (D - 1) ^ 3 / (N * D) ≤ D ^ 3 / (N * D) :=
        div_le_div_of_nonneg_right hDm1_cube hNDpos.le
      _ = D ^ 2 / N := by
        field_simp [ne_of_gt hN, ne_of_gt hDpos]
  have hBc_a0sq :
      (Bc / 2) * a0 ^ 2 =
        -((6250000000000 : ℝ) * ((D - 1) ^ 3 / (N * D))) := by
    dsimp [Bc, a0]
    field_simp [ne_of_gt hN, ne_of_gt hDpos, ne_of_gt hDm1]; ring
  have hBc_a0sq_lower :
      -(1000000000000000 : ℝ) * x ≤ (Bc / 2) * a0 ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcube_frac
      (show 0 ≤ (6250000000000 : ℝ) by norm_num)
    have hneg := neg_le_neg hmul
    calc
      -(1000000000000000 : ℝ) * x ≤ -((6250000000000 : ℝ) * x) := by
        nlinarith only [hx]
      _ ≤ -((6250000000000 : ℝ) * ((D - 1) ^ 3 / (N * D))) := by
        exact hneg
      _ = (Bc / 2) * a0 ^ 2 := by rw [hBc_a0sq]
  have hB1_a0 :
      2 * b1 * aLoop * a0 =
        -((576 : ℝ) * ((D - 1) ^ 3 / (N * D))) := by
    dsimp [b1, aLoop, a0]
    field_simp [ne_of_gt hN, ne_of_gt hDpos, ne_of_gt hDm1]; ring
  have hB1_a0_lower :
      -(1000000000000000 : ℝ) * x ≤ 2 * b1 * aLoop * a0 := by
    have hmul := mul_le_mul_of_nonneg_left hcube_frac
      (show 0 ≤ (576 : ℝ) by norm_num)
    have hneg := neg_le_neg hmul
    calc
      -(1000000000000000 : ℝ) * x ≤ -((576 : ℝ) * x) := by
        nlinarith only [hx]
      _ ≤ -((576 : ℝ) * ((D - 1) ^ 3 / (N * D))) := by
        exact hneg
      _ = 2 * b1 * aLoop * a0 := by rw [hB1_a0]
  have hb0_aLoop :
      2 * b0 * aLoop =
        -(32 : ℝ) * (((D ^ 2 + 3 * D) * (D - 1)) / (N * D)) -
          192 * ((D - 1) / N) := by
    dsimp [b0, aLoop]
    field_simp [ne_of_gt hN, ne_of_gt hDpos]; ring
  have hb0_frac1 :
      ((D ^ 2 + 3 * D) * (D - 1)) / (N * D) ≤ 2 * x := by
    have hnum : D ^ 2 + 3 * D ≤ 2 * D ^ 2 := by
      nlinarith only [hD4]
    have hprod : (D ^ 2 + 3 * D) * (D - 1) ≤ 2 * D ^ 3 := by
      have hprod' : (D ^ 2 + 3 * D) * (D - 1) ≤
          (2 * D ^ 2) * D :=
        mul_le_mul hnum (show D - 1 ≤ D by linarith only [hD4])
          (by positivity) (by positivity)
      calc
        (D ^ 2 + 3 * D) * (D - 1) ≤ (2 * D ^ 2) * D := hprod'
        _ = 2 * D ^ 3 := by ring
    dsimp [x]
    calc
      ((D ^ 2 + 3 * D) * (D - 1)) / (N * D) ≤
          (2 * D ^ 3) / (N * D) :=
        div_le_div_of_nonneg_right hprod hNDpos.le
      _ = 2 * (D ^ 2 / N) := by
        field_simp [ne_of_gt hN, ne_of_gt hDpos]
  have hb0_frac2 : (D - 1) / N ≤ x := by
    have hnum : D - 1 ≤ D ^ 2 := by nlinarith only [hD4]
    dsimp [x]
    exact div_le_div_of_nonneg_right hnum hN.le
  have hb0_term1 :
      -((64 : ℝ) * x) ≤
        -(32 * (((D ^ 2 + 3 * D) * (D - 1)) / (N * D))) := by
    have hmul := mul_le_mul_of_nonneg_left hb0_frac1
      (show 0 ≤ (32 : ℝ) by norm_num)
    have hneg := neg_le_neg hmul
    calc
      -((64 : ℝ) * x) = -(32 * (2 * x)) := by ring
      _ ≤ -(32 * (((D ^ 2 + 3 * D) * (D - 1)) / (N * D))) := by
        exact hneg
  have hb0_term2 :
      -((192 : ℝ) * x) ≤ -(192 * ((D - 1) / N)) := by
    have hmul := mul_le_mul_of_nonneg_left hb0_frac2
      (show 0 ≤ (192 : ℝ) by norm_num)
    have hneg := neg_le_neg hmul
    exact hneg
  have hb0_aLoop_lower :
      -(1000000000000000 : ℝ) * x ≤ 2 * b0 * aLoop := by
    calc
      -(1000000000000000 : ℝ) * x ≤ -(64 : ℝ) * x - 192 * x := by
        nlinarith only [hx]
      _ ≤ -32 * (((D ^ 2 + 3 * D) * (D - 1)) / (N * D)) -
          192 * ((D - 1) / N) := by
        have hsum := add_le_add hb0_term1 hb0_term2
        linarith only [hsum]
      _ = 2 * b0 * aLoop := by rw [hb0_aLoop]
  have hcLoop_aLoop :
      2 * cLoop * (aLoop ^ 2 + aLoop) =
        -((96 / N) * (D ^ 2 - 1)) := by
    dsimp [cLoop, aLoop]
    field_simp [ne_of_gt hN]; ring
  have hcLoop_frac : (D ^ 2 - 1) / N ≤ x := by
    have hnum : D ^ 2 - 1 ≤ D ^ 2 := by nlinarith
    dsimp [x]
    exact div_le_div_of_nonneg_right hnum hN.le
  have hcLoop_lower :
      -(1000000000000000 : ℝ) * x ≤
        2 * cLoop * (aLoop ^ 2 + aLoop) := by
    have hmul := mul_le_mul_of_nonneg_left hcLoop_frac
      (show 0 ≤ (96 : ℝ) by norm_num)
    have hneg := neg_le_neg hmul
    calc
      -(1000000000000000 : ℝ) * x ≤ -((96 : ℝ) * x) := by
        nlinarith only [hx]
      _ ≤ -((96 : ℝ) * ((D ^ 2 - 1) / N)) := by
        exact hneg
      _ = 2 * cLoop * (aLoop ^ 2 + aLoop) := by
        rw [hcLoop_aLoop]
        field_simp [ne_of_gt hN]
  have hRa0_lower :
      -(1000000000000000 : ℝ) * x ≤ -2 * R * a0 := by
    have hmul := mul_le_mul_of_nonneg_left hprefix'
      (show 0 ≤ (2 : ℝ) by norm_num)
    have hneg := neg_le_neg hmul
    calc
      -(1000000000000000 : ℝ) * x ≤ -(2 * x) := by
        nlinarith only [hx]
      _ ≤ -(2 * (a0 * R)) := by exact hneg
      _ = -2 * R * a0 := by ring
  linarith only [hx, hAc_a0_lower, hBc_a0_half_lower, hBc_a0sq_lower,
    hRa0_lower, hB1_a0_lower, hb0_aLoop_lower, hcLoop_lower]

set_option maxHeartbeats 2400000 in
/-- The lower half of McKay–Wormald Eq. (5): for `4 ≤ d(n) = o(√n)` with `n d` even, there is
`C ≥ 0` such that the lower envelope `mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope`
for the cutoff rectangle is eventually at least `exp (-E - C d² / n)`, where `E` is the regular
moment exponent. -/
theorem mckayWormaldSelectors_eventually_lowerPaperScaleOuterEnvelope_paper_bound
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ hL : mckayWormaldN1 n (d n) <
            Fintype.card (Fin n × Fin (d n)) + 1,
        ∃ hD : mckayWormaldN2 n (d n) <
            Fintype.card (Fin n × Fin n) + 1,
        ∃ hT : mckayWormaldN3 n (d n) <
            Fintype.card (Fin n × Fin n) + 1,
          Real.exp (-mckayWormaldRegularMomentExponent n (d n) -
              C * ((d n : ℝ) ^ 2 / (n : ℝ))) ≤
            mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope hL hD hT := by
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  have hcarrier := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hfull := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hwindow := mckayWormaldSelectors_eventually_paperScale_error_window d hd hdegree
  have hprefix_square :=
    mckayWormaldSelectors_eventually_paperScale_prefix_square_weight_bound d hd hdegree
  have hloop_tail :=
    mckayWormaldSelectors_eventually_loop_factorial_tail_le_degree_square_scale d hd hN
  have htriple_tail :=
    mckayWormaldSelectors_eventually_triple_factorial_tail_le_degree_square_scale d hd hN
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible d hd hN hdegree
  have hdegree_n := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hdegree_sq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall_degree : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) / (n : ℝ) ≤ 1 / (10 ^ 20 : ℝ) :=
    ((tendsto_order.1 hdegree_n).2 _ (by norm_num)).mono fun n hn => hn.le
  have hsmall_sq : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (10 ^ 40 : ℝ) :=
    ((tendsto_order.1 hdegree_sq).2 _ (by norm_num)).mono fun n hn => hn.le
  have hsmall_inv : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ))⁻¹ ≤ 1 / (10 ^ 30 : ℝ) :=
    ((tendsto_order.1 hinv).2 _ (by norm_num)).mono fun n hn => hn.le
  refine ⟨10 ^ 40, by norm_num, ?_⟩
  filter_upwards [hquad, hcarrier, hfull, hwindow, hprefix_square, hloop_tail,
    htriple_tail, hadm, hsmall_degree, hsmall_sq, hsmall_inv, hd,
    hN, eventually_gt_atTop (0 : ℕ)] with
    n hquad hcarrier hfull hwindow hprefix_square hloop_tail htriple_tail hadm
      hsmall_degree hsmall_sq hsmall_inv hdn hpar hn
  rcases hadm with ⟨hL, hD, hT, hconditions, hC⟩
  refine ⟨hL, hD, hT, ?_⟩
  let N : ℝ := (n : ℝ)
  let Dd : ℝ := (d n : ℝ)
  let K : ℕ := mckayWormaldN2 n (d n)
  let x : ℝ := Dd ^ 2 / N
  let a0 : ℝ := (Dd - 1) ^ 2 / 4
  have hx_eq : x = Dd ^ 2 / N := by rfl
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hNone : (1 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ n by omega)
  have hD4 : 4 ≤ Dd := by
    dsimp [Dd]
    exact_mod_cast hdn
  have hDpos : 0 < Dd := by linarith
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have ha0 : 0 < a0 := by
    dsimp [a0]
    have : (1 : ℝ) < Dd := by linarith
    positivity
  have ha0_one : 1 ≤ a0 := by
    dsimp [a0]
    nlinarith [hD4]
  have hxsmall : x ≤ 1 / (10 ^ 40 : ℝ) := by
    simpa [x, N, Dd] using hsmall_sq
  have hxhalf : x ≤ 1 / 2 := by
    exact hxsmall.trans (by norm_num)
  have hdegree_small : Dd / N ≤ 1 / (10 ^ 20 : ℝ) := by
    simpa [N, Dd] using hsmall_degree
  have hinv_small : N⁻¹ ≤ 1 / (10 ^ 30 : ℝ) := by
    simpa [N] using hsmall_inv
  have hKpos : 0 < K := by
    dsimp [K, mckayWormaldN2]
    have hd1 : 0 < d n - 1 := by omega
    have hterm : 0 < 2 * (d n - 1) ^ 2 := by
      exact Nat.mul_pos (by norm_num) (pow_pos hd1 2)
    exact lt_of_lt_of_le hterm (Nat.le_max_right _ _)
  have hKle : K ≤ mckayWormaldN2 n (d n) := by rfl
  have hKplus : (K + 1 : ℕ) = mckayWormaldN2 n (d n) + 1 := by rfl
  have hinner_small : ∀ delta ≤ K,
      x + 4 * (8 * (Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
          (N * Dd) + 48 / N) * ((Dd - 1) / 2) +
        (192 / N) * (((Dd - 1) / 2) ^ 2 + (Dd - 1) / 2) ≤ 1 / 2 := by
    intro delta hdelta
    have hdeltaD : (delta : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdelta
    have hfullR : 10240 * ((K : ℝ) + Dd + 2) ≤ N := by
      have h := hfull
      dsimp [K, N, Dd]
      exact_mod_cast h
    have hKN : 0 ≤ (K : ℝ) := by positivity
    have hD1 : 0 ≤ Dd - 1 := by linarith
    have hDhalf : (Dd - 1) / 2 ≤ Dd / 2 := by linarith
    have hterm : Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ) ≤
        Dd ^ 2 + 3 * Dd + 72 * (K : ℝ) := by nlinarith
    have hfrac :
        (Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) / (N * Dd) *
            ((Dd - 1) / 2) ≤
          (Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) / (2 * N) := by
      have hnum : 0 ≤ Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ) := by positivity
      have hden : 0 < N * Dd := by positivity
      have hstep := div_le_div_of_nonneg_right hterm hden.le
      have hstep' := mul_le_mul_of_nonneg_right hstep
        (show 0 ≤ (Dd - 1) / 2 by linarith)
      have hstep'' := mul_le_mul_of_nonneg_left hDhalf
        (show 0 ≤ (Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) / (N * Dd) by positivity)
      calc
        (Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) / (N * Dd) *
              ((Dd - 1) / 2) ≤
            (Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) / (N * Dd) * ((Dd - 1) / 2) := hstep'
        _ ≤ (Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) / (N * Dd) * (Dd / 2) := hstep''
        _ = (Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) / (2 * N) := by
          field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
    have hDoverN : Dd / N ≤ 1 / 10240 := by
      apply (div_le_iff₀ hNpos).2
      nlinarith [hfullR]
    have hKoverN : (K : ℝ) / N ≤ 1 / 10240 := by
      apply (div_le_iff₀ hNpos).2
      nlinarith [hfullR]
    have hmain :
          x + 32 * ((Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
          (N * Dd)) * ((Dd - 1) / 2) +
          192 * ((Dd - 1) / 2) ^ 2 / N +
          384 * ((Dd - 1) / 2) / N ≤ 1 / 2 := by
      have hbound := hfrac
      have hDsq : Dd ^ 2 / N ≤ 1 / 1024 := by
        apply (div_le_iff₀ hNpos).2
        have hquadR : 1024 * Dd ^ 2 ≤ N := by
          dsimp [N, Dd]
          exact hquad
        nlinarith
      have hDterm : Dd / N ≤ 1 / 10240 := hDoverN
      have hKterm : (K : ℝ) / N ≤ 1 / 10240 := hKoverN
      have hfrac' :
          32 * ((Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
            (N * Dd)) * ((Dd - 1) / 2) ≤
            16 * (Dd ^ 2 / N + 3 * (Dd / N) + 72 * ((K : ℝ) / N)) := by
        calc
          32 * ((Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
              (N * Dd)) * ((Dd - 1) / 2) ≤
              32 * ((Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) /
                (2 * N)) := by
            calc
              32 * ((Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
                  (N * Dd)) * ((Dd - 1) / 2) =
                  32 * (((Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
                    (N * Dd)) * ((Dd - 1) / 2)) := by ring
              _ ≤ 32 * ((Dd ^ 2 + 3 * Dd + 72 * (K : ℝ)) /
                  (2 * N)) :=
                mul_le_mul_of_nonneg_left hbound (by norm_num)
          _ = 16 * (Dd ^ 2 / N + 3 * (Dd / N) + 72 * ((K : ℝ) / N)) := by
            field_simp [ne_of_gt hNpos]
            ring
      have hsqpoly : (Dd - 1) ^ 2 ≤ Dd ^ 2 := by
        nlinarith [hD4]
      have hsqbound : ((Dd - 1) / 2) ^ 2 / N ≤
          (Dd ^ 2 / N) / 4 := by
        calc
          ((Dd - 1) / 2) ^ 2 / N = (Dd - 1) ^ 2 / (4 * N) := by
            field_simp [ne_of_gt hNpos]
            ring
          _ ≤ Dd ^ 2 / (4 * N) := by
            exact div_le_div_of_nonneg_right hsqpoly (by positivity)
          _ = (Dd ^ 2 / N) / 4 := by
            field_simp [ne_of_gt hNpos]
      have hlinear : ((Dd - 1) / 2) / N ≤
          (Dd / N) / 2 := by
        calc
          ((Dd - 1) / 2) / N = (Dd - 1) / (2 * N) := by
            field_simp [ne_of_gt hNpos]
          _ ≤ Dd / (2 * N) := by
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (Dd / N) / 2 := by
            field_simp [ne_of_gt hNpos]
      have hsqmul : 192 * ((Dd - 1) / 2) ^ 2 / N ≤
          192 * (Dd ^ 2 / N) / 4 := by
        have h := mul_le_mul_of_nonneg_left hsqbound
          (show 0 ≤ (192 : ℝ) by norm_num)
        calc
          192 * ((Dd - 1) / 2) ^ 2 / N =
              192 * (((Dd - 1) / 2) ^ 2 / N) := by ring
          _ ≤ 192 * ((Dd ^ 2 / N) / 4) := h
          _ = 192 * (Dd ^ 2 / N) / 4 := by ring
      have hlinearmul : 384 * ((Dd - 1) / 2) / N ≤
          384 * (Dd / N) / 2 := by
        have h := mul_le_mul_of_nonneg_left hlinear
          (show 0 ≤ (384 : ℝ) by norm_num)
        calc
          384 * ((Dd - 1) / 2) / N =
              384 * (((Dd - 1) / 2) / N) := by ring
          _ ≤ 384 * ((Dd / N) / 2) := h
          _ = 384 * (Dd / N) / 2 := by ring
      calc
        x + 32 * ((Dd ^ 2 + 3 * Dd + 72 * (delta : ℝ)) /
            (N * Dd)) * ((Dd - 1) / 2) +
            192 * ((Dd - 1) / 2) ^ 2 / N +
            384 * ((Dd - 1) / 2) / N ≤
            x + 16 * (Dd ^ 2 / N + 3 * (Dd / N) + 72 * ((K : ℝ) / N)) +
              192 * (Dd ^ 2 / N) / 4 + 384 * (Dd / N) / 2 := by
          linarith [hfrac', hsqmul, hlinearmul]
        _ ≤ 1 / 2 := by
          nlinarith [hxsmall, hDsq, hDterm, hKterm]
    convert hmain using 1
    field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
    ring
  have hLlower : 4 * (d n - 1) ≤ mckayWormaldN1 n (d n) := by
    dsimp [mckayWormaldN1]
    exact Nat.le_max_right _ _
  have hLlowerR : 4 * (Dd - 1) ≤
      (mckayWormaldN1 n (d n) : ℝ) := by
    have h := (show ((4 * (d n - 1) : ℕ) : ℝ) ≤
        (mckayWormaldN1 n (d n) : ℝ) by exact_mod_cast hLlower)
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h
    norm_num [Dd] at h ⊢
    exact h
  have hloop_scale :
      ((Dd - 1) / 2) /
          ((mckayWormaldN1 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (show (0 : ℝ) <
      ((mckayWormaldN1 n (d n) + 2 : ℕ) : ℝ) by positivity)).2
    norm_num [Nat.cast_add]
    nlinarith [hLlowerR]
  have hfullR : 10240 * ((K : ℝ) + Dd + 2) ≤ N := by
    have h := hfull
    dsimp [K, N, Dd]
    exact_mod_cast h
  have hquadR : 1024 * Dd ^ 2 ≤ N := by
    simpa [N, Dd] using hquad
  let cOuter : ℝ := -200000000000000
  let u : ℕ → ℝ := fun j =>
    mckayWormaldRegularLemma44RelativeCorrection n (d n) (j + 1) +
      cOuter * (((d n : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))
  let A : ℝ :=
    (((d n : ℝ) ^ 2 - 4 * (d n : ℝ) + 2) /
      ((n : ℝ) * (d n : ℝ))) +
      cOuter * ((d n : ℝ) ^ 2 /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)))
  let B : ℝ :=
    8 / ((n : ℝ) * (d n : ℝ)) -
        16 * ((d n : ℝ) - 2) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) +
      cOuter / ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))
  let rho : ℝ := (1000000000000000 : ℝ) *
    (Dd / N + ((K + 1 : ℕ) : ℝ) / (N * Dd))
  let R : ℝ := rho ^ 2
  have hprefix_square0 : (1000000000000000 : ℝ) ^ 2 * a0 *
      (Dd / N + ((K + 1 : ℕ) : ℝ) / (N * Dd)) ^ 2 ≤ x := by
    simpa [a0, x, N, Dd, K] using hprefix_square
  have hprefix_square' : a0 * R ≤ x := by
    calc
      a0 * R = (1000000000000000 : ℝ) ^ 2 * a0 *
          (Dd / N + ((K + 1 : ℕ) : ℝ) / (N * Dd)) ^ 2 := by
        dsimp [R, rho]
        ring
      _ ≤ x := hprefix_square0
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hR : R ≤ x := by
    have hmul : R ≤ a0 * R := by
      calc
        R = 1 * R := by ring
        _ ≤ a0 * R := mul_le_mul_of_nonneg_right ha0_one hRnonneg
    exact hmul.trans hprefix_square'
  have hu_sq : ∀ m ≤ K, ∀ j < m, (u j) ^ 2 ≤ R := by
    intro m hm j hj
    have hcorr :=
      mckayWormaldRegularPaperScale_correction_abs_le_degree_cutoff_scale
        (n := n) (d := d n) (j := j) (gamma := cOuter)
        (by exact_mod_cast hn) hdn (by
          dsimp [cOuter]
          norm_num)
    have hcorr' : |u j| ≤
        (1000000000000000 : ℝ) *
          (Dd / N + ((j + 1 : ℕ) : ℝ) / (N * Dd)) := by
      simpa [u, N, Dd] using hcorr
    have hjK : ((j + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show j + 1 ≤ K + 1 by omega)
    have hbase : Dd / N + ((j + 1 : ℕ) : ℝ) / (N * Dd) ≤
        Dd / N + ((K + 1 : ℕ) : ℝ) / (N * Dd) := by
      have hden : 0 ≤ N * Dd := (mul_nonneg hNpos.le hDpos.le)
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_right hjK hden)
    have hρ : |u j| ≤ rho := by
      dsimp [rho]
      exact hcorr'.trans (mul_le_mul_of_nonneg_left hbase (by norm_num))
    have hsquare : |u j| ^ 2 ≤ rho ^ 2 := by
      nlinarith [abs_nonneg (u j), sq_nonneg (rho - |u j|)]
    calc
      (u j) ^ 2 = |u j| ^ 2 := by rw [sq_abs]
      _ ≤ rho ^ 2 := hsquare
      _ = R := by rfl
  have hsum_sq : ∀ m ≤ K,
      (∑ j ∈ Finset.range m, (u j) ^ 2) ≤ (m : ℝ) * R := by
    intro m hm
    calc
      (∑ j ∈ Finset.range m, (u j) ^ 2) ≤
          ∑ j ∈ Finset.range m, R := by
        apply Finset.sum_le_sum
        intro j hj
        exact hu_sq m hm j (Finset.mem_range.mp hj)
      _ = (m : ℝ) * R := by simp
  have hprefix : ∀ m ≤ K,
      Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 -
          2 * ∑ j ∈ Finset.range m, (u j) ^ 2) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n (d n) j cOuter) /
          (a0 ^ m / (Nat.factorial m : ℝ)) := by
    intro m hm
    have hKN : ∀ j < m, 10240 * ((j + 1 : ℕ) : ℝ) ≤ N := by
      intro j hj
      have hjK : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show j + 1 ≤ K by omega)
      nlinarith [hfullR]
    have hwindow_m : ∀ j < m,
        200000000000000 *
            (((d n : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) ≤ 1 / 4 := by
      intro j hj
      have hjK : ((j + 1 : ℕ) : ℝ) ≤
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j + 1 ≤ mckayWormaldN2 n (d n) + 1 by
          omega)
      have hw := hwindow ((j + 1 : ℕ) : ℝ) (by positivity) hjK
      simpa using hw
    have hcOuter : |cOuter| ≤ 200000000000000 := by
      dsimp [cOuter]
      norm_num
    have hp :=
      mckayWormaldRegularPaperScale_prefix_product_ge_exp_signed_correction
        (n := n) (d := d n) (m := m) (c := cOuter)
        (by exact_mod_cast hn) hdn hquadR hKN hwindow_m hcOuter
    simpa [u, A, B, cOuter, a0, N, Dd] using hp
  let Q : ℝ := mckayWormaldTripleMainScale n (d n)
  let kappa : ℝ := mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
      (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
      (mckayWormaldN3 n (d n))
  let Qcorr : ℝ := Q * (1 - kappa)
  have htriple_scale : Q /
      ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    simpa [Q] using
      (mckayWormaldSelectors_triple_main_scale_div_N3_add_two_le_half
        (n := n) (d := d n) hn hdn hpar)
  have hkappa : 0 ≤ kappa := by
    have hfloor : 0 < mckayWormaldFixedRectangleResidualFloor n (d n)
        (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
        (mckayWormaldN3 n (d n)) := by
      exact lt_of_le_of_lt (Nat.zero_le _) hC
    have hfloor_real : (0 : ℝ) <
        (mckayWormaldFixedRectangleResidualFloor n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) : ℝ) := by
      exact_mod_cast hfloor
    have hd1 : (0 : ℝ) < (d n : ℝ) - 1 := by
      have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    have hd2 : (0 : ℝ) < (d n : ℝ) - 2 := by
      have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    dsimp [kappa, mckayWormaldFixedRectangleTripleLowerCorrection]
    positivity
  have hfactor_le : 1 - kappa ≤ 1 := by linarith
  have hfactor_nonneg : 0 ≤ 1 - kappa := by
    have h := mckayWormald_fixedRectangle_triple_lower_correction_nonneg_of_scale
      (n := n) (d := d n) (L := mckayWormaldN1 n (d n))
      (D := mckayWormaldN2 n (d n)) (T := mckayWormaldN3 n (d n)) hdn hcarrier
    simpa [kappa] using h
  have hQnonneg : 0 ≤ Q := by
    dsimp [Q, mckayWormaldTripleMainScale]
    positivity
  have hQcorr_nonneg : 0 ≤ Qcorr := by
    dsimp [Qcorr]
    exact mul_nonneg hQnonneg hfactor_nonneg
  have hQcorr_le_Q : Qcorr ≤ Q := by
    dsimp [Qcorr]
    exact (mul_le_mul_of_nonneg_left hfactor_le hQnonneg).trans_eq (by ring)
  have hcorrected_scale : Qcorr /
      ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    exact (div_le_div_of_nonneg_right hQcorr_le_Q (by positivity)).trans
      htriple_scale
  have hrect : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldLSwitchingCollisionCoefficient (d n) <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a ha b hb c hc
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  let aLoop : ℝ := (Dd - 1) / 2
  let b0 : ℝ := -4 * (8 * ((Dd ^ 2 + 3 * Dd) / (N * Dd)) + 48 / N)
  let b1 : ℝ := -2304 / (N * Dd)
  let cLoop : ℝ := -192 / N
  let K0 : ℝ := aLoop - 2 * x + 2 * b0 * aLoop +
    2 * cLoop * (aLoop ^ 2 + aLoop)
  have haLoop : 0 ≤ aLoop := by
    dsimp [aLoop]
    linarith
  have hb0 : b0 ≤ 0 := by
    dsimp [b0]
    have : 0 ≤ 4 * (8 * ((Dd ^ 2 + 3 * Dd) / (N * Dd)) + 48 / N) := by
      positivity
    linarith
  have hcLoop : cLoop ≤ 0 := by
    dsimp [cLoop]
    have : 0 ≤ 192 / N := by positivity
    rw [show -192 / N = -(192 / N) by ring]
    exact neg_nonpos.mpr this
  have hB : B ≤ 0 := by
    have hbase : 8 / ((n : ℝ) * (d n : ℝ)) -
        16 * ((d n : ℝ) - 2) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤ 0 := by
      have hD4' : (4 : ℝ) ≤ (d n : ℝ) := by simpa [Dd] using hD4
      have hnum : 8 * ((d n : ℝ) - 1) -
          16 * ((d n : ℝ) - 2) ≤ 0 := by
        nlinarith [hD4']
      have hDm1 : (0 : ℝ) < (d n : ℝ) - 1 := by linarith
      have hden : 0 < (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
        exact mul_pos (mul_pos hNpos hDpos) hDm1
      calc
        8 / ((n : ℝ) * (d n : ℝ)) -
              16 * ((d n : ℝ) - 2) /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) =
            (8 * ((d n : ℝ) - 1) - 16 * ((d n : ℝ) - 2)) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) := by
          field_simp [ne_of_gt hNpos, ne_of_gt hDpos,
            ne_of_gt hDm1]
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hden.le
    have hco : cOuter /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · dsimp [cOuter]
        norm_num
      · have hd1 : 0 ≤ (d n : ℝ) - 1 := by
          have := hD4
          dsimp [Dd] at this
          linarith
        exact mul_nonneg (mul_nonneg hNpos.le hDpos.le) hd1
    dsimp [B]
    exact add_nonpos hbase hco
  let Texp : ℝ := Real.exp Qcorr -
    2 * Qcorr ^ (mckayWormaldN3 n (d n) + 1) /
      (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ)
  have hTexp_nonneg : 0 ≤ Texp := by
    dsimp [Texp, Qcorr, Q, kappa]
    exact mckayWormald_factorial_exp_tail_nonneg _ _ hQcorr_nonneg
      (by simpa [Q, Qcorr, kappa] using hcorrected_scale)
  have hinner_lower : ∀ m ≤ K,
      Texp * Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ)) ≤
        mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m := by
    intro m hm
    have hscale' :
        (mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)))) /
          ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
      simpa [Q, Qcorr, kappa] using hcorrected_scale
    have hloop_scale' :
        (((d n : ℝ) - 1) / 2) /
          ((mckayWormaldN1 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
      simpa [aLoop, Dd] using hloop_scale
    have htail' :
        2 * (((d n : ℝ) - 1) / 2) ^ (mckayWormaldN1 n (d n) + 1) /
            (Nat.factorial (mckayWormaldN1 n (d n) + 1) : ℝ) ≤ x := by
      simpa [x, N, Dd] using hloop_tail
    have hsmall' : x +
        4 * (8 * (((d n : ℝ) ^ 2 + 3 * (d n : ℝ) +
          72 * (m : ℝ)) / ((n : ℝ) * (d n : ℝ))) + 48 / (n : ℝ)) *
            (((d n : ℝ) - 1) / 2) +
          (192 / (n : ℝ)) * ((((d n : ℝ) - 1) / 2) ^ 2 +
            (((d n : ℝ) - 1) / 2)) ≤ 1 / 2 := by
      convert hinner_small m hm using 1
      field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
      ring
    have hi := mckayWormald_fixedRectangle_lowerInnerEnvelope_ge_loop_exponential
      (n := n) (d := d n) (L := mckayWormaldN1 n (d n))
      (D := mckayWormaldN2 n (d n)) (T := mckayWormaldN3 n (d n))
      (delta := m) hdn hL hD hT hm hcarrier hscale' hrect hloop_scale'
      x hx htail' hsmall'
    have hi' : Texp * Real.exp
        (aLoop - 2 * (x + (-(b0 + b1 * (m : ℝ))) * aLoop +
          (-cLoop) * (aLoop ^ 2 + aLoop))) ≤
        mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m := by
      convert hi using 1
      dsimp [Texp, Qcorr, Q, kappa, aLoop, b0, b1, cLoop, N, Dd]
      ring_nf
    calc
      Texp * Real.exp (K0 + 2 * b1 * aLoop * (m : ℝ)) =
          Texp * Real.exp
            (aLoop - 2 * (x + (-(b0 + b1 * (m : ℝ))) * aLoop +
              (-cLoop) * (aLoop ^ 2 + aLoop))) := by
        congr 1
        dsimp [K0]
        ring_nf
      _ ≤ _ := hi'
  let bTotal : ℝ := A + B / 2 - 2 * R + 2 * b1 * aLoop
  let cTotal : ℝ := B / 2
  have hcTotal : cTotal ≤ 0 := by
    dsimp [cTotal]
    linarith
  have hproduct_inner : ∀ m ≤ K,
      (a0 ^ m / (Nat.factorial m : ℝ)) *
          (Texp * Real.exp (K0 + bTotal * (m : ℝ) +
            cTotal * (m : ℝ) ^ 2)) ≤
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n (d n) j cOuter) *
          mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m := by
    exact mckayWormald_lower_outer_product_term
      (n := n) (d := d n) (L := mckayWormaldN1 n (d n))
      (D := mckayWormaldN2 n (d n)) (T := mckayWormaldN3 n (d n)) (K := K)
      hL hD hT a0 Texp K0 bTotal cTotal A B R b1 aLoop cOuter u ha0
      (by rfl) (by rfl) hprefix hsum_sq hTexp_nonneg hinner_lower
  let A0 : ℝ := (Dd ^ 2 - 4 * Dd + 2) / (N * Dd)
  let Ac : ℝ := cOuter * (Dd ^ 2 / (N * Dd * (Dd - 1)))
  let B0 : ℝ := 8 / (N * Dd) - 16 * (Dd - 2) /
    (N * Dd * (Dd - 1))
  let Bc : ℝ := cOuter / (N * Dd * (Dd - 1))
  have hDm1 : 0 < Dd - 1 := by linarith
  have hDm2 : 0 ≤ Dd - 2 := by linarith
  have hNDpos : 0 < N * Dd := mul_pos hNpos hDpos
  have hNDm1pos : 0 < N * Dd * (Dd - 1) := mul_pos hNDpos hDm1
  have hbaseline :
      Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 + (B0 / 2) * a0 ^ 2 =
        -mckayWormaldRegularMomentExponent n (d n) -
          ((Dd - 1) * (Dd - 3)) / (N * Dd) := by
    have hNreal : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast hn
    have hDreal : (0 : ℝ) < (d n : ℝ) := by
      simpa [Dd] using hDpos
    have hDm1real : (0 : ℝ) < (d n : ℝ) - 1 := by
      simpa [Dd] using hDm1
    dsimp [Q, a0, aLoop, A0, B0, mckayWormaldTripleMainScale,
      mckayWormaldRegularMomentExponent, N, Dd]
    push_cast
    field_simp [ne_of_gt hNreal, ne_of_gt hDreal, ne_of_gt hDm1real]; ring
  have hbase_error :
      -x ≤ -(((Dd - 1) * (Dd - 3)) / (N * Dd)) := by
    have hprod : (Dd - 1) * (Dd - 3) ≤ Dd ^ 2 := by
      have h1 : Dd - 1 ≤ Dd := by linarith only [hD4]
      have h2 : Dd - 3 ≤ Dd := by linarith only [hD4]
      have hleft : 0 ≤ Dd - 3 := by linarith only [hD4]
      have hDnonneg : 0 ≤ Dd := by positivity
      have hprod' : (Dd - 1) * (Dd - 3) ≤ Dd * Dd :=
        mul_le_mul h1 h2 hleft hDnonneg
      nlinarith only [hprod']
    have hD_one' : (1 : ℝ) ≤ Dd := by linarith only [hD4]
    have hD2_le_D3 : Dd ^ 2 ≤ Dd ^ 3 := by
      have hmul : Dd ^ 2 * 1 ≤ Dd ^ 2 * Dd :=
        mul_le_mul_of_nonneg_left hD_one' (sq_nonneg Dd)
      simpa only [mul_one, pow_succ] using hmul
    have hprod3 : (Dd - 1) * (Dd - 3) ≤ Dd ^ 3 :=
      hprod.trans hD2_le_D3
    have hfrac :
        ((Dd - 1) * (Dd - 3)) / (N * Dd) ≤ Dd ^ 2 / N := by
      calc
        ((Dd - 1) * (Dd - 3)) / (N * Dd) ≤ Dd ^ 3 / (N * Dd) :=
          div_le_div_of_nonneg_right hprod3 hNDpos.le
        _ = Dd ^ 2 / N := by
          field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
    dsimp [x]
    exact neg_le_neg hfrac
  have hbase_lower :
      -mckayWormaldRegularMomentExponent n (d n) - x ≤
        Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 + (B0 / 2) * a0 ^ 2 := by
    rw [hbaseline]
    simpa only [sub_eq_add_neg, add_comm] using
      (add_le_add_left hbase_error
        (-mckayWormaldRegularMomentExponent n (d n)))
  have hA0_nonneg : 0 ≤ A0 := by
    have hnum : 0 ≤ Dd ^ 2 - 4 * Dd + 2 := by
      nlinarith [sq_nonneg (Dd - 2), hD4]
    dsimp [A0]
    exact div_nonneg hnum hNDpos.le
  have hA0_le : A0 ≤ Dd / N := by
    have hnum : Dd ^ 2 - 4 * Dd + 2 ≤ Dd ^ 2 := by
      nlinarith [hD4]
    have hdiv := div_le_div_of_nonneg_right hnum hNDpos.le
    calc
      A0 ≤ Dd ^ 2 / (N * Dd) := by simpa [A0] using hdiv
      _ = Dd / N := by
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
  have hDfrac : Dd ^ 2 / (N * Dd * (Dd - 1)) ≤ Dd / N := by
    apply (div_le_iff₀ hNDm1pos).2
    field_simp [ne_of_gt hNpos, ne_of_gt hDpos, ne_of_gt hDm1]
    nlinarith [hD4]
  have hInvfrac : 1 / (N * Dd * (Dd - 1)) ≤ 1 / N := by
    have hDprod : 1 ≤ Dd * (Dd - 1) := by
      nlinarith [hD4]
    have hden : N ≤ N * Dd * (Dd - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hDprod hNpos.le
      nlinarith
    exact (div_le_div_iff₀ hNDm1pos hNpos).2 (by nlinarith [hden])
  have hB0_nonpos : B0 ≤ 0 := by
    have hnum : 8 * (Dd - 1) - 16 * (Dd - 2) ≤ 0 := by
      nlinarith [hD4]
    have hfrac : (8 * (Dd - 1) - 16 * (Dd - 2)) /
        (N * Dd * (Dd - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hNDm1pos.le
    calc
      B0 = (8 * (Dd - 1) - 16 * (Dd - 2)) /
          (N * Dd * (Dd - 1)) := by
        dsimp [B0]
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos, ne_of_gt hDm1]
      _ ≤ 0 := hfrac
  have hB0_lower : -(24 : ℝ) / (N * Dd) ≤ B0 := by
    have hfrac2 : (Dd - 2) / (N * Dd * (Dd - 1)) ≤
        1 / (N * Dd) := by
      calc
        (Dd - 2) / (N * Dd * (Dd - 1)) ≤
            (Dd - 1) / (N * Dd * (Dd - 1)) := by
          exact div_le_div_of_nonneg_right (by linarith) hNDm1pos.le
        _ = 1 / (N * Dd) := by
          field_simp [ne_of_gt hNDpos, ne_of_gt hDm1]
    have hmul := mul_le_mul_of_nonneg_left hfrac2
      (show 0 ≤ (16 : ℝ) by norm_num)
    have hmul' : 16 * ((Dd - 2) / (N * Dd * (Dd - 1))) ≤
        16 / (N * Dd) := by
      calc
        16 * ((Dd - 2) / (N * Dd * (Dd - 1))) =
            16 * ((Dd - 2) / (N * Dd * (Dd - 1))) := rfl
        _ ≤ 16 * (1 / (N * Dd)) := hmul
        _ = 16 / (N * Dd) := by ring
    have hneg : -(16 : ℝ) / (N * Dd) ≤
        -16 * ((Dd - 2) / (N * Dd * (Dd - 1))) := by
      have h := neg_le_neg hmul'
      simpa only [neg_div, neg_mul] using h
    have hstep : -(8 : ℝ) / (N * Dd) ≤
        8 / (N * Dd) - 16 * ((Dd - 2) / (N * Dd * (Dd - 1))) := by
      calc
        -(8 : ℝ) / (N * Dd) = 8 / (N * Dd) + (-(16 : ℝ) / (N * Dd)) := by ring
        _ ≤ 8 / (N * Dd) +
            (-16 * ((Dd - 2) / (N * Dd * (Dd - 1)))) :=
          add_le_add_right hneg _
        _ = 8 / (N * Dd) - 16 * ((Dd - 2) /
            (N * Dd * (Dd - 1))) := by ring
    have hweak : -(24 : ℝ) / (N * Dd) ≤ -(8 : ℝ) / (N * Dd) := by
      have hpos : 0 ≤ (16 : ℝ) / (N * Dd) := by positivity
      have hneg' : -(16 / (N * Dd)) ≤ 0 := neg_nonpos.mpr hpos
      calc
        -(24 : ℝ) / (N * Dd) = -(8 : ℝ) / (N * Dd) +
            (-(16 / (N * Dd))) := by ring
        _ ≤ -(8 : ℝ) / (N * Dd) + 0 := add_le_add_right hneg' _
        _ = -(8 : ℝ) / (N * Dd) := by ring
    calc
      -(24 : ℝ) / (N * Dd) ≤ -(8 : ℝ) / (N * Dd) := hweak
      _ ≤ 8 / (N * Dd) - 16 * ((Dd - 2) / (N * Dd * (Dd - 1))) := hstep
      _ = B0 := by
        dsimp [B0]
        ring
  have hBc_nonpos : Bc ≤ 0 := by
    dsimp [Bc]
    apply div_nonpos_of_nonpos_of_nonneg
    · dsimp [cOuter]
      norm_num
    · exact hNDm1pos.le
  have hAc_nonpos : Ac ≤ 0 := by
    dsimp [Ac]
    exact mul_nonpos_of_nonpos_of_nonneg (by
      dsimp [cOuter]
      norm_num) (by positivity)
  have hAc_lower : -(200000000000000 * (Dd / N)) ≤ Ac := by
    have hmul := mul_le_mul_of_nonneg_left hDfrac
      (show 0 ≤ (200000000000000 : ℝ) by norm_num)
    dsimp [Ac, cOuter]
    calc
      -(200000000000000 * (Dd / N)) ≤
          -(200000000000000 * (Dd ^ 2 / (N * Dd * (Dd - 1)))) :=
        neg_le_neg hmul
      _ = (-200000000000000 : ℝ) *
          (Dd ^ 2 / (N * Dd * (Dd - 1))) := by ring
  have ha0_le : a0 ≤ Dd ^ 2 / 4 := by
    dsimp [a0]
    have hsq : (Dd - 1) ^ 2 ≤ Dd ^ 2 := by
      exact (sq_le_sq₀ (by linarith only [hD4]) (by positivity)).2
        (by linarith only [hD4])
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  have ha0_den : a0 / (N * Dd * (Dd - 1)) ≤ 1 / N := by
    have hnum0 : Dd ^ 2 / 4 ≤ Dd * (Dd - 1) := by
      nlinarith only [hD4, sq_nonneg Dd]
    have hnum : a0 ≤ Dd * (Dd - 1) := ha0_le.trans hnum0
    have hmul := mul_le_mul_of_nonneg_left hnum hNpos.le
    apply (div_le_div_iff₀ hNDm1pos hNpos).2
    calc
      a0 * N = N * a0 := by ring
      _ ≤ N * (Dd * (Dd - 1)) := hmul
      _ = 1 * (N * Dd * (Dd - 1)) := by ring
  have hBc_lower : -(200000000000000 / N) ≤ Bc := by
    dsimp [Bc, cOuter]
    exact mckayWormald_lower_of_inv_two_factors N Dd
      200000000000000 _ hInvfrac mckayWormald_large_constant_nonneg (by rfl)
  have hB0a_lower : -(6 * (Dd / N)) ≤ B0 * a0 := by
    exact mckayWormald_component_B0_mul_lower N Dd a0 B0 hNpos hDpos ha0
      ha0_le hB0_lower
  have hBca_lower : -(200000000000000 / N) ≤ Bc * a0 := by
    dsimp [Bc, cOuter]
    exact mckayWormald_component_Bc_mul_lower N Dd a0
      200000000000000 ha0_den mckayWormald_large_constant_nonneg
  have hB1_lower : -(2304 / N) ≤ 2 * b1 * aLoop := by
    change -(2304 / N) ≤
      2 * (-(2304 : ℝ) / (N * Dd)) * ((Dd - 1) / 2)
    exact mckayWormald_component_B1_lower N Dd hNpos hDpos
  have hB1_nonpos : 2 * b1 * aLoop ≤ 0 := by
    change 2 * (-(2304 : ℝ) / (N * Dd)) * ((Dd - 1) / 2) ≤ 0
    exact mckayWormald_component_B1_nonpos N Dd hNpos hDpos hDm1
  have hA_split : A = A0 + Ac := by rfl
  have hB_split : B = B0 + Bc := by rfl
  have hsplit :
      bTotal + 2 * cTotal * a0 =
        A0 + Ac + B0 / 2 + Bc / 2 - 2 * R +
          2 * b1 * aLoop + (B0 + Bc) * a0 := by
    change (A + B / 2 - 2 * R + 2 * b1 * aLoop) +
      2 * (B / 2) * a0 = _
    rw [hA_split, hB_split]
    exact mckayWormald_affine_quadratic_split A0 Ac B0 Bc R b1 aLoop a0
  have hD_one : 1 ≤ Dd := le_trans (by norm_num) hD4
  have hDm1_one : 1 ≤ Dd - 1 := by linarith only [hD4]
  have hInvND : 1 / (N * Dd) ≤ 1 / N :=
    mckayWormald_inv_mul_factor_le_inv N Dd hNpos hD_one
  have hInvNDm1 : 1 / (N * Dd * (Dd - 1)) ≤ 1 / (N * Dd) := by
    exact mckayWormald_inv_mul_factor_le_inv (N * Dd) (Dd - 1)
      hNDpos hDm1_one
  have hB0_lowerN : -(24 / N) ≤ B0 :=
    mckayWormald_lower_of_inv_factor N Dd 24 B0 hInvND (by norm_num)
      hB0_lower
  have hBc_lowerND : -(200000000000000 / (N * Dd)) ≤ Bc := by
    dsimp [Bc, cOuter]
    exact mckayWormald_lower_of_inv_factor (N * Dd) (Dd - 1)
      200000000000000
      (-(200000000000000 : ℝ) / (N * Dd * (Dd - 1))) hInvNDm1
      mckayWormald_large_constant_nonneg (le_refl _)
  have hB_lower :
      -(200000000000024 : ℝ) / (N * Dd) ≤ B := by
    have hsum := add_le_add hB0_lower hBc_lowerND
    calc
      -(200000000000024 : ℝ) / (N * Dd) =
          -(24 : ℝ) / (N * Dd) - 200000000000000 / (N * Dd) := by ring
      _ ≤ B0 + Bc := hsum
      _ = B := by rw [hB_split]
  have hc_le : |cTotal| ≤ (1000000000000000 : ℝ) / (N * Dd) := by
    have hcabs : |cTotal| = -cTotal := abs_of_nonpos hcTotal
    rw [hcabs]
    dsimp [cTotal]
    have hneg : -B ≤ (200000000000024 : ℝ) / (N * Dd) := by
      have h := neg_le_neg hB_lower
      simpa [div_eq_mul_inv] using h
    have hhalf : (-B) / 2 ≤
        ((200000000000024 : ℝ) / (N * Dd)) / 2 :=
      div_le_div_of_nonneg_right hneg (by norm_num)
    calc
      -(B / 2) = (-B) / 2 := by ring
      _ ≤ ((200000000000024 : ℝ) / (N * Dd)) / 2 := hhalf
      _ ≤ (1000000000000000 : ℝ) / (N * Dd) := by
        have hpos : 0 ≤ (1 : ℝ) / (N * Dd) :=
          (one_div_pos.mpr hNDpos).le
        calc
          ((200000000000024 : ℝ) / (N * Dd)) / 2 =
              (200000000000024 / 2 : ℝ) * (1 / (N * Dd)) := by ring
          _ ≤ 1000000000000000 * (1 / (N * Dd)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
          _ = (1000000000000000 : ℝ) / (N * Dd) := by ring
  have hB0a_nonpos : B0 * a0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hB0_nonpos ha0.le
  have hBca_nonpos : Bc * a0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hBc_nonpos ha0.le
  have hsum_nonpos : B0 + Bc ≤ 0 := add_nonpos hB0_nonpos hBc_nonpos
  have hprod_nonpos : (B0 + Bc) * a0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hsum_nonpos ha0.le
  have hs_upper : bTotal + 2 * cTotal * a0 ≤ 1 / 100 := by
    rw [hsplit]
    have hA0small : A0 ≤ 1 / 100 := by
      calc
        A0 ≤ Dd / N := hA0_le
        _ ≤ 1 / (10 ^ 20 : ℝ) := hdegree_small
        _ ≤ 1 / 100 := mckayWormald_tiny_fraction_le_one_hundred
    exact mckayWormald_affine_quadratic_upper A0 Ac B0 Bc R
      (2 * b1 * aLoop) a0 (1 / 100) hA0small hAc_nonpos hB0_nonpos
      hBc_nonpos hRnonneg hB1_nonpos hprod_nonpos
  have hs_lower : -(1 / 100 : ℝ) ≤ bTotal + 2 * cTotal * a0 := by
    rw [hsplit]
    have hinv_small_div : 1 / N ≤ 1 / (10 ^ 30 : ℝ) := by
      simpa only [one_div, one_mul] using hinv_small
    have hbudget := mckayWormald_outer_lower_budget (Dd / N) (1 / N) x
      hdegree_small hinv_small_div hxsmall
    have hbudget' :
        200000000000000 * (Dd / N) + (24 / N) / 2 +
            (200000000000000 / N) / 2 + 2 * x + 2304 / N +
            6 * (Dd / N) + 200000000000000 / N ≤ 1 / 100 := by
      convert hbudget using 1
      ring
    exact mckayWormald_affine_quadratic_lower A0 Ac B0 Bc R
      (2 * b1 * aLoop) a0 (200000000000000 * (Dd / N)) (24 / N)
      (200000000000000 / N) x (2304 / N) (6 * (Dd / N))
      (200000000000000 / N) (1 / 100) hA0_nonneg hAc_lower hB0_lowerN
      hBc_lower hR hB1_lower hB0a_lower hBca_lower hbudget'
  let s : ℝ := bTotal + 2 * cTotal * a0
  have hs_small : |s| ≤ 1 / 100 := by
    dsimp [s]
    exact (abs_le).2 ⟨hs_lower, hs_upper⟩
  have hs_one : |s| ≤ 1 := by
    linarith only [hs_small]
  have hexp_upper : Real.exp s ≤ 51 / 50 := by
    have hdiff := Real.abs_exp_sub_one_le hs_one
    have hdiff' : Real.exp s - 1 ≤ 2 * |s| :=
      (le_abs_self (Real.exp s - 1)).trans hdiff
    linarith only [hs_small, hdiff']
  let q : ℝ := a0 * Real.exp s
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_le_tight : q ≤ (51 / 50 : ℝ) * a0 := by
    dsimp [q]
    exact (mul_le_mul_of_nonneg_left hexp_upper ha0.le).trans_eq (by ring)
  have hq_le : q ≤ 2 * a0 := by
    linarith only [hq_le_tight, ha0]
  have hqa : |q - a0| ≤ 2 * a0 * |s| := by
    have hdiff := Real.abs_exp_sub_one_le hs_one
    have hmul := mul_le_mul_of_nonneg_left hdiff ha0.le
    calc
      |q - a0| = |a0 * (Real.exp s - 1)| := by
        dsimp [q]
        congr 1
        ring
      _ = a0 * |Real.exp s - 1| := by
        rw [abs_mul, abs_of_nonneg ha0.le]
      _ ≤ a0 * (2 * |s|) := hmul
      _ = 2 * a0 * |s| := by ring
  let S : ℝ :=
    ((2 * mckayWormaldN1 n (d n) + 4 * mckayWormaldN2 n (d n) +
        6 * mckayWormaldN3 n (d n) : ℕ) : ℝ)
  let F : ℝ :=
    (mckayWormaldFixedRectangleResidualFloor n (d n)
      (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
      (mckayWormaldN3 n (d n)) : ℝ)
  have hS_nat :
      2 * mckayWormaldN1 n (d n) + 4 * mckayWormaldN2 n (d n) +
          6 * mckayWormaldN3 n (d n) ≤ n := by
    omega
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Nat.cast_nonneg (α := ℝ) _
  have hS_le : S ≤ N := by
    dsimp [S, N]
    exact Nat.cast_le.mpr hS_nat
  have hS_nd :
      2 * mckayWormaldN1 n (d n) + 4 * mckayWormaldN2 n (d n) +
          6 * mckayWormaldN3 n (d n) ≤ n * d n := by
    have hdn_pos : 0 < d n := by omega
    have hn_le_nd : n ≤ n * d n := Nat.le_mul_of_pos_right n hdn_pos
    exact hS_nat.trans hn_le_nd
  have hfloor_nat :
      mckayWormaldFixedRectangleResidualFloor n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) =
        n * d n -
          (2 * mckayWormaldN1 n (d n) + 4 * mckayWormaldN2 n (d n) +
            6 * mckayWormaldN3 n (d n)) := by
    exact mckayWormaldFixedRectangleResidualFloor_eq_sub hS_nd
  have hF_eq : F = N * Dd - S := by
    dsimp [F, S, N, Dd]
    rw [hfloor_nat, Nat.cast_sub hS_nd]
    rw [Nat.cast_mul]
  have hND_lower : N ≤ N * Dd / 4 := by
    exact mckayWormald_nonneg_scale_le_scale_mul_div_four N Dd hNpos.le hD4
  have hF_lower : N * Dd / 2 ≤ F := by
    rw [hF_eq]
    have hprod : 0 ≤ N * Dd := mul_nonneg hNpos.le hDpos.le
    have hhalf : N * Dd / 4 ≤ N * Dd / 2 := by
      linarith only [hprod]
    have hS_half : S ≤ N * Dd / 2 := hS_le.trans (hND_lower.trans hhalf)
    linarith only [hS_half]
  have hdegree_one : Dd / N ≤ 1 := by
    exact hdegree_small.trans (mckayWormald_one_div_ten_pow_le_one 20)
  have hx_one : x ≤ 1 := by
    exact hxsmall.trans (mckayWormald_one_div_ten_pow_le_one 40)
  have hsquare_one : Dd ^ 2 / N ≤ 1 := by
    simpa [x] using hx_one
  have hQkappa : Q * kappa ≤ 1000 * x := by
    have h :=
      mckayWormald_triple_main_scale_mul_lower_correction_le_degree_square_scale
        N Dd S F hNpos hD4 hS_nonneg hS_le hF_lower hdegree_one hsquare_one
    simpa [Q, kappa, S, F, N, Dd, x, mckayWormaldTripleMainScale,
      mckayWormaldFixedRectangleTripleLowerCorrection, hfloor_nat, mul_assoc] using h
  have hQcorr_lower : Q - 1000 * x ≤ Qcorr := by
    dsimp [Qcorr]
    calc
      Q - 1000 * x ≤ Q - Q * kappa := sub_le_sub_left hQkappa Q
      _ = Q * (1 - kappa) := by ring
  have htriple_tail' :
      2 * Q ^ (mckayWormaldN3 n (d n) + 1) /
          (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ) ≤ x := by
    simpa [Q] using htriple_tail
  have hQcorr_tail :
      2 * Qcorr ^ (mckayWormaldN3 n (d n) + 1) /
          (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ) ≤ x := by
    have hpow := pow_le_pow_left₀ hQcorr_nonneg hQcorr_le_Q
      (mckayWormaldN3 n (d n) + 1)
    have hnum := mul_le_mul_of_nonneg_left hpow
      (show (0 : ℝ) ≤ 2 by norm_num)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans htriple_tail'
  have hTexp_lower : Real.exp (Qcorr - 2 * x) ≤ Texp := by
    have h := mckayWormald_factorial_exp_tail_ge_exp_sub_two_budget
      Qcorr x (mckayWormaldN3 n (d n)) hQcorr_nonneg hx hQcorr_tail hxhalf
    simpa [Texp] using h
  have ha0_lower : Dd ^ 2 / 8 ≤ a0 := by
    dsimp [a0]
    nlinarith only [hD4]
  have hRfrac : R ≤ x / a0 := by
    apply (le_div_iff₀ ha0).2
    calc
      R * a0 = a0 * R := by ring
      _ ≤ x := hprefix_square'
  have hxa : x / a0 ≤ 8 / N := by
    apply (div_le_iff₀ ha0).2
    dsimp [x, a0]
    field_simp [ne_of_gt hNpos]
    nlinarith only [hD4]
  have hR_N : R ≤ 8 / N := hRfrac.trans hxa
  have hs_upper' : s ≤ Dd / N := by
    dsimp [s]
    rw [hsplit]
    linarith only [hA0_le, hAc_nonpos, hB0_nonpos, hBc_nonpos, hRnonneg,
      hB1_nonpos, hprod_nonpos]
  have hInv_le_DoverN : 1 / N ≤ Dd / N := by
    have hD_one : (1 : ℝ) ≤ Dd := by nlinarith only [hD4]
    exact div_le_div_of_nonneg_right hD_one hNpos.le
  have hs_lower' :
      -(1000000000000000 : ℝ) * (Dd / N) ≤ s := by
    dsimp [s]
    rw [hsplit]
    conv_lhs => rw [neg_mul]
    apply mckayWormald_affine_quadratic_lower
      A0 Ac B0 Bc R (2 * b1 * aLoop) a0
      (200000000000000 * (Dd / N)) (24 / N)
      (200000000000000 / N) (8 / N) (2304 / N)
      (6 * (Dd / N)) (200000000000000 / N)
      (1000000000000000 * (Dd / N))
    · exact hA0_nonneg
    · exact hAc_lower
    · exact hB0_lowerN
    · exact hBc_lower
    · exact hR_N
    · exact hB1_lower
    · exact hB0a_lower
    · exact hBca_lower
    · exact mckayWormald_outer_signed_scale_budget
        N Dd hInv_le_DoverN (div_nonneg hDpos.le hNpos.le)
  have hs_abs : |s| ≤ (1000000000000000 : ℝ) * (Dd / N) := by
    have hDoverN_nonneg : 0 ≤ Dd / N := div_nonneg hDpos.le hNpos.le
    have hscale : Dd / N ≤ (1000000000000000 : ℝ) * (Dd / N) := by
      have hconst : (1 : ℝ) ≤ 1000000000000000 := by norm_num
      calc
        Dd / N = 1 * (Dd / N) := (one_mul _).symm
        _ ≤ (1000000000000000 : ℝ) * (Dd / N) :=
          mul_le_mul_of_nonneg_right hconst hDoverN_nonneg
    have hlower_abs :
        -((1000000000000000 : ℝ) * (Dd / N)) ≤ s := by
      rw [← neg_mul]
      exact hs_lower'
    exact (abs_le).2 ⟨hlower_abs, hs_upper'.trans hscale⟩
  let M : ℝ := ((n * d n / 2 : ℕ) : ℝ)
  have hMnat : 0 < n * d n / 2 := by
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact Nat.div_pos (by omega) (by norm_num)
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast hMnat
  have hMform : M = N * Dd / 2 := by
    dsimp [M, N, Dd]
    rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  have hKlower_nat : 2 * (d n - 1) ^ 2 ≤ K := by
    dsimp [K, mckayWormaldN2]
    exact Nat.le_max_right _ _
  have hKlower : 2 * (Dd - 1) ^ 2 ≤ (K : ℝ) := by
    have h := (show ((2 * (d n - 1) ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) by
      exact_mod_cast hKlower_nat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)] at h
    norm_num [Dd] at h ⊢
    exact h
  have ha_over_K : a0 / (K : ℝ) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by exact_mod_cast hKpos)).2
    dsimp [a0]
    nlinarith only [hKlower]
  have hq_div_K : q / (K : ℝ) ≤ 51 / 400 := by
    have hstep := div_le_div_of_nonneg_right hq_le_tight
      (show (0 : ℝ) ≤ (K : ℝ) by positivity)
    calc
      q / (K : ℝ) ≤ ((51 / 50 : ℝ) * a0) / (K : ℝ) := hstep
      _ = (51 / 50 : ℝ) * (a0 / (K : ℝ)) := by ring
      _ ≤ (51 / 50 : ℝ) * (1 / 8) :=
        mul_le_mul_of_nonneg_left ha_over_K (by norm_num)
      _ = 51 / 400 := by norm_num
  have hscale0 :
      q / ((K + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hden : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hstep : q / ((K + 2 : ℕ) : ℝ) ≤ q / (K : ℝ) := by
      apply (div_le_div_iff₀ (by positivity) hden).2
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Nat.le_add_right K 2)) hq_nonneg
    calc
      q / ((K + 2 : ℕ) : ℝ) ≤ q / (K : ℝ) := hstep
      _ ≤ 51 / 400 := hq_div_K
      _ ≤ 1 / 2 := by norm_num
  have hbase : Real.exp 1 * q / (K : ℝ) ≤ 7 / 20 := by
    calc
      Real.exp 1 * q / (K : ℝ) = Real.exp 1 * (q / (K : ℝ)) := by ring
      _ ≤ Real.exp 1 * (51 / 400) :=
        mul_le_mul_of_nonneg_left hq_div_K (le_of_lt (Real.exp_pos 1))
      _ ≤ 7 / 20 := by
        nlinarith only [Real.exp_one_lt_d9]
  have hlog : Real.log M ≤ (K : ℝ) := by
    dsimp [M]
    have hceil :
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (((n * d n / 2 : ℕ) : ℝ))) : ℝ) ≤
          (mckayWormaldN2 n (d n) : ℝ) := by
      dsimp [mckayWormaldN2]
      rw [Nat.cast_max]
      exact le_max_left _ _
    exact hceil.trans (hmax.trans (by simp [K]))
  have hq_tail : q ^ K / (Nat.factorial K : ℝ) ≤ 1 / M :=
    mckayWormald_factorial_shifted_base_tail_le_inv hKpos hq_nonneg hbase hMpos hlog
  have htarget : 2 * (1 / M) ≤ x := by
    calc
      2 * (1 / M) = 2 / M := by simp [div_eq_mul_inv]
      _ ≤ x := by
        rw [hMform]
        dsimp [x]
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
        have hDnonneg : 0 ≤ Dd := by positivity
        have hD_one' : (1 : ℝ) ≤ Dd := by linarith only [hD4]
        have hDsq : (1 : ℝ) ^ 2 ≤ Dd ^ 2 :=
          (sq_le_sq₀ (by norm_num) hDnonneg).2 hD_one'
        have hDcube : (4 : ℝ) ≤ Dd ^ 3 := by
          have hmul : (4 : ℝ) * (1 : ℝ) ^ 2 ≤ Dd * Dd ^ 2 :=
            mul_le_mul hD4 hDsq (by norm_num) hDnonneg
          calc
            (4 : ℝ) = 4 * (1 : ℝ) ^ 2 := by norm_num
            _ ≤ Dd * Dd ^ 2 := hmul
            _ = Dd ^ 3 := by ring
        nlinarith only [hDcube]
  have htail1 :
      2 * q ^ K / (Nat.factorial K : ℝ) ≤ 4 / (N * Dd) := by
    calc
      2 * q ^ K / (Nat.factorial K : ℝ) =
          2 * (q ^ K / (Nat.factorial K : ℝ)) := by ring
      _ ≤ 2 * (1 / M) :=
        mul_le_mul_of_nonneg_left hq_tail (by norm_num)
      _ = 4 / (N * Dd) := by
        rw [hMform]
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
        norm_num
  have hK1scale : q / ((K + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hden : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hstep : q / ((K + 1 : ℕ) : ℝ) ≤ q / (K : ℝ) := by
      apply (div_le_div_iff₀ (by positivity) hden).2
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Nat.le_succ K)) hq_nonneg
    exact hstep.trans (by linarith only [hq_div_K])
  have htailK1 :
      2 * q ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) ≤ x := by
    exact mckayWormald_factorial_shifted_base_next_tail_le_degree_square_scale
      (q := q) (M := M) (x := x) (K := K)
      hKpos hq_nonneg hq_tail hK1scale hMpos htarget
  have hscale1 :
      q / (((K - 1) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hKminus : (K - 1) + 2 = K + 1 := by omega
    rw [hKminus]
    exact hK1scale
  have hcenter :
      |cTotal| * ((q - a0) ^ 2 + q +
        2 * a0 * q * (2 * q ^ K / (Nat.factorial K : ℝ))) ≤
        10 ^ 37 * x := by
    have ht_nonneg : 0 ≤ 2 * q ^ K / (Nat.factorial K : ℝ) := by
      exact div_nonneg
        (mul_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two) (pow_nonneg hq_nonneg K))
        (Nat.cast_nonneg (α := ℝ) (Nat.factorial K))
    have h := mckayWormald_centered_square_budget_le_degree_square_scale
      N Dd a0 q cTotal s (2 * q ^ K / (Nat.factorial K : ℝ)) x
      hNone hD4 ha0.le ha0_le hq_nonneg hq_le hs_abs hqa
      (abs_nonneg _) hc_le ht_nonneg htail1 hx_eq hdegree_small hxsmall
    exact h

  have hq_linear : a0 * (1 + s) ≤ q := by
    have h := Real.add_one_le_exp s
    have h' : 1 + s ≤ Real.exp s := by
      calc
        1 + s = s + 1 := by ring
        _ ≤ Real.exp s := h
    dsimp [q]
    exact mul_le_mul_of_nonneg_left h' ha0.le
  have hE0_split :
      Q + K0 - cTotal * a0 ^ 2 + a0 * (1 + s) =
        (Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 +
            (B0 / 2) * a0 ^ 2) - 2 * x + Ac * a0 +
          (Bc / 2) * a0 + (Bc / 2) * a0 ^ 2 - 2 * R * a0 +
          2 * b1 * aLoop * a0 + 2 * b0 * aLoop +
          2 * cLoop * (aLoop ^ 2 + aLoop) := by
    dsimp [s, K0, bTotal, cTotal]
    rw [hA_split, hB_split]
    ring
  have hcorrection_lower :
      -(10000000000000000 : ℝ) * x ≤
        -2 * x + Ac * a0 + (Bc / 2) * a0 + (Bc / 2) * a0 ^ 2 -
          2 * R * a0 + 2 * b1 * aLoop * a0 + 2 * b0 * aLoop +
          2 * cLoop * (aLoop ^ 2 + aLoop) := by
    have hprefix_budget :
        ((Dd - 1) ^ 2 / 4) * R ≤ Dd ^ 2 / N := by
      simpa [a0, x] using hprefix_square'
    change -(10000000000000000 : ℝ) * (Dd ^ 2 / N) ≤
      -2 * (Dd ^ 2 / N) +
        (-(200000000000000 : ℝ)) * (Dd ^ 2 / (N * Dd * (Dd - 1))) *
            ((Dd - 1) ^ 2 / 4) +
        ((-(200000000000000 : ℝ) / (N * Dd * (Dd - 1))) / 2) *
            ((Dd - 1) ^ 2 / 4) +
        ((-(200000000000000 : ℝ) / (N * Dd * (Dd - 1))) / 2) *
            (((Dd - 1) ^ 2 / 4) ^ 2) -
        2 * R * ((Dd - 1) ^ 2 / 4) +
        2 * (-(2304 : ℝ) / (N * Dd)) * ((Dd - 1) / 2) *
            ((Dd - 1) ^ 2 / 4) +
        2 * (-4 * (8 * ((Dd ^ 2 + 3 * Dd) / (N * Dd)) + 48 / N)) *
            ((Dd - 1) / 2) +
        2 * (-192 / N) * (((Dd - 1) / 2) ^ 2 + (Dd - 1) / 2)
    exact mckayWormald_lower_outer_correction_budget
      N Dd R hNpos hD4 hprefix_budget
  have hE0_lower :
      -mckayWormaldRegularMomentExponent n (d n) - 10 ^ 17 * x ≤
        Q + K0 - cTotal * a0 ^ 2 + a0 * (1 + s) := by
    rw [hE0_split]
    linarith only [hbase_lower, hcorrection_lower, hx]
  have hE_total :
      -mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x ≤
        (Qcorr - 2 * x) + K0 - cTotal * a0 ^ 2 + q -
          2 * ((10 ^ 37 : ℝ) * x + x) := by
    linarith only [hE0_lower, hq_linear, hQcorr_lower, hx]
  have htotal :
      Real.exp (-mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x) ≤
        Texp * Real.exp K0 *
          Real.exp (-cTotal * a0 ^ 2 + q -
            2 * ((10 ^ 37 : ℝ) * x + x)) := by
    have hexp :
        Real.exp (-mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x) ≤
          Real.exp (Qcorr - 2 * x) * Real.exp K0 *
            Real.exp (-cTotal * a0 ^ 2 + q -
              2 * ((10 ^ 37 : ℝ) * x + x)) := by
      calc
        Real.exp (-mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x) ≤
            Real.exp ((Qcorr - 2 * x) + K0 +
              (-cTotal * a0 ^ 2 + q - 2 * ((10 ^ 37 : ℝ) * x + x))) := by
          apply Real.exp_le_exp.mpr
          linarith only [hE_total]
        _ = Real.exp (Qcorr - 2 * x) * Real.exp K0 *
            Real.exp (-cTotal * a0 ^ 2 + q -
              2 * ((10 ^ 37 : ℝ) * x + x)) := by
          rw [Real.exp_add, Real.exp_add]
    have hmul := mul_le_mul_of_nonneg_right hTexp_lower
      (mul_nonneg (Real.exp_pos K0).le
        (Real.exp_pos (-cTotal * a0 ^ 2 + q -
          2 * ((10 ^ 37 : ℝ) * x + x))).le)
    calc
      Real.exp (-mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x) ≤
          Real.exp (Qcorr - 2 * x) * Real.exp K0 *
            Real.exp (-cTotal * a0 ^ 2 + q -
              2 * ((10 ^ 37 : ℝ) * x + x)) := hexp
      _ = Real.exp (Qcorr - 2 * x) *
          (Real.exp K0 * Real.exp (-cTotal * a0 ^ 2 + q -
            2 * ((10 ^ 37 : ℝ) * x + x))) := by ring
      _ ≤ Texp * (Real.exp K0 * Real.exp (-cTotal * a0 ^ 2 + q -
          2 * ((10 ^ 37 : ℝ) * x + x))) := hmul
      _ = Texp * Real.exp K0 *
          Real.exp (-cTotal * a0 ^ 2 + q -
            2 * ((10 ^ 37 : ℝ) * x + x)) := by ring
  have hsmall_fold : (10 ^ 37 : ℝ) * x + x ≤ 1 / 2 := by
    nlinarith only [hxsmall]
  have hfold :
      Real.exp (-mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x) ≤
        ∑ m ∈ Finset.range (K + 1),
          (∏ j ∈ Finset.range m,
            mckayWormaldRegularPaperScaleAdjacentFactor n (d n) j cOuter) *
            mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m := by
    exact mckayWormald_lower_outer_shifted_base_factorial_fold
      a0 Texp K0 bTotal cTotal (10 ^ 37 * x) x
      (-mckayWormaldRegularMomentExponent n (d n) - 10 ^ 40 * x) K
      (fun m => ∏ j ∈ Finset.range m,
        mckayWormaldRegularPaperScaleAdjacentFactor n (d n) j cOuter)
      (fun m => mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT m)
      ha0.le hcTotal hTexp_nonneg hKpos (by positivity) (by positivity)
      (by simpa [q] using hscale0) (by simpa [q] using hscale1)
      (by simpa [q] using htailK1) hsmall_fold (by simpa [q] using hcenter)
      hproduct_inner (by simpa [q] using htotal)
  exact (by
    simpa [mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope, K, cOuter] using hfold)

/-- `exp x ≤ 1 + x + 2 x²` for `x ≤ 1 / 2`. It follows from `exp (-x) ≥ 1 - x` and keeps the
linear term. -/
lemma mckayWormald_exp_le_one_add_self_add_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hden : 0 < 1 - x := by linarith
  have hlower : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hinv : 1 / Real.exp (-x) ≤ 1 / (1 - x) :=
    one_div_le_one_div_of_le hden hlower
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
    simpa [Real.exp_neg] using hinv
  have hpoly : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg x]
  exact hexp_le.trans hpoly

/-- If `0 ≤ q_j` and the cumulative corrections are bounded by an affine and a quadratic term in
`k`, the factorial series `∑_{k ≤ m} a^k / k! · ∏_{j < k} (1 + q_j)` is at most an explicit
exponential, via `mckayWormald_factorial_exponential_positive_quadratic_moment_upper`. -/
theorem mckayWormald_factorial_product_inner_positive_quadratic_upper
    (a b e : ℝ) (m : ℕ) (q : ℕ → ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e)
    (hecut : e * (m : ℝ) ^ 2 ≤ 1)
    (hq : ∀ j, 0 ≤ q j)
    (hprefix : ∀ ell ≤ m,
      (∑ j ∈ Finset.range ell, q j) ≤
        b * (ell : ℝ) + e * (ell : ℝ) ^ 2) :
    (∑ ell ∈ Finset.range (m + 1),
      a ^ ell / (Nat.factorial ell : ℝ) *
        (∏ j ∈ Finset.range ell, (1 + q j))) ≤
      Real.exp (a * Real.exp b +
        2 * e * ((a * Real.exp b) ^ 2 + a * Real.exp b)) := by
  have hpoint : ∀ ell ∈ Finset.range (m + 1),
      a ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell, (1 + q j)) ≤
        a ^ ell / (Nat.factorial ell : ℝ) *
          Real.exp (b * (ell : ℝ) + e * (ell : ℝ) ^ 2) := by
    intro ell hell
    have hellm : ell ≤ m := by
      have hlt : ell < m + 1 := Finset.mem_range.mp hell
      omega
    have hprod :
        (∏ j ∈ Finset.range ell, (1 + q j)) ≤
          Real.exp (∑ j ∈ Finset.range ell, q j) := by
      apply Real.prod_one_add_le_exp_sum
      exact hq
    have hexp :
        Real.exp (∑ j ∈ Finset.range ell, q j) ≤
          Real.exp (b * (ell : ℝ) + e * (ell : ℝ) ^ 2) :=
      (Real.exp_le_exp).2 (hprefix ell hellm)
    exact mul_le_mul_of_nonneg_left (hprod.trans hexp) (by positivity)
  have hsum := Finset.sum_le_sum hpoint
  have hmom :=
    mckayWormald_factorial_exponential_positive_quadratic_moment_upper
      a b 0 e m ha (by norm_num) he hecut
  exact hsum.trans (by simpa using hmom)

/-- For `4 ≤ d(n) = o(√n)`, eventually the loop cutoff `N₁` satisfies the side condition of the
quadratic factorial moment bound for the inner loop sum. -/
lemma mckayWormaldSelectors_eventually_upper_inner_quadratic_cutoff
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      4 / ((n : ℝ) * (d n : ℝ)) *
          ((mckayWormaldN1 n (d n) : ℝ) ^ 2) ≤ 1 := by
  have hLplus := mckayWormaldN1_plus_one_div_sqrt_n_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) /
        Real.sqrt (n : ℝ)) ≤ 1 / 4 := by
    filter_upwards [(tendsto_order.1 hLplus).2 (1 / 4 : ℝ) (by norm_num)] with n hn
    exact hn.le
  filter_upwards [hd, hsmall, eventually_gt_atTop (0 : ℕ)] with n hdn hs hn
  let N : ℝ := (n : ℝ)
  let D : ℝ := (d n : ℝ)
  let L : ℝ := (mckayWormaldN1 n (d n) : ℝ)
  let Lp : ℝ := (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ))
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hdn
  have hD : 0 < D := by linarith
  have hL : 0 ≤ L := by positivity
  have hLp : 0 ≤ Lp := by positivity
  have hLLp : L ≤ Lp := by
    dsimp [L, Lp]
    exact_mod_cast (Nat.le_succ (mckayWormaldN1 n (d n)))
  have hLsq : L ^ 2 ≤ Lp ^ 2 := by
    exact (sq_le_sq₀ hL hLp).2 hLLp
  have hs' : Lp / Real.sqrt N ≤ 1 / 4 := by
    simpa [N, Lp] using hs
  have hratio_sq : (Lp / Real.sqrt N) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (by norm_num)).2 hs'
  have hratio : 4 / (N * D) * L ^ 2 ≤ 1 := by
    calc
      4 / (N * D) * L ^ 2 ≤ 4 / (N * D) * Lp ^ 2 :=
        mul_le_mul_of_nonneg_left hLsq (by positivity)
      _ = 4 / D * (Lp / Real.sqrt N) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hN)]
        field_simp [ne_of_gt hN, ne_of_gt hD]
      _ ≤ 4 / D * (1 / 4 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hratio_sq (by positivity)
      _ ≤ 1 := by
        have hfour : 4 / D ≤ 1 := by
          apply (div_le_iff₀ hD).2
          linarith
        nlinarith
  simpa [N, D, L, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hratio

/-- For `4 ≤ d(n) = o(√n)`, eventually the double-link cutoff `N₂ + 1` satisfies the side
condition of the positive quadratic factorial moment bound for the outer sum. -/
lemma mckayWormaldSelectors_eventually_upper_outer_quadratic_cutoff
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      (50000000000000 : ℝ) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) *
          (((mckayWormaldN2 n (d n) : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have hcut := mckayWormaldN2_plus_one_sq_div_n_degree_sq_tendsto_zero d hd hdegree
  have hscaled : Tendsto (fun n : ℕ =>
      (100000000000000 : ℝ) *
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) ^ 2))) atTop (𝓝 0) := by
    simpa using hcut.const_mul (100000000000000 : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (100000000000000 : ℝ) *
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) ^ 2)) ≤ 1 := by
    filter_upwards [(tendsto_order.1 hscaled).2 (1 : ℝ) (by norm_num)] with n hn
    exact hn.le
  filter_upwards [hd, hsmall, eventually_gt_atTop (0 : ℕ)] with n hdn hs hn
  let N : ℝ := (n : ℝ)
  let D : ℝ := (d n : ℝ)
  let K : ℝ := ((mckayWormaldN2 n (d n) : ℕ) : ℝ)
  let Kp : ℝ := (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ))
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hdn
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hK : 0 ≤ K := by positivity
  have hKp : 0 ≤ Kp := by positivity
  have hKKp : K ≤ Kp := by
    dsimp [K, Kp]
    exact_mod_cast (Nat.le_succ (mckayWormaldN2 n (d n)))
  have hKsq : K ^ 2 ≤ Kp ^ 2 := by
    exact (sq_le_sq₀ hK hKp).2 hKKp
  have hdenpos : 0 < N * D * (D - 1) := by positivity
  have hdenhalf : N * D ^ 2 / 2 ≤ N * D * (D - 1) := by
    have hrel : D ^ 2 / 2 ≤ D * (D - 1) := by
      nlinarith [hD4]
    calc
      N * D ^ 2 / 2 = N * (D ^ 2 / 2) := by ring
      _ ≤ N * (D * (D - 1)) :=
        mul_le_mul_of_nonneg_left hrel hN.le
      _ = N * D * (D - 1) := by ring
  have hfrac :
      K ^ 2 / (N * D * (D - 1)) ≤
        2 * Kp ^ 2 / (N * D ^ 2) := by
    calc
      K ^ 2 / (N * D * (D - 1)) ≤
          Kp ^ 2 / (N * D * (D - 1)) :=
        div_le_div_of_nonneg_right hKsq hdenpos.le
      _ ≤ Kp ^ 2 / (N * D ^ 2 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg Kp) (by positivity) hdenhalf
      _ = 2 * Kp ^ 2 / (N * D ^ 2) := by
        field_simp [ne_of_gt hN, ne_of_gt hD]
  have hmain :
      (50000000000000 : ℝ) *
          (K ^ 2 / (N * D * (D - 1))) ≤
        (100000000000000 : ℝ) * (Kp ^ 2 / (N * D ^ 2)) := by
    calc
      (50000000000000 : ℝ) *
          (K ^ 2 / (N * D * (D - 1))) ≤
          50000000000000 * (2 * Kp ^ 2 / (N * D ^ 2)) :=
        mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = 100000000000000 * (Kp ^ 2 / (N * D ^ 2)) := by ring
  have hscaled' :
      100000000000000 * (Kp ^ 2 / (N * D ^ 2)) ≤ 1 := by
    simpa [N, D, Kp] using hs
  have hresult :
      50000000000000 * (K ^ 2 / (N * D * (D - 1))) ≤ 1 :=
    hmain.trans hscaled'
  simpa [N, D, K, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hresult

set_option maxHeartbeats 2400000 in
/-- An exponential upper bound on `mckayWormald_fixedRectangle_upperInnerEnvelope` at fixed `δ`:
the residuals are compared class by class only to obtain a correction affine in `(j, δ)`, and
the factorial moment is then applied to the whole loop sum. -/
lemma mckayWormald_fixedRectangle_upperInnerEnvelope_le_exp
    {n d L D T delta : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hDoverN : (d : ℝ) / (n : ℝ) ≤ 1 / 10240)
    (hdeltaoverN : (delta : ℝ) / (n : ℝ) ≤ 1 / 10240)
    (hcut : 4 / ((n : ℝ) * (d : ℝ)) * (L : ℝ) ^ 2 ≤ 1) :
    mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT delta ≤
      Real.exp (mckayWormaldTripleMainScale n d +
        ((d : ℝ) - 1) / 2 + 200 * ((d : ℝ) ^ 2 / (n : ℝ)) +
          16 * ((delta : ℝ) / (n : ℝ))) := by
  let N : ℝ := (n : ℝ)
  let Dd : ℝ := (d : ℝ)
  let x : ℝ := Dd ^ 2 / N
  let aLoop : ℝ := (Dd - 1) / 2
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ Dd := by
    dsimp [Dd]
    exact_mod_cast hd
  have hDpos : 0 < Dd := by linarith
  have hdeltaR : 0 ≤ (delta : ℝ) := by positivity
  have hDoverN' : Dd / N ≤ 1 / 10240 := by
    simpa [N, Dd] using hDoverN
  have hdeltaoverN' : (delta : ℝ) / N ≤ 1 / 10240 := by
    simpa [N] using hdeltaoverN
  have hcut' : 4 / (N * Dd) * (L : ℝ) ^ 2 ≤ 1 := by
    simpa [N, Dd] using hcut
  let q : ℕ → ℝ := fun j =>
    2 * (((2 * (j + 1) + 4 * delta +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
      (mckayWormaldLSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          (j + 1) delta 0) : ℝ))
  have hq_nonneg : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    positivity
  have hcoll :
      (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) ≤
        5 * Dd ^ 2 := by
    dsimp [mckayWormaldLSwitchingCollisionCoefficient, Dd]
    norm_num
    nlinarith [show (4 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  have hq_aff :
      ∀ j, j < L →
        q j ≤ 30 * (Dd / N) +
          8 * (((j + 1 : ℕ) : ℝ) / (N * Dd)) +
          16 * ((delta : ℝ) / (N * Dd)) := by
    intro j hj
    have hcond := hrectL (j + 1) (by omega) delta hdelta 0 (by omega)
    have hRcast :
        (n : ℝ) * (d : ℝ) ≤
          2 * (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) delta 0) : ℝ) := by
      exact_mod_cast hcond.2.1
    have hRpos :
        0 < (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) := by
      have hnd : 0 < (n : ℝ) * (d : ℝ) := by positivity
      nlinarith
    have hSnonneg :
        0 ≤ ((2 * (j + 1) + 4 * delta +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) := by
      positivity
    have hdenhalf :
        (n : ℝ) * (d : ℝ) / 2 ≤
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) delta 0) : ℝ) := by
      linarith only [hRcast]
    have hq_res :
        q j ≤ 4 *
          (((2 * (j + 1) + 4 * delta +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
            (N * Dd)) := by
      dsimp [q]
      calc
        2 * (((2 * (j + 1) + 4 * delta +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) delta 0) : ℝ)) ≤
            2 * (((2 * (j + 1) + 4 * delta +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
              ((n : ℝ) * (d : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left
          · exact div_le_div_of_nonneg_left hSnonneg (by positivity) hdenhalf
          · norm_num
        _ = 4 *
            (((2 * (j + 1) + 4 * delta +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
              (N * Dd)) := by
          dsimp [N, Dd]
          field_simp [ne_of_gt (show (0 : ℝ) < n by exact_mod_cast hn),
            ne_of_gt (show (0 : ℝ) < d by
              exact_mod_cast (show 0 < d by omega))]
          ring
    have hnum :
        4 * ((2 * (j + 1) + 4 * delta +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) ≤
          8 * ((j + 1 : ℕ) : ℝ) + 16 * (delta : ℝ) +
            30 * Dd ^ 2 := by
      push_cast
      nlinarith [hcoll, sq_nonneg Dd]
    calc
      q j ≤ 4 * (((2 * (j + 1) + 4 * delta +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
            (N * Dd)) := hq_res
      _ ≤ (8 * ((j + 1 : ℕ) : ℝ) + 16 * (delta : ℝ) +
            30 * Dd ^ 2) / (N * Dd) := by
        calc
          4 * (((2 * (j + 1) + 4 * delta +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
                (N * Dd)) =
              4 * ((2 * (j + 1) + 4 * delta +
                mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
                (N * Dd) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 30 * (Dd / N) +
          8 * (((j + 1 : ℕ) : ℝ) / (N * Dd)) +
          16 * ((delta : ℝ) / (N * Dd)) := by
        dsimp [N, Dd]
        field_simp [ne_of_gt (show (0 : ℝ) < n by exact_mod_cast hn),
          ne_of_gt (show (0 : ℝ) < d by
            exact_mod_cast (show 0 < d by omega))]
        ring
  have hsum_affine : ∀ ell : ℕ,
      (∑ j ∈ Finset.range ell, (30 * (Dd / N) +
          8 * (((j + 1 : ℕ) : ℝ) / (N * Dd)) +
          16 * ((delta : ℝ) / (N * Dd)))) =
        (30 * (Dd / N) + 16 * ((delta : ℝ) / (N * Dd)) +
            4 / (N * Dd)) * (ell : ℝ) +
          (4 / (N * Dd)) * (ell : ℝ) ^ 2 := by
    intro ell
    induction ell with
    | zero => simp
    | succ ell ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hcoef : 4 / (N * Dd) ≤ Dd / N := by
    field_simp [ne_of_gt hN, ne_of_gt hDpos]
    nlinarith [hD4]
  let b : ℝ := 32 * (Dd / N) + 16 * ((delta : ℝ) / (N * Dd))
  let e : ℝ := 4 / (N * Dd)
  have hbnonneg : 0 ≤ b := by
    dsimp [b]
    positivity
  have henonneg : 0 ≤ e := by
    dsimp [e]
    positivity
  have hprefix : ∀ ell ≤ L,
      (∑ j ∈ Finset.range ell, q j) ≤
        b * (ell : ℝ) + e * (ell : ℝ) ^ 2 := by
    intro ell hell
    have hsum := Finset.sum_le_sum (s := Finset.range ell)
      (fun j hj => hq_aff j (by
        have hj' := Finset.mem_range.mp hj
        omega))
    calc
      (∑ j ∈ Finset.range ell, q j) ≤
          ∑ j ∈ Finset.range ell, (30 * (Dd / N) +
              8 * (((j + 1 : ℕ) : ℝ) / (N * Dd)) +
              16 * ((delta : ℝ) / (N * Dd))) := hsum
      _ = (30 * (Dd / N) + 16 * ((delta : ℝ) / (N * Dd)) +
            4 / (N * Dd)) * (ell : ℝ) +
          (4 / (N * Dd)) * (ell : ℝ) ^ 2 := hsum_affine ell
      _ ≤ b * (ell : ℝ) + e * (ell : ℝ) ^ 2 := by
        dsimp [b, e]
        have hellR : 0 ≤ (ell : ℝ) := by positivity
        nlinarith
  have hcut'' : e * (L : ℝ) ^ 2 ≤ 1 := by
    dsimp [e]
    exact hcut'
  have hinner_sum :
      (∑ ell ∈ Finset.range (L + 1),
        aLoop ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell, (1 + q j))) ≤
        Real.exp (aLoop * Real.exp b +
          2 * e * ((aLoop * Real.exp b) ^ 2 + aLoop * Real.exp b)) := by
    apply mckayWormald_factorial_product_inner_positive_quadratic_upper
      aLoop b e L q
    · dsimp [aLoop]
      linarith
    · exact henonneg
    · exact hcut''
    · exact hq_nonneg
    · exact hprefix
  have hbsmall : b ≤ 1 / 100 := by
    have hdelden : (delta : ℝ) / (N * Dd) ≤ (delta : ℝ) / N := by
      have hden : N ≤ N * Dd := by
        have hmul := mul_le_mul_of_nonneg_left
          (show (1 : ℝ) ≤ Dd by linarith) hN.le
        nlinarith
      exact div_le_div_of_nonneg_left hdeltaR hN hden
    dsimp [b]
    nlinarith [hDoverN', hdeltaoverN', hdelden]
  have hb_one : b ≤ 1 := by linarith
  have hbabs : |b| ≤ 1 := by
    rw [abs_of_nonneg hbnonneg]
    exact hb_one
  have hexpb_diff : Real.exp b - 1 ≤ 2 * |b| := by
    exact (le_abs_self (Real.exp b - 1)).trans (Real.abs_exp_sub_one_le hbabs)
  have hexpb : Real.exp b ≤ 1 + 2 * b := by
    rw [abs_of_nonneg hbnonneg] at hexpb_diff
    linarith
  have hexpb_tight : Real.exp b ≤ 51 / 50 := by
    nlinarith [hexpb, hbsmall]
  let q0 : ℝ := aLoop * Real.exp b
  have haLoop : 0 ≤ aLoop := by
    dsimp [aLoop]
    linarith
  have hq0_nonneg : 0 ≤ q0 := by
    dsimp [q0]
    positivity
  have hq0_linear : q0 ≤ aLoop + 32 * x + 16 * ((delta : ℝ) / N) := by
    have hmul := mul_le_mul_of_nonneg_left hexpb haLoop
    dsimp [q0]
    calc
      aLoop * Real.exp b ≤ aLoop * (1 + 2 * b) := hmul
      _ = aLoop + 2 * aLoop * b := by ring
      _ ≤ aLoop + 32 * x + 16 * ((delta : ℝ) / N) := by
        dsimp [aLoop, b, x]
        field_simp [ne_of_gt hN, ne_of_gt hDpos]
        nlinarith [hD4, hdeltaR]
  have hq0_le : q0 ≤ Dd := by
    have hq0_tight : q0 ≤ (51 / 50 : ℝ) * aLoop := by
      dsimp [q0]
      calc
        aLoop * Real.exp b ≤ aLoop * (51 / 50) :=
          mul_le_mul_of_nonneg_left hexpb_tight haLoop
        _ = (51 / 50) * aLoop := by ring
    have haLoop_le : aLoop ≤ Dd / 2 := by
      dsimp [aLoop]
      linarith
    nlinarith [hq0_tight, haLoop_le, hD4]
  have hq0_sq : q0 ^ 2 + q0 ≤ 2 * Dd ^ 2 := by
    have hq0_sq' : q0 ^ 2 ≤ Dd ^ 2 :=
      (sq_le_sq₀ hq0_nonneg (by positivity)).2 hq0_le
    nlinarith [hD4]
  have hcorr : 2 * e * (q0 ^ 2 + q0) ≤ 4 * x := by
    have hmul := mul_le_mul_of_nonneg_left hq0_sq
      (show 0 ≤ 2 * e by positivity)
    calc
      2 * e * (q0 ^ 2 + q0) ≤ 2 * e * (2 * Dd ^ 2) := hmul
      _ = 16 * (Dd / N) := by
        dsimp [e]
        field_simp [ne_of_gt hN, ne_of_gt hDpos]
        ring
      _ ≤ 4 * x := by
        dsimp [x]
        field_simp [ne_of_gt hN]
        nlinarith [hD4]
  have hinner_exp :
      Real.exp (q0 + 2 * e * (q0 ^ 2 + q0)) ≤
        Real.exp (aLoop + 36 * x + 16 * ((delta : ℝ) / N)) := by
    apply Real.exp_le_exp.2
    linarith [hq0_linear, hcorr]
  have hinner_sum_actual :
      (∑ ell ∈ Finset.range (L + 1),
        (((Dd - 1) / 2) : ℝ) ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell,
            (1 + 2 * (((2 * (j + 1) + 4 * delta +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
              (mckayWormaldLSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) delta 0) : ℝ))))) ≤
        Real.exp (q0 + 2 * e * (q0 ^ 2 + q0)) := by
    simpa [q, aLoop] using hinner_sum
  unfold mckayWormald_fixedRectangle_upperInnerEnvelope
  calc
    _ ≤ Real.exp (mckayWormaldTripleMainScale n d +
          100 * ((d : ℝ) ^ 2 / (n : ℝ))) *
        Real.exp (q0 + 2 * e * (q0 ^ 2 + q0)) :=
      mul_le_mul_of_nonneg_left hinner_sum_actual (by positivity)
    _ ≤ Real.exp (mckayWormaldTripleMainScale n d +
          100 * ((d : ℝ) ^ 2 / (n : ℝ))) *
        Real.exp (aLoop + 36 * x + 16 * ((delta : ℝ) / N)) :=
      mul_le_mul_of_nonneg_left hinner_exp (by positivity)
    _ = Real.exp (mckayWormaldTripleMainScale n d +
          aLoop + 136 * x + 16 * ((delta : ℝ) / N)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [x, N, Dd]
      ring
    _ ≤ Real.exp (mckayWormaldTripleMainScale n d +
          aLoop + 200 * x + 16 * ((delta : ℝ) / N)) := by
      apply Real.exp_le_exp.2
      nlinarith [show 0 ≤ x by positivity]
    _ = _ := by
      dsimp [aLoop, x, N, Dd]

set_option maxHeartbeats 2400000 in
/-- The exponent inequality in the upper half of Eq. (5) (McKay–Wormald Lemma 5.1) at fixed `n`:
the exponent produced by the upper factorial fold (triple main scale, loop base, outer tangent
terms and positive quadratic correction) is at most `-E + 10^35 d² / n`. -/
lemma mckayWormald_fixed_n_upperPaperScaleOuterEnvelope_main_exponent_bound
    {n degree : ℕ}
    (hn : 0 < n) (hd : 4 ≤ degree)
    (hsmall_degree : (degree : ℝ) / (n : ℝ) ≤ 1 / (10 ^ 20 : ℝ))
    (hsmall_sq : (degree : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (10 ^ 40 : ℝ))
    (hsmall_inv : ((n : ℝ))⁻¹ ≤ 1 / (10 ^ 30 : ℝ)) :
    (let N : ℝ := (n : ℝ);
     let Dd : ℝ := (degree : ℝ);
     let x : ℝ := Dd ^ 2 / N;
     let a0 : ℝ := (Dd - 1) ^ 2 / 4;
     let aLoop : ℝ := (Dd - 1) / 2;
     let cOuter : ℝ := 100000000000000;
     let Q : ℝ := mckayWormaldTripleMainScale n degree;
     let A : ℝ :=
       (Dd ^ 2 - 4 * Dd + 2) / (N * Dd) +
         cOuter * (Dd ^ 2 / (N * Dd * (Dd - 1)));
     let B : ℝ :=
       8 / (N * Dd) - 16 * (Dd - 2) / (N * Dd * (Dd - 1)) +
         cOuter / (N * Dd * (Dd - 1));
     let B0 : ℝ := 8 / (N * Dd) - 16 * (Dd - 2) /
       (N * Dd * (Dd - 1));
     let Bc : ℝ := cOuter / (N * Dd * (Dd - 1));
     let bTotal : ℝ := A + B / 2 + 16 / N;
     let cTotal : ℝ := B0 / 2;
     let eTotal : ℝ := Bc / 2;
     let s : ℝ := bTotal + 2 * cTotal * a0;
     let q0 : ℝ := a0 * Real.exp s;
     Q + aLoop + 200 * x - cTotal * a0 ^ 2 + q0 +
           2 * eTotal * (q0 ^ 2 + q0) ≤
       -mckayWormaldRegularMomentExponent n degree + (10 ^ 35 : ℝ) * x) := by
  let N : ℝ := (n : ℝ)
  let Dd : ℝ := (degree : ℝ)
  let x : ℝ := Dd ^ 2 / N
  let a0 : ℝ := (Dd - 1) ^ 2 / 4
  let aLoop : ℝ := (Dd - 1) / 2
  let cOuter : ℝ := 100000000000000
  let Q : ℝ := mckayWormaldTripleMainScale n degree
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ Dd := by
    dsimp [Dd]
    exact_mod_cast hd
  have hDpos : 0 < Dd := by linarith
  have hDm1 : 0 < Dd - 1 := by linarith
  have hNDpos : 0 < N * Dd := mul_pos hNpos hDpos
  have hNDm1pos : 0 < N * Dd * (Dd - 1) := mul_pos hNDpos hDm1
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have ha0 : 0 < a0 := by
    dsimp [a0]
    positivity
  have ha0_le : a0 ≤ Dd ^ 2 / 4 := by
    dsimp [a0]
    have hsq : (Dd - 1) ^ 2 ≤ Dd ^ 2 := by
      exact (sq_le_sq₀ (by linarith only [hD4]) (by positivity)).2
        (by linarith only [hD4])
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  have haLoop : 0 ≤ aLoop := by
    dsimp [aLoop]
    linarith
  have hxsmall : x ≤ 1 / (10 ^ 40 : ℝ) := by
    simpa [x, N, Dd] using hsmall_sq
  have hdegree_small : Dd / N ≤ 1 / (10 ^ 20 : ℝ) := by
    simpa [N, Dd] using hsmall_degree
  have hinv_small : 1 / N ≤ 1 / (10 ^ 30 : ℝ) := by
    simpa [N, one_div] using hsmall_inv
  let A : ℝ :=
    (Dd ^ 2 - 4 * Dd + 2) / (N * Dd) +
      cOuter * (Dd ^ 2 / (N * Dd * (Dd - 1)))
  let B : ℝ :=
    8 / (N * Dd) - 16 * (Dd - 2) / (N * Dd * (Dd - 1)) +
      cOuter / (N * Dd * (Dd - 1))
  let A0 : ℝ := (Dd ^ 2 - 4 * Dd + 2) / (N * Dd)
  let Ac : ℝ := cOuter * (Dd ^ 2 / (N * Dd * (Dd - 1)))
  let B0 : ℝ := 8 / (N * Dd) - 16 * (Dd - 2) /
    (N * Dd * (Dd - 1))
  let Bc : ℝ := cOuter / (N * Dd * (Dd - 1))
  let bTotal : ℝ := A + B / 2 + 16 / N
  let cTotal : ℝ := B0 / 2
  let eTotal : ℝ := Bc / 2
  have hA_split : A = A0 + Ac := by rfl
  have hB_split : B = B0 + Bc := by rfl
  have hDfrac : Dd ^ 2 / (N * Dd * (Dd - 1)) ≤ Dd / N := by
    apply (div_le_iff₀ hNDm1pos).2
    field_simp [ne_of_gt hNpos, ne_of_gt hDpos, ne_of_gt hDm1]
    nlinarith [hD4]
  have hInvfrac : 1 / (N * Dd * (Dd - 1)) ≤ 1 / N := by
    have hDprod : 1 ≤ Dd * (Dd - 1) := by
      nlinarith [hD4]
    have hden : N ≤ N * Dd * (Dd - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hDprod hNpos.le
      nlinarith
    exact (div_le_div_iff₀ hNDm1pos hNpos).2 (by nlinarith [hden])
  have hA0_nonneg : 0 ≤ A0 := by
    have hnum : 0 ≤ Dd ^ 2 - 4 * Dd + 2 := by
      nlinarith [sq_nonneg (Dd - 2), hD4]
    dsimp [A0]
    exact div_nonneg hnum hNDpos.le
  have hA0_le : A0 ≤ Dd / N := by
    have hnum : Dd ^ 2 - 4 * Dd + 2 ≤ Dd ^ 2 := by
      nlinarith [hD4]
    have hdiv := div_le_div_of_nonneg_right hnum hNDpos.le
    calc
      A0 ≤ Dd ^ 2 / (N * Dd) := by simpa [A0] using hdiv
      _ = Dd / N := by
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos]
  have hB0_nonpos : B0 ≤ 0 := by
    have hnum : 8 * (Dd - 1) - 16 * (Dd - 2) ≤ 0 := by
      nlinarith [hD4]
    have hfrac : (8 * (Dd - 1) - 16 * (Dd - 2)) /
        (N * Dd * (Dd - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hNDm1pos.le
    calc
      B0 = (8 * (Dd - 1) - 16 * (Dd - 2)) /
          (N * Dd * (Dd - 1)) := by
        dsimp [B0]
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos, ne_of_gt hDm1]
      _ ≤ 0 := hfrac
  have hB0_lower : -(24 : ℝ) / (N * Dd) ≤ B0 := by
    have hfrac2 : (Dd - 2) / (N * Dd * (Dd - 1)) ≤
        1 / (N * Dd) := by
      calc
        (Dd - 2) / (N * Dd * (Dd - 1)) ≤
            (Dd - 1) / (N * Dd * (Dd - 1)) := by
          exact div_le_div_of_nonneg_right (by linarith) hNDm1pos.le
        _ = 1 / (N * Dd) := by
          field_simp [ne_of_gt hNDpos, ne_of_gt hDm1]
    have hmul := mul_le_mul_of_nonneg_left hfrac2
      (show 0 ≤ (16 : ℝ) by norm_num)
    have hneg : -(16 : ℝ) / (N * Dd) ≤
        -16 * ((Dd - 2) / (N * Dd * (Dd - 1))) := by
      calc
        -(16 : ℝ) / (N * Dd) = -(16 * (1 / (N * Dd))) := by ring
        _ ≤ -(16 * ((Dd - 2) / (N * Dd * (Dd - 1)))) :=
          neg_le_neg hmul
        _ = -16 * ((Dd - 2) / (N * Dd * (Dd - 1))) := by ring
    have hstep : -(8 : ℝ) / (N * Dd) ≤
        8 / (N * Dd) - 16 * ((Dd - 2) /
          (N * Dd * (Dd - 1))) := by
      calc
        -(8 : ℝ) / (N * Dd) = 8 / (N * Dd) +
            (-(16 : ℝ) / (N * Dd)) := by ring
        _ ≤ 8 / (N * Dd) +
            (-16 * ((Dd - 2) / (N * Dd * (Dd - 1)))) :=
          add_le_add_right hneg _
        _ = 8 / (N * Dd) - 16 * ((Dd - 2) /
            (N * Dd * (Dd - 1))) := by ring
    have hweak : -(24 : ℝ) / (N * Dd) ≤ -(8 : ℝ) / (N * Dd) := by
      have hpos : 0 ≤ (16 : ℝ) / (N * Dd) := by positivity
      calc
        -(24 : ℝ) / (N * Dd) = -(8 : ℝ) / (N * Dd) -
            16 / (N * Dd) := by ring
        _ ≤ -(8 : ℝ) / (N * Dd) := sub_le_self _ hpos
    calc
      -(24 : ℝ) / (N * Dd) ≤ -(8 : ℝ) / (N * Dd) := hweak
      _ ≤ 8 / (N * Dd) - 16 * ((Dd - 2) /
          (N * Dd * (Dd - 1))) := hstep
      _ = B0 := by
        dsimp [B0]
        ring
  have hB0_lowerN : -(24 / N) ≤ B0 := by
    have hD_one : 1 ≤ Dd := by linarith [hD4]
    have hInvND : 1 / (N * Dd) ≤ 1 / N :=
      mckayWormald_inv_mul_factor_le_inv N Dd hNpos hD_one
    exact mckayWormald_lower_of_inv_factor N Dd 24 B0 hInvND
      (by norm_num) hB0_lower
  have hB0a_lower : -(6 * (Dd / N)) ≤ B0 * a0 := by
    exact mckayWormald_component_B0_mul_lower N Dd a0 B0 hNpos hDpos ha0
      ha0_le hB0_lower
  have hAc_nonneg : 0 ≤ Ac := by
    dsimp [Ac, cOuter]
    positivity
  have hBc_nonneg : 0 ≤ Bc := by
    dsimp [Bc, cOuter]
    positivity
  have ha0_den : a0 / (N * Dd * (Dd - 1)) ≤ 1 / N := by
    have hnum0 : Dd ^ 2 / 4 ≤ Dd * (Dd - 1) := by
      nlinarith [hD4, sq_nonneg Dd]
    have hnum : a0 ≤ Dd * (Dd - 1) := ha0_le.trans hnum0
    have hmul := mul_le_mul_of_nonneg_left hnum hNpos.le
    apply (div_le_div_iff₀ hNDm1pos hNpos).2
    calc
      a0 * N = N * a0 := by ring
      _ ≤ N * (Dd * (Dd - 1)) := hmul
      _ = 1 * (N * Dd * (Dd - 1)) := by ring
  have hAc_le : Ac ≤ (100000000000000 : ℝ) * (Dd / N) := by
    have hmul := mul_le_mul_of_nonneg_left hDfrac
      (show 0 ≤ (100000000000000 : ℝ) by norm_num)
    simpa [Ac, cOuter] using hmul
  have hAc_a0 : Ac * a0 ≤ (100000000000000 : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left ha0_den
      (show 0 ≤ (100000000000000 : ℝ) * Dd ^ 2 by positivity)
    calc
      Ac * a0 = (100000000000000 : ℝ) * Dd ^ 2 *
          (a0 / (N * Dd * (Dd - 1))) := by
        dsimp [Ac, cOuter]
        ring
      _ ≤ (100000000000000 : ℝ) * Dd ^ 2 * (1 / N) := hmul
      _ = (100000000000000 : ℝ) * x := by
        dsimp [x]
        ring
  have hBc_a0 : Bc * a0 ≤ (100000000000000 : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left ha0_den
      (show 0 ≤ (100000000000000 : ℝ) by norm_num)
    have hone_x : 1 / N ≤ x := by
      apply (div_le_iff₀ hNpos).2
      dsimp [x]
      field_simp [ne_of_gt hNpos]
      nlinarith [sq_nonneg Dd, hD4]
    calc
      Bc * a0 = (100000000000000 : ℝ) *
          (a0 / (N * Dd * (Dd - 1))) := by
        dsimp [Bc, cOuter]
        ring
      _ ≤ (100000000000000 : ℝ) * (1 / N) := hmul
      _ ≤ (100000000000000 : ℝ) * x :=
        mul_le_mul_of_nonneg_left hone_x (by norm_num)
  have hBc_upperN : Bc ≤ (100000000000000 : ℝ) / N := by
    have hmul := mul_le_mul_of_nonneg_left hInvfrac
      (show 0 ≤ (100000000000000 : ℝ) by norm_num)
    calc
      Bc = (100000000000000 : ℝ) *
          (1 / (N * Dd * (Dd - 1))) := by
        dsimp [Bc, cOuter]
        ring
      _ ≤ (100000000000000 : ℝ) * (1 / N) := hmul
      _ = (100000000000000 : ℝ) / N := by ring
  have ha0_linear : 16 / N * a0 ≤ 4 * x := by
    have hmul := mul_le_mul_of_nonneg_left ha0_le
      (show 0 ≤ (16 : ℝ) / N by positivity)
    calc
      16 / N * a0 ≤ 16 / N * (Dd ^ 2 / 4) := hmul
      _ = 4 * x := by
        dsimp [x]
        field_simp [ne_of_gt hNpos]
        ring
  have hB_split_nonpos : B0 * a0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hB0_nonpos ha0.le
  have hAc_a0_nonneg : 0 ≤ Ac * a0 := mul_nonneg hAc_nonneg ha0.le
  have hBc_a0_nonneg : 0 ≤ Bc * a0 := mul_nonneg hBc_nonneg ha0.le
  have hbaseline :
      Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 +
          (B0 / 2) * a0 ^ 2 =
        -mckayWormaldRegularMomentExponent n (degree) -
          ((Dd - 1) * (Dd - 3)) / (N * Dd) := by
    have hNreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hDreal : (0 : ℝ) < (degree : ℝ) := by simpa [Dd] using hDpos
    have hDm1real : (0 : ℝ) < (degree : ℝ) - 1 := by
      simpa [Dd] using hDm1
    dsimp [Q, a0, aLoop, A0, B0, mckayWormaldTripleMainScale,
      mckayWormaldRegularMomentExponent, N, Dd]
    push_cast
    field_simp [ne_of_gt hNreal, ne_of_gt hDreal, ne_of_gt hDm1real]; ring
  have hbaseline_le :
      Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 +
          (B0 / 2) * a0 ^ 2 ≤
        -mckayWormaldRegularMomentExponent n (degree) := by
    rw [hbaseline]
    have hnonneg : 0 ≤ ((Dd - 1) * (Dd - 3)) / (N * Dd) := by
      apply div_nonneg
      · exact mul_nonneg (by linarith [hD4]) (by linarith [hD4])
      · exact hNDpos.le
    linarith
  have hs_split :
      let s : ℝ := bTotal + 2 * cTotal * a0
      s = A0 + Ac + B0 / 2 + Bc / 2 + 16 / N + B0 * a0 := by
    dsimp [bTotal, cTotal]
    rw [hA_split, hB_split]
    ring
  let s : ℝ := bTotal + 2 * cTotal * a0
  have hs_upper : s ≤ 1 / 100 := by
    rw [show s = A0 + Ac + B0 / 2 + Bc / 2 + 16 / N + B0 * a0 by
      exact hs_split]
    have hAc_small : Ac ≤ (100000000000000 : ℝ) * (1 / (10 ^ 20 : ℝ)) :=
      hAc_le.trans (mul_le_mul_of_nonneg_left hdegree_small (by norm_num))
    have hBc_small : Bc / 2 ≤ (100000000000000 : ℝ) * (1 / (10 ^ 30 : ℝ)) := by
      have hinv_small' : (N⁻¹ : ℝ) ≤ 1 / (10 ^ 30 : ℝ) := by
        simpa [one_div] using hinv_small
      have hsmall' : Bc ≤ (100000000000000 : ℝ) *
          (1 / (10 ^ 30 : ℝ)) := by
        calc
          Bc ≤ (100000000000000 : ℝ) / N := hBc_upperN
          _ = (100000000000000 : ℝ) * N⁻¹ := by ring
          _ ≤ (100000000000000 : ℝ) * (1 / (10 ^ 30 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_small' (by norm_num)
      nlinarith
    have hA0_small : A0 ≤ 1 / (10 ^ 20 : ℝ) := hA0_le.trans hdegree_small
    have hB0a : B0 * a0 ≤ 0 := hB_split_nonpos
    have hBhalf_nonpos : B0 / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hB0_nonpos (by norm_num)
    have hinv_small' : (N⁻¹ : ℝ) ≤ 1 / (10 ^ 30 : ℝ) := by
      simpa [one_div] using hinv_small
    have hlinear_small : 16 / N ≤ 16 * (1 / (10 ^ 30 : ℝ)) := by
      calc
        16 / N = 16 * N⁻¹ := by ring
        _ ≤ 16 * (1 / (10 ^ 30 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_small' (by norm_num)
    calc
      A0 + Ac + B0 / 2 + Bc / 2 + 16 / N + B0 * a0 ≤
          1 / (10 ^ 20 : ℝ) +
            (100000000000000 : ℝ) * (1 / (10 ^ 20 : ℝ)) + 0 +
            (100000000000000 : ℝ) * (1 / (10 ^ 30 : ℝ)) +
            16 * (1 / (10 ^ 30 : ℝ)) + 0 := by
        linarith [hAc_small, hBc_small, hA0_small, hBhalf_nonpos,
          hB0a, hlinear_small]
      _ ≤ 1 / 100 := by norm_num
  have hs_lower : -(1 / 100 : ℝ) ≤ s := by
    rw [show s = A0 + Ac + B0 / 2 + Bc / 2 + 16 / N + B0 * a0 by
      exact hs_split]
    have hBhalf : -(12 / N : ℝ) ≤ B0 / 2 := by
      have h : (-(24 / N : ℝ)) / 2 ≤ B0 / 2 :=
        div_le_div_of_nonneg_right hB0_lowerN (by norm_num)
      calc
        -(12 / N : ℝ) = (-(24 / N : ℝ)) / 2 := by ring
        _ ≤ B0 / 2 := h
    have hBhalf_small : -(1 / 1000 : ℝ) ≤ B0 / 2 := by
      have h12 : 12 / N ≤ 12 * (1 / (10 ^ 30 : ℝ)) := by
        have hinv_small' : (N⁻¹ : ℝ) ≤ 1 / (10 ^ 30 : ℝ) := by
          simpa [one_div] using hinv_small
        calc
          12 / N = 12 * N⁻¹ := by ring
          _ ≤ 12 * (1 / (10 ^ 30 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_small' (by norm_num)
      nlinarith [hBhalf, h12]
    have hB0a_small : -(1 / 1000 : ℝ) ≤ B0 * a0 := by
      have h6 : 6 * (Dd / N) ≤ 6 * (1 / (10 ^ 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdegree_small (by norm_num)
      nlinarith [hB0a_lower, h6]
    have hBc_half_nonneg : 0 ≤ Bc / 2 :=
      div_nonneg hBc_nonneg (by norm_num)
    have hlinear_nonneg : 0 ≤ 16 / N := by positivity
    have hpos_terms : 0 ≤ A0 + Ac + Bc / 2 + 16 / N := by
      linarith [hA0_nonneg, hAc_nonneg, hBc_half_nonneg, hlinear_nonneg]
    calc
      -(1 / 100 : ℝ) ≤ -(1 / 1000 : ℝ) + -(1 / 1000 : ℝ) := by norm_num
      _ ≤ A0 + Ac + B0 / 2 + Bc / 2 + 16 / N + B0 * a0 := by
        linarith [hpos_terms, hBhalf_small, hB0a_small]
  have hs_abs : |s| ≤ (1000000000000000 : ℝ) * (Dd / N) := by
    have hDoverN_nonneg : 0 ≤ Dd / N := div_nonneg hDpos.le hNpos.le
    have hInv_le : 1 / N ≤ Dd / N := by
      have hDone : (1 : ℝ) ≤ Dd := by linarith [hD4]
      exact div_le_div_of_nonneg_right hDone hNpos.le
    have hBhalf : -(12 / N : ℝ) ≤ B0 / 2 := by
      have h : (-(24 / N : ℝ)) / 2 ≤ B0 / 2 :=
        div_le_div_of_nonneg_right hB0_lowerN (by norm_num)
      calc
        -(12 / N : ℝ) = (-(24 / N : ℝ)) / 2 := by ring
        _ ≤ B0 / 2 := h
    have hBhalf_scale : -(12 * (Dd / N)) ≤ B0 / 2 := by
      have h12scale : 12 / N ≤ 12 * (Dd / N) := by
        calc
          12 / N = 12 * (1 / N) := by ring
          _ ≤ 12 * (Dd / N) :=
            mul_le_mul_of_nonneg_left hInv_le (by norm_num)
      linarith [hBhalf, h12scale]
    have hlower : -(1000000000000000 : ℝ) * (Dd / N) ≤ s := by
      rw [show s = A0 + Ac + B0 / 2 + Bc / 2 + 16 / N + B0 * a0 by
        exact hs_split]
      have hBc_half_nonneg : 0 ≤ Bc / 2 :=
        div_nonneg hBc_nonneg (by norm_num)
      have hlinear_nonneg : 0 ≤ 16 / N := by positivity
      have hpos_terms : 0 ≤ A0 + Ac + Bc / 2 + 16 / N := by
        linarith [hA0_nonneg, hAc_nonneg, hBc_half_nonneg, hlinear_nonneg]
      linarith [hpos_terms, hBhalf_scale, hB0a_lower, hDoverN_nonneg]
    have hupper : s ≤ (1000000000000000 : ℝ) * (Dd / N) := by
      have hAc_scale : Ac ≤ 100000000000000 * (Dd / N) := hAc_le
      have hBc_scale : Bc / 2 ≤ 50000000000000 * (Dd / N) := by
        have hCscale : (100000000000000 : ℝ) / N ≤
            100000000000000 * (Dd / N) := by
          calc
            (100000000000000 : ℝ) / N =
                100000000000000 * (1 / N) := by ring
            _ ≤ 100000000000000 * (Dd / N) :=
              mul_le_mul_of_nonneg_left hInv_le (by norm_num)
        linarith [hBc_upperN, hCscale]
      have hA0_scale : A0 ≤ Dd / N := hA0_le
      have hlinear_scale : 16 / N ≤ 16 * (Dd / N) := by
        calc
          16 / N = 16 * (1 / N) := by ring
          _ ≤ 16 * (Dd / N) :=
            mul_le_mul_of_nonneg_left hInv_le (by norm_num)
      nlinarith [hAc_scale, hBc_scale, hA0_scale, hlinear_scale,
        hB0_nonpos, hB_split_nonpos]
    apply (abs_le).2
    constructor
    · calc
        -((1000000000000000 : ℝ) * (Dd / N)) =
            -(1000000000000000 : ℝ) * (Dd / N) := by ring
        _ ≤ s := hlower
    · exact hupper
  have hs_half : s ≤ 1 / 2 := hs_upper.trans (by norm_num)
  have hs_sq : s ^ 2 ≤
      ((1000000000000000 : ℝ) * (Dd / N)) ^ 2 := by
    rw [← sq_abs s]
    exact (sq_le_sq₀ (abs_nonneg s) (by positivity)).2 hs_abs
  have hDsq_le_N : Dd ^ 2 ≤ N := by
    have h := (div_le_iff₀ hNpos).mp (by
      simpa [x] using hxsmall : Dd ^ 2 / N ≤ 1 / (10 ^ 40 : ℝ))
    nlinarith
  have hs_correction : 2 * a0 * s ^ 2 ≤ (10 ^ 30 : ℝ) * x := by
    have h1 := mul_le_mul_of_nonneg_left hs_sq
      (show 0 ≤ 2 * a0 by positivity)
    have hDsq_overN : Dd ^ 2 / N ≤ 1 := by
      exact (div_le_iff₀ hNpos).2 (by simpa using hDsq_le_N)
    have hratio : (Dd / N) ^ 2 ≤ 1 / N := by
      calc
        (Dd / N) ^ 2 = (Dd ^ 2 / N) * (1 / N) := by
          field_simp [ne_of_gt hNpos]
        _ ≤ 1 * (1 / N) :=
          mul_le_mul_of_nonneg_right hDsq_overN (by positivity)
        _ = 1 / N := by ring
    have hcoef : 2 * a0 ≤ Dd ^ 2 := by
      have hcoef0 : 2 * a0 ≤ 2 * (Dd ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left ha0_le (by norm_num)
      have hsq : 0 ≤ Dd ^ 2 := sq_nonneg Dd
      calc
        2 * a0 ≤ 2 * (Dd ^ 2 / 4) := hcoef0
        _ = Dd ^ 2 / 2 := by ring
        _ ≤ Dd ^ 2 := by linarith
    calc
      2 * a0 * s ^ 2 ≤
          2 * a0 * ((1000000000000000 : ℝ) * (Dd / N)) ^ 2 := h1
      _ ≤ Dd ^ 2 *
          ((1000000000000000 : ℝ) * (Dd / N)) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hcoef
          (sq_nonneg (1000000000000000 * (Dd / N)))
      _ = ((10 ^ 30 : ℝ) * Dd ^ 2) * (Dd / N) ^ 2 := by
        norm_num
        ring
      _ ≤ ((10 ^ 30 : ℝ) * Dd ^ 2) * (1 / N) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (10 ^ 30 : ℝ) * x := by
        dsimp [x]
        field_simp [ne_of_gt hNpos]
  have hs_scalar : Real.exp s ≤ 1 + s + 2 * s ^ 2 :=
    mckayWormald_exp_le_one_add_self_add_two_sq hs_half
  let q0 : ℝ := a0 * Real.exp s
  have hq0_nonneg : 0 ≤ q0 := by
    dsimp [q0]
    positivity
  have hq0_upper : q0 ≤ a0 * (1 + s + 2 * s ^ 2) := by
    dsimp [q0]
    exact mul_le_mul_of_nonneg_left hs_scalar ha0.le
  have hq0_le_Dsq : q0 ≤ Dd ^ 2 := by
    have hs_one : s ≤ 1 / 100 := hs_upper
    have hexp : Real.exp s ≤ 51 / 50 := by
      have h := Real.abs_exp_sub_one_le (show |s| ≤ 1 by
        rw [abs_le]
        constructor <;> linarith [hs_lower, hs_upper])
      have h' : Real.exp s - 1 ≤ 2 * |s| :=
        (le_abs_self (Real.exp s - 1)).trans h
      have habs : |s| ≤ 1 / 100 := by
        rw [abs_le]
        constructor <;> linarith [hs_lower, hs_upper]
      linarith
    have hq := mul_le_mul_of_nonneg_left hexp ha0.le
    have hq_bound : a0 * (51 / 50 : ℝ) ≤
        (Dd ^ 2 / 4) * (51 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_right ha0_le (by norm_num)
    have htarget : (Dd ^ 2 / 4) * (51 / 50 : ℝ) ≤ Dd ^ 2 := by
      have hsq : 0 ≤ Dd ^ 2 := sq_nonneg Dd
      linarith
    calc
      q0 ≤ a0 * (51 / 50 : ℝ) := hq
      _ ≤ (Dd ^ 2 / 4) * (51 / 50 : ℝ) := hq_bound
      _ ≤ Dd ^ 2 := htarget
  have hq0_sqplus : q0 ^ 2 + q0 ≤ 2 * Dd ^ 4 := by
    have hsq : q0 ^ 2 ≤ (Dd ^ 2) ^ 2 :=
      (sq_le_sq₀ hq0_nonneg (by positivity)).2 hq0_le_Dsq
    have hDsq_one : (1 : ℝ) ≤ Dd ^ 2 := by
      nlinarith only [hD4]
    have hDsq_nonneg : 0 ≤ Dd ^ 2 := sq_nonneg Dd
    have hDsq_le_sq : Dd ^ 2 ≤ (Dd ^ 2) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hDsq_one hDsq_nonneg
      have h' : Dd ^ 2 ≤ Dd ^ 2 * Dd ^ 2 := by
        simpa only [one_mul] using h
      calc
        Dd ^ 2 ≤ Dd ^ 2 * Dd ^ 2 := h'
        _ = (Dd ^ 2) ^ 2 := by ring
    calc
      q0 ^ 2 + q0 ≤ (Dd ^ 2) ^ 2 + Dd ^ 2 :=
        add_le_add hsq hq0_le_Dsq
      _ ≤ (Dd ^ 2) ^ 2 + (Dd ^ 2) ^ 2 := by linarith
      _ = 2 * Dd ^ 4 := by ring
  have hDratio : Dd / (Dd - 1) ≤ 2 := by
    apply (div_le_iff₀ hDm1).2
    linarith [hD4]
  have hDfour : Dd ^ 4 / (N * Dd * (Dd - 1)) ≤ 2 * x := by
    calc
      Dd ^ 4 / (N * Dd * (Dd - 1)) =
          (Dd ^ 2 / N) * (Dd / (Dd - 1)) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hDpos, ne_of_gt hDm1]
      _ ≤ x * 2 := by
        exact mul_le_mul_of_nonneg_left hDratio hx
      _ = 2 * x := by ring
  have houter_correction :
      2 * eTotal * (q0 ^ 2 + q0) ≤ (400000000000000 : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left hq0_sqplus
      (show 0 ≤ 2 * eTotal by positivity)
    have hC : (0 : ℝ) ≤ 100000000000000 := by norm_num
    calc
      2 * eTotal * (q0 ^ 2 + q0) ≤
          2 * eTotal * (2 * Dd ^ 4) := hmul
      _ = (200000000000000 : ℝ) *
          (Dd ^ 4 / (N * Dd * (Dd - 1))) := by
        dsimp [eTotal, Bc, cOuter]
        ring
      _ ≤ (200000000000000 : ℝ) * (2 * x) :=
        mul_le_mul_of_nonneg_left hDfour (by norm_num)
      _ = (400000000000000 : ℝ) * x := by ring
  have hresidual :
      200 * x + Ac * a0 + (Bc / 2) * a0 + 16 / N * a0 +
          2 * a0 * s ^ 2 + 2 * eTotal * (q0 ^ 2 + q0) ≤
        (10 ^ 35 : ℝ) * x := by
    have hBc_half : (Bc / 2) * a0 ≤
        (100000000000000 : ℝ) * x := by
      calc
        (Bc / 2) * a0 = (Bc * a0) / 2 := by ring
        _ ≤ ((100000000000000 : ℝ) * x) / 2 :=
          div_le_div_of_nonneg_right hBc_a0 (by norm_num)
        _ ≤ (100000000000000 : ℝ) * x := by
          nlinarith only [hx]
    have hcoeff :
        (200 : ℝ) + 100000000000000 + 100000000000000 + 4 +
            10 ^ 30 + 400000000000000 ≤ 10 ^ 35 := by norm_num
    have hscaled := mul_le_mul_of_nonneg_right hcoeff hx
    calc
      200 * x + Ac * a0 + (Bc / 2) * a0 + 16 / N * a0 +
          2 * a0 * s ^ 2 + 2 * eTotal * (q0 ^ 2 + q0) ≤
          (200 + 100000000000000 + 100000000000000 + 4 +
            10 ^ 30 + 400000000000000) * x := by
        linarith only [hAc_a0, hBc_half, ha0_linear, hs_correction,
          houter_correction, hx]
      _ ≤ (10 ^ 35 : ℝ) * x := hscaled
  have hE_split :
      Q + aLoop + 200 * x - cTotal * a0 ^ 2 + a0 * (1 + s) =
        (Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 +
          (B0 / 2) * a0 ^ 2) +
          (200 * x + Ac * a0 + (Bc / 2) * a0 + 16 / N * a0) := by
    dsimp [s, bTotal, cTotal, eTotal]
    rw [hA_split, hB_split]
    ring
  have hmain_exp :
      Q + aLoop + 200 * x - cTotal * a0 ^ 2 + q0 +
          2 * eTotal * (q0 ^ 2 + q0) ≤
        -mckayWormaldRegularMomentExponent n (degree) +
          (10 ^ 35 : ℝ) * x := by
    calc
      Q + aLoop + 200 * x - cTotal * a0 ^ 2 + q0 +
            2 * eTotal * (q0 ^ 2 + q0) ≤
          (Q + aLoop + 200 * x - cTotal * a0 ^ 2 +
            a0 * (1 + s)) + 2 * a0 * s ^ 2 +
            2 * eTotal * (q0 ^ 2 + q0) := by
        linarith only [hq0_upper]
      _ = (Q + a0 + aLoop + A0 * a0 + (B0 / 2) * a0 +
            (B0 / 2) * a0 ^ 2) +
          (200 * x + Ac * a0 + (Bc / 2) * a0 + 16 / N * a0 +
            2 * a0 * s ^ 2 + 2 * eTotal * (q0 ^ 2 + q0)) := by
        rw [hE_split]
        ring
      _ ≤ -mckayWormaldRegularMomentExponent n (degree) +
          (10 ^ 35 : ℝ) * x := by
        linarith only [hbaseline_le, hresidual]
  exact hmain_exp

set_option maxHeartbeats 2400000 in
/-- At fixed `n` and degree, under explicit size conditions,
`mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope ≤ exp (-E + 10^40 d² / n)`. -/
lemma mckayWormald_fixed_n_upperPaperScaleOuterEnvelope_paper_bound
    {n degree : ℕ}
    (hn : 0 < n) (hd : 4 ≤ degree)
    (hL : mckayWormaldN1 n degree < Fintype.card (Fin n × Fin degree) + 1)
    (hD : mckayWormaldN2 n degree < Fintype.card (Fin n × Fin n) + 1)
    (hT : mckayWormaldN3 n degree < Fintype.card (Fin n × Fin n) + 1)
    (hquad : 1024 * (degree : ℝ) ^ 2 ≤ (n : ℝ))
    (hfull : 10240 * (mckayWormaldN2 n degree + degree + 2) ≤ n)
    (hwindow : ∀ K : ℝ, 0 < K →
      K ≤ ((mckayWormaldN2 n degree + 1 : ℕ) : ℝ) →
      200000000000000 *
          (((degree : ℝ) ^ 2 + K) /
            ((n : ℝ) * (degree : ℝ) * ((degree : ℝ) - 1))) ≤ 1 / 4)
    (hinnerCut : 4 / ((n : ℝ) * (degree : ℝ)) *
        ((mckayWormaldN1 n degree : ℝ) : ℝ) ^ 2 ≤ 1)
    (houterCut : (50000000000000 : ℝ) /
        ((n : ℝ) * (degree : ℝ) * ((degree : ℝ) - 1)) *
        ((mckayWormaldN2 n degree : ℝ) : ℝ) ^ 2 ≤ 1)
    (hsmall_degree : (degree : ℝ) / (n : ℝ) ≤ 1 / (10 ^ 20 : ℝ))
    (hsmall_sq : (degree : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (10 ^ 40 : ℝ))
    (hsmall_inv : ((n : ℝ))⁻¹ ≤ 1 / (10 ^ 30 : ℝ))
    (hrect : ∀ a ≤ mckayWormaldN1 n degree,
      ∀ b ≤ mckayWormaldN2 n degree,
      ∀ c ≤ mckayWormaldN3 n degree,
        mckayWormaldLSwitchingCollisionCoefficient degree <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          n * degree ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient degree ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hL hD hT ≤
      Real.exp (-mckayWormaldRegularMomentExponent n degree +
        (10 ^ 40 : ℝ) * ((degree : ℝ) ^ 2 / (n : ℝ))) := by
  let N : ℝ := (n : ℝ)
  let Dd : ℝ := (degree : ℝ)
  let K : ℕ := mckayWormaldN2 n degree
  let x : ℝ := Dd ^ 2 / N
  let a0 : ℝ := (Dd - 1) ^ 2 / 4
  let aLoop : ℝ := (Dd - 1) / 2
  let cOuter : ℝ := 100000000000000
  let Q : ℝ := mckayWormaldTripleMainScale n degree
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD4 : 4 ≤ Dd := by
    dsimp [Dd]
    exact_mod_cast hd
  have hDpos : 0 < Dd := by linarith
  have hDm1 : 0 < Dd - 1 := by linarith
  have hNDpos : 0 < N * Dd := mul_pos hNpos hDpos
  have hNDm1pos : 0 < N * Dd * (Dd - 1) := mul_pos hNDpos hDm1
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have ha0 : 0 < a0 := by
    dsimp [a0]
    positivity
  have ha0_le : a0 ≤ Dd ^ 2 / 4 := by
    dsimp [a0]
    have hsq : (Dd - 1) ^ 2 ≤ Dd ^ 2 := by
      exact (sq_le_sq₀ (by linarith only [hD4]) (by positivity)).2
        (by linarith only [hD4])
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  have haLoop : 0 ≤ aLoop := by
    dsimp [aLoop]
    linarith
  have hxsmall : x ≤ 1 / (10 ^ 40 : ℝ) := by
    simpa [x, N, Dd] using hsmall_sq
  have hdegree_small : Dd / N ≤ 1 / (10 ^ 20 : ℝ) := by
    simpa [N, Dd] using hsmall_degree
  have hinv_small : 1 / N ≤ 1 / (10 ^ 30 : ℝ) := by
    simpa [N, one_div] using hsmall_inv
  have hDoverN : Dd / N ≤ 1 / 10240 := by
    exact hdegree_small.trans (by norm_num)
  have hfullR : 10240 * ((K : ℝ) + Dd + 2) ≤ N := by
    have h := hfull
    dsimp [K, N, Dd]
    exact_mod_cast h
  have hquadR : 1024 * Dd ^ 2 ≤ N := by
    simpa [N, Dd] using hquad
  have hcutInnerR : 4 / (N * Dd) *
      ((mckayWormaldN1 n degree : ℝ) ^ 2) ≤ 1 := by
    simpa [N, Dd] using hinnerCut
  have houterCutR : (50000000000000 : ℝ) /
      (N * Dd * (Dd - 1)) * (K : ℝ) ^ 2 ≤ 1 := by
    simpa [N, Dd, K] using houterCut
  have hinner : ∀ m ≤ K,
      mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT m ≤
        Real.exp (Q + aLoop + 200 * x + 16 * ((m : ℝ) / N)) := by
    intro m hm
    have hmD : m ≤ mckayWormaldN2 n degree := by
      simpa [K] using hm
    have hmR : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm
    have hdeltaoverN : (m : ℝ) / N ≤ 1 / 10240 := by
      apply (div_le_iff₀ hNpos).2
      nlinarith [hfullR]
    have hi := mckayWormald_fixedRectangle_upperInnerEnvelope_le_exp
      (n := n) (d := degree) (L := mckayWormaldN1 n degree)
      (D := mckayWormaldN2 n degree) (T := mckayWormaldN3 n degree)
      (delta := m) hn hd hL hD hT hmD hrect hDoverN hdeltaoverN hcutInnerR
    simpa [Q, aLoop, x, N, Dd] using hi
  let A : ℝ :=
    (Dd ^ 2 - 4 * Dd + 2) / (N * Dd) +
      cOuter * (Dd ^ 2 / (N * Dd * (Dd - 1)))
  let B : ℝ :=
    8 / (N * Dd) - 16 * (Dd - 2) / (N * Dd * (Dd - 1)) +
      cOuter / (N * Dd * (Dd - 1))
  let A0 : ℝ := (Dd ^ 2 - 4 * Dd + 2) / (N * Dd)
  let Ac : ℝ := cOuter * (Dd ^ 2 / (N * Dd * (Dd - 1)))
  let B0 : ℝ := 8 / (N * Dd) - 16 * (Dd - 2) /
    (N * Dd * (Dd - 1))
  let Bc : ℝ := cOuter / (N * Dd * (Dd - 1))
  let bTotal : ℝ := A + B / 2 + 16 / N
  let cTotal : ℝ := B0 / 2
  let eTotal : ℝ := Bc / 2
  have hB_split : B = B0 + Bc := by rfl
  have hB0_nonpos : B0 ≤ 0 := by
    have hnum : 8 * (Dd - 1) - 16 * (Dd - 2) ≤ 0 := by
      nlinarith [hD4]
    have hfrac : (8 * (Dd - 1) - 16 * (Dd - 2)) /
        (N * Dd * (Dd - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hNDm1pos.le
    calc
      B0 = (8 * (Dd - 1) - 16 * (Dd - 2)) /
          (N * Dd * (Dd - 1)) := by
        dsimp [B0]
        field_simp [ne_of_gt hNpos, ne_of_gt hDpos, ne_of_gt hDm1]
      _ ≤ 0 := hfrac
  let s : ℝ := bTotal + 2 * cTotal * a0
  let q0 : ℝ := a0 * Real.exp s
  have hmain_exp :
      Q + aLoop + 200 * x - cTotal * a0 ^ 2 + q0 +
          2 * eTotal * (q0 ^ 2 + q0) ≤
        -mckayWormaldRegularMomentExponent n degree +
          (10 ^ 35 : ℝ) * x := by
    simpa [N, Dd, x, a0, aLoop, cOuter, Q, A, B, A0, Ac, B0, Bc,
      bTotal, cTotal, eTotal, s, q0] using
      (mckayWormald_fixed_n_upperPaperScaleOuterEnvelope_main_exponent_bound
        (n := n) (degree := degree) hn hd hsmall_degree hsmall_sq hsmall_inv)
  have hinner_cutoff_moment : eTotal * (K : ℝ) ^ 2 ≤ 1 := by
    dsimp [eTotal, Bc]
    calc
      (100000000000000 : ℝ) / (N * Dd * (Dd - 1)) / 2 *
          (K : ℝ) ^ 2 =
        (50000000000000 : ℝ) / (N * Dd * (Dd - 1)) *
          (K : ℝ) ^ 2 := by ring
      _ ≤ 1 := by simpa using houterCutR
  have hcTotal : cTotal ≤ 0 := by
    dsimp [cTotal]
    exact div_nonpos_of_nonpos_of_nonneg hB0_nonpos (by norm_num)
  have heTotal : 0 ≤ eTotal := by
    dsimp [eTotal]
    positivity
  have hmoment :=
    mckayWormald_factorial_exponential_positive_quadratic_moment_upper
      a0 bTotal cTotal eTotal K ha0.le hcTotal heTotal hinner_cutoff_moment
  have hmoment' :
      (∑ m ∈ Finset.range (K + 1),
        a0 ^ m / (Nat.factorial m : ℝ) *
          Real.exp (bTotal * (m : ℝ) +
            (cTotal + eTotal) * (m : ℝ) ^ 2)) ≤
        Real.exp (-cTotal * a0 ^ 2 + q0 +
          2 * eTotal * (q0 ^ 2 + q0)) := by
    simpa [q0, s] using hmoment
  have hterm : ∀ m ≤ K,
      (∏ j ∈ Finset.range m,
        mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
          100000000000000) *
          mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT m ≤
        a0 ^ m / (Nat.factorial m : ℝ) *
          Real.exp (Q + aLoop + 200 * x + bTotal * (m : ℝ) +
            (cTotal + eTotal) * (m : ℝ) ^ 2) := by
    intro m hm
    have hKN : ∀ j < m, 10240 * ((j + 1 : ℕ) : ℝ) ≤ N := by
      intro j hj
      have hjK : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show j + 1 ≤ K by omega)
      have hstep : 10240 * ((j + 1 : ℕ) : ℝ) ≤ 10240 * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hjK (by norm_num)
      have hpad : 10240 * (K : ℝ) ≤
          10240 * ((K : ℝ) + Dd + 2) := by
        have hnonneg : 0 ≤ Dd + 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      exact hstep.trans (hpad.trans hfullR)
    have hwindow_m : ∀ j < m,
        200000000000000 *
            (((degree : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
              ((n : ℝ) * (degree : ℝ) * ((degree : ℝ) - 1))) ≤ 1 / 4 := by
      intro j hj
      exact hwindow ((j + 1 : ℕ) : ℝ) (by positivity)
        (by exact_mod_cast (show j + 1 ≤ mckayWormaldN2 n (degree) + 1 by omega))
    have hfactor_nonneg : ∀ j < m,
        0 ≤ mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
          100000000000000 := by
      intro j hj
      have hp := mckayWormaldRegularPaperScale_adjacent_factor_pos
        (N := N) (D := Dd) (K := ((j + 1 : ℕ) : ℝ)) hNpos hD4
        (by positivity) hquadR (hKN j hj) (hwindow_m j hj)
      simpa [mckayWormaldRegularPaperScaleAdjacentFactor, N, Dd,
        sub_eq_add_neg] using hp.2.le
    have hPnonneg : 0 ≤ ∏ j ∈ Finset.range m,
        mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
          100000000000000 := by
      apply Finset.prod_nonneg
      intro j hj
      exact hfactor_nonneg j (Finset.mem_range.mp hj)
    have hp := mckayWormaldRegularPaperScale_prefix_product_log_linearization
      (n := n) (d := degree) (m := m) (c := cOuter) hn hd hquadR
      hKN hwindow_m (by dsimp [cOuter]; norm_num)
    have hpref :
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
            100000000000000) /
          (a0 ^ m / (Nat.factorial m : ℝ)) ≤
        Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2) := by
      have hsum :
          (∑ j ∈ Finset.range m, (
            mckayWormaldRegularLemma44RelativeCorrection n (degree) (j + 1) +
              cOuter * (((degree : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
                ((n : ℝ) * (degree : ℝ) * ((degree : ℝ) - 1))))) =
            (A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2 := by
        simpa [A, B, cOuter, N, Dd] using
          (mckayWormaldRegularPaperScale_cumulative_correction_eq_quadratic
            (n := n) (d := degree) (k := m) hn (by omega) cOuter)
      calc
        (∏ j ∈ Finset.range m,
            mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
              100000000000000) /
            (a0 ^ m / (Nat.factorial m : ℝ)) ≤
            Real.exp (∑ j ∈ Finset.range m, (
              mckayWormaldRegularLemma44RelativeCorrection n (degree) (j + 1) +
                cOuter * (((degree : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ)) /
                  ((n : ℝ) * (degree : ℝ) * ((degree : ℝ) - 1))))) := by
          simpa [a0, cOuter, N, Dd] using hp.2
        _ = Real.exp ((A + B / 2) * (m : ℝ) +
            (B / 2) * (m : ℝ) ^ 2) := by rw [hsum]
    have hbase_pos : 0 < a0 ^ m / (Nat.factorial m : ℝ) := by
      positivity
    have hPbound :
        (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
            100000000000000) ≤
          (a0 ^ m / (Nat.factorial m : ℝ)) *
            Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hpref hbase_pos.le
      calc
        _ = (a0 ^ m / (Nat.factorial m : ℝ)) *
            ((∏ j ∈ Finset.range m,
              mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
                100000000000000) /
              (a0 ^ m / (Nat.factorial m : ℝ))) := by
          field_simp [ne_of_gt hbase_pos]
        _ ≤ _ := hmul
    have hi := hinner m hm
    calc
      _ ≤ (∏ j ∈ Finset.range m,
          mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
            100000000000000) *
          Real.exp (Q + aLoop + 200 * x + 16 * ((m : ℝ) / N)) :=
        mul_le_mul_of_nonneg_left hi hPnonneg
      _ ≤ ((a0 ^ m / (Nat.factorial m : ℝ)) *
          Real.exp ((A + B / 2) * (m : ℝ) + (B / 2) * (m : ℝ) ^ 2)) *
          Real.exp (Q + aLoop + 200 * x + 16 * ((m : ℝ) / N)) :=
        mul_le_mul_of_nonneg_right hPbound (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        dsimp [bTotal, cTotal, eTotal]
        rw [hB_split]
        ring_nf
  have hfold :
      mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hL hD hT ≤
        Real.exp (Q + aLoop + 200 * x) *
          Real.exp (-cTotal * a0 ^ 2 + q0 +
            2 * eTotal * (q0 ^ 2 + q0)) := by
    have hterms := Finset.sum_le_sum (s := Finset.range (K + 1))
      (fun m hm => hterm m (by
        have := Finset.mem_range.mp hm
        omega))
    have hfactor :
        (∑ m ∈ Finset.range (K + 1),
          a0 ^ m / (Nat.factorial m : ℝ) *
            Real.exp (Q + aLoop + 200 * x + bTotal * (m : ℝ) +
              (cTotal + eTotal) * (m : ℝ) ^ 2)) =
          Real.exp (Q + aLoop + 200 * x) *
            (∑ m ∈ Finset.range (K + 1),
              a0 ^ m / (Nat.factorial m : ℝ) *
                Real.exp (bTotal * (m : ℝ) +
                  (cTotal + eTotal) * (m : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have harg :
          Q + aLoop + 200 * x + bTotal * (m : ℝ) +
              (cTotal + eTotal) * (m : ℝ) ^ 2 =
            (Q + aLoop + 200 * x) +
              (bTotal * (m : ℝ) + (cTotal + eTotal) * (m : ℝ) ^ 2) := by
        ring
      calc
        a0 ^ m / (Nat.factorial m : ℝ) *
              Real.exp (Q + aLoop + 200 * x + bTotal * (m : ℝ) +
                (cTotal + eTotal) * (m : ℝ) ^ 2) =
            a0 ^ m / (Nat.factorial m : ℝ) *
              Real.exp ((Q + aLoop + 200 * x) +
                (bTotal * (m : ℝ) + (cTotal + eTotal) * (m : ℝ) ^ 2)) := by
          rw [harg]
        _ = a0 ^ m / (Nat.factorial m : ℝ) *
              (Real.exp (Q + aLoop + 200 * x) *
                Real.exp (bTotal * (m : ℝ) +
                  (cTotal + eTotal) * (m : ℝ) ^ 2)) := by
          rw [Real.exp_add]
        _ = Real.exp (Q + aLoop + 200 * x) *
              (a0 ^ m / (Nat.factorial m : ℝ) *
                Real.exp (bTotal * (m : ℝ) +
                  (cTotal + eTotal) * (m : ℝ) ^ 2)) := by ring
    have hfoldK :
        (∑ m ∈ Finset.range (K + 1),
          (∏ j ∈ Finset.range m,
            mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
              100000000000000) *
            mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT m) ≤
        Real.exp (Q + aLoop + 200 * x) *
          Real.exp (-cTotal * a0 ^ 2 + q0 +
            2 * eTotal * (q0 ^ 2 + q0)) := by
      calc
        (∑ m ∈ Finset.range (K + 1),
            (∏ j ∈ Finset.range m,
              mckayWormaldRegularPaperScaleAdjacentFactor n (degree) j
                100000000000000) *
              mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT m) ≤
            (∑ m ∈ Finset.range (K + 1),
              a0 ^ m / (Nat.factorial m : ℝ) *
                Real.exp (Q + aLoop + 200 * x + bTotal * (m : ℝ) +
                  (cTotal + eTotal) * (m : ℝ) ^ 2)) := hterms
        _ = Real.exp (Q + aLoop + 200 * x) *
            (∑ m ∈ Finset.range (K + 1),
              a0 ^ m / (Nat.factorial m : ℝ) *
                Real.exp (bTotal * (m : ℝ) +
                  (cTotal + eTotal) * (m : ℝ) ^ 2)) := hfactor
        _ ≤ Real.exp (Q + aLoop + 200 * x) *
            Real.exp (-cTotal * a0 ^ 2 + q0 +
              2 * eTotal * (q0 ^ 2 + q0)) :=
          mul_le_mul_of_nonneg_left hmoment' (Real.exp_nonneg _)
    unfold mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope
    simpa [K, cOuter] using hfoldK
  calc
    mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hL hD hT ≤
        Real.exp (Q + aLoop + 200 * x) *
          Real.exp (-cTotal * a0 ^ 2 + q0 +
            2 * eTotal * (q0 ^ 2 + q0)) := hfold
    _ = Real.exp (Q + aLoop + 200 * x - cTotal * a0 ^ 2 + q0 +
          2 * eTotal * (q0 ^ 2 + q0)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-mckayWormaldRegularMomentExponent n (degree) +
          (10 ^ 40 : ℝ) * x) := by
      apply Real.exp_le_exp.2
      nlinarith [hmain_exp, hx]
    _ = Real.exp (-mckayWormaldRegularMomentExponent n (degree) +
          (10 ^ 40 : ℝ) * ((degree : ℝ) ^ 2 / (n : ℝ))) := by
      congr 2


set_option maxHeartbeats 2400000 in
/-- The upper half of McKay–Wormald Eq. (5): for `4 ≤ d(n) = o(√n)` with `n d` even, there is
`C ≥ 0` such that the upper envelope `mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope`
for the cutoff rectangle is eventually at most `exp (-E + C d² / n)`, where `E` is the regular
moment exponent. -/
theorem mckayWormaldSelectors_eventually_upperPaperScaleOuterEnvelope_paper_bound
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ hL : mckayWormaldN1 n (d n) <
            Fintype.card (Fin n × Fin (d n)) + 1,
        ∃ hD : mckayWormaldN2 n (d n) <
            Fintype.card (Fin n × Fin n) + 1,
        ∃ hT : mckayWormaldN3 n (d n) <
            Fintype.card (Fin n × Fin n) + 1,
          mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hL hD hT ≤
            Real.exp (-mckayWormaldRegularMomentExponent n (d n) +
              C * ((d n : ℝ) ^ 2 / (n : ℝ))) := by
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  have hfull := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hwindow := mckayWormaldSelectors_eventually_paperScale_error_window d hd hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible d hd hN hdegree
  have hinnerCut := mckayWormaldSelectors_eventually_upper_inner_quadratic_cutoff
    d hd hdegree
  have houterCut := mckayWormaldSelectors_eventually_upper_outer_quadratic_cutoff
    d hd hdegree
  have hdegree_n := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hdegree_sq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall_degree : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) / (n : ℝ) ≤ 1 / (10 ^ 20 : ℝ) :=
    ((tendsto_order.1 hdegree_n).2 _ (by norm_num)).mono fun n hn => hn.le
  have hsmall_sq : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (10 ^ 40 : ℝ) :=
    ((tendsto_order.1 hdegree_sq).2 _ (by norm_num)).mono fun n hn => hn.le
  have hsmall_inv : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ))⁻¹ ≤ 1 / (10 ^ 30 : ℝ) :=
    ((tendsto_order.1 hinv).2 _ (by norm_num)).mono fun n hn => hn.le
  refine ⟨10 ^ 40, by norm_num, ?_⟩
  filter_upwards [hquad, hfull, hwindow, hadm, hinnerCut, houterCut,
    hsmall_degree, hsmall_sq, hsmall_inv, hd,
    eventually_gt_atTop (0 : ℕ)] with
    n hquad hfull hwindow hadm hinnerCut houterCut hsmall_degree hsmall_sq
      hsmall_inv hdn hn
  rcases hadm with ⟨hL, hD, hT, hconditions, _⟩
  refine ⟨hL, hD, hT, ?_⟩
  have hrect : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldLSwitchingCollisionCoefficient (d n) <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a ha b hb c hc
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  exact mckayWormald_fixed_n_upperPaperScaleOuterEnvelope_paper_bound
    (n := n) (degree := d n)
    hn hdn hL hD hT hquad hfull hwindow hinnerCut houterCut
    hsmall_degree hsmall_sq hsmall_inv hrect
set_option maxHeartbeats 1800000 in
/-- `mckayWormald_fixedRectangle_upperInnerEnvelope` is nonnegative at every fixed `δ`. -/
lemma mckayWormald_fixedRectangle_upperInnerEnvelope_nonneg
    {n d L D T delta : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hrectL : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    0 ≤ mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT delta := by
  unfold mckayWormald_fixedRectangle_upperInnerEnvelope
  apply mul_nonneg (Real.exp_pos _).le
  apply Finset.sum_nonneg
  intro ell hell
  apply mul_nonneg
  · have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 1 ≤ d by omega)
      linarith
    positivity
  · apply Finset.prod_nonneg
    intro j hj
    have hjell : j < ell := Finset.mem_range.mp hj
    have hjL : j + 1 ≤ L := by
      have hell_le : ell ≤ L := by
        have := Finset.mem_range.mp hell
        omega
      omega
    have hrect := hrectL (j + 1) hjL delta hdelta 0 (Nat.zero_le _)
    have hRpos : 0 < mckayWormaldLSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          (j + 1) delta 0) := by
      exact lt_of_le_of_lt (Nat.zero_le _) hrect.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) delta 0) : ℝ) := by
      exact_mod_cast hRpos
    have hnumer :
        0 ≤ ((2 * (j + 1) + 4 * delta +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) := by
      positivity
    have hq :
        0 ≤ 2 * (((2 * (j + 1) + 4 * delta +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) delta 0) : ℝ)) := by
      exact mul_nonneg (by positivity) (div_nonneg hnumer hRreal.le)
    linarith

set_option maxHeartbeats 1200000 in
/-- Bounding each fixed-`δ` term of the factorized class sum by an upper bound gives an upper
bound by the weighted sum of these bounds. -/
lemma mckayWormald_fixedRectangle_factorized_fold_le_upperOuter
    {L D T : ℕ}
    (card : ℕ → ℕ → ℕ → ℝ)
    (hpos : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T, 0 < card a b c)
    (upper : ℕ → ℝ)
    (hinner : ∀ delta ≤ D,
      (∑ ell ∈ Finset.range (L + 1),
        (card ell delta 0 / card 0 delta 0) *
          (∑ t ∈ Finset.range (T + 1),
            card ell delta t / card ell delta 0)) ≤ upper delta) :
    (∑ delta ∈ Finset.range (D + 1),
      (card 0 delta 0 / card 0 0 0) *
        (∑ ell ∈ Finset.range (L + 1),
          (card ell delta 0 / card 0 delta 0) *
            (∑ t ∈ Finset.range (T + 1),
              card ell delta t / card ell delta 0))) ≤
      ∑ delta ∈ Finset.range (D + 1),
        (card 0 delta 0 / card 0 0 0) * upper delta := by
  apply Finset.sum_le_sum
  intro delta hdelta_mem
  have hdelta : delta ≤ D := by
    have := Finset.mem_range.mp hdelta_mem
    omega
  have hmass : 0 ≤ card 0 delta 0 / card 0 0 0 := by
    exact div_nonneg
      (le_of_lt (hpos 0 (by omega) delta hdelta 0 (by omega)))
      (le_of_lt (hpos 0 (by omega) 0 (by omega) 0 (by omega)))
  exact mul_le_mul_of_nonneg_left (hinner delta hdelta) hmass

set_option maxHeartbeats 1200000 in
/-- The fixed-`δ` factorization: `∑_ℓ ∑_t |C(ℓ, δ, t)| / |C(0, 0, 0)|` equals
`|C(0, δ, 0)| / |C(0, 0, 0)|` times `∑_ℓ ∑_t |C(ℓ, δ, t)| / |C(0, δ, 0)|`. -/
lemma mckayWormald_fixedDelta_class_ratio_sum_eq_factorized_inner
    {L D T : ℕ}
    (card : ℕ → ℕ → ℕ → ℝ)
    (hpos : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T, 0 < card a b c) :
    ∀ delta ≤ D,
      (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0) =
        ∑ ell ∈ Finset.range (L + 1),
          (card ell delta 0 / card 0 delta 0) *
            (∑ t ∈ Finset.range (T + 1),
              card ell delta t / card ell delta 0) := by
  intro delta hdelta
  have hdelta0 : 0 < card 0 delta 0 := hpos 0 (by omega) delta hdelta 0 (by omega)
  have hell0 : ∀ ell ≤ L, 0 < card ell delta 0 := by
    intro ell hell
    exact hpos ell hell delta hdelta 0 (by omega)
  calc
    (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0) =
        ∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1),
            (card ell delta 0 / card 0 delta 0) *
              (card ell delta t / card ell delta 0) := by
      apply Finset.sum_congr rfl
      intro ell hell_mem
      apply Finset.sum_congr rfl
      intro t ht_mem
      have hell : ell ≤ L := by
        have := Finset.mem_range.mp hell_mem
        omega
      have hmass : 0 < card ell delta 0 := hell0 ell hell
      field_simp [ne_of_gt hdelta0, ne_of_gt hmass]
    _ = ∑ ell ∈ Finset.range (L + 1),
          (card ell delta 0 / card 0 delta 0) *
            (∑ t ∈ Finset.range (T + 1),
              card ell delta t / card ell delta 0) := by
      apply Finset.sum_congr rfl
      intro ell hell_mem
      simp only [Finset.mul_sum]

set_option maxHeartbeats 1200000 in
/-- Bounding each fixed-`δ` term of the factorized class sum from below gives a lower bound by the
weighted sum of these bounds. -/
lemma mckayWormald_fixedRectangle_lowerOuter_le_factorized_fold
    {L D T : ℕ}
    (card : ℕ → ℕ → ℕ → ℝ)
    (hpos : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T, 0 < card a b c)
    (lower : ℕ → ℝ)
    (hinner : ∀ delta ≤ D,
      lower delta ≤
        ∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0) :
    (∑ delta ∈ Finset.range (D + 1),
      (card 0 delta 0 / card 0 0 0) * lower delta) ≤
      ∑ delta ∈ Finset.range (D + 1),
        (card 0 delta 0 / card 0 0 0) *
          (∑ ell ∈ Finset.range (L + 1),
            (card ell delta 0 / card 0 delta 0) *
              (∑ t ∈ Finset.range (T + 1),
                card ell delta t / card ell delta 0)) := by
  apply Finset.sum_le_sum
  intro delta hdelta_mem
  have hdelta : delta ≤ D := by
    have := Finset.mem_range.mp hdelta_mem
    omega
  have hmass : 0 ≤ card 0 delta 0 / card 0 0 0 := by
    exact div_nonneg
      (le_of_lt (hpos 0 (by omega) delta hdelta 0 (by omega)))
      (le_of_lt (hpos 0 (by omega) 0 (by omega) 0 (by omega)))
  calc
    (card 0 delta 0 / card 0 0 0) * lower delta ≤
        (card 0 delta 0 / card 0 0 0) *
          (∑ ell ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0) :=
      mul_le_mul_of_nonneg_left (hinner delta hdelta) hmass
    _ = (card 0 delta 0 / card 0 0 0) *
          (∑ ell ∈ Finset.range (L + 1),
            (card ell delta 0 / card 0 delta 0) *
              (∑ t ∈ Finset.range (T + 1),
                card ell delta t / card ell delta 0)) := by
      rw [mckayWormald_fixedDelta_class_ratio_sum_eq_factorized_inner
        card hpos delta hdelta]

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the cutoff class mass is at least
`mckayWormald_fixedRectangle_lowerOuterEnvelope` for the cutoff rectangle. The factorization of
`mckayWormaldSelectors_eventually_selectorClassRatioSum_eq_fixedDelta_folds` supplies the
right-hand side, and the fixed-`δ` lower bounds hold for the same rectangle. -/
theorem mckayWormaldSelectors_eventually_selectorClassRatioSum_ge_fixedRectangle_lowerEnvelope
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        mckayWormald_fixedRectangle_lowerOuterEnvelope hL hD hT ≤
          mckayWormaldSelectorClassRatioSum n (d n) := by
  have hselector :=
    mckayWormaldSelectors_eventually_selectorClassRatioSum_eq_fixedDelta_folds
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have htriple_scale : ∀ᶠ n : ℕ in atTop,
      mckayWormaldTripleMainScale n (d n) /
        ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    exact mckayWormaldSelectors_triple_main_scale_div_N3_add_two_le_half
      hn hdn hNn
  filter_upwards [hselector, hadm, hscale, htriple_scale, hd] with
    n hselector hadm hscale htriple_scale hdn
  rcases hselector with ⟨hL, hD, hT, hclasses, hselector⟩
  rcases hadm with ⟨hL₂, hD₂, hT₂, hconditions, hC⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  let card : ℕ → ℕ → ℕ → ℝ := fun ell delta t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ)
  have hclasspos : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) := by
    intro a ha b hb c hc
    exact hclasses a ha b hb c hc
  have hpos : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n), 0 < card a b c := by
    intro a ha b hb c hc
    dsimp [card]
    exact_mod_cast hclasspos a ha b hb c hc
  have hrectL : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldLSwitchingCollisionCoefficient (d n) <
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          2 * mckayWormaldLSwitchingCollisionCoefficient (d n) ≤
            mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    simpa using ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  have hrectT : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n),
        mckayWormaldTSwitchingCollisionCoefficient (d n) <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
          n * d n ≤ 2 *
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) := by
    intro a ha b hb c hc
    have hcond := hconditions a (by omega) b (by omega) c (by omega)
    simpa using ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
  have hkappa : 0 ≤ mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
      (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
      (mckayWormaldN3 n (d n)) := by
    have hfloor : 0 < mckayWormaldFixedRectangleResidualFloor n (d n)
        (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
        (mckayWormaldN3 n (d n)) := by
      have hC' := hC
      exact lt_of_le_of_lt (Nat.zero_le _) hC'
    have hfloor_real : (0 : ℝ) <
        (mckayWormaldFixedRectangleResidualFloor n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) : ℝ) := by
      exact_mod_cast hfloor
    have hd1 : (0 : ℝ) < (d n : ℝ) - 1 := by
      have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    have hd2 : (0 : ℝ) < (d n : ℝ) - 2 := by
      have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    dsimp [mckayWormaldFixedRectangleTripleLowerCorrection]
    positivity
  have hfactor_le :
      1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) ≤ 1 := by
    linarith
  have hmain_nonneg : 0 ≤ mckayWormaldTripleMainScale n (d n) := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have hprod :
      mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n))) ≤
        mckayWormaldTripleMainScale n (d n) := by
    calc
      _ ≤ mckayWormaldTripleMainScale n (d n) * 1 :=
        mul_le_mul_of_nonneg_left hfactor_le hmain_nonneg
      _ = _ := by ring
  have hden : (0 : ℝ) <
      ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) := by positivity
  have hquot :
      (mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)))) /
          ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤
        mckayWormaldTripleMainScale n (d n) /
          ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hprod hden.le
  have hcorrected_scale := hquot.trans htriple_scale
  have hinner : ∀ delta ≤ mckayWormaldN2 n (d n),
      mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta ≤
        ∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
          ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
    intro delta hdelta
    have hfinite :=
      mckayWormald_fixedRectangle_ell_t_class_ratio_sum_ge_raw_correction
        hdn hL hD hT hdelta hclasspos hrectL hrectT hC hscale hcorrected_scale
    change
      (Real.exp (mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)))) -
        2 * (mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)))) ^
          (mckayWormaldN3 n (d n) + 1) /
        (Nat.factorial (mckayWormaldN3 n (d n) + 1) : ℝ)) *
        (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
          (((d n : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell,
              (1 - 2 *
                (mckayWormaldLSwitchingReverseError
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    (j + 1) delta 0) : ℝ) /
                (((d n : ℝ) - 1) *
                  (mckayWormaldLSwitchingResidual
                    (mckayWormaldFixedRectangleClassIndex hL hD hT
                      (j + 1) delta 0) : ℝ) ^ 2)))) ≤
        _
    exact hfinite
  have houter :=
    mckayWormald_fixedRectangle_lowerOuter_le_factorized_fold card hpos
      (fun delta => mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta)
      hinner
  have houter' :
      mckayWormald_fixedRectangle_lowerOuterEnvelope hL hD hT ≤
        ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          (card 0 delta 0 / card 0 0 0) *
            (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              (card ell delta 0 / card 0 delta 0) *
                (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                  card ell delta t / card ell delta 0)) := by
    change
      (∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
        (card 0 delta 0 / card 0 0 0) *
          mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta) ≤ _
    exact houter
  calc
    mckayWormald_fixedRectangle_lowerOuterEnvelope hL hD hT ≤
        ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          (card 0 delta 0 / card 0 0 0) *
            (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              (card ell delta 0 / card 0 delta 0) *
                (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                  card ell delta t / card ell delta 0)) := houter'
    _ = mckayWormaldSelectorClassRatioSum n (d n) := hselector.symm

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the cutoff class mass is at least
`mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope`. The sign condition on the triple
correction makes the lower fixed-`δ` bound a nonnegative weight in the lower adjacent-ratio
chain. -/
theorem mckayWormaldSelectors_eventually_selectorClassRatioSum_ge_lowerPaperScaleOuterEnvelope
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope hL hD hT ≤
          mckayWormaldSelectorClassRatioSum n (d n) := by
  have hchain :=
    mckayWormaldSelectors_eventually_fixedRectangle_paperScale_delta_chain
      d hd hN hdegree
  have hlower :=
    mckayWormaldSelectors_eventually_selectorClassRatioSum_ge_fixedRectangle_lowerEnvelope
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  have hscale := mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have htriple_scale : ∀ᶠ n : ℕ in atTop,
      mckayWormaldTripleMainScale n (d n) /
        ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    exact mckayWormaldSelectors_triple_main_scale_div_N3_add_two_le_half
      hn hdn hNn
  filter_upwards [hchain, hlower, hadm, hscale, htriple_scale, hd] with
    n hchain hlower hadm hscale htriple_scale hdn
  rcases hchain with ⟨hL, hD, hT, hclasses, hchain⟩
  rcases hlower with ⟨hL₂, hD₂, hT₂, _, hlower⟩
  rcases hadm with ⟨hL₃, hD₃, hT₃, hconditions, hC⟩
  have hL₂_eq : hL₂ = hL := Subsingleton.elim _ _
  have hD₂_eq : hD₂ = hD := Subsingleton.elim _ _
  have hT₂_eq : hT₂ = hT := Subsingleton.elim _ _
  have hL₃_eq : hL₃ = hL := Subsingleton.elim _ _
  have hD₃_eq : hD₃ = hD := Subsingleton.elim _ _
  have hT₃_eq : hT₃ = hT := Subsingleton.elim _ _
  subst hL₂
  subst hD₂
  subst hT₂
  subst hL₃
  subst hD₃
  subst hT₃
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  have hcorrected_scale :
      (mckayWormaldTripleMainScale n (d n) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)))) /
          ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    have hmain_nonneg : 0 ≤ mckayWormaldTripleMainScale n (d n) := by
      dsimp [mckayWormaldTripleMainScale]
      positivity
    have hkappa : 0 ≤ mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
        (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
        (mckayWormaldN3 n (d n)) := by
      have hfloor : 0 < mckayWormaldFixedRectangleResidualFloor n (d n)
          (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
          (mckayWormaldN3 n (d n)) := by
        exact lt_of_le_of_lt (Nat.zero_le _) hC
      have hfloor_real : (0 : ℝ) <
          (mckayWormaldFixedRectangleResidualFloor n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)) : ℝ) := by
        exact_mod_cast hfloor
      have hd1 : (0 : ℝ) < (d n : ℝ) - 1 := by
        have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
        linarith
      have hd2 : (0 : ℝ) < (d n : ℝ) - 2 := by
        have hdreal : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
        linarith
      dsimp [mckayWormaldFixedRectangleTripleLowerCorrection]
      positivity
    have hfactor_le :
        1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
            (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
            (mckayWormaldN3 n (d n)) ≤ 1 := by
      linarith
    have hprod :
        mckayWormaldTripleMainScale n (d n) *
            (1 - mckayWormaldFixedRectangleTripleLowerCorrection n (d n)
              (mckayWormaldN1 n (d n)) (mckayWormaldN2 n (d n))
              (mckayWormaldN3 n (d n))) ≤
          mckayWormaldTripleMainScale n (d n) := by
      calc
        _ ≤ mckayWormaldTripleMainScale n (d n) * 1 :=
          mul_le_mul_of_nonneg_left hfactor_le hmain_nonneg
        _ = _ := by ring
    have hden : (0 : ℝ) <
        ((mckayWormaldN3 n (d n) + 2 : ℕ) : ℝ) := by positivity
    exact (div_le_div_of_nonneg_right hprod hden.le).trans htriple_scale
  let lowerWeight : ℕ → ℝ := fun delta =>
    mckayWormald_fixedRectangle_lowerInnerEnvelope hL hD hT delta
  have hweight : ∀ delta ≤ mckayWormaldN2 n (d n), 0 ≤ lowerWeight delta := by
    intro delta hdelta
    dsimp [lowerWeight]
    apply mckayWormald_fixedRectangle_lowerInnerEnvelope_nonneg
      hdn hL hD hT hdelta hscale hcorrected_scale
    intro a ha b hb c hc
    have hcond := hconditions a ha b hb c hc
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  have hweighted := hchain lowerWeight hweight
  calc
    mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope hL hD hT =
        ∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          (∏ j ∈ Finset.range m,
            mckayWormaldRegularPaperScaleAdjacentFactor
              n (d n) j (-200000000000000)) * lowerWeight m := by
      rfl
    _ ≤ ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          ((Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
            lowerWeight delta := hweighted.1
    _ = mckayWormald_fixedRectangle_lowerOuterEnvelope hL hD hT := by
      rfl
    _ ≤ mckayWormaldSelectorClassRatioSum n (d n) := hlower

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the cutoff class mass is at most
`mckayWormald_fixedRectangle_upperOuterEnvelope` for the cutoff rectangle. -/
theorem mckayWormaldSelectors_eventually_selectorClassRatioSum_le_fixedRectangle_upperEnvelope
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        mckayWormaldSelectorClassRatioSum n (d n) ≤
          mckayWormald_fixedRectangle_upperOuterEnvelope hL hD hT := by
  have hselector :=
    mckayWormaldSelectors_eventually_selectorClassRatioSum_eq_fixedDelta_folds
      d hd hN hdegree
  have hupper :=
    mckayWormaldSelectors_eventually_fixedRectangle_ell_t_class_ratio_sum_le_prefix_correction
      d hd hN hdegree
  filter_upwards [hselector, hupper] with n hselector hupper
  rcases hselector with ⟨hL, hD, hT, hclasses, hselector⟩
  rcases hupper with ⟨hL', hD', hT', hupper⟩
  have hL_eq : hL' = hL := Subsingleton.elim _ _
  have hD_eq : hD' = hD := Subsingleton.elim _ _
  have hT_eq : hT' = hT := Subsingleton.elim _ _
  subst hL'
  subst hD'
  subst hT'
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  let card : ℕ → ℕ → ℕ → ℝ := fun ell delta t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ)
  have hpos : ∀ a ≤ mckayWormaldN1 n (d n),
      ∀ b ≤ mckayWormaldN2 n (d n),
      ∀ c ≤ mckayWormaldN3 n (d n), 0 < card a b c := by
    intro a ha b hb c hc
    dsimp [card]
    exact_mod_cast hclasses a ha b hb c hc
  let upper : ℕ → ℝ := fun delta =>
    mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT delta
  have hinner : ∀ delta ≤ mckayWormaldN2 n (d n),
      (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
        (card ell delta 0 / card 0 delta 0) *
          (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
            card ell delta t / card ell delta 0)) ≤ upper delta := by
    intro delta hdelta
    have hfinite := hupper delta hdelta
    have hfactor := mckayWormald_fixedDelta_class_ratio_sum_eq_factorized_inner
      card hpos delta hdelta
    calc
      (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
          (card ell delta 0 / card 0 delta 0) *
            (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
              card ell delta t / card ell delta 0)) =
          ∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
            ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
              card ell delta t / card 0 delta 0 := hfactor.symm
      _ ≤ upper delta := by
        exact hfinite
  have houter := mckayWormald_fixedRectangle_factorized_fold_le_upperOuter
    card hpos upper hinner
  calc
    mckayWormaldSelectorClassRatioSum n (d n) =
        ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          (card 0 delta 0 / card 0 0 0) *
            (∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              (card ell delta 0 / card 0 delta 0) *
                (∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
                  card ell delta t / card ell delta 0)) := by
      exact hselector
    _ ≤ ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          (card 0 delta 0 / card 0 0 0) * upper delta := houter
    _ = mckayWormald_fixedRectangle_upperOuterEnvelope hL hD hT := by
      rfl

set_option maxHeartbeats 3600000 in
/-- For `4 ≤ d(n) = o(√n)` with `n d` even, eventually the cutoff class mass is at most
`mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope`. The upper fixed-`δ` bound is a
nonnegative weight, so the weighted adjacent-ratio chain applies. -/
theorem mckayWormaldSelectors_eventually_selectorClassRatioSum_le_paperScaleOuterEnvelope
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        mckayWormaldSelectorClassRatioSum n (d n) ≤
          mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hL hD hT := by
  have hchain :=
    mckayWormaldSelectors_eventually_fixedRectangle_paperScale_delta_chain
      d hd hN hdegree
  have hupper :=
    mckayWormaldSelectors_eventually_selectorClassRatioSum_le_fixedRectangle_upperEnvelope
      d hd hN hdegree
  have hadm := mckayWormaldSelectors_eventually_fixedRectangle_admissible
    d hd hN hdegree
  filter_upwards [hchain, hupper, hadm, hd] with n hchain hupper hadm hdn
  rcases hchain with ⟨hL, hD, hT, hclasses, hchain⟩
  rcases hupper with ⟨hL₂, hD₂, hT₂, _, hupper⟩
  rcases hadm with ⟨hL₃, hD₃, hT₃, hconditions, _⟩
  have hL₂_eq : hL₂ = hL := Subsingleton.elim _ _
  have hD₂_eq : hD₂ = hD := Subsingleton.elim _ _
  have hT₂_eq : hT₂ = hT := Subsingleton.elim _ _
  have hL₃_eq : hL₃ = hL := Subsingleton.elim _ _
  have hD₃_eq : hD₃ = hD := Subsingleton.elim _ _
  have hT₃_eq : hT₃ = hT := Subsingleton.elim _ _
  subst hL₂
  subst hD₂
  subst hT₂
  subst hL₃
  subst hD₃
  subst hT₃
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  let upperWeight : ℕ → ℝ := fun delta =>
    mckayWormald_fixedRectangle_upperInnerEnvelope hL hD hT delta
  have hweight : ∀ delta ≤ mckayWormaldN2 n (d n), 0 ≤ upperWeight delta := by
    intro delta hdelta
    dsimp [upperWeight]
    apply mckayWormald_fixedRectangle_upperInnerEnvelope_nonneg
      hdn hL hD hT hdelta
    intro a ha b hb c hc
    have hcond := hconditions a ha b hb c hc
    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
  have hweighted := hchain upperWeight hweight
  calc
    mckayWormaldSelectorClassRatioSum n (d n) ≤
        mckayWormald_fixedRectangle_upperOuterEnvelope hL hD hT := hupper
    _ = ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          ((Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) *
            upperWeight delta := by
      rfl
    _ ≤ ∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
          (∏ j ∈ Finset.range m,
            mckayWormaldRegularPaperScaleAdjacentFactor
              n (d n) j 100000000000000) * upperWeight m := hweighted.2
    _ = mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hL hD hT := by
      rfl

/-- McKay–Wormald Eq. (5) on the cutoff rectangle: for `4 ≤ d(n) = o(√n)` with `n d` even, there
is `C ≥ 0` such that eventually
`exp (-E - C d² / n) ≤ mckayWormaldSelectorClassRatioSum n d ≤ exp (-E + C d² / n)`, where `E`
is the regular moment exponent. -/
theorem mckayWormaldSelectorClassRatioSum_paper_sandwich
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-mckayWormaldRegularMomentExponent n (d n) -
            C * ((d n : ℝ) ^ 2 / (n : ℝ))) ≤
          mckayWormaldSelectorClassRatioSum n (d n) ∧
        mckayWormaldSelectorClassRatioSum n (d n) ≤
          Real.exp (-mckayWormaldRegularMomentExponent n (d n) +
            C * ((d n : ℝ) ^ 2 / (n : ℝ))) := by
  rcases mckayWormaldSelectors_eventually_lowerPaperScaleOuterEnvelope_paper_bound
      d hd hN hdegree with ⟨Clo, hClo, hlo⟩
  rcases mckayWormaldSelectors_eventually_upperPaperScaleOuterEnvelope_paper_bound
      d hd hN hdegree with ⟨Cup, hCup, hup⟩
  have hLower :=
    mckayWormaldSelectors_eventually_selectorClassRatioSum_ge_lowerPaperScaleOuterEnvelope
      d hd hN hdegree
  have hUpper :=
    mckayWormaldSelectors_eventually_selectorClassRatioSum_le_paperScaleOuterEnvelope
      d hd hN hdegree
  refine ⟨Clo + Cup, add_nonneg hClo hCup, ?_⟩
  filter_upwards [hlo, hup, hLower, hUpper,
    eventually_gt_atTop (0 : ℕ)] with n hlo_n hup_n hLower_n hUpper_n hn
  rcases hlo_n with ⟨hLlo, hDlo, hTlo, hlo_n⟩
  rcases hup_n with ⟨hLup, hDup, hTup, hup_n⟩
  rcases hLower_n with ⟨hL₁, hD₁, hT₁, _, hLower_n⟩
  rcases hUpper_n with ⟨hL₂, hD₂, hT₂, _, hUpper_n⟩
  have hLlo_eq : hLlo = hL₁ := Subsingleton.elim _ _
  have hDlo_eq : hDlo = hD₁ := Subsingleton.elim _ _
  have hTlo_eq : hTlo = hT₁ := Subsingleton.elim _ _
  have hLup_eq : hLup = hL₂ := Subsingleton.elim _ _
  have hDup_eq : hDup = hD₂ := Subsingleton.elim _ _
  have hTup_eq : hTup = hT₂ := Subsingleton.elim _ _
  subst hL₁
  subst hD₁
  subst hT₁
  subst hL₂
  subst hD₂
  subst hT₂
  have hx : 0 ≤ (d n : ℝ) ^ 2 / (n : ℝ) := by positivity
  constructor
  · calc
      Real.exp (-mckayWormaldRegularMomentExponent n (d n) -
          (Clo + Cup) * ((d n : ℝ) ^ 2 / (n : ℝ))) ≤
          Real.exp (-mckayWormaldRegularMomentExponent n (d n) -
            Clo * ((d n : ℝ) ^ 2 / (n : ℝ))) := by
        apply (Real.exp_le_exp).2
        nlinarith
      _ ≤ mckayWormald_fixedRectangle_lowerPaperScaleOuterEnvelope hLlo hDlo hTlo :=
        hlo_n
      _ ≤ mckayWormaldSelectorClassRatioSum n (d n) := hLower_n
  · calc
      mckayWormaldSelectorClassRatioSum n (d n) ≤
          mckayWormald_fixedRectangle_upperPaperScaleOuterEnvelope hLup hDup hTup :=
        hUpper_n
      _ ≤ Real.exp (-mckayWormaldRegularMomentExponent n (d n) +
          Cup * ((d n : ℝ) ^ 2 / (n : ℝ))) := hup_n
      _ ≤ Real.exp (-mckayWormaldRegularMomentExponent n (d n) +
          (Clo + Cup) * ((d n : ℝ) ^ 2 / (n : ℝ))) := by
        apply (Real.exp_le_exp).2
        nlinarith

/-- McKay–Wormald Eq. (5) for a regular degree sequence, in logarithmic form: the cutoff class
mass equals `exp (-E + r)` eventually, with `r = O(d² / n)`. The full class mass
`mckayWormaldTruncatedClassRatioSum` also needs the estimate for classes outside the
rectangle. -/
theorem mckayWormaldSelectorClassRatioSum_moment_remainder
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        mckayWormaldSelectorClassRatioSum n (d n) =
          Real.exp (-mckayWormaldRegularMomentExponent n (d n) + r n) := by
  rcases mckayWormaldSelectorClassRatioSum_paper_sandwich d hd hN hdegree with
    ⟨C, hC, hbounds⟩
  exact mckayWormald_exp_sandwich_to_log_remainder
    (S := fun n => mckayWormaldSelectorClassRatioSum n (d n))
    (E := fun n => mckayWormaldRegularMomentExponent n (d n))
    (x := fun n => (d n : ℝ) ^ 2 / (n : ℝ))
    (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      positivity)
    ⟨C, hC, hbounds⟩

/-- The probability that a uniform pairing of `Fin n × Fin d` lies in
`mckayWormaldTruncatedCarrier`: at most one loop at each vertex and at most three links between
any two vertices. -/
noncomputable def mckayWormaldTruncatedCarrierProbability (n d : ℕ) : ℝ :=
  (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- The probability that a uniform pairing of `Fin n × Fin d` is truncated and lies outside the
cutoff rectangle: more than `N₁` loops, more than `N₂` double links or more than `N₃` triple
links. -/
noncomputable def mckayWormaldSelectorOutsideRectangleProbability (n d : ℕ) : ℝ :=
  (Fintype.card
    {p : mckayWormaldTruncatedCarrier n d //
      mckayWormaldTruncatedOutsideRectangleEvent
        (L := mckayWormaldN1 n d)
        (D := mckayWormaldN2 n d)
        (T := mckayWormaldN3 n d) p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, the probability that a uniform pairing is truncated
but has more than `N₁` loops, more than `N₂` double links or more than `N₃` triple links is
`O(d² / n)`. -/
theorem mckayWormaldTruncatedOutsideRectangle_probability_isBigO
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    (fun n : ℕ =>
      (Fintype.card
        {p : mckayWormaldTruncatedCarrier n (d n) //
          mckayWormaldTruncatedOutsideRectangleEvent
            (L := mckayWormaldN1 n (d n))
            (D := mckayWormaldN2 n (d n))
            (T := mckayWormaldN3 n (d n)) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) =O[atTop]
      (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) := by
  let q : ℕ → ℝ := fun n =>
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n (d n) //
        mckayWormaldTruncatedOutsideRectangleEvent
          (L := mckayWormaldN1 n (d n))
          (D := mckayWormaldN2 n (d n))
          (T := mckayWormaldN3 n (d n)) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)
  let x : ℕ → ℝ := fun n => (d n : ℝ) ^ 2 / (n : ℝ)
  have hCq : Tendsto
      (fun n : ℕ => ((n * d n : ℕ) : ℝ) * q n) atTop (𝓝 0) := by
    dsimp only [q]
    exact
      mckayWormaldTruncatedOutsideRectangleProbability_mckayWormaldN123_mul_carrier_tendsto_zero
        d hd hN hdegree
  have hCq_bound : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) * q n ≤ 1 := by
    exact ((tendsto_order.1 hCq).2 (1 : ℝ) (by norm_num)).mono
      (fun n h => h.le)
  have hCpos : ∀ᶠ n : ℕ in atTop,
      0 < ((n * d n : ℕ) : ℝ) := by
    filter_upwards [hd, eventually_ge_atTop (1 : ℕ)] with n hdn hn
    have hprod : 0 < n * d n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hprod
  have hq_bound : ∀ᶠ n : ℕ in atTop, q n ≤
      1 / ((n * d n : ℕ) : ℝ) := by
    filter_upwards [hCq_bound, hCpos] with n hq hC
    apply (le_div_iff₀ hC).2
    simpa [mul_comm] using hq
  have hx_bound : ∀ᶠ n : ℕ in atTop,
      1 / ((n * d n : ℕ) : ℝ) ≤ x n := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d n := by
      exact_mod_cast (show 0 < d n by omega)
    dsimp [x]
    have hndR : (0 : ℝ) < (n * d n : ℕ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (by omega))
    have hleft : 1 / ((n * d n : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
      apply (div_le_div_iff₀ hndR hnR).2
      push_cast
      norm_num
      have hnat : n ≤ n * d n := by
        calc
          n = n * 1 := by omega
          _ ≤ n * d n := Nat.mul_le_mul_left n (by omega)
      exact_mod_cast hnat
    have hdsq : (1 : ℝ) ≤ (d n : ℝ) ^ 2 := by
      have hd4 : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
      nlinarith [sq_nonneg ((d n : ℝ) - 1)]
    exact hleft.trans (by
      apply (div_le_div_iff_of_pos_right hnR).2
      exact hdsq)
  change (fun n : ℕ => q n) =O[atTop] (fun n : ℕ => x n)
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [hq_bound, hx_bound] with n hq hx
  have hq0 : 0 ≤ q n := by
    dsimp [q]
    positivity
  have hx0 : 0 ≤ x n := by
    dsimp [x]
    positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0, abs_of_nonneg hx0] using hq.trans hx

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, removing the classes outside the cutoff rectangle
changes the logarithm of the truncated probability only by `O(d² / n)`: eventually
`p - q > 0` and `p / (p - q) = exp r` with `r = O(d² / n)`, where `p` is the truncated probability
and `q` the outside probability. The proof uses `p - q = p (1 - q / p)`; dividing an absolute
bound on `q` by the exponentially small simplicity probability would not suffice. -/
theorem mckayWormaldSelectorOutsideRectangle_log_ratio_isBigO
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < mckayWormaldTruncatedCarrierProbability n (d n) -
            mckayWormaldSelectorOutsideRectangleProbability n (d n) ∧
          Real.exp (r n) =
            mckayWormaldTruncatedCarrierProbability n (d n) /
              (mckayWormaldTruncatedCarrierProbability n (d n) -
                mckayWormaldSelectorOutsideRectangleProbability n (d n)) := by
  let p : ℕ → ℝ := fun n => mckayWormaldTruncatedCarrierProbability n (d n)
  let q : ℕ → ℝ := fun n => mckayWormaldSelectorOutsideRectangleProbability n (d n)
  let x : ℕ → ℝ := fun n => (d n : ℝ) ^ 2 / (n : ℝ)
  have hterm : Tendsto x atTop (𝓝 0) := by
    dsimp only [x]
    exact mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hp : Tendsto p atTop (𝓝 1) := by
    dsimp only [p, mckayWormaldTruncatedCarrierProbability]
    exact mckayWormaldTruncatedCarrier_probability_tendsto_one d hd hN hdegree
  have hp_lower : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ p n := by
    exact ((tendsto_order.1 hp).1 (1 / 2 : ℝ) (by norm_num)).mono
      (fun n h => h.le)
  have hqbig : (fun n : ℕ => q n) =O[atTop] (fun n : ℕ => x n) := by
    dsimp only [q, x, mckayWormaldSelectorOutsideRectangleProbability]
    exact mckayWormaldTruncatedOutsideRectangle_probability_isBigO d hd hN hdegree
  rcases (Asymptotics.isBigO_iff'.1 hqbig) with ⟨C, hCpos, hC⟩
  have hq_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ q n := by
    filter_upwards [] with n
    dsimp [q, mckayWormaldSelectorOutsideRectangleProbability]
    positivity
  have hx_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ x n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [x]
    positivity
  have hq_le : ∀ᶠ n : ℕ in atTop, q n ≤ C * x n := by
    filter_upwards [hC, hq_nonneg, hx_nonneg] with n hn hqn hxn
    simpa [Real.norm_eq_abs, abs_of_nonneg hqn, abs_of_nonneg hxn] using hn
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * C * x n ≤ (1 / 2 : ℝ) := by
    have hscaled : Tendsto (fun n : ℕ => 2 * C * x n) atTop (𝓝 0) := by
      simpa [mul_assoc] using hterm.const_mul (2 * C)
    exact ((tendsto_order.1 hscaled).2 (1 / 2 : ℝ) (by norm_num)).mono
      (fun n h => h.le)
  have htransfer : ∀ᶠ n : ℕ in atTop,
      0 < p n - q n ∧
        0 ≤ Real.log (p n / (p n - q n)) ∧
          Real.log (p n / (p n - q n)) ≤ 4 * C * x n := by
    filter_upwards [hp_lower, hq_le, hsmall, hq_nonneg, hx_nonneg] with
      n hp_half hq hsmall_n hq0 hx0
    have hp0 : 0 < p n := lt_of_lt_of_le (by norm_num) hp_half
    have hcx0 : 0 ≤ C * x n := mul_nonneg (le_of_lt hCpos) hx0
    have hz0 : 0 ≤ q n / p n := div_nonneg hq0 (le_of_lt hp0)
    have hzupper : q n / p n ≤ 2 * C * x n := by
      apply (div_le_iff₀ hp0).2
      have hfactor : 0 ≤ 2 * p n - 1 := by linarith
      have hprod : 0 ≤ (2 * p n - 1) * (C * x n) :=
        mul_nonneg hfactor hcx0
      nlinarith
    have hzsmall : q n / p n ≤ (1 / 2 : ℝ) := hzupper.trans hsmall_n
    have hleft : 0 < 1 - q n / p n := by linarith
    have hidentity : p n * (1 - q n / p n) = p n - q n := by
      field_simp [ne_of_gt hp0]
    have hden : 0 < p n - q n := by
      rw [← hidentity]
      exact mul_pos hp0 hleft
    have hratio : p n / (p n - q n) = (1 - q n / p n)⁻¹ := by
      rw [← hidentity]
      field_simp [ne_of_gt hp0, ne_of_gt hleft]
    have hlog_nonpos : Real.log (1 - q n / p n) ≤ 0 := by
      apply Real.log_nonpos
      · linarith
      · linarith
    have hlog_inv := Real.log_le_sub_one_of_pos
      (show 0 < (1 - q n / p n)⁻¹ by positivity)
    rw [Real.log_inv] at hlog_inv
    have hinv_identity : (1 - q n / p n)⁻¹ - 1 =
        (q n / p n) / (1 - q n / p n) := by
      field_simp [ne_of_gt hleft]
      ring
    rw [hinv_identity] at hlog_inv
    have hfrac : (q n / p n) / (1 - q n / p n) ≤
        2 * (q n / p n) := by
      apply (div_le_iff₀ hleft).2
      nlinarith
    have hlog_upper : Real.log ((1 - q n / p n)⁻¹) ≤
        2 * (q n / p n) := by
      rw [Real.log_inv]
      exact hlog_inv.trans hfrac
    have hlog_nonneg : 0 ≤ Real.log ((1 - q n / p n)⁻¹) := by
      rw [Real.log_inv]
      linarith
    have hratio_nonneg : 0 ≤ Real.log (p n / (p n - q n)) := by
      rw [hratio]
      exact hlog_nonneg
    have hratio_upper : Real.log (p n / (p n - q n)) ≤ 4 * C * x n := by
      rw [hratio]
      calc
        Real.log ((1 - q n / p n)⁻¹) ≤ 2 * (q n / p n) := hlog_upper
        _ ≤ 4 * C * x n := by nlinarith [hzupper]
    exact ⟨hden, hratio_nonneg, hratio_upper⟩
  refine ⟨fun n => Real.log (p n / (p n - q n)), ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound (4 * C)
    filter_upwards [htransfer, hx_nonneg] with n hn hxn
    simpa [Real.norm_eq_abs, abs_of_nonneg hn.2.1, abs_of_nonneg hxn] using hn.2.2
  · filter_upwards [htransfer, hq_nonneg] with n hn hq0
    have hp0 : 0 < p n := by linarith
    exact ⟨hn.1, Real.exp_log (div_pos hp0 hn.1)⟩

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, the full normalized class mass
`mckayWormaldTruncatedClassRatioSum` equals `exp (-E + r)` eventually, with `r = O(d² / n)`: the
cutoff class mass combined with the outside-rectangle estimate. -/
theorem mckayWormaldTruncatedClassRatioSum_moment_remainder
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        mckayWormaldTruncatedClassRatioSum n (d n) =
          Real.exp (-mckayWormaldRegularMomentExponent n (d n) + r n) := by
  rcases mckayWormaldSelectorClassRatioSum_moment_remainder d hd hN hdegree with
    ⟨rr, hrr, hmass⟩
  rcases mckayWormaldSelectorOutsideRectangle_log_ratio_isBigO d hd hN hdegree with
    ⟨rt, hrt, htail⟩
  have hgraph := eventually_exists_simpleRegularGraph_of_parity_degreeLittleO
    d hN hdegree
  have hrectangle :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hN hdegree
  refine ⟨fun n => rr n + rt n, hrr.add hrt, ?_⟩
  filter_upwards [hgraph, hrectangle, hmass, htail] with
    n hgn hrectangle hmass_n htail_n
  rcases hgn with ⟨G, hG⟩
  rcases hrectangle with ⟨hL, hD, hT, _⟩
  have hzero := mckayWormaldZeroClass_card_pos_of_simpleRegularGraph G hG
  have hzeroIndex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0 =
        mckayWormaldZeroClassIndex n (d n) := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
  have hrectangle_eq :
      mckayWormaldSelectorClassRatioSum n (d n) =
        ∑ t ∈ Finset.range (mckayWormaldN3 n (d n) + 1),
          ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            ∑ ell ∈ Finset.range (mckayWormaldN1 n (d n) + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
    have hfiltered :=
      mckayWormaldTruncatedRectangle_class_ratio_sum_eq_filtered
        (n := n) (d := d n)
        (L := mckayWormaldN1 n (d n))
        (D := mckayWormaldN2 n (d n))
        (T := mckayWormaldN3 n (d n)) hL hD hT
    dsimp [mckayWormaldSelectorClassRatioSum]
    simpa only [hzeroIndex] using hfiltered.symm
  have hdecomp0 :=
    mckayWormaldTruncatedCarrier_probability_eq_fixedRectangle_class_ratio_sum_add_outside
      (n := n) (d := d n) (L := mckayWormaldN1 n (d n))
      (D := mckayWormaldN2 n (d n)) (T := mckayWormaldN3 n (d n))
      hzero (by exact hL) (by exact hD) (by exact hT)
  rw [← hrectangle_eq] at hdecomp0
  have hdecomp :
      mckayWormaldTruncatedCarrierProbability n (d n) =
        simplePairingProbability n (d n) *
            mckayWormaldSelectorClassRatioSum n (d n) +
          mckayWormaldSelectorOutsideRectangleProbability n (d n) := by
    simpa [mckayWormaldTruncatedCarrierProbability,
      mckayWormaldSelectorOutsideRectangleProbability] using hdecomp0
  have hnorm :
      mckayWormaldTruncatedCarrierProbability n (d n) =
        simplePairingProbability n (d n) *
          mckayWormaldTruncatedClassRatioSum n (d n) := by
    change (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) =
      simplePairingProbability n (d n) *
        ∑ i : mckayWormaldClassIndex n (d n),
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldZeroClassIndex n (d n))) : ℝ)
    exact mckayWormaldTruncatedCarrier_probability_eq_simplePairing_mul_class_ratio_sum hzero
  have hsimple : 0 < simplePairingProbability n (d n) := by
    rw [simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card]
    have hpairing : 0 < Fintype.card (FinitePairingOn (Fin n × Fin (d n))) := by
      have hz : Nonempty
          (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n (d n))) :=
        Fintype.card_pos_iff.mp hzero
      rcases hz with ⟨p⟩
      exact Fintype.card_pos_iff.mpr ⟨p.1.1⟩
    exact div_pos (by exact_mod_cast hzero) (by exact_mod_cast hpairing)
  have hclass_tail :
      mckayWormaldTruncatedCarrierProbability n (d n) -
          mckayWormaldSelectorOutsideRectangleProbability n (d n) =
        simplePairingProbability n (d n) *
          mckayWormaldSelectorClassRatioSum n (d n) := by
    linarith [hdecomp]
  have hcross :
      mckayWormaldTruncatedClassRatioSum n (d n) *
          (mckayWormaldTruncatedCarrierProbability n (d n) -
            mckayWormaldSelectorOutsideRectangleProbability n (d n)) =
        mckayWormaldSelectorClassRatioSum n (d n) *
          mckayWormaldTruncatedCarrierProbability n (d n) := by
    calc
      mckayWormaldTruncatedClassRatioSum n (d n) *
            (mckayWormaldTruncatedCarrierProbability n (d n) -
              mckayWormaldSelectorOutsideRectangleProbability n (d n)) =
          mckayWormaldTruncatedClassRatioSum n (d n) *
            (simplePairingProbability n (d n) *
              mckayWormaldSelectorClassRatioSum n (d n)) := by
          rw [hclass_tail]
      _ = (simplePairingProbability n (d n) *
            mckayWormaldTruncatedClassRatioSum n (d n)) *
              mckayWormaldSelectorClassRatioSum n (d n) := by ring
      _ = mckayWormaldTruncatedCarrierProbability n (d n) *
            mckayWormaldSelectorClassRatioSum n (d n) := by rw [hnorm]
      _ = mckayWormaldSelectorClassRatioSum n (d n) *
            mckayWormaldTruncatedCarrierProbability n (d n) := by ring
  have hfull_transfer :
      mckayWormaldTruncatedClassRatioSum n (d n) =
        mckayWormaldSelectorClassRatioSum n (d n) *
          (mckayWormaldTruncatedCarrierProbability n (d n) /
            (mckayWormaldTruncatedCarrierProbability n (d n) -
              mckayWormaldSelectorOutsideRectangleProbability n (d n))) := by
    calc
      mckayWormaldTruncatedClassRatioSum n (d n) =
          mckayWormaldTruncatedClassRatioSum n (d n) *
            (mckayWormaldTruncatedCarrierProbability n (d n) -
              mckayWormaldSelectorOutsideRectangleProbability n (d n)) /
              (mckayWormaldTruncatedCarrierProbability n (d n) -
                mckayWormaldSelectorOutsideRectangleProbability n (d n)) := by
          field_simp [ne_of_gt htail_n.1]
      _ = (mckayWormaldSelectorClassRatioSum n (d n) *
            mckayWormaldTruncatedCarrierProbability n (d n)) /
              (mckayWormaldTruncatedCarrierProbability n (d n) -
                mckayWormaldSelectorOutsideRectangleProbability n (d n)) := by
          rw [hcross]
      _ = mckayWormaldSelectorClassRatioSum n (d n) *
          (mckayWormaldTruncatedCarrierProbability n (d n) /
            (mckayWormaldTruncatedCarrierProbability n (d n) -
              mckayWormaldSelectorOutsideRectangleProbability n (d n))) := by ring
  calc
    mckayWormaldTruncatedClassRatioSum n (d n) =
        mckayWormaldSelectorClassRatioSum n (d n) *
          Real.exp (rt n) := by
      rw [hfull_transfer, ← htail_n.2]
    _ = Real.exp (-mckayWormaldRegularMomentExponent n (d n) + rr n) *
          Real.exp (rt n) := by rw [hmass_n]
    _ = Real.exp (-mckayWormaldRegularMomentExponent n (d n) +
          (rr n + rt n)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- For `4 ≤ d(n) = o(√n)` with `n d` even, the truncated probability is eventually positive and
its logarithm is `O(d² / n)`. The lower bound is the complement estimate of McKay–Wormald Lemma
3.2; the upper bound is `p ≤ 1`. -/
theorem mckayWormaldTruncatedCarrier_probability_log_remainder_isBigO
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) ∧
          r n = Real.log
            ((Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) := by
  let p : ℕ → ℝ := fun n =>
    (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)
  let x : ℕ → ℝ := fun n => (d n : ℝ) ^ 2 / (n : ℝ)
  let e : ℕ → ℝ := fun n =>
    4 * x n + 16 * ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2)
  have hterm : Tendsto x atTop (𝓝 0) := by
    simpa [x] using mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hfour0 : Tendsto
      (fun n : ℕ => 16 * ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hsq2 : Tendsto (fun n : ℕ => x n ^ 2) atTop (𝓝 0) := by
      simpa using hterm.pow 2
    have hmul := hsq2.const_mul 16
    have hmul0 : Tendsto (fun n : ℕ => 16 * x n ^ 2) atTop (𝓝 0) := by
      simpa using hmul
    apply hmul0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [x]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp [ne_of_gt hnR]
  have herr : Tendsto e atTop (𝓝 0) := by
    dsimp [e]
    simpa using (hterm.const_mul 4).add hfour0
  have hsmall : ∀ᶠ n : ℕ in atTop, e n ≤ 1 / 2 := by
    exact ((tendsto_order.1 herr).2 (1 / 2 : ℝ) (by norm_num)).mono
      (fun n h => h.le)
  have hbound : ∀ᶠ n : ℕ in atTop, x n ≤ 1 := by
    exact ((tendsto_order.1 hterm).2 (1 : ℝ) (by norm_num)).mono
      (fun n h => h.le)
  have hlow : ∀ᶠ n : ℕ in atTop, 1 - e n ≤ p n := by
    filter_upwards [hd, hN, eventually_ge_atTop (4 : ℕ)] with n hdn hNn hn
    have hlarge : 16 ≤ n * d n := by
      have hmul := Nat.mul_le_mul hn hdn
      norm_num at hmul ⊢
      exact hmul
    dsimp [e, x, p]
    exact mckayWormaldTruncatedCarrier_probability_ge_regular_complement
      hNn (by omega) hlarge
  have hupp : ∀ᶠ n : ℕ in atTop, p n ≤ 1 := by
    filter_upwards [hN, eventually_ge_atTop (4 : ℕ), hd] with n hNn hn hdn
    have hden := mckayWormald_pairing_card_pos_of_parity hNn
    have hcard :
        Fintype.card (mckayWormaldTruncatedCarrier n (d n)) ≤
          Fintype.card (FinitePairingOn (Fin n × Fin (d n))) :=
      Fintype.card_subtype_le (mckayWormaldTruncated (n := n) (d := d n))
    have hcardR :
        (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) ≤
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) := by
      exact_mod_cast hcard
    dsimp [p]
    apply (div_le_iff₀ (by exact_mod_cast hden)).2
    simpa using hcardR
  have hnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ e n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [e, x]
    positivity
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [hlow, hsmall] with n hln hsn
    have hleft : 0 < 1 - e n := by linarith
    exact lt_of_lt_of_le hleft hln
  have hlog : ∀ᶠ n : ℕ in atTop,
      -2 * e n ≤ Real.log (p n) ∧ Real.log (p n) ≤ 0 := by
    filter_upwards [hlow, hupp, hsmall, hnonneg, hpos] with n hln hup hsn hene hpn
    have hleft : 0 < 1 - e n := by linarith
    have hlog_upper : Real.log (p n) ≤ 0 :=
      Real.log_nonpos (le_of_lt hpn) hup
    have hlog_inv := Real.log_le_sub_one_of_pos
      (show 0 < (1 - e n)⁻¹ by positivity)
    have hinv_identity : (1 - e n)⁻¹ - 1 = e n / (1 - e n) := by
      field_simp [ne_of_gt hleft]
      ring
    rw [Real.log_inv] at hlog_inv
    rw [hinv_identity] at hlog_inv
    have hfrac : e n / (1 - e n) ≤ 2 * e n := by
      apply (div_le_iff₀ hleft).2
      nlinarith
    have hlog_lower_left : -2 * e n ≤ Real.log (1 - e n) := by
      linarith
    have hlog_monotone : Real.log (1 - e n) ≤ Real.log (p n) :=
      Real.strictMonoOn_log.monotoneOn hleft hpn hln
    exact ⟨hlog_lower_left.trans hlog_monotone, hlog_upper⟩
  refine ⟨fun n => Real.log (p n), ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound 40
    filter_upwards [hlog, hbound, eventually_gt_atTop (0 : ℕ)] with n hlogn hxn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hxnonneg : 0 ≤ x n := by
      dsimp [x]
      positivity
    have hxsq :
        ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2) = x n ^ 2 := by
      dsimp [x]
      field_simp [ne_of_gt hnR]
    have hebound : e n ≤ 20 * x n := by
      dsimp [e]
      rw [hxsq]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonpos hlogn.2]
    rw [Real.norm_eq_abs, abs_of_nonneg hxnonneg]
    linarith [hlogn.1]
  · filter_upwards [hpos] with n hpn
    exact ⟨hpn, rfl⟩

/-- McKay–Wormald Lemma 5.1 for a regular degree sequence: for `4 ≤ d(n) = o(√n)` with `n d`
even, the probability that a uniform pairing is simple is eventually `exp (E + r)`, where `E` is
`mckayWormaldRegularMomentExponent` and `r = O(d² / n)`. The proof combines the class mass
estimate with the truncated-probability estimate. -/
theorem simplePairingProbability_mckayWormald_moment_remainder
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        simplePairingProbability n (d n) =
          Real.exp (mckayWormaldRegularMomentExponent n (d n) + r n) := by
  rcases mckayWormaldTruncatedClassRatioSum_moment_remainder d hd hN hdegree with
    ⟨rc, hrc, hmass⟩
  rcases mckayWormaldTruncatedCarrier_probability_log_remainder_isBigO
      d hd hN hdegree with ⟨rt, hrt, htrunc⟩
  have hgraph := eventually_exists_simpleRegularGraph_of_parity_degreeLittleO
    d hN hdegree
  refine ⟨fun n => rt n - rc n, hrt.sub hrc, ?_⟩
  filter_upwards [hgraph, hmass, htrunc] with n hgn hmn htn
  rcases hgn with ⟨G, hG⟩
  have hzero := mckayWormaldZeroClass_card_pos_of_simpleRegularGraph G hG
  have hnorm :
      (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) =
        simplePairingProbability n (d n) *
          mckayWormaldTruncatedClassRatioSum n (d n) := by
    change
      (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) =
        simplePairingProbability n (d n) *
          ∑ i : mckayWormaldClassIndex n (d n),
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldZeroClassIndex n (d n))) : ℝ)
    exact mckayWormaldTruncatedCarrier_probability_eq_simplePairing_mul_class_ratio_sum
      hzero
  have hclasspos : 0 < mckayWormaldTruncatedClassRatioSum n (d n) := by
    rw [hmn]
    positivity
  have hmulpos : 0 < simplePairingProbability n (d n) *
      mckayWormaldTruncatedClassRatioSum n (d n) := by
    rw [← hnorm]
    exact htn.1
  have htrunc_exp :
      Real.exp (rt n) =
        (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) := by
    rw [htn.2, Real.exp_log htn.1]
  calc
    simplePairingProbability n (d n) =
        (simplePairingProbability n (d n) *
          mckayWormaldTruncatedClassRatioSum n (d n)) /
          mckayWormaldTruncatedClassRatioSum n (d n) := by
      field_simp [ne_of_gt hclasspos]
    _ =
        ((Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) /
          mckayWormaldTruncatedClassRatioSum n (d n) := by
      rw [← hnorm]
    _ = Real.exp (rt n) /
        Real.exp (-mckayWormaldRegularMomentExponent n (d n) + rc n) := by
      rw [← htrunc_exp, hmn]
    _ = Real.exp (rt n -
        (-mckayWormaldRegularMomentExponent n (d n) + rc n)) := by
      rw [Real.exp_sub]
    _ = Real.exp (mckayWormaldRegularMomentExponent n (d n) +
        (rt n - rc n)) := by
      congr 1
      ring

/-- The simplicity probability for growing degree, in the form quoted by Ben-Shimon–Krivelevich
from McKay–Wormald: for `4 ≤ d(n) = o(√n)` with `n d` even,
`P(simple) = exp ((1 - d²) / 4 - d³ / (12 n) + r)` eventually, with `r = O(d² / n)`. -/
theorem simplePairingProbability_mckayWormald_additive_remainder
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∃ r : ℕ → ℝ,
      (fun n : ℕ => r n) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        simplePairingProbability n (d n) =
          Real.exp
            ((1 - (d n : ℝ) ^ 2) / 4 -
              (d n : ℝ) ^ 3 / (12 * (n : ℝ)) + r n) := by
  rcases simplePairingProbability_mckayWormald_moment_remainder
      d hd hN hdegree with ⟨r, hbig, heq⟩
  have hcorrection := mckayWormaldRegularMomentCorrection_isBigO d hd
  have htotal :
      (fun n : ℕ => r n + mckayWormaldRegularMomentCorrection n (d n)) =O[atTop]
        (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) := by
    simpa using hbig.add hcorrection
  refine ⟨fun n => r n + mckayWormaldRegularMomentCorrection n (d n), htotal, ?_⟩
  filter_upwards [heq, hd, eventually_gt_atTop (0 : ℕ)] with n hnEq hdn hn
  have hdp : 0 < d n := by omega
  rw [hnEq, mckayWormaldRegularMomentExponent_eq_target_add_correction
    (by exact_mod_cast hn) (by exact_mod_cast hdp)]
  congr 1
  ring

/-- For `4 ≤ d(n) = o(√n)` with `n d` even,
`P(simple) / exp ((1 - d²) / 4 - d³ / (12 n)) → 1`, since the remainder `O(d² / n)` tends to
zero. -/
theorem simplePairingProbability_relative_asymptotic_tendsto_one
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        simplePairingProbability n (d n) /
          Real.exp ((1 - (d n : ℝ) ^ 2) / 4 -
            (d n : ℝ) ^ 3 / (12 * (n : ℝ))))
      atTop (𝓝 1) := by
  rcases simplePairingProbability_mckayWormald_additive_remainder
      d hd hN hdegree with ⟨r, hbig, heq⟩
  have hterm :
      Tendsto (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hsquare := hdegree.pow (n := 2) (by norm_num)
    have hratio :
        Tendsto
          (fun n : ℕ =>
            (d n : ℝ) ^ 2 / (Real.sqrt (n : ℝ)) ^ 2)
          atTop (𝓝 0) := by
      simpa using hsquare.tendsto_div_nhds_zero
    apply hratio.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [Real.sq_sqrt hn0]
  rcases hbig.exists_pos with ⟨c, hc, hbound⟩
  have hbound' : ∀ᶠ n : ℕ in atTop,
      ‖r n‖ ≤ c * ‖(d n : ℝ) ^ 2 / (n : ℝ)‖ :=
    isBigOWith_iff.mp hbound
  have habs :
      Tendsto
        (fun n : ℕ => c * ‖(d n : ℝ) ^ 2 / (n : ℝ)‖)
        atTop (𝓝 0) := by
    simpa using (hterm.norm.const_mul c)
  have hlow : ∀ᶠ n : ℕ in atTop,
      -(c * ‖(d n : ℝ) ^ 2 / (n : ℝ)‖) ≤ r n := by
    filter_upwards [hbound'] with n hn
    exact (abs_le.mp hn).1
  have hupp : ∀ᶠ n : ℕ in atTop,
      r n ≤ c * ‖(d n : ℝ) ^ 2 / (n : ℝ)‖ := by
    filter_upwards [hbound'] with n hn
    exact (abs_le.mp hn).2
  have hneg :
      Tendsto
        (fun n : ℕ => -(c * ‖(d n : ℝ) ^ 2 / (n : ℝ)‖))
        atTop (𝓝 0) := by
    simpa using habs.neg
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg habs hlow hupp
  have hremexp : Tendsto (fun n : ℕ => Real.exp (r n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hr
  let M : ℕ → ℝ := fun n =>
    (1 - (d n : ℝ) ^ 2) / 4 -
      (d n : ℝ) ^ 3 / (12 * (n : ℝ))
  have hquot : ∀ᶠ n : ℕ in atTop,
      Real.exp (M n + r n) / Real.exp (M n) = Real.exp (r n) := by
    filter_upwards [] with n
    rw [Real.exp_add]
    field_simp [ne_of_gt (Real.exp_pos _)]
  have hquot' :
      (fun n : ℕ => Real.exp (r n)) =ᶠ[atTop]
        (fun n : ℕ => Real.exp (M n + r n) / Real.exp (M n)) := by
    filter_upwards [hquot] with n hn
    exact hn.symm
  have hquot_tendsto :
      Tendsto
        (fun n : ℕ => Real.exp (M n + r n) / Real.exp (M n))
        atTop (𝓝 1) := hremexp.congr' hquot'
  have hratio : ∀ᶠ n : ℕ in atTop,
      simplePairingProbability n (d n) / Real.exp (M n) =
        Real.exp (M n + r n) / Real.exp (M n) := by
    filter_upwards [heq] with n hn
    rw [show M n =
        (1 - (d n : ℝ) ^ 2) / 4 -
          (d n : ℝ) ^ 3 / (12 * (n : ℝ)) by rfl]
    rw [hn]
  have hratio' :
      (fun n : ℕ => Real.exp (M n + r n) / Real.exp (M n)) =ᶠ[atTop]
        (fun n : ℕ => simplePairingProbability n (d n) / Real.exp (M n)) := by
    filter_upwards [hratio] with n hn
    exact hn.symm
  have hresult :
      Tendsto
        (fun n : ℕ => simplePairingProbability n (d n) / Real.exp (M n))
        atTop (𝓝 1) := hquot_tendsto.congr' hratio'
  simpa [M] using hresult

/-- The enumeration of simple regular graphs of fixed even degree: for `d ≥ 4` even,

`#{simple d-regular graphs on Fin n} · (d!)^n / (n d - 1)!! → exp ((1 - d²) / 4)`

as `n → ∞`. Evenness of `d` makes every `n d` even. -/
theorem simpleRegularGraph_enumeration_ratio_tendsto_exp_fixed_even_degree
    (d : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d) :
    Tendsto
      (fun n : ℕ =>
        (((simpleRegularGraphFinset n d).card : ℝ) *
            ((Nat.factorial d) ^ n : ℝ)) /
          (Nat.doubleFactorial (n * d - 1) : ℝ))
      atTop
      (𝓝 (Real.exp ((1 - (d : ℝ) ^ 2) / 4))) := by
  have hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d :=
    Filter.Eventually.of_forall (fun n => dvd_mul_of_dvd_right heven n)
  have hdegree :
      (fun n : ℕ => (d : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ)) := by
    rw [isLittleO_const_left]
    right
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg] using hsqrt
  have hrelative :=
    simplePairingProbability_relative_asymptotic_tendsto_one
      (fun _ : ℕ => d) (Filter.Eventually.of_forall (fun _ => hd)) hN hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmul :
      Tendsto
        (fun n : ℕ => ((d : ℝ) ^ 3 / 12) * ((n : ℝ))⁻¹)
        atTop (𝓝 0) := by
    simpa using hinv.const_mul ((d : ℝ) ^ 3 / 12)
  have hterm :
      Tendsto
        (fun n : ℕ => (d : ℝ) ^ 3 / (12 * (n : ℝ)))
        atTop (𝓝 0) := by
    apply hmul.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp
  let c : ℝ := (1 - (d : ℝ) ^ 2) / 4
  have hconst : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hbase := hconst.sub hterm
  have hexponent :
      Tendsto
        (fun n : ℕ =>
          (1 - (d : ℝ) ^ 2) / 4 -
            (d : ℝ) ^ 3 / (12 * (n : ℝ)))
        atTop (𝓝 ((1 - (d : ℝ) ^ 2) / 4)) := by
    simpa [c] using hbase
  have hexp :
      Tendsto
        (fun n : ℕ =>
          Real.exp ((1 - (d : ℝ) ^ 2) / 4 -
            (d : ℝ) ^ 3 / (12 * (n : ℝ))))
        atTop
        (𝓝 (Real.exp ((1 - (d : ℝ) ^ 2) / 4))) := by
    exact (Real.continuous_exp.tendsto _).comp hexponent
  have hprob :
      Tendsto (fun n : ℕ => simplePairingProbability n d) atTop
        (𝓝 (Real.exp ((1 - (d : ℝ) ^ 2) / 4))) := by
    have hprod :
        Tendsto
          (fun n : ℕ =>
            (simplePairingProbability n d /
                Real.exp ((1 - (d : ℝ) ^ 2) / 4 -
                  (d : ℝ) ^ 3 / (12 * (n : ℝ)))) *
              Real.exp ((1 - (d : ℝ) ^ 2) / 4 -
                (d : ℝ) ^ 3 / (12 * (n : ℝ))))
          atTop
          (𝓝 (1 * Real.exp ((1 - (d : ℝ) ^ 2) / 4))) := by
      exact hrelative.mul hexp
    have heq : ∀ᶠ n : ℕ in atTop,
        (simplePairingProbability n d /
            Real.exp ((1 - (d : ℝ) ^ 2) / 4 -
              (d : ℝ) ^ 3 / (12 * (n : ℝ)))) *
          Real.exp ((1 - (d : ℝ) ^ 2) / 4 -
            (d : ℝ) ^ 3 / (12 * (n : ℝ))) =
          simplePairingProbability n d := by
      filter_upwards [] with n
      field_simp [ne_of_gt (Real.exp_pos _)]
    simpa using hprod.congr' heq
  have heq : ∀ᶠ n : ℕ in atTop,
      simplePairingProbability n d =
        (((simpleRegularGraphFinset n d).card : ℝ) *
            ((Nat.factorial d) ^ n : ℝ)) /
          (Nat.doubleFactorial (n * d - 1) : ℝ) := by
    filter_upwards [hN] with n hn
    exact simplePairingProbability_eq_graph_card_factorial_div_doubleFactorial hn
  exact hprob.congr' heq

/-- For a fixed even `d ≥ 4`, the probability that a uniform pairing of `Fin n × Fin d` is simple
tends to `exp ((1 - d²) / 4)`. -/
theorem simplePairingProbability_tendsto_exp_fixed_even_degree
    (d : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d) :
    Tendsto (fun n : ℕ => simplePairingProbability n d) atTop
      (𝓝 (Real.exp ((1 - (d : ℝ) ^ 2) / 4))) := by
  have hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d :=
    Filter.Eventually.of_forall (fun n => dvd_mul_of_dvd_right heven n)
  have heq : ∀ᶠ n : ℕ in atTop,
      (((simpleRegularGraphFinset n d).card : ℝ) *
          ((Nat.factorial d) ^ n : ℝ)) /
        (Nat.doubleFactorial (n * d - 1) : ℝ) =
      simplePairingProbability n d := by
    filter_upwards [hN] with n hn
    exact (simplePairingProbability_eq_graph_card_factorial_div_doubleFactorial hn).symm
  exact
    (simpleRegularGraph_enumeration_ratio_tendsto_exp_fixed_even_degree d hd heven).congr'
      heq

/-- The fixed-degree conclusion of Section 5.1 of Feige–Kilian: for even `d ≥ 4`, if the
configuration-model bad mass `configurationUniformBoundPairingRatio n d (k n) (m n)` tends to
zero (with `k n ≥ 16` and `d (m n) ≤ n` eventually), then for all large `n` some simple
`d`-regular graph on `Fin n` satisfies `edgeExpansionAtLeast H d (k n) Q` for every `|Q| ≤ m n`.
The simplicity probability has a positive limit, so the conditioning argument of
`Games.FeigeKilian.RandomRegular.Transfer` applies. -/
theorem eventually_exists_expanding_simple_regular_graph_of_fixed_even_degree
    (d : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (k m : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 16 ≤ k n)
    (hsmall : ∀ᶠ n : ℕ in atTop, d * m n ≤ n)
    (hconfig :
      Tendsto
        (fun n : ℕ =>
          configurationUniformBoundPairingRatio n d (k n) (m n))
        atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree d ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H d (k n) Q := by
  have hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d :=
    Filter.Eventually.of_forall (fun n => dvd_mul_of_dvd_right heven n)
  have hd' : ∀ᶠ n : ℕ in atTop, 4 ≤ d :=
    Filter.Eventually.of_forall (fun _ => hd)
  have henumeration :
      Tendsto
        (fun n : ℕ =>
          (((simpleRegularGraphFinset n d).card : ℝ) *
              ((Nat.factorial d) ^ n : ℝ)) /
            (Nat.doubleFactorial (n * d - 1) : ℝ))
        atTop (𝓝 (Real.exp ((1 - (d : ℝ) ^ 2) / 4))) := by
    apply
      (simplePairingProbability_tendsto_exp_fixed_even_degree d hd heven).congr'
    filter_upwards [hN] with n hn
    exact simplePairingProbability_eq_graph_card_factorial_div_doubleFactorial hn
  exact eventually_exists_expanding_simple_regular_graph_of_graph_enumeration_ratio_tendsto_pos
    (fun _ => d) k m hN hd' hk hsmall hconfig (Real.exp_pos _) henumeration

end
end
end Games.FeigeKilian
