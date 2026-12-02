import PCP.Dinur.Amplification.RandomWalk
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# From the two moment bounds to `√t` amplification (Dinur §6.1, Eq (7))

This module carries out the real-arithmetic step that turns the two
moment estimates of Section 6 of Dinur, *The PCP theorem by gap amplification* (Lemma 6.2,
first moment, and Lemma 6.3, second moment) into the lower bound on `Pr[N>0]` of Equation (7),
and then into the saturated bound `Ω(√t)·min(UNSAT, 1/t)` of Lemma 6.1 / Lemma 1.6.

Everything here is stated over an abstract finite weighted sample space
(`s : Finset ι` with nonnegative weights `w`) and an abstract nonnegative random
variable `N`.  The only inputs are

* `EN ≥ c₁·√t·ρ`        (Lemma 6.2: `|I| ≈ √t` indicators each of mean
  `Ω(1)·ρ`, where `ρ = |F|/|E|`), and
* `EN2 ≤ c₂·√t·ρ`       (Lemma 6.3: `E[Z²] ≤ O(√t)·ρ` once the cross-term
  sum is bounded by `geom_tail_sum_le` and `ρ ≤ 1/√t`),

with `0 < c₁`, `0 < c₂`, `0 ≤ ρ`, `0 < EN2`.  We conclude, via
Fact 2.6 (`ConstraintGraph.prob_pos_ge_of_moments` in
`PCP.Dinur.Amplification.RandomWalk`):

* `Pr[N>0] ≥ EN²/EN2 ≥ (c₁²/c₂)·√t·ρ`   (`amplification_from_moments`).

When `min(UNSAT, 1/t) ≤ ρ` (in the paper `ρ = |F|/|E| = min(UNSAT, 1/t)`, Eq (6)), this yields
`(c₁²/c₂)·√t·min(UNSAT, 1/t) ≤ Pr[N>0]` (`amplification_envelope`), the form used by
`PoweringData.UNSAT_power_ge_amplified_of_moments` in `PCP.Dinur.Powering.Soundness`, since
`Pr[N>0] ≤ UNSAT(Gᵗ)`.

The saturation at `1/t` comes from the choice of `ρ` (the edge set `F` in the paper): the
second-moment bound `EN2 ≤ c₂·√t·ρ` of Lemma 6.3 needs `ρ ≤ 1/√t`, and
`min(UNSAT, 1/t) ≤ 1/t ≤ 1/√t` for `t ≥ 1` (`rho_le_inv_sqrt`).
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {ι : Type*}

/-! ## Pure arithmetic core: ratio of the moment envelopes -/

/-- **Quotient monotonicity for the moment ratio.**  If the first moment is at
least `A ≥ 0` and the (positive) second moment is at most `B`, then the
Paley–Zygmund ratio `EN²/EN2` is at least `A²/B`.

This is the elementary `gcongr` step `EN²/EN2 ≥ A²/B` underlying Equation (7):
the numerator only increases and the denominator only decreases. -/
theorem moment_ratio_ge {EN EN2 A B : ℝ}
    (hA : 0 ≤ A) (hEN : A ≤ EN) (hB0 : 0 < B) (hEN2 : EN2 ≤ B)
    (hEN2pos : 0 < EN2) :
    A ^ 2 / B ≤ EN ^ 2 / EN2 := by
  have hEN0 : 0 ≤ EN := le_trans hA hEN
  have hA2 : A ^ 2 ≤ EN ^ 2 := by nlinarith [hA, hEN, hEN0]
  -- A²/B ≤ EN²/B ≤ EN²/EN2: numerator up, denominator down.
  have hEN2sq : (0 : ℝ) ≤ EN ^ 2 := by positivity
  calc A ^ 2 / B ≤ EN ^ 2 / B := div_le_div_of_nonneg_right hA2 hB0.le
    _ ≤ EN ^ 2 / EN2 := div_le_div_of_nonneg_left hEN2sq hEN2pos hEN2

/-- **Collapse of the envelope ratio.**  With the explicit envelopes
`A = c₁·√t·ρ` and `B = c₂·√t·ρ` (`c₁, c₂ > 0`, `ρ ≥ 0`), the moment ratio
`A²/B` equals exactly `(c₁²/c₂)·√t·ρ`:
`(c₁√t ρ)² / (c₂√t ρ) = (c₁²/c₂)·√t·ρ`.

We treat the degenerate factor `√t·ρ = 0` (i.e. `t = 0` or `ρ = 0`) uniformly:
both sides are then `0`. -/
theorem envelope_ratio_eq (c1 c2 t rho : ℝ)
    (hc2 : 0 < c2) (hrho : 0 ≤ rho) :
    (c1 * Real.sqrt t * rho) ^ 2 / (c2 * Real.sqrt t * rho)
      = (c1 ^ 2 / c2) * Real.sqrt t * rho := by
  have hsqrt : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  rcases eq_or_lt_of_le hsqrt with hs0 | hspos
  · -- √t = 0
    rw [← hs0]; ring
  · rcases eq_or_lt_of_le hrho with hr0 | hrpos
    · -- ρ = 0
      rw [← hr0]; ring
    · -- generic positive case: clear denominators
      have hden : c2 * Real.sqrt t * rho ≠ 0 := by positivity
      field_simp

/-- **Numeric envelope lower bound for the moment ratio.**  Combining
`moment_ratio_ge` with `envelope_ratio_eq`: if the first moment is at least
`c₁·√t·ρ` and the (positive) second moment is at most `c₂·√t·ρ`, then the
Paley–Zygmund ratio `EN²/EN2` is at least `(c₁²/c₂)·√t·ρ`.  This is the
arithmetic heart of Equation (7). -/
theorem moment_ratio_ge_envelope {EN EN2 c1 c2 t rho : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho : 0 ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤ EN)
    (hEN2pos : 0 < EN2) (hEN2 : EN2 ≤ c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * rho ≤ EN ^ 2 / EN2 := by
  have hA : 0 ≤ c1 * Real.sqrt t * rho := by positivity
  have hB0 : 0 < c2 * Real.sqrt t * rho := lt_of_lt_of_le hEN2pos hEN2
  have hstep :=
    moment_ratio_ge (A := c1 * Real.sqrt t * rho) (B := c2 * Real.sqrt t * rho)
      hA hEN hB0 hEN2 hEN2pos
  rwa [envelope_ratio_eq c1 c2 t rho hc2 hrho] at hstep

/-! ## Equation (7): assembled second-moment lower bound on `Pr[N>0]`

We now plug the arithmetic envelope into Fact 2.6
(`prob_pos_ge_of_moments`, in `PCP.Dinur.Amplification.RandomWalk`), over an
abstract finite weighted sample space `s` with nonnegative weights `w` and a
nonnegative random variable `N`.  The hypotheses are exactly the outputs of
Lemmas 6.2 and 6.3 expressed on this space:

* `EN  := ∑ w·N   ≥ c₁·√t·ρ`,
* `EN2 := ∑ w·N²  ≤ c₂·√t·ρ`   (and `> 0`),

and the conclusion is the support mass `Pr[N>0] := ∑_{N>0} w ≥ (c₁²/c₂)·√t·ρ`. -/

/-- **Amplification from moments (Equation (7)).**  On a finite weighted sample
space, a nonnegative random variable `N` whose first moment dominates
`c₁·√t·ρ` and whose (positive) second moment is dominated by `c₂·√t·ρ` has
support probability mass at least `(c₁²/c₂)·√t·ρ`:
`Pr[N>0] ≥ EN²/EN2 ≥ (c₁²/c₂)·√t·ρ`.

The first inequality is Fact 2.6 (`prob_pos_ge_of_moments`); the second is the
arithmetic envelope `moment_ratio_ge_envelope`.  This is precisely Dinur's
Equation (7), with `ρ = |F|/|E|`. -/
theorem amplification_from_moments
    (s : Finset ι) (w N : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hN : ∀ i ∈ s, 0 ≤ N i)
    (c1 c2 t rho : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho : 0 ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤ ∑ i ∈ s, w i * N i)
    (hEN2pos : 0 < ∑ i ∈ s, w i * N i ^ 2)
    (hEN2 : (∑ i ∈ s, w i * N i ^ 2) ≤ c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * rho ≤
      (∑ i ∈ s.filter (fun i => 0 < N i), w i) := by
  -- Fact 2.6: Pr[N>0] ≥ EN²/EN2.
  have hfact :
      (∑ i ∈ s, w i * N i) ^ 2 / (∑ i ∈ s, w i * N i ^ 2) ≤
        (∑ i ∈ s.filter (fun i => 0 < N i), w i) :=
    prob_pos_ge_of_moments s w N hw hN hEN2pos
  -- Arithmetic envelope: EN²/EN2 ≥ (c₁²/c₂)·√t·ρ.
  have henv :
      (c1 ^ 2 / c2) * Real.sqrt t * rho ≤
        (∑ i ∈ s, w i * N i) ^ 2 / (∑ i ∈ s, w i * N i ^ 2) :=
    moment_ratio_ge_envelope hc1 hc2 hrho hEN hEN2pos hEN2
  exact le_trans henv hfact

/-! ## Saturation regime and the `√t · min(UNSAT, 1/t)` envelope

In the paper the density `ρ = |F|/|E|` is chosen to be `min(UNSAT_σ(G), 1/t)`
(Equation (6)); the second-moment bound of Lemma 6.3 is available precisely
because this `ρ` satisfies `ρ ≤ 1/√t` (it is `≤ 1/t ≤ 1/√t` for `t ≥ 1`).  We
record that licensing fact and then specialise `amplification_from_moments` to
`ρ = min(UNSAT, 1/t)`, giving the envelope used by
`UNSAT_power_ge_amplified_of_moments`. -/

/-- The chosen density `ρ = min(u, 1/t)` satisfies `ρ ≤ 1/√t` for `t ≥ 1`, which
is the hypothesis under which Lemma 6.3's second-moment bound holds.  (For
`t ≥ 1`, `√t ≤ t`, hence `1/t ≤ 1/√t`.) -/
theorem rho_le_inv_sqrt {u t : ℝ} (ht : 1 ≤ t) :
    min u (1 / t) ≤ 1 / Real.sqrt t := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  -- √t ≤ t since 1 ≤ t, via `Real.sqrt_le_iff`: √t ≤ t ↔ 0 ≤ t ∧ t ≤ t².
  have hsle : Real.sqrt t ≤ t := by
    rw [Real.sqrt_le_iff]
    refine ⟨ht0.le, ?_⟩
    nlinarith [ht]
  have hinv : 1 / t ≤ 1 / Real.sqrt t := by
    apply one_div_le_one_div_of_le hsqrt_pos hsle
  exact le_trans (min_le_right _ _) hinv

/-- **Saturated `√t` amplification bound.**  If `0 ≤ t`, `0 ≤ u`, `min(u, 1/t) ≤ ρ`, and the
moment hypotheses of `amplification_from_moments` hold at `ρ`, then

`(c₁²/c₂)·√t·min(u, 1/t) ≤ Pr[N>0]`.

In the paper `u = UNSAT_σ(G)` and `ρ = min(u, 1/t)` (Equation (6)). Setting `β = c₁²/c₂`,
this lower bound together with `Pr[N>0] ≤ UNSAT(Gᵗ)` (`walkEdgeRel_rejects`) gives
Lemma 6.1, in the form of `UNSAT_power_ge_amplified_of_moments`. -/
theorem amplification_envelope
    (s : Finset ι) (w N : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hN : ∀ i ∈ s, 0 ≤ N i)
    (c1 c2 t u rho : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hmin_le_rho : min u (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤ ∑ i ∈ s, w i * N i)
    (hEN2pos : 0 < ∑ i ∈ s, w i * N i ^ 2)
    (hEN2 : (∑ i ∈ s, w i * N i ^ 2) ≤ c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * min u (1 / t) ≤
      (∑ i ∈ s.filter (fun i => 0 < N i), w i) := by
  -- `min u (1/t) ≥ 0`, hence `ρ ≥ 0`.
  have hmin_nonneg : 0 ≤ min u (1 / t) := by
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · apply le_min hu
      rw [← ht0]; simp
    · apply le_min hu
      positivity
  have hrho : 0 ≤ rho := le_trans hmin_nonneg hmin_le_rho
  -- Paley–Zygmund in `ρ`-form: `(c₁²/c₂)·√t·ρ ≤ Pr[N>0]`.
  have hfm :
      (c1 ^ 2 / c2) * Real.sqrt t * rho ≤
        (∑ i ∈ s.filter (fun i => 0 < N i), w i) :=
    amplification_from_moments s w N hw hN c1 c2 t rho hc1 hc2 hrho hEN hEN2pos hEN2
  -- Replace `ρ` by the smaller `min(u, 1/t)` in the conclusion.
  refine le_trans ?_ hfm
  have hcoef : 0 ≤ (c1 ^ 2 / c2) * Real.sqrt t := by positivity
  exact mul_le_mul_of_nonneg_left hmin_le_rho hcoef
