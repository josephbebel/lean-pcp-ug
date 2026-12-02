import PCP.Dinur.Spectral.ExpanderInterface
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Second-moment and geometric-sum facts for Dinur's Lemma 1.6

This module collects the finite probabilistic and analytic facts used in the soundness half
of graph powering (Lemma 1.6 of Dinur, *The PCP theorem by gap amplification*, proved in
Section 6 of the paper). Each is stated over a finite sample space (a `Finset` with
nonnegative weights) and used in `PCP.Dinur.Powering.Soundness`.

* Fact 2.6 (`secondMoment_prob_pos`): the Cauchy–Schwarz
  second-moment lower bound `Pr[X>0] ≥ E[X]² / E[X²]`, in the finite-weight
  form `E[X]² ≤ E[X²] · Pr[X>0]`, and its ratio form `prob_pos_ge_of_moments`
  `Pr[X>0] ≥ E[X]²/E[X²]`, which turns Lemmas 6.2/6.3 into Equation (7).

* The geometric-tail bound of Section 6.2 (`geom_tail_sum_le`):
  `∑_{i<m} rⁱ ≤ 1 / (1 - r)` for `0 ≤ r < 1`, used to bound the
  cross-term sum `∑_{i<j} |λ|^{j-i}` by an `O(√t)` factor.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {ι : Type*}

/-! ## Fact 2.6 (second-moment inequality) -/

/-- **Fact 2.6** (Dinur Section 2.2), finite-probability form.

For a finite sample space `s` with nonnegative weights `w` and a nonnegative
random variable `X`, the (weighted) first moment squared is bounded by the
second moment times the probability mass of the support:
`(∑ w·X)² ≤ (∑ w·X²) · (∑_{X>0} w)`.

Dividing through (when `∑ w·X² > 0`) gives Dinur's `Pr[X>0] ≥ E²[X]/E[X²]`.
The proof is the Cauchy–Schwarz step of Fact 2.6: write the support sum of
`√w·X · √w` and apply `sum_mul_sq_le_sq_mul_sq`. -/
theorem secondMoment_prob_pos (s : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hX : ∀ i ∈ s, 0 ≤ X i) :
    (∑ i ∈ s, w i * X i) ^ 2 ≤
      (∑ i ∈ s, w i * X i ^ 2) * (∑ i ∈ s.filter (fun i => 0 < X i), w i) := by
  classical
  -- Restrict the first-moment sum to the support of `X` (off-support terms are 0).
  set T : Finset ι := s.filter (fun i => 0 < X i) with hT
  have hmean : (∑ i ∈ s, w i * X i) = ∑ i ∈ T, w i * X i := by
    rw [hT, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rcases lt_or_eq_of_le (hX i hi) with hpos | hzero
    · simp [hpos]
    · simp [← hzero]
  have hsq : (∑ i ∈ s, w i * X i ^ 2) = ∑ i ∈ T, w i * X i ^ 2 := by
    rw [hT, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rcases lt_or_eq_of_le (hX i hi) with hpos | hzero
    · simp [hpos]
    · simp [← hzero]
  rw [hmean, hsq]
  -- Cauchy–Schwarz: a i = √(w i) · X i, b i = √(w i), over the support T.
  have hwT : ∀ i ∈ T, 0 ≤ w i := fun i hi => hw i (Finset.mem_of_mem_filter i hi)
  have hkey :=
    Finset.sum_mul_sq_le_sq_mul_sq T (fun i => Real.sqrt (w i) * X i)
      (fun i => Real.sqrt (w i))
  -- Rewrite the three sums in `hkey` into the desired moments.
  have e1 : (∑ i ∈ T, (Real.sqrt (w i) * X i) * Real.sqrt (w i)) =
      ∑ i ∈ T, w i * X i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : Real.sqrt (w i) * Real.sqrt (w i) = w i :=
      Real.mul_self_sqrt (hwT i hi)
    calc Real.sqrt (w i) * X i * Real.sqrt (w i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * X i := by ring
      _ = w i * X i := by rw [h]
  have e2 : (∑ i ∈ T, (Real.sqrt (w i) * X i) ^ 2) = ∑ i ∈ T, w i * X i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hwT i hi)
    rw [mul_pow, this]
  have e3 : (∑ i ∈ T, (Real.sqrt (w i)) ^ 2) = ∑ i ∈ T, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (hwT i hi)
  rw [e1, e2, e3] at hkey
  exact hkey

/-- **Fact 2.6 in ratio form.**  If additionally the second moment `E[X²]` is
positive, the support probability mass is at least `E[X]²/E[X²]`.  This is the
exact statement Dinur uses to convert the moment estimates of Lemmas 6.2/6.3
into the lower bound on `Pr[N>0]` (Equation (7)). -/
theorem prob_pos_ge_of_moments (s : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hX : ∀ i ∈ s, 0 ≤ X i)
    (hpos : 0 < ∑ i ∈ s, w i * X i ^ 2) :
    (∑ i ∈ s, w i * X i) ^ 2 / (∑ i ∈ s, w i * X i ^ 2) ≤
      (∑ i ∈ s.filter (fun i => 0 < X i), w i) := by
  rw [div_le_iff₀ hpos, mul_comm]
  exact secondMoment_prob_pos s w X hw hX

/-! ## Geometric-tail envelope (Section 6.2 cross-term collapse) -/

/-- The finite geometric sum `∑_{i<m} r^i = (r^m - 1)/(r - 1)` for `r ≠ 1`
(`geom_sum_eq`). -/
theorem geom_range_sum {r : ℝ} (hr : r ≠ 1) (m : ℕ) :
    (∑ i ∈ Finset.range m, r ^ i) = (r ^ m - 1) / (r - 1) :=
  geom_sum_eq hr m

/-- **Geometric-tail bound.**  For `0 ≤ r < 1`, the partial geometric sums are
bounded by `1/(1-r)`, uniformly in the number of terms `m`.  Section 6.2 uses this to bound
`∑_{i<j} |λ|^{j-i}` by an `O(√t)` factor (the constant being `1/(1-|λ|)`). -/
theorem geom_tail_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ i ∈ Finset.range m, r ^ i) ≤ 1 / (1 - r) := by
  have hne : r ≠ 1 := ne_of_lt hr1
  rw [geom_range_sum hne m]
  have hden : 0 < 1 - r := by linarith
  have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  -- (r^m - 1)/(r - 1) = (1 - r^m)/(1 - r) ≤ 1/(1 - r)
  have hrne : r - 1 ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
  have heq : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    rw [div_eq_div_iff hrne (by linarith)]
    ring
  rw [heq, div_le_div_iff₀ hden hden]
  nlinarith [hrm, hrm0, hden]

/- Prop 2.5 of Dinur, derived from the spectral gap, is `randomWalkDecay_of_spectralGap` in
`PCP.Dinur.Spectral.MixingLemma`.  Section 6.2 sums its consequence
`E[Zᵢ Zⱼ] ≤ (|F|/|E|)·(|F|/|E| + |λ|^{j-i-1})` over the middle window to get an
`O(√t)·|F|/|E|` bound, using `geom_tail_sum_le` above. -/

end ConstraintGraph
end
end PCP.Dinur
