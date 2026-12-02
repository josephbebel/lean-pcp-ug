import Invariance.Mossel.Averaging.Iteration
import Invariance.Mossel.Multilinear.Influence

/-!
# Vector invariance summation estimates

This file formalizes the final summation step in the proof of Theorem 4.1 of Mossel, *Gaussian
bounds for noise correlation of functions* (the invariance principle, called CJ in Lean names).
Once the one-coordinate Lindeberg estimate has the paper's factor
`2 B k^3 η^{-3d} Inf_i(Q)^{3/2}`, Proposition 3.8 (`∑ Inf_i(Q) ≤ d Var(Q)` for degree `≤ d`) and
the low-influence hypothesis turn the sum of coordinate costs into `2 d B k^3 η^{-3d} √τ`.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- The coefficient `2 B k³ / η^{3d}` multiplying each one-coordinate error
`Inf_i(Q)^{3/2}` in the proof of Theorem 4.1 of Mossel. -/
def cjLindebergStepConstant (B η : ℝ) (d k : ℕ) : ℝ :=
  2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d)

theorem cjLindebergStepConstant_nonneg
    {B η : ℝ} {d k : ℕ} (hB : 0 ≤ B) (hη : 0 < η) :
    0 ≤ cjLindebergStepConstant B η d k := by
  unfold cjLindebergStepConstant
  positivity

/--
The final summation in the proof of Theorem 4.1 of Mossel: for `Q` of degree `≤ d` with
`Var(Q) ≤ 1` and all influences at most `τ`, the one-coordinate errors sum to at most
`cjLindebergStepConstant B η d k * (d √τ)`.
-/
theorem sum_cjLindebergInfluenceErrors_le
    {τ : ℝ} {d : ℕ} {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1) :
    (∑ i : Fin n,
        cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i)))
      ≤
    cjLindebergStepConstant B η d k * ((d : ℝ) * Real.sqrt τ) := by
  have hsum :
      (∑ i : Fin n, Q.influence i * Real.sqrt (Q.influence i))
        ≤ (d : ℝ) * Real.sqrt τ := by
    have hbase :=
      Q.sum_influence_mul_sqrt_le_sqrt_tau_mul_degree_mul_variance
        hsupp hsmall
    have hdvar : (d : ℝ) * Q.variance ≤ (d : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
    calc
      (∑ i : Fin n, Q.influence i * Real.sqrt (Q.influence i))
          ≤ Real.sqrt τ * ((d : ℝ) * Q.variance) := hbase
      _ ≤ Real.sqrt τ * ((d : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left hdvar (Real.sqrt_nonneg τ)
      _ = (d : ℝ) * Real.sqrt τ := by
          ring
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum
    (cjLindebergStepConstant_nonneg hB hη)

/--
The estimate `sum_cjLindebergInfluenceErrors_le` with the coefficient written out as
`2 B k^3 / η^(3d)`.
-/
theorem sum_cjLindebergInfluenceErrors_le_paper
    {τ : ℝ} {d : ℕ} {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1) :
    (∑ i : Fin n,
        cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i)))
      ≤
    2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
      Real.sqrt τ / η ^ (3 * d) := by
  have h :=
    Q.sum_cjLindebergInfluenceErrors_le
      hB hη hsupp hsmall hvar
  calc
    (∑ i : Fin n,
        cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i)))
        ≤ cjLindebergStepConstant B η d k * ((d : ℝ) * Real.sqrt τ) := h
    _ = 2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / η ^ (3 * d) := by
        unfold cjLindebergStepConstant
        ring

/--
Theorem 4.1 of Mossel in hybrid form, given the one-coordinate Lindeberg estimate. The sequence
`E t` is the expectation of the test function after the first `t` ensembles have been replaced;
if each step costs at most `cjLindebergStepConstant B η d k * Inf_i(Q)^{3/2}`, then
`|E 0 - E n| ≤ cjLindebergStepConstant B η d k * (d √τ)`.
-/
theorem cjEndpointError_le
    {τ : ℝ} {d : ℕ} {B η : ℝ}
    (E : ℕ → ℝ)
    (hB : 0 ≤ B) (hη : 0 < η)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hstep : ∀ i : Fin n,
      |E (i : ℕ) - E ((i : ℕ) + 1)|
        ≤ cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i))) :
    |E 0 - E n| ≤
      cjLindebergStepConstant B η d k * ((d : ℝ) * Real.sqrt τ) := by
  let step : ℕ → ℝ := fun t =>
    if ht : t < n then
      cjLindebergStepConstant B η d k *
        (Q.influence ⟨t, ht⟩ * Real.sqrt (Q.influence ⟨t, ht⟩))
    else
      0
  have hchain :
      |E 0 - E n| ≤ (Finset.range n).sum step :=
    abs_chain_endpoint_le_sum_range_step_bounds E step
      (fun t ht => by
        simpa [step, ht] using hstep ⟨t, ht⟩)
  have hrange :
      (Finset.range n).sum step =
        ∑ i : Fin n,
          cjLindebergStepConstant B η d k *
            (Q.influence i * Real.sqrt (Q.influence i)) := by
    rw [← Fin.sum_univ_eq_sum_range step n]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    simp [step, i.isLt]
  have hsum :=
    Q.sum_cjLindebergInfluenceErrors_le
      hB hη hsupp hsmall hvar
  calc
    |E 0 - E n| ≤ (Finset.range n).sum step := hchain
    _ =
        ∑ i : Fin n,
          cjLindebergStepConstant B η d k *
            (Q.influence i * Real.sqrt (Q.influence i)) := hrange
    _ ≤ cjLindebergStepConstant B η d k * ((d : ℝ) * Real.sqrt τ) := hsum

/--
The bound `cjEndpointError_le` with the coefficient written out in the normalization of the
statement of Theorem 4.1 of Mossel.
-/
theorem cjEndpointError_le_paper
    {τ : ℝ} {d : ℕ} {B η : ℝ}
    (E : ℕ → ℝ)
    (hB : 0 ≤ B) (hη : 0 < η)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hstep : ∀ i : Fin n,
      |E (i : ℕ) - E ((i : ℕ) + 1)|
        ≤ cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / η ^ (3 * d) := by
  have h :=
    Q.cjEndpointError_le E hB hη hsupp hsmall hvar hstep
  calc
    |E 0 - E n|
        ≤ cjLindebergStepConstant B η d k * ((d : ℝ) * Real.sqrt τ) := h
    _ = 2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / η ^ (3 * d) := by
        unfold cjLindebergStepConstant
        ring

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
