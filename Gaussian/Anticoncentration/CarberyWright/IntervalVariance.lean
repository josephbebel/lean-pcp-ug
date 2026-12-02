import Gaussian.Anticoncentration.CarberyWright.Interval
import Gaussian.Anticoncentration.SmallBall.Prelude
open Finset

/-!
# Carbery–Wright interval-mass bound with arbitrary Gaussian variance

`Gaussian.Anticoncentration.CarberyWright.Interval` gives the interval-mass bound of
Filmus–Kindler–Mossel–Wimmer (CCC 2016) for polynomials of Gaussian variance `1`. This file
proves it for any positive variance `v` (`gaussianPi_real_interval_eval_le_of_variance_pos`), by
subtracting the constant coefficient and dividing by `√v`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace CarberyWright
open Boolean

open Gaussian.SmallBall

namespace MultilinearPoly

@[simp] lemma eval_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    (MultilinearPoly.const n c).eval x = c := by
  classical
  unfold MultilinearPoly.eval MultilinearPoly.const
  rw [Fintype.sum_eq_single ∅]
  · simp
  · intro S hS
    by_cases hSe : S = ∅
    · exact (hS hSe).elim
    · simp [hSe]

end MultilinearPoly

/-- The Gaussian variance of a multilinear polynomial is the sum of its squared nonconstant
coefficients. -/
lemma gaussianVariance_eval_eq_nonemptyCoeffSqSum
    {n : ℕ} (q : MultilinearPoly n) :
    gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 =
      nonemptyCoeffSqSum q := by
  classical
  have hsq := gaussianMean_eval_sq_eq_coeff_empty_sq_add_sum_erase (n := n) q
  have hmean := gaussianMean_eval_eq_coeff_empty (n := n) q
  -- Expand the variance; the `coeff ∅` terms cancel.
  rw [hsq, hmean]
  ring_nf

lemma nonemptyCoeffSqSum_sub_const
    {n : ℕ} (q : MultilinearPoly n) (c : ℝ) :
    nonemptyCoeffSqSum (q - MultilinearPoly.const n c) = nonemptyCoeffSqSum q := by
  classical
  unfold nonemptyCoeffSqSum
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hS0 : S ≠ ∅ := (Finset.mem_erase.1 hS).1
  simp [coeff_sub_const_of_ne_empty (q := q) (c := c) hS0]

lemma nonemptyCoeffSqSum_smul
    {n : ℕ} (a : ℝ) (q : MultilinearPoly n) :
    nonemptyCoeffSqSum (a • q) = (a ^ (2 : ℕ)) * nonemptyCoeffSqSum q := by
  classical
  unfold nonemptyCoeffSqSum
  -- Pull out the scalar from the coefficient squares and factor the constant out of the sum.
  have hcoeff : ∀ S : Finset (Fin n), (a • q).coeff S = a * q.coeff S := by
    intro S
    simp
  calc
    Finset.sum (Finset.univ.erase ∅) (fun S : Finset (Fin n) => ((a • q).coeff S) ^ 2)
        =
      Finset.sum (Finset.univ.erase ∅) (fun S : Finset (Fin n) => (a ^ (2 : ℕ)) * (q.coeff S) ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro S hS
        simp [hcoeff, pow_two, mul_assoc, mul_left_comm, mul_comm]
    _ =
      (a ^ (2 : ℕ)) * Finset.sum (Finset.univ.erase ∅) (fun S : Finset (Fin n) => (q.coeff S) ^ 2) := by
        symm
        simpa [Finset.mul_sum, mul_assoc] using
          (Finset.mul_sum (Finset.univ.erase ∅)
            (fun S : Finset (Fin n) => (q.coeff S) ^ 2) (a ^ (2 : ℕ)))

/-- Carbery–Wright interval-mass bound for a multilinear polynomial `q` of degree at most
`d ≥ 1` with Gaussian variance `v > 0`:
`γ{z | σ < q z ≤ σ + η} ≤ cwConst · d · (η / (2√v))^(1/d)`. -/
theorem gaussianPi_real_interval_eval_le_of_variance_pos
    {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hd : 0 < d)
    (hqdeg : q.hasDegreeAtMost d)
    (v : ℝ)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = v)
    (hv_pos : 0 < v)
    (σ η : ℝ) (hη_pos : 0 < η) :
    (gaussianPi n).real {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
      ≤
      cwConst * (d : ℝ) * (((η / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) := by
  classical
  -- Center the polynomial by its constant coefficient and rescale.
  have hsqrtv_pos : 0 < Real.sqrt v := Real.sqrt_pos.2 hv_pos

  set c : ℝ := q.coeff ∅
  set q0 : MultilinearPoly n := q - MultilinearPoly.const n c
  set q1 : MultilinearPoly n := (1 / Real.sqrt v) • q0

  have hdeg_q0 : q0.hasDegreeAtMost d := by
    intro S hSd
    have hS0 : S ≠ ∅ := by
      by_contra hS
      subst hS
      simp at hSd
    have hcoeff : q.coeff S = 0 := hqdeg S hSd
    simp [q0, coeff_sub_const_of_ne_empty (q := q) (c := c) hS0, hcoeff]

  have hdeg_q1 : q1.hasDegreeAtMost d := by
    intro S hSd
    have h0 : q0.coeff S = 0 := hdeg_q0 S hSd
    simp [q1, h0]

  -- Normalization: `Var(q1) = 1`.
  have hv_eq :
      v = nonemptyCoeffSqSum q := by
    simpa [hvar] using (gaussianVariance_eval_eq_nonemptyCoeffSqSum (n := n) q)
  have hvar1 :
      gaussianMean n (fun z => (q1.eval z) ^ 2) - (gaussianMean n (fun z => q1.eval z)) ^ 2 = 1 := by
    have hvar_q1 :
        gaussianMean n (fun z => (q1.eval z) ^ 2) - (gaussianMean n (fun z => q1.eval z)) ^ 2 =
          nonemptyCoeffSqSum q1 := by
      simpa using (gaussianVariance_eval_eq_nonemptyCoeffSqSum (n := n) q1)
    have hsum_q1 :
        nonemptyCoeffSqSum q1 = 1 := by
      have hsub : nonemptyCoeffSqSum q0 = nonemptyCoeffSqSum q := by
        simpa [q0] using (nonemptyCoeffSqSum_sub_const (n := n) q c)
      have hsmul : nonemptyCoeffSqSum q1 =
          (1 / Real.sqrt v) ^ (2 : ℕ) * nonemptyCoeffSqSum q0 := by
        simpa [q1] using (nonemptyCoeffSqSum_smul (n := n) (a := (1 / Real.sqrt v)) q0)
      have hv_ne : v ≠ 0 := ne_of_gt hv_pos
      have hsqrt_ne : Real.sqrt v ≠ 0 := ne_of_gt hsqrtv_pos
      calc
        nonemptyCoeffSqSum q1
            = (1 / Real.sqrt v) ^ (2 : ℕ) * nonemptyCoeffSqSum q0 := hsmul
        _ = (1 / Real.sqrt v) ^ (2 : ℕ) * nonemptyCoeffSqSum q := by
              simp [hsub]
        _ = (1 / Real.sqrt v) ^ (2 : ℕ) * v := by
              simp [hv_eq]
        _ = 1 := by
              have hv_sqrt_sq : v = (Real.sqrt v) ^ (2 : ℕ) := by
                simpa using (Real.sq_sqrt (le_of_lt hv_pos)).symm
              rw [hv_sqrt_sq]
              simp [pow_two, div_eq_mul_inv, mul_assoc,  mul_comm, hsqrt_ne]
    simp [hvar_q1, hsum_q1]

  -- Rewrite the interval event for `q` as an interval event for `q1`.
  have hset :
      {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η} =
        {z : Fin n → ℝ |
            (σ - c) / Real.sqrt v < q1.eval z ∧
              q1.eval z ≤ (σ - c) / Real.sqrt v + (η / Real.sqrt v)} := by
    ext z
    have hq0 : q0.eval z = q.eval z - c := by
      simp [q0, c]
    have hq1 : q1.eval z = (q.eval z - c) / Real.sqrt v := by
      simp [q1, hq0, div_eq_mul_inv,   mul_comm]
    have hq1mul : q1.eval z * Real.sqrt v = q.eval z - c := by
      have hsqrt_ne : Real.sqrt v ≠ 0 := ne_of_gt hsqrtv_pos
      calc
        q1.eval z * Real.sqrt v = ((q.eval z - c) / Real.sqrt v) * Real.sqrt v := by
          simp [hq1]
        _ = q.eval z - c := by
          field_simp [hsqrt_ne]
    constructor <;> intro hz
    · have hlt : (σ - c) / Real.sqrt v < q1.eval z := by
        have : σ - c < q.eval z - c := by linarith [hz.1]
        have : (σ - c) / Real.sqrt v < (q.eval z - c) / Real.sqrt v := by
          exact (div_lt_div_of_pos_right this hsqrtv_pos)
        simpa [hq1] using this
      have hle : q1.eval z ≤ (σ - c) / Real.sqrt v + η / Real.sqrt v := by
        have : q.eval z - c ≤ (σ + η) - c := by linarith [hz.2]
        have : (q.eval z - c) / Real.sqrt v ≤ ((σ + η) - c) / Real.sqrt v := by
          exact div_le_div_of_nonneg_right (by simpa using this) (le_of_lt hsqrtv_pos)
        have hrew : ((σ + η) - c) / Real.sqrt v = (σ - c) / Real.sqrt v + η / Real.sqrt v := by
          ring_nf
        simpa [hq1, hrew] using this
      exact ⟨hlt, hle⟩
    · have hlt : σ < q.eval z := by
        have : σ - c < q1.eval z * Real.sqrt v := (div_lt_iff₀ hsqrtv_pos).1 hz.1
        have : σ - c < q.eval z - c := by simpa [hq1mul] using this
        linarith
      have hle : q.eval z ≤ σ + η := by
        have hrew : (σ - c) / Real.sqrt v + η / Real.sqrt v = ((σ + η) - c) / Real.sqrt v := by
          ring_nf
        have : q1.eval z ≤ ((σ + η) - c) / Real.sqrt v := by
          simpa [hrew] using hz.2
        have : q1.eval z * Real.sqrt v ≤ (σ + η) - c := (le_div_iff₀ hsqrtv_pos).1 this
        have : q.eval z - c ≤ (σ + η) - c := by simpa [hq1mul] using this
        linarith
      exact ⟨hlt, hle⟩

  -- Apply the normalized Carbery–Wright interval-mass bound to `q1`.
  have hcw :=
    gaussianPi_real_interval_eval_le (q := q1) (d := d) hd hdeg_q1 hvar1
      ((σ - c) / Real.sqrt v) (η / Real.sqrt v) (by
        exact div_pos hη_pos hsqrtv_pos)
  -- Transfer the bound back to `q`.
  have hmono :
      (gaussianPi n).real {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
        ≤
      cwConst * (d : ℝ) * (((η / Real.sqrt v) / 2) ^ (1 / (d : ℝ))) := by
    simpa [hset] using hcw
  simpa using hmono

end CarberyWright

end

end

end Gaussian
