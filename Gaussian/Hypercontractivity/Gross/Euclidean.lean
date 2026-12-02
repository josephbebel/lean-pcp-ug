import Gaussian.Entropy.Euclidean
import Gaussian.Hypercontractivity.Gross.Dirichlet
import Gaussian.Hypercontractivity.Gross.Entropy
import Gaussian.BakryLedoux.Leibniz
import Gaussian.BakryLedoux.WeightedQuantile
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Euclidean.OUContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Euclidean forms of the Gross–Nelson quantities

Restatements of the regularized orbit, the moment `A_ε`, the moment-log and the entropy of
`Gaussian.Hypercontractivity.Gross` as integrals over Euclidean Gaussian space
`GaussianSpaceEuc n`, where gradients and the carré du champ are defined, and the chain rule
`Γ(u^{q/2}) = (q/2)² u^(q-2) Γ(u)` for positive `u` of class `C¹`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The regularized orbit `u_ε(t) = P_t f + ε` as a function on Euclidean Gaussian space. -/
def gaussianUεEuc
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ε t : ℝ) :
    Gaussian.GaussianSpaceEuc n → ℝ :=
  fun x => gaussianUε n f ε t x.ofLp

lemma gaussianUεEuc_pos
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hε : 0 < ε) :
    ∀ x, 0 < gaussianUεEuc n f ε t x := by
  intro x
  simpa [gaussianUεEuc] using
    gaussianUε_pos (n := n) (f := f) (ε := ε) (t := t) hf_nonneg hε x.ofLp

lemma gaussianGrossQ_two_le_of_mem_Ioo
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    2 ≤ gaussianGrossQ t := by
  exact gaussianGrossQ_two_le_of_nonneg ht.1.le

/-- Uniform upper bound for the Gross exponent curve on `Set.Ioo 0 T`.

This is the general-`T` form of `gaussianGrossQ_le_three_of_mem_Ioo`, which is the special case
`T = Real.log (Real.sqrt 2)`, where `gaussianGrossQ T = 3`. -/
lemma gaussianGrossQ_le_of_mem_Ioo
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    gaussianGrossQ t ≤ gaussianGrossQ T :=
  gaussianGrossQ_le_of_le ht.2.le

lemma gaussianMean_eq_integral_euc
    {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n g = ∫ x, g x.ofLp ∂Gaussian.gaussianMeasureEuc n := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [Gaussian.gaussianMeasureEuc_eq_map]
  exact
    (MeasureTheory.integral_map_equiv (Gaussian.euclideanToCoord n) (fun y => g y)).symm

lemma gaussianAε_eq_integral_euc
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ} :
    gaussianAε n f ε t =
      ∫ x, (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t ∂Gaussian.gaussianMeasureEuc n := by
  unfold gaussianAε
  simpa [gaussianUεEuc] using
    (gaussianMean_eq_integral_euc
      (n := n) (g := fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t))

lemma gaussianGrossMomentLog_eq_integral_euc
    {n : ℕ} {u : Gaussian.GaussianSpaceEuc n → ℝ} {q : ℝ} :
    gaussianGrossMomentLog n (fun x => u (WithLp.toLp 2 x)) q =
      ∫ x, u x ^ q * Real.log (u x) ∂Gaussian.gaussianMeasureEuc n := by
  unfold gaussianGrossMomentLog
  simpa using
    (gaussianMean_eq_integral_euc
      (n := n) (g := fun x => u (WithLp.toLp 2 x) ^ q * Real.log (u (WithLp.toLp 2 x))))

lemma gaussianGrossEntropy_eq_entropyEuc
    {n : ℕ} {u : Gaussian.GaussianSpaceEuc n → ℝ} {q : ℝ} :
    gaussianGrossEntropy n (fun x => u (WithLp.toLp 2 x)) q =
      gaussianEntropyEuc n (fun x => u x ^ q) := by
  unfold gaussianGrossEntropy gaussianEntropyEuc
  have h1 :=
    gaussianMean_eq_integral_euc
      (n := n)
      (g := fun x => (fun y => u (WithLp.toLp 2 y)) x ^ q * Real.log ((fun y => u (WithLp.toLp 2 y)) x ^ q))
  have h2 :=
    gaussianMean_eq_integral_euc
      (n := n) (g := fun x => (fun y => u (WithLp.toLp 2 y)) x ^ q)
  rw [show Gaussian.gaussianMean n (fun x => u (WithLp.toLp 2 x) ^ q * Real.log (u (WithLp.toLp 2 x) ^ q)) =
      Gaussian.gaussianMean n (fun x => u (WithLp.toLp 2 x) ^ q * Real.log (u (WithLp.toLp 2 x) ^ q)) by rfl]
  rw [show Gaussian.gaussianMean n (fun x => u (WithLp.toLp 2 x) ^ q) =
      Gaussian.gaussianMean n (fun x => u (WithLp.toLp 2 x) ^ q) by rfl]
  rw [h1, h2]

/-- The carré du champ of a power: `Γ(u^{q/2}) = (q/2)² u^(q-2) Γ(u)` for positive `u` of class
`C¹` and `q/2 ≥ 1`. -/
lemma carreduChampSelfEuc_rpow_comp
    {n : ℕ} {u : Gaussian.GaussianSpaceEuc n → ℝ} {q : ℝ}
    (hq : (1 : ℝ) ≤ q / 2)
    (hu : ContDiff ℝ 1 u)
    (hu_pos : ∀ x, 0 < u x) (x : Gaussian.GaussianSpaceEuc n) :
    Gaussian.carreduChampSelfEuc (fun y => u y ^ (q / 2)) x =
      ((q / 2) ^ 2) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x := by
  have hΦ1 : ContDiff ℝ 1 (fun y : ℝ => y ^ (q / 2)) := by
    have hq' : ((1 : ℕ) : ℝ) ≤ q / 2 := by simpa using hq
    simpa using Real.contDiff_rpow_const_of_le (n := 1) hq'
  have h_grad_chain :
      ∀ i, Gaussian.eGrad (fun y => u y ^ (q / 2)) x i =
        (q / 2) * u x ^ (q / 2 - 1) * Gaussian.eGrad u x i := by
    intro i
    rw [show (fun y => u y ^ (q / 2)) = (fun y => ((fun z : ℝ => z ^ (q / 2)) ∘ u) y) by rfl]
    rw [Gaussian.eGrad_comp_scalar (fun y : ℝ => y ^ (q / 2)) u hΦ1 hu x i]
    rw [Real.deriv_rpow_const (u x) (q / 2)]
  calc
    Gaussian.carreduChampSelfEuc (fun y => u y ^ (q / 2)) x
        = ∑ i : Fin n,
            Gaussian.eGrad (fun y => u y ^ (q / 2)) x i *
              Gaussian.eGrad (fun y => u y ^ (q / 2)) x i := by
            simp [Gaussian.carreduChampSelfEuc, Gaussian.carreduChampEuc]
    _ = ∑ i : Fin n,
          (((q / 2) * u x ^ (q / 2 - 1)) * ((q / 2) * u x ^ (q / 2 - 1))) *
            ((Gaussian.eGrad u x i) ^ 2) := by
          congr 1
          ext i
          rw [h_grad_chain i]
          ring
    _ = (((q / 2) * u x ^ (q / 2 - 1)) * ((q / 2) * u x ^ (q / 2 - 1))) *
          ∑ i : Fin n, (Gaussian.eGrad u x i) ^ 2 := by
          rw [Finset.mul_sum]
    _ = ((q / 2) ^ 2) * (u x ^ (q / 2 - 1)) ^ (2 : ℕ) * ∑ i : Fin n, (Gaussian.eGrad u x i) ^ 2 := by
          ring
    _ = ((q / 2) ^ 2) * u x ^ (q - 2) * ∑ i : Fin n, (Gaussian.eGrad u x i) ^ 2 := by
          have hsq :
              (u x ^ (q / 2 - 1)) ^ (2 : ℕ) = u x ^ (q - 2) := by
            calc
              (u x ^ (q / 2 - 1)) ^ (2 : ℕ) = (u x ^ (q / 2 - 1)) ^ (2 : ℝ) := by
                simp
              _ = u x ^ ((q / 2 - 1) * 2) := by
                rw [← Real.rpow_mul (hu_pos x).le]
              _ = u x ^ (q - 2) := by congr 1; ring
          rw [hsq]
    _ = ((q / 2) ^ 2) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x := by
          simp [Gaussian.carreduChampSelfEuc, Gaussian.carreduChampEuc, pow_two, mul_assoc]

end

end Gaussian
