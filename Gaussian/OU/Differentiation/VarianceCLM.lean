import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian variance of linear functionals

Under `∏ᵢ N(0,1)`, the variance of a continuous linear functional `L` is `∑ᵢ L(eᵢ)²`.
-/

namespace Gaussian
open _root_.MeasureTheory
/-- The variance of a continuous linear functional under a product of independent standard
Gaussians is the sum of its squared coefficients: for `γⁿ = ∏ᵢ N(0,1)` and `L(x) = ∑ᵢ aᵢ xᵢ`
with `aᵢ = L(eᵢ)`, `Var[L; γⁿ] = ∑ᵢ aᵢ²`.

**Proof**: write `Var[∑ᵢ aᵢ Xᵢ]` as the double sum of covariances `cov[aᵢXᵢ, aⱼXⱼ]`. The
coordinates are independent under `Measure.pi`, so the off-diagonal terms vanish, and each
diagonal term is `aᵢ² Var[Xᵢ] = aᵢ²` by `variance_id_gaussianReal`.
-/
lemma variance_continuousLinearMap_pi_gaussianReal {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    let γ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1
    ProbabilityTheory.variance L (MeasureTheory.Measure.pi γ) =
      ∑ i : Fin n, ((L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i)) 1) ^ 2 := by
  intro γ
  -- Define aᵢ = L(eᵢ) where eᵢ = Pi.single i 1 is the i-th basis vector
  let a : Fin n → ℝ := fun i => L (Pi.single i 1)
  have ha : ∀ i, (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i)) 1 = a i := by
    intro i
    simp only [ContinuousLinearMap.comp_apply]
    rfl
  simp_rw [ha]
  -- Step 1: Decompose L(x) = ∑ᵢ xᵢ * aᵢ
  have h_decomp : ∀ x : Fin n → ℝ,
      L x = ∑ i : Fin n, x i * a i := fun x => by
    calc L x = L.toLinearMap x := rfl
      _ = ∑ i, x i • L.toLinearMap (fun j => if i = j then 1 else 0) :=
          L.toLinearMap.pi_apply_eq_sum_univ x
      _ = ∑ i, x i * a i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]
          congr 2
          ext j; simp only [Pi.single_apply, eq_comm]
  -- Step 2: Rewrite variance as variance of the sum
  have h_ae_eq : (L : (Fin n → ℝ) → ℝ) =ᵐ[MeasureTheory.Measure.pi γ]
      fun x => ∑ i : Fin n, x i * a i := by
    filter_upwards with x; exact h_decomp x
  rw [ProbabilityTheory.variance_congr h_ae_eq]
  -- Coordinate projections are in `L²`
  have h_memLp_coord : ∀ i, MeasureTheory.MemLp (fun ω : Fin n → ℝ => ω i) 2
      (MeasureTheory.Measure.pi γ) := fun i => by
    -- Use that measurePreserving_eval gives (Measure.pi γ).map (· i) = γ i
    have hmp := MeasureTheory.measurePreserving_eval γ i
    have h_memLp_id := ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
    exact h_memLp_id.comp_measurePreserving hmp
  have h_memLp_scaled : ∀ i, MeasureTheory.MemLp (fun ω : Fin n → ℝ => ω i * a i) 2
      (MeasureTheory.Measure.pi γ) := fun i =>
    (h_memLp_coord i).mul_const (a i)
  rw [ProbabilityTheory.variance_fun_sum h_memLp_scaled]
  -- Step 3: by independence of the coordinates, only diagonal covariance terms survive
  have h_indep : ProbabilityTheory.iIndepFun (fun i (ω : Fin n → ℝ) => ω i)
      (MeasureTheory.Measure.pi γ) := by
    exact ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  -- Variance of coordinate projection equals 1 (variance of N(0,1))
  have h_var_coord : ∀ i, ProbabilityTheory.variance (fun ω : Fin n → ℝ => ω i)
      (MeasureTheory.Measure.pi γ) = 1 := fun i => by
    have hmp := MeasureTheory.measurePreserving_eval γ i
    -- Var[f ∘ g; μ] = Var[f; μ.map g] when g is measure-preserving
    have hvar := ProbabilityTheory.variance_map (X := id) measurable_id.aemeasurable hmp.aemeasurable
    rw [hmp.map_eq] at hvar
    simp only [Function.comp_def, id_eq] at hvar
    rw [← hvar, ProbabilityTheory.variance_id_gaussianReal]
    simp only [NNReal.coe_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · -- Diagonal term: cov[aᵢXᵢ, aᵢXᵢ] = Var[aᵢXᵢ] = aᵢ² Var[Xᵢ]
    rw [ProbabilityTheory.covariance_self (h_memLp_scaled i).aemeasurable]
    -- Var[fun ω => ω i * a i; Measure.pi γ] = (a i)² * Var[Xᵢ] = (a i)² * 1 = (a i)²
    rw [ProbabilityTheory.variance_mul_const, h_var_coord i, one_mul, sq]
  · -- Off-diagonal: for j ≠ i, cov[aᵢXᵢ, aⱼXⱼ] = 0 by independence
    intro j _ hji
    rw [ProbabilityTheory.covariance_mul_const_left, ProbabilityTheory.covariance_mul_const_right]
    -- cov[Xᵢ, Xⱼ] = 0 for i ≠ j by independence
    have h_cov_zero : ProbabilityTheory.covariance (fun ω : Fin n → ℝ => ω i)
        (fun ω => ω j) (MeasureTheory.Measure.pi γ) = 0 := by
      exact (h_indep.indepFun hji).symm.covariance_eq_zero (h_memLp_coord i) (h_memLp_coord j)
    rw [h_cov_zero]; ring
end Gaussian
