import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.TwoVariable.ThirdMomentSup

/-!
# Cube-vs-Gaussian invariance for an arbitrary low-degree multilinear polynomial

The smooth invariance statements in `Invariance.FKMW.CubeGaussian.Endgame.Smooth` are stated for
harmonic extensions of slice functions and bound the Lindeberg sum with a *uniform*
per-coordinate bound, which gives an error `n * √(τ³)` that grows with `n`.
Here the Lindeberg sum is bounded for an arbitrary `MultilinearPoly n` of degree `≤ d` at general
`p`, keeping the per-coordinate derivative energy

  `derivEnergy q k = ∑_{S ∋ k} (q.coeff S)²`,

so that the error is a multiple of `∑_k (derivEnergy q k)^{3/2}`
(`abs_gaussianMean_sub_cubeMeanP_le`). The two helper bounds `sum_derivEnergy_le` and
`sum_sqrt_mul_pow_three_le` give `∑_k (derivEnergy q k)^{3/2} ≤ √τ · d ∑_S (q.coeff S)²` when
every `derivEnergy q k ≤ τ`.

The proof uses:
* `TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSupPoly`
  (Lindeberg telescoping for products `ψ(poly1) * χ(linearSum)`, used with `χ ≡ 1`);
* the hypercontractive `2 → 4` bound for each hybrid of the Lindeberg replacement,
  `integral_eval_replaceOn_abs_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_abs_pow_two`;
* the `L²` identity for each hybrid, `integral_eval_sq_replaceOn_eq_sum_coeff_sq`;
* the `L³ ≤ √(L² L⁴)` Hölder step.
-/

namespace Boolean.KindlerSafra
section

open Gaussian Invariance.FKMW.CubeGaussian MeasureTheory ProbabilityTheory
open scoped BigOperators
open Slice Invariance.FKMW.CubeGaussian Invariance.FKMW

noncomputable section

/-- Derivative energy of `q` in direction `k`: the squared `L²` mass of `∂_k q`. -/
def derivEnergy {n : ℕ} (q : MultilinearPoly n) (k : Fin n) : ℝ :=
  ∑ T : Finset (Fin n), ((discreteDerivativePoly q k).coeff T) ^ 2

lemma derivEnergy_nonneg {n : ℕ} (q : MultilinearPoly n) (k : Fin n) : 0 ≤ derivEnergy q k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `derivEnergy q k = ∑_{S ∋ k} (q.coeff S)²`. -/
lemma derivEnergy_eq {n : ℕ} (q : MultilinearPoly n) (k : Fin n) :
    derivEnergy q k = ∑ S : Finset (Fin n), if k ∈ S then (q.coeff S) ^ 2 else 0 := by
  classical
  unfold derivEnergy discreteDerivativePoly
  simp only [apply_ite (fun t : ℝ => t ^ 2), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_ite, Finset.sum_const_zero,
    add_zero]
  -- bijection `T ↦ insert k T` from `{k ∉ T}` to `{k ∈ S}`
  refine Finset.sum_bij (fun T _ => insert k T) ?_ ?_ ?_ ?_
  · intro T _; simp
  · intro T₁ h₁ T₂ h₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [← Finset.erase_insert h₁, ← Finset.erase_insert h₂, h]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase k, by simp, Finset.insert_erase hS⟩
  · intro T _; rfl

/-- Third moment of the Lindeberg term `polySplitB q k` at the hybrid in which the coordinates in
`s` are replaced, for a degree-`≤ d` multilinear polynomial `q`:
`∫ |∂_k q|³ ≤ √((replaceOnK p)^{2d} · (derivEnergy q k)³)`. -/
lemma stage_thirdMoment_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {n : ℕ}
    (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d) (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |Lindeberg.polySplitB q k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)
        ∂(μΩ (n := n) p))
      ≤ Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * (derivEnergy q k) ^ (3 : ℕ)) := by
  classical
  have : IsProbabilityMeasure (μΩ (n := n) p) :=
    μ_isProbabilityMeasure (n := n) (p := p) hp0.le hp1.le
  set D : MultilinearPoly n := discreteDerivativePoly q k with hD
  set u : Ω n → ℝ := fun ω =>
    D.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω) with hu
  have hpt : ∀ ω, Lindeberg.polySplitB q k (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω) = u ω := by
    intro ω
    simpa [u, D] using Lindeberg.polySplitB_eq_discreteDerivativePoly_eval q k
      (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)
  simp_rw [hpt]
  have hu_meas : Measurable u := by
    have hEval : Measurable (fun z : Fin n → ℝ => D.eval z) := MultilinearPoly.measurable_eval D
    exact hEval.comp (measurable_pi_iff.mpr fun i =>
      measurable_replaceOn (n := n) (p0 := p) (s := s) (i := i))
  have hu4 : Integrable (fun ω => |u ω| ^ (4 : ℕ)) (μΩ (n := n) p) := by
    have h := integrable_eval_replaceOn_pow_four (n := n) (p0 := p) hp0 hp1 s D
    refine (h.congr ?_)
    filter_upwards with ω
    simp [u, abs_pow_four_eq_pow_four_local]
  have hu2 : Integrable (fun ω => |u ω| ^ (2 : ℕ)) (μΩ (n := n) p) :=
    MeasureTheory.integrable_pow_two_of_integrable_pow_four
      (by simpa only [Real.norm_eq_abs] using hu_meas.norm.aestronglyMeasurable) hu4
  have h23 := integral_abs_pow_three_sq_le_mul_integral_abs_pow_two_integral_abs_pow_four
    (μ := μΩ (n := n) p) u hu_meas hu2 hu4
  have hI2 : (∫ ω, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) = derivEnergy q k := by
    have h := integral_eval_sq_replaceOn_eq_sum_coeff_sq (n := n) p hp0 hp1 D s
    simpa [u, D, derivEnergy, abs_pow_two_eq_pow_two] using h
  have hI4 := integral_eval_replaceOn_abs_pow_four_le_pow_replaceOnK_sq_degree_mul_sq_integral_eval_replaceOn_abs_pow_two
    p hp0 hp1 d D (discreteDerivativePoly_hasDegreeAtMost q d hq k) s
  change (∫ ω, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p)) ≤ _ * (∫ ω, |u ω| ^ (2 : ℕ) ∂(μΩ (n := n) p)) ^ 2
    at hI4
  rw [hI2] at h23 hI4
  have hE := derivEnergy_nonneg q k
  have hsq : (∫ ω, |u ω| ^ (3 : ℕ) ∂(μΩ (n := n) p)) ^ 2 ≤
      (((replaceOnK p) ^ (2 : ℕ)) ^ d) * (derivEnergy q k) ^ (3 : ℕ) := by
    calc _ ≤ derivEnergy q k * ∫ ω, |u ω| ^ (4 : ℕ) ∂(μΩ (n := n) p) := h23
      _ ≤ derivEnergy q k * ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * (derivEnergy q k) ^ 2) :=
          mul_le_mul_of_nonneg_left hI4 hE
      _ = _ := by ring
  exact Real.le_sqrt_of_sq_le hsq

/-- The supremum over hybrids, `polySplitBThirdMomentSupPoly`, obeys the bound of
`stage_thirdMoment_le`. -/
lemma polySplitBThirdMomentSupPoly_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {n : ℕ}
    (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d) (k : Fin n) :
    Invariance.FKMW.TwoVarInvariance.RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly (n := n) q p k
      ≤ Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * (derivEnergy q k) ^ (3 : ℕ)) := by
  classical
  unfold Invariance.FKMW.TwoVarInvariance.RhsBound.CubeGaussian.polySplitBThirdMomentSupPoly
  refine Finset.sup'_le _ _ ?_
  intro s _
  exact stage_thirdMoment_le p hp0 hp1 d q hq k s


/-- Smooth cube-vs-Gaussian invariance for an arbitrary degree-`≤ d` multilinear polynomial `q`:
for `ψ` of class `C³` with `|ψ'''| ≤ M`, the difference between the Gaussian and `μ_p` means of
`ψ ∘ q` is at most `(M/6) (1/√(p(1-p)) + 3) ∑_k √((replaceOnK p)^{2d} (derivEnergy q k)³)`. -/
theorem abs_gaussianMean_sub_cubeMeanP_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {n : ℕ}
    (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (A0 A1 A2 M : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ A0) (hψ1 : ∀ t, |deriv ψ t| ≤ A1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2) (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ M) :
    |Gaussian.gaussianMean n (fun z => ψ (q.eval z)) -
        cubeMeanP n p (fun x => ψ (q.eval (fun i => stdBool p (x i))))|
      ≤ (1 / 6 : ℝ) * (M * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
          ∑ k : Fin n, Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * (derivEnergy q k) ^ (3 : ℕ)) := by
  classical
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hψ3 0)
  have hχ : ContDiff ℝ 3 (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have h := Invariance.FKMW.TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_sum_polySplitBThirdMomentSupPoly
    q p hp0 hp1 hψ hχ A0 A1 A2 M hψ0 hψ1 hψ2 hψ3 1 0 0 0
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp [iteratedDeriv_const])
    (fun _ => by simp [iteratedDeriv_const])
  simp only [mul_one, mul_zero, zero_mul, add_zero] at h
  refine le_trans h ?_
  have hc : 0 ≤ (1 / Real.sqrt (p * (1 - p))) + 3 := by positivity
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := polySplitBThirdMomentSupPoly_le p hp0 hp1 d q hq k
  have := mul_le_mul_of_nonneg_left hk (mul_nonneg hM hc)
  nlinarith [this]


/-- `∑_k derivEnergy q k = ∑_S |S| (q.coeff S)² ≤ d ∑_S (q.coeff S)²` for `deg q ≤ d`. -/
lemma sum_derivEnergy_le {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hq : q.hasDegreeAtMost d) :
    ∑ k : Fin n, derivEnergy q k ≤ (d : ℝ) * ∑ S : Finset (Fin n), (q.coeff S) ^ 2 := by
  classical
  simp_rw [derivEnergy_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun k : Fin n => k ∈ S) = S := by ext; simp
  rw [hcard]
  by_cases hS : d < S.card
  · simp [hq S hS]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp hS) (sq_nonneg _)

/-- `∑_k √(A W_k³) ≤ √A · √τ · ∑_k W_k` when `0 ≤ W_k ≤ τ`. -/
lemma sum_sqrt_mul_pow_three_le {n : ℕ} (A τ : ℝ) (hA : 0 ≤ A) (W : Fin n → ℝ)
    (hW0 : ∀ k, 0 ≤ W k) (hWτ : ∀ k, W k ≤ τ) :
    ∑ k : Fin n, Real.sqrt (A * (W k) ^ (3 : ℕ)) ≤ Real.sqrt A * Real.sqrt τ * ∑ k, W k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : A * (W k) ^ (3 : ℕ) = A * (W k) ^ 2 * W k := by ring
  rw [h3, Real.sqrt_mul (mul_nonneg hA (sq_nonneg _)), Real.sqrt_mul hA,
    Real.sqrt_sq (hW0 k)]
  have := Real.sqrt_le_sqrt (hWτ k)
  have hsA := Real.sqrt_nonneg A
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hsA (hW0 k))]

end

end
end Boolean.KindlerSafra
