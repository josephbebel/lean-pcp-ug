import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# `L^(3/2)` bounds for sums of squared norms

For finitely many complex functions `c i ∈ L³(μ)` on a probability space, let
`V = ∑ i, |c i|²`. Minkowski's inequality in `L^(3/2)`, applied to the functions `|c i|²`, gives
`‖V‖_{3/2} ≤ ∑ i, (∫ |c i|³)^(2/3)` (`lpNorm_sum_normSq_le_sum_cubeMoment`). Consequently, if
`∫ |c i|³ ≤ C * (m2 i)^(3/2)` for every `i`, with `C ≥ 0` and `m2 i ≥ 0`, then
`∫ V^(3/2) ≤ C * (∑ i, m2 i)^(3/2)`
(`integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds`).
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory

noncomputable section

lemma _root_.ForMathlib.sq_rpow_threeHalves_eq_cube
    (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = x ^ (3 : ℕ) := by
  have h2 : (x ^ (2 : ℕ) : ℝ) = x ^ (2 : ℝ) := by
    simp
  have h3 : x ^ (3 : ℝ) = (x ^ (3 : ℕ) : ℝ) := by
    simp
  calc
    (x ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = (x ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [h2]
    _ = x ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ (3 : ℝ) := by congr 1; norm_num
    _ = x ^ (3 : ℕ) := by
      rw [h3]

lemma _root_.ForMathlib.complex_normSq_rpow_threeHalves
    (z : ℂ) :
    (Complex.normSq z) ^ (3 / 2 : ℝ) = ‖z‖ ^ (3 : ℝ) := by
  rw [Complex.normSq_eq_norm_sq]
  rw [ForMathlib.sq_rpow_threeHalves_eq_cube ‖z‖ (norm_nonneg z)]
  simp

lemma _root_.ForMathlib.memLp_normSq_of_memLp_three
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    (f : α → ℂ)
    (hf : MemLp f 3 μ) :
    MemLp (fun x => Complex.normSq (f x)) (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
  have hpow := hf.norm_rpow_div (q := ENNReal.ofReal (2 : ℝ)) (Or.inl (by norm_num)) ENNReal.ofReal_ne_top
  convert hpow using 1
  · funext x
    simp [Complex.normSq_eq_norm_sq]
  · have htwo : (0 : ℝ) < 2 := by
      norm_num
    calc
      ENNReal.ofReal (3 / 2 : ℝ)
          = ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal ((2 : ℝ)⁻¹) := by
              rw [show (3 / (2 : ℝ)) = 3 * (2 : ℝ)⁻¹ by norm_num]
              rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      _ = (3 : ENNReal) * (ENNReal.ofReal (2 : ℝ))⁻¹ := by
            rw [show (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) by norm_num]
            rw [show ENNReal.ofReal ((2 : ℝ)⁻¹) = (ENNReal.ofReal (2 : ℝ))⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos htwo]]
      _ = 3 / ENNReal.ofReal (2 : ℝ) := by
            rw [div_eq_mul_inv]

lemma _root_.ForMathlib.lpNorm_normSq_eq_cubeMoment
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (f : α → ℂ)
    (hf : MemLp f 3 μ) :
    lpNorm (fun x => Complex.normSq (f x)) (ENNReal.ofReal (3 / 2 : ℝ)) μ
      =
    (∫ x, ‖f x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
  have hmem : MemLp (fun x => Complex.normSq (f x)) (ENNReal.ofReal (3 / 2 : ℝ)) μ :=
    ForMathlib.memLp_normSq_of_memLp_three f hf
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by norm_num)
    hmem.aestronglyMeasurable]
  rw [show ((ENNReal.ofReal (3 / 2 : ℝ)).toReal)⁻¹ = (2 / 3 : ℝ) by norm_num]
  have hint :
      ∫ x, ‖Complex.normSq (f x)‖ ^ ((ENNReal.ofReal (3 / 2 : ℝ)).toReal) ∂μ
        =
      ∫ x, ‖f x‖ ^ (3 : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [show (ENNReal.ofReal (3 / 2 : ℝ)).toReal = (3 / 2 : ℝ) by norm_num]
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    simpa using ForMathlib.complex_normSq_rpow_threeHalves (f x)
  exact congrArg (fun t : ℝ => t ^ (2 / 3 : ℝ)) hint

/-- Minkowski's inequality in `L^(3/2)` for the squared norms of `L³` functions `c i` on a
probability space: `(∫ (∑ i, |c i|²)^(3/2))^(2/3) ≤ ∑ i, (∫ |c i|³)^(2/3)`. -/
theorem _root_.ForMathlib.lpNorm_sum_normSq_le_sum_cubeMoment
    {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (c : ι → α → ℂ)
    (hc : ∀ i, MemLp (c i) 3 μ) :
    (∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ)
      ≤
    ∑ i, (∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
  let F : ι → α → ℝ := fun i x => Complex.normSq (c i x)
  have hmem : ∀ i, MemLp (F i) (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    intro i
    exact ForMathlib.memLp_normSq_of_memLp_three (c i) (hc i)
  have hp : (1 : ENNReal) ≤ ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [show (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) by simp]
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have hsum_mem :
      MemLp (fun x => ∑ i, F i x) (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    simpa [F] using
      (MeasureTheory.memLp_finsetSum (s := Finset.univ) (f := F) (hf := fun i _ => hmem i))
  have hsum :=
    MeasureTheory.lpNorm_sum_le
      (s := Finset.univ)
      (f := F)
      (hf := fun i _ => hmem i)
      hp
  have hsum' :
      lpNorm (fun x => ∑ i, F i x) (ENNReal.ofReal (3 / 2 : ℝ)) μ
        ≤
      ∑ i, lpNorm (F i) (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    have hsum_fun : (fun x => ∑ i, F i x) = ∑ i, F i := by
      funext x
      simp [Finset.sum_apply]
    rw [hsum_fun]
    exact hsum
  have hleft :
      lpNorm (fun x => ∑ i, F i x) (ENNReal.ofReal (3 / 2 : ℝ)) μ
        =
      (∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by norm_num)
      hsum_mem.aestronglyMeasurable]
    rw [show ((ENNReal.ofReal (3 / 2 : ℝ)).toReal)⁻¹ = (2 / 3 : ℝ) by norm_num]
    refine congrArg (fun t : ℝ => t ^ (2 / 3 : ℝ)) ?_
    refine integral_congr_ae ?_
    filter_upwards with x
    have hnonneg : 0 ≤ ∑ i, Complex.normSq (c i x) := by
      exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    rw [show (ENNReal.ofReal (3 / 2 : ℝ)).toReal = (3 / 2 : ℝ) by norm_num]
    rw [Real.norm_of_nonneg hnonneg]
  calc
    (∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ)
      = lpNorm (fun x => ∑ i, F i x) (ENNReal.ofReal (3 / 2 : ℝ)) μ := hleft.symm
    _ ≤ ∑ i, lpNorm (F i) (ENNReal.ofReal (3 / 2 : ℝ)) μ := hsum'
    _ = ∑ i, (∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simpa [F] using (ForMathlib.lpNorm_normSq_eq_cubeMoment (μ := μ) (f := c i) (hf := hc i))

/-- On a probability space, if each `c i ∈ L³` satisfies `∫ |c i|³ ≤ C * (m2 i)^(3/2)`, with
`C ≥ 0` and `m2 i ≥ 0`, then `∫ (∑ i, |c i|²)^(3/2) ≤ C * (∑ i, m2 i)^(3/2)`. -/
theorem _root_.ForMathlib.integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds
    {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (c : ι → α → ℂ)
    (hc : ∀ i, MemLp (c i) 3 μ)
    (C : ℝ)
    (m2 : ι → ℝ)
    (hC : 0 ≤ C)
    (hm2 : ∀ i, 0 ≤ m2 i)
    (hcube :
      ∀ i,
        ∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ
          ≤
        C * (m2 i) ^ (3 / 2 : ℝ)) :
    ∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ
      ≤
    C * (∑ i, m2 i) ^ (3 / 2 : ℝ) := by
  have hbase :=
    ForMathlib.lpNorm_sum_normSq_le_sum_cubeMoment (μ := μ) c hc
  have hterm :
      ∀ i, (∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ) ≤ C ^ (2 / 3 : ℝ) * m2 i := by
    intro i
    have hcube_nonneg : 0 ≤ ∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ := by
      exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hbound_nonneg : 0 ≤ C * (m2 i) ^ (3 / 2 : ℝ) := by
      exact mul_nonneg hC (Real.rpow_nonneg (hm2 i) _)
    have hpow :
        (∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ)
          ≤
        (C * (m2 i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      exact Real.rpow_le_rpow hcube_nonneg (hcube i) (by positivity : 0 ≤ (2 / 3 : ℝ))
    calc
      (∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ)
        ≤
      (C * (m2 i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := hpow
      _ = C ^ (2 / 3 : ℝ) * m2 i := by
        have hm2pow : ((m2 i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = m2 i := by
          have hexp : ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = (1 : ℝ) := by norm_num
          rw [← Real.rpow_mul (hm2 i), hexp, Real.rpow_one]
        rw [Real.mul_rpow hC (Real.rpow_nonneg (hm2 i) _)]
        rw [hm2pow]
  have hsum :
      (∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ)
        ≤
      C ^ (2 / 3 : ℝ) * ∑ i, m2 i := by
    calc
      (∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ)
        ≤
      ∑ i, (∫ x, ‖c i x‖ ^ (3 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := hbase
      _ ≤
      ∑ i, (C ^ (2 / 3 : ℝ) * m2 i) := by
        exact Finset.sum_le_sum fun i _ => hterm i
      _ = C ^ (2 / 3 : ℝ) * ∑ i, m2 i := by
        rw [Finset.mul_sum]
  have hleft_nonneg :
      0 ≤ ∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ := by
    exact integral_nonneg fun x => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) _
  have hsum_nonneg : 0 ≤ ∑ i, m2 i := Finset.sum_nonneg fun i _ => hm2 i
  calc
    ∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ
      =
    ((∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      have hleft_pow :
          ((∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
            =
          ∫ x, (∑ i, Complex.normSq (c i x)) ^ (3 / 2 : ℝ) ∂μ := by
        have hexp : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) := by norm_num
        rw [← Real.rpow_mul hleft_nonneg, hexp, Real.rpow_one]
      symm
      exact hleft_pow
    _ ≤
    (C ^ (2 / 3 : ℝ) * ∑ i, m2 i) ^ (3 / 2 : ℝ) := by
      exact Real.rpow_le_rpow (by positivity) hsum (by positivity : 0 ≤ (3 / 2 : ℝ))
    _ = C * (∑ i, m2 i) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum_nonneg]
      have hCpow : (C ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = C := by
        have hexp : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) := by norm_num
        rw [← Real.rpow_mul hC, hexp, Real.rpow_one]
      rw [hCpow]

end

end
end UniqueGames
