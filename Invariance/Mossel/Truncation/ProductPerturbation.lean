import Invariance.Mossel.Truncation.Defs

/-!
# Product perturbation estimates for Mossel's clamped product

This file formalizes the deterministic estimate behind the `χ` part of
Mossel's Theorem 4.2: perturbing the input to the clamped
product changes it by at most the sum of coordinate perturbation magnitudes.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

theorem finset_prod_nonneg_of_mem_Icc {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    0 ≤ ∏ i ∈ s, u i := by
  exact Finset.prod_nonneg fun i hi => (hu i hi).1

theorem finset_prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    ∏ i ∈ s, u i ≤ 1 := by
  exact Finset.prod_le_one₀
    (fun i hi => (hu i hi).1)
    (fun i hi => (hu i hi).2)

/--
For two `[0,1]`-valued vectors, the product map is `1`-Lipschitz from
coordinate `ℓ¹` distance to absolute distance.
-/
theorem abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    |(∏ i ∈ s, u i) - ∏ i ∈ s, v i|
      ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  revert u v
  refine Finset.induction_on s ?empty ?insert
  · intro u v _hu _hv
    simp
  · intro a s ha ih u v hu hv
    have hu_s : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := by
      intro i hi
      exact hu i (Finset.mem_insert_of_mem hi)
    have hv_s : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1 := by
      intro i hi
      exact hv i (Finset.mem_insert_of_mem hi)
    have hU0 : 0 ≤ ∏ i ∈ s, u i :=
      finset_prod_nonneg_of_mem_Icc s u hu_s
    have hU1 : ∏ i ∈ s, u i ≤ 1 :=
      finset_prod_le_one_of_mem_Icc s u hu_s
    have hUabs : |∏ i ∈ s, u i| ≤ 1 := by
      rw [abs_of_nonneg hU0]
      exact hU1
    have hv_a0 : 0 ≤ v a := (hv a (Finset.mem_insert_self a s)).1
    have hv_a1 : v a ≤ 1 := (hv a (Finset.mem_insert_self a s)).2
    have hv_a_abs : |v a| ≤ 1 := by
      rw [abs_of_nonneg hv_a0]
      exact hv_a1
    have htail := ih u v hu_s hv_s
    calc
      |(∏ i ∈ insert a s, u i) - ∏ i ∈ insert a s, v i|
          =
        |u a * (∏ i ∈ s, u i) - v a * (∏ i ∈ s, v i)| := by
          simp [ha]
      _ =
        |(u a - v a) * (∏ i ∈ s, u i) +
          v a * ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)| := by
          congr 1
          ring
      _ ≤
        |(u a - v a) * (∏ i ∈ s, u i)| +
          |v a * ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)| :=
          abs_add_le _ _
      _ =
        |u a - v a| * |∏ i ∈ s, u i| +
          |v a| * |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |u a - v a| * 1 +
          1 * |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hUabs (abs_nonneg (u a - v a)))
            (mul_le_mul_of_nonneg_right hv_a_abs
              (abs_nonneg ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)))
      _ = |u a - v a| + |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| := by
          ring
      _ ≤ |u a - v a| + ∑ i ∈ s, |u i - v i| := by
          exact add_le_add_right htail _
      _ = ∑ i ∈ insert a s, |u i - v i| := by
          simp [ha]

/-- The scalar clamp to `[0,1]` is `1`-Lipschitz. -/
theorem abs_clamp01_sub_clamp01_le (x y : ℝ) :
    |clamp01 x - clamp01 y| ≤ |x - y| := by
  unfold clamp01
  have hmin :
      |min (max x 0) 1 - min (max y 0) 1|
        ≤ |max x 0 - max y 0| := by
    have h :=
      abs_min_sub_min_le_max (max x 0) (1 : ℝ) (max y 0) (1 : ℝ)
    simpa using h
  exact hmin.trans (abs_max_sub_max_le_abs x y 0)

/-- The clamped product is `1`-Lipschitz in coordinate `ℓ¹` distance. -/
theorem abs_truncProd_sub_truncProd_le_sum_abs_sub
    {k : ℕ} (x y : Fin k → ℝ) :
    |truncProd x - truncProd y| ≤ ∑ i : Fin k, |x i - y i| := by
  have hprod :
      |(∏ i : Fin k, clamp01 (x i)) - ∏ i : Fin k, clamp01 (y i)|
        ≤ ∑ i : Fin k, |clamp01 (x i) - clamp01 (y i)| := by
    exact abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
      (s := (Finset.univ : Finset (Fin k)))
      (u := fun i : Fin k => clamp01 (x i))
      (v := fun i : Fin k => clamp01 (y i))
      (fun i _hi => clamp01_mem_Icc (x i))
      (fun i _hi => clamp01_mem_Icc (y i))
  have hsum :
      (∑ i : Fin k, |clamp01 (x i) - clamp01 (y i)|)
        ≤ ∑ i : Fin k, |x i - y i| := by
    exact Finset.sum_le_sum fun i _hi => abs_clamp01_sub_clamp01_le (x i) (y i)
  have hprod' :
      |truncProd x - truncProd y|
        ≤ ∑ i : Fin k, |clamp01 (x i) - clamp01 (y i)| := by
    simpa [truncProd] using hprod
  exact hprod'.trans hsum

/--
Tail form used in the proof of Theorem 4.2: changing `x` by an additive
tail `b` changes `χ` by at most `∑ |b_i|`.
-/
theorem abs_truncProd_add_sub_truncProd_le_sum_abs_tail
    {k : ℕ} (x b : Fin k → ℝ) :
    |truncProd (fun i : Fin k => x i + b i) - truncProd x|
      ≤ ∑ i : Fin k, |b i| := by
  have h :=
    abs_truncProd_sub_truncProd_le_sum_abs_sub
      (fun i : Fin k => x i + b i) x
  have hsum :
      (∑ i : Fin k, |x i + b i - x i|) = ∑ i : Fin k, |b i| := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    congr 1
    ring
  rwa [hsum] at h

end

end Invariance.Mossel
