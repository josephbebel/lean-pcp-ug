import Mathlib.Tactic

/-!
# Truncation functionals from Mossel's smoothed invariance theorem

This file defines the deterministic truncation objects from Section 4.3 of Mossel's paper
("Invariance principle --- other functionals, and smoothed version"): the clamp `clamp01` to
`[0, 1]`, the functional `ζ` (`trunc`, the squared Euclidean distance to the cube `[0,1]^k`) and
the clamped product `χ` (`truncProd`). The main estimate is the tail bound used there:
perturbing a point of the cube `[0,1]^k` by a vector `b` produces truncation error at most
`∑ b_i^2`.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/-- Scalar clamp `f_[0,1](x) = min(max(x,0),1)`. -/
def clamp01 (x : ℝ) : ℝ :=
  min (max x 0) 1

/-- Scalar truncation error `(x - clamp01 x)²`, the squared distance from `x` to `[0, 1]`. -/
def truncScalar (x : ℝ) : ℝ :=
  (x - clamp01 x) ^ (2 : ℕ)

/-- Mossel's vector truncation functional `ζ(x) = ∑ᵢ (xᵢ - clamp01 xᵢ)²`, the squared Euclidean
distance from `x` to the cube `[0,1]^k`. -/
def trunc {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, truncScalar (x i)

/-- Mossel's clamped-product functional `χ(x) = ∏ᵢ clamp01 xᵢ`. -/
def truncProd {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, clamp01 (x i)

theorem clamp01_nonneg (x : ℝ) :
    0 ≤ clamp01 x := by
  unfold clamp01
  exact le_min (le_max_right x 0) (by norm_num)

theorem clamp01_le_one (x : ℝ) :
    clamp01 x ≤ 1 := by
  unfold clamp01
  exact min_le_right (max x 0) 1

theorem clamp01_mem_Icc (x : ℝ) :
    clamp01 x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨clamp01_nonneg x, clamp01_le_one x⟩

theorem clamp01_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    clamp01 x = x := by
  unfold clamp01
  rw [max_eq_left hx0, min_eq_left hx1]

/--
`clamp01 x` is a nearest point to `x` in `[0,1]`: `|x - clamp01 x| ≤ |x - z|` for every
`z ∈ [0, 1]`.
-/
theorem abs_sub_clamp01_le_abs_sub_of_mem_Icc
    {x z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |x - clamp01 x| ≤ |x - z| := by
  by_cases hx0 : x < 0
  · have hclamp : clamp01 x = 0 := by
      unfold clamp01
      rw [max_eq_right (le_of_lt hx0), min_eq_left (by norm_num)]
    have hxz_nonpos : x - z ≤ 0 := by
      linarith
    rw [hclamp]
    rw [show |x - 0| = -x by rw [sub_zero, abs_of_neg hx0]]
    rw [abs_of_nonpos hxz_nonpos]
    linarith
  · have hx0_nonneg : 0 ≤ x := le_of_not_gt hx0
    by_cases hx1 : x ≤ 1
    · have hclamp : clamp01 x = x := clamp01_of_mem_Icc hx0_nonneg hx1
      simp [hclamp]
    · have hx1_lt : 1 < x := lt_of_not_ge hx1
      have hclamp : clamp01 x = 1 := by
        unfold clamp01
        rw [max_eq_left hx0_nonneg, min_eq_right (le_of_lt hx1_lt)]
      have hxz_nonneg : 0 ≤ x - z := by
        linarith
      rw [hclamp]
      rw [abs_of_nonneg (by linarith : 0 ≤ x - 1)]
      rw [abs_of_nonneg hxz_nonneg]
      linarith

theorem truncScalar_nonneg (x : ℝ) :
    0 ≤ truncScalar x := by
  unfold truncScalar
  exact sq_nonneg (x - clamp01 x)

theorem trunc_nonneg {k : ℕ} (x : Fin k → ℝ) :
    0 ≤ trunc x := by
  unfold trunc
  exact Finset.sum_nonneg fun i _hi => truncScalar_nonneg (x i)

theorem truncScalar_eq_zero_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    truncScalar x = 0 := by
  unfold truncScalar
  rw [clamp01_of_mem_Icc hx0 hx1]
  simp

theorem sq_le_sq_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    x ^ (2 : ℕ) ≤ y ^ (2 : ℕ) := by
  calc
    x ^ (2 : ℕ) = |x| ^ (2 : ℕ) := by
      rw [sq_abs]
    _ ≤ |y| ^ (2 : ℕ) := by
      nlinarith [h, abs_nonneg x, abs_nonneg y]
    _ = y ^ (2 : ℕ) := by
      rw [sq_abs]

theorem truncScalar_add_le_sq_of_base_mem_Icc
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    truncScalar (a + b) ≤ b ^ (2 : ℕ) := by
  unfold truncScalar
  have hnearest :
      |a + b - clamp01 (a + b)| ≤ |a + b - a| :=
    abs_sub_clamp01_le_abs_sub_of_mem_Icc (x := a + b) (z := a) ha0 ha1
  have hsquare :=
    sq_le_sq_of_abs_le hnearest
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsquare

/--
If the base vector `a` lies in `[0,1]^k`, then `ζ(a + b) ≤ ∑ᵢ bᵢ²`.
-/
theorem trunc_add_le_tail_sq_of_base_mem_Icc
    {k : ℕ} {a b : Fin k → ℝ}
    (ha : ∀ i : Fin k, 0 ≤ a i ∧ a i ≤ 1) :
    trunc (fun i : Fin k => a i + b i)
      ≤ ∑ i : Fin k, b i ^ (2 : ℕ) := by
  unfold trunc
  exact Finset.sum_le_sum fun i _hi =>
    truncScalar_add_le_sq_of_base_mem_Icc (ha i).1 (ha i).2

theorem truncProd_nonneg {k : ℕ} (x : Fin k → ℝ) :
    0 ≤ truncProd x := by
  unfold truncProd
  exact Finset.prod_nonneg fun i _hi => clamp01_nonneg (x i)

theorem truncProd_le_one {k : ℕ} (x : Fin k → ℝ) :
    truncProd x ≤ 1 := by
  unfold truncProd
  exact Finset.prod_le_one₀ (fun i _hi => clamp01_nonneg (x i))
    (fun i _hi => clamp01_le_one (x i))

theorem truncProd_mem_Icc {k : ℕ} (x : Fin k → ℝ) :
    truncProd x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨truncProd_nonneg x, truncProd_le_one x⟩

end

end Invariance.Mossel
