import Mathlib
import Gaussian.Anticoncentration.KLS.Defs

/-!
# Log-concavity of minima and truncated differences on `ℝ`

Log-concavity of `min f q` and `(f - q)₊` when `f` is log-concave and `q` is a positive log-affine
function `A e^{α (τ - x₀)}`, a two-term Hölder inequality used for the latter, and continuity of a
log-concave function on an open interval where it is positive. These are used when a needle density
is cut by an exponential (`Gaussian.Anticoncentration.KLS.TiltCut`).
-/

namespace Gaussian
section
namespace CarberyWright

open Set

noncomputable section

/-- The minimum of two nonnegative log-concave functions is log-concave. -/
theorem isLogConcaveFunR_min {f g : ℝ → ℝ} (hf : IsLogConcaveFunR f) (hg : IsLogConcaveFunR g) :
    IsLogConcaveFunR (fun x => Min.min (f x) (g x)) := by
  refine ⟨fun x => le_min (hf.1 x) (hg.1 x), ?_⟩
  intro x y s t hs ht hst
  show Min.min (f x) (g x) ^ s * Min.min (f y) (g y) ^ t ≤ Min.min (f (s * x + t * y)) (g (s * x + t * y))
  refine le_min ?_ ?_
  · calc Min.min (f x) (g x) ^ s * Min.min (f y) (g y) ^ t ≤ f x ^ s * f y ^ t :=
          mul_le_mul (Real.rpow_le_rpow (le_min (hf.1 x) (hg.1 x)) (min_le_left _ _) hs.le)
            (Real.rpow_le_rpow (le_min (hf.1 y) (hg.1 y)) (min_le_left _ _) ht.le)
            (Real.rpow_nonneg (le_min (hf.1 y) (hg.1 y)) _) (Real.rpow_nonneg (hf.1 x) _)
      _ ≤ f (s * x + t * y) := hf.2 x y s t hs ht hst
  · calc Min.min (f x) (g x) ^ s * Min.min (f y) (g y) ^ t ≤ g x ^ s * g y ^ t :=
          mul_le_mul (Real.rpow_le_rpow (le_min (hf.1 x) (hg.1 x)) (min_le_right _ _) hs.le)
            (Real.rpow_le_rpow (le_min (hf.1 y) (hg.1 y)) (min_le_right _ _) ht.le)
            (Real.rpow_nonneg (le_min (hf.1 y) (hg.1 y)) _) (Real.rpow_nonneg (hg.1 x) _)
      _ ≤ g (s * x + t * y) := hg.2 x y s t hs ht hst

/-- The log-affine function `A e^{α (τ - x₀)}` evaluates multiplicatively on convex combinations. -/
theorem exp_affine_rpow_mul {A : ℝ} (hA : 0 < A) (α x₀ x y s t : ℝ) (hst : s + t = 1) :
    (A * Real.exp (α * (x - x₀))) ^ s * (A * Real.exp (α * (y - x₀))) ^ t =
      A * Real.exp (α * (s * x + t * y - x₀)) := by
  rw [Real.mul_rpow hA.le (Real.exp_pos _).le, Real.mul_rpow hA.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have h1 : A ^ s * A ^ t = A := by
    rw [← Real.rpow_add hA, hst, Real.rpow_one]
  calc A ^ s * Real.exp (α * (x - x₀) * s) * (A ^ t * Real.exp (α * (y - x₀) * t))
      = (A ^ s * A ^ t) * (Real.exp (α * (x - x₀) * s) * Real.exp (α * (y - x₀) * t)) := by ring
    _ = A * Real.exp (α * (s * x + t * y - x₀)) := by
      rw [h1, ← Real.exp_add]
      congr 2
      linear_combination (-(α * x₀)) * hst

/-- A log-affine function is log-concave. -/
theorem isLogConcaveFunR_exp_affine {A : ℝ} (hA : 0 < A) (α x₀ : ℝ) :
    IsLogConcaveFunR (fun τ => A * Real.exp (α * (τ - x₀))) := by
  refine ⟨fun x => by positivity, ?_⟩
  intro x y s t hs ht hst
  exact (exp_affine_rpow_mul hA α x₀ x y s t hst).le

/-- Two-term Hölder inequality: for `s, t > 0` with `s + t = 1`, `0 ≤ A ≤ a`, `0 ≤ B ≤ b` and
`a, b > 0`, `A^s B^t + (a - A)^s (b - B)^t ≤ a^s b^t`. -/
theorem holder_two_terms {s t A B a b : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hA : 0 ≤ A) (hAa : A ≤ a) (hB : 0 ≤ B) (hBb : B ≤ b) (ha : 0 < a) (hb : 0 < b) :
    A ^ s * B ^ t + (a - A) ^ s * (b - B) ^ t ≤ a ^ s * b ^ t := by
  set α := A / a with hα
  set β := B / b with hβ
  have hα0 : 0 ≤ α := div_nonneg hA ha.le
  have hα1 : α ≤ 1 := (div_le_one ha).2 hAa
  have hβ0 : 0 ≤ β := div_nonneg hB hb.le
  have hβ1 : β ≤ 1 := (div_le_one hb).2 hBb
  have hAeq : A = a * α := by rw [hα]; field_simp
  have hBeq : B = b * β := by rw [hβ]; field_simp
  have h1 : A ^ s * B ^ t = a ^ s * b ^ t * (α ^ s * β ^ t) := by
    rw [hAeq, hBeq, Real.mul_rpow ha.le hα0, Real.mul_rpow hb.le hβ0]; ring
  have h2 : (a - A) ^ s * (b - B) ^ t =
      a ^ s * b ^ t * ((1 - α) ^ s * (1 - β) ^ t) := by
    have e1 : a - A = a * (1 - α) := by rw [hAeq]; ring
    have e2 : b - B = b * (1 - β) := by rw [hBeq]; ring
    rw [e1, e2, Real.mul_rpow ha.le (by linarith), Real.mul_rpow hb.le (by linarith)]; ring
  have g1 : α ^ s * β ^ t ≤ s * α + t * β :=
    Real.geom_mean_le_arith_mean2_weighted hs.le ht.le hα0 hβ0 hst
  have g2 : (1 - α) ^ s * (1 - β) ^ t ≤ s * (1 - α) + t * (1 - β) :=
    Real.geom_mean_le_arith_mean2_weighted hs.le ht.le (by linarith) (by linarith) hst
  have hab : 0 ≤ a ^ s * b ^ t := by positivity
  rw [h1, h2, ← mul_add]
  calc a ^ s * b ^ t * (α ^ s * β ^ t + (1 - α) ^ s * (1 - β) ^ t)
      ≤ a ^ s * b ^ t * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hab
        have : s * α + t * β + (s * (1 - α) + t * (1 - β)) = 1 := by nlinarith [hst]
        linarith
    _ = a ^ s * b ^ t := mul_one _

/-- `(f - q)₊` is log-concave when `f` is and `q` is log-affine and positive. -/
theorem isLogConcaveFunR_sub_exp_affine {f : ℝ → ℝ} (hf : IsLogConcaveFunR f) {A : ℝ} (hA : 0 < A)
    (α x₀ : ℝ) :
    IsLogConcaveFunR (fun τ => max (f τ - A * Real.exp (α * (τ - x₀))) 0) := by
  refine ⟨fun x => le_max_right _ _, ?_⟩
  intro x y s t hs ht hst
  show max (f x - A * Real.exp (α * (x - x₀)) ) 0 ^ s * max (f y - A * Real.exp (α * (y - x₀))) 0 ^ t
    ≤ max (f (s * x + t * y) - A * Real.exp (α * (s * x + t * y - x₀))) 0
  set q : ℝ → ℝ := fun τ => A * Real.exp (α * (τ - x₀)) with hq
  have hq0 : ∀ τ, 0 < q τ := fun τ => by simp only [hq]; positivity
  have hqdef : ∀ τ, A * Real.exp (α * (τ - x₀)) = q τ := fun τ => rfl
  simp only [hqdef]
  by_cases hx : f x - q x ≤ 0
  · rw [max_eq_right hx, Real.zero_rpow hs.ne', zero_mul]
    exact le_max_right _ _
  by_cases hy : f y - q y ≤ 0
  · rw [max_eq_right hy, Real.zero_rpow ht.ne', mul_zero]
    exact le_max_right _ _
  push Not at hx hy
  rw [max_eq_left hx.le, max_eq_left hy.le]
  have hfx : q x < f x := by linarith
  have hfy : q y < f y := by linarith
  have hH := holder_two_terms hs ht hst (hq0 x).le hfx.le (hq0 y).le hfy.le
    ((hq0 x).trans hfx) ((hq0 y).trans hfy)
  have hqz : q (s * x + t * y) = q x ^ s * q y ^ t :=
    (exp_affine_rpow_mul hA α x₀ x y s t hst).symm
  have hfz := hf.2 x y s t hs ht hst
  calc (f x - q x) ^ s * (f y - q y) ^ t ≤ f x ^ s * f y ^ t - q x ^ s * q y ^ t := by linarith
    _ ≤ f (s * x + t * y) - q (s * x + t * y) := by rw [hqz]; linarith
    _ ≤ max (f (s * x + t * y) - q (s * x + t * y)) 0 := le_max_left _ _

/-- A log-concave function positive on an open interval is continuous there. -/
theorem isLogConcaveFunR_continuousOn_Ioo {f : ℝ → ℝ} (hf : IsLogConcaveFunR f) {a b : ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < f x) : ContinuousOn f (Ioo a b) := by
  have hconc : ConcaveOn ℝ (Ioo a b) (fun x => Real.log (f x)) := by
    refine ⟨convex_Ioo a b, ?_⟩
    intro x hx y hy s t hs ht hst
    simp only [smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · have : t = 1 := by linarith
      subst this; simp
    rcases ht.eq_or_lt with rfl | ht'
    · have : s = 1 := by linarith
      subst this; simp
    have h := hf.2 x y s t hs' ht' hst
    have hx' := hpos x hx
    have hy' := hpos y hy
    have hpr : 0 < f x ^ s * f y ^ t :=
      mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)
    have h2 := Real.log_le_log hpr h
    rw [Real.log_mul (Real.rpow_pos_of_pos hx' _).ne' (Real.rpow_pos_of_pos hy' _).ne',
      Real.log_rpow hx', Real.log_rpow hy'] at h2
    exact h2
  have hcont : ContinuousOn (fun x => Real.log (f x)) (Ioo a b) := hconc.continuousOn isOpen_Ioo
  exact (Real.continuous_exp.comp_continuousOn hcont).congr
    (fun x hx => (Real.exp_log (hpos x hx)).symm)

end

end CarberyWright
end
end Gaussian
