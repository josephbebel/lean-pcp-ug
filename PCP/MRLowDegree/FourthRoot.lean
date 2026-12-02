import Mathlib.Analysis.Real.Sqrt

/-!
# Fourth and eighth roots

The error terms of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
are fourth roots of degree terms such as `k d / |F|` and eighth roots of subfield terms such as
`1 / |H|`.  Fourth roots are needed because the squared error terms must dominate square-root
losses from Reed–Muller distance and sampling.  This file defines
`mrFourthRoot x = sqrt (sqrt x)` and `mrEighthRoot x = sqrt (mrFourthRoot x)` and proves their
elementary properties: positivity, monotonicity, powers, and comparisons on `[0,1]`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

/-- The fourth root `sqrt (sqrt x)` used in the paper's error terms (equal to `0` for `x ≤ 0`). -/
def mrFourthRoot (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt x)

/-- The fourth root is nonnegative. -/
theorem mrFourthRoot_nonneg {x : ℝ} :
    0 ≤ mrFourthRoot x := by
  unfold mrFourthRoot
  exact Real.sqrt_nonneg _

/-- The fourth root is positive on positive inputs. -/
theorem mrFourthRoot_pos {x : ℝ} (hx : 0 < x) :
    0 < mrFourthRoot x := by
  unfold mrFourthRoot
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

/-- The fourth root is monotone. -/
theorem mrFourthRoot_le {x y : ℝ} (hxy : x ≤ y) :
    mrFourthRoot x ≤ mrFourthRoot y := by
  unfold mrFourthRoot
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy)

/-- Raising a nonnegative fourth root to the fourth power recovers the input. -/
theorem mrFourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (mrFourthRoot x) ^ (4 : ℕ) = x := by
  unfold mrFourthRoot
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  rw [show (Real.sqrt (Real.sqrt x)) ^ (4 : ℕ) =
      ((Real.sqrt (Real.sqrt x)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
  rw [Real.sq_sqrt hsqrt_nonneg]
  rw [Real.sq_sqrt hx]

/-- The eighth root `sqrt (sqrt (sqrt x))`, used for the subfield term `1/|H|` in Theorems 1 and 2
and in Lemma 9.1. -/
def mrEighthRoot (x : ℝ) : ℝ :=
  Real.sqrt (mrFourthRoot x)

/-- The eighth root is nonnegative. -/
theorem mrEighthRoot_nonneg {x : ℝ} :
    0 ≤ mrEighthRoot x := by
  unfold mrEighthRoot
  exact Real.sqrt_nonneg _

/-- The eighth root is positive on positive inputs. -/
theorem mrEighthRoot_pos {x : ℝ} (hx : 0 < x) :
    0 < mrEighthRoot x := by
  unfold mrEighthRoot
  exact Real.sqrt_pos.mpr (mrFourthRoot_pos hx)

/-- The eighth root is monotone. -/
theorem mrEighthRoot_le {x y : ℝ} (hxy : x ≤ y) :
    mrEighthRoot x ≤ mrEighthRoot y := by
  unfold mrEighthRoot
  exact Real.sqrt_le_sqrt (mrFourthRoot_le hxy)

/-- Raising a nonnegative eighth root to the eighth power recovers the input. -/
theorem mrEighthRoot_pow_eight {x : ℝ} (hx : 0 ≤ x) :
    (mrEighthRoot x) ^ (8 : ℕ) = x := by
  unfold mrEighthRoot
  have hfr_nonneg : 0 ≤ mrFourthRoot x := mrFourthRoot_nonneg
  rw [show (Real.sqrt (mrFourthRoot x)) ^ (8 : ℕ) =
      ((Real.sqrt (mrFourthRoot x)) ^ (2 : ℕ)) ^ (4 : ℕ) by ring]
  rw [Real.sq_sqrt hfr_nonneg]
  exact mrFourthRoot_pow_four hx

/--
For `x ≤ 1`, the eighth root of `x` is at most `1`.
-/
theorem mrEighthRoot_le_one {x : ℝ}
    (hx_le_one : x ≤ 1) :
    mrEighthRoot x ≤ 1 := by
  unfold mrEighthRoot
  have hfr_le_one : mrFourthRoot x ≤ 1 := by
    have : mrFourthRoot x ≤ mrFourthRoot 1 := mrFourthRoot_le hx_le_one
    simpa [mrFourthRoot, Real.sqrt_one] using this
  calc Real.sqrt (mrFourthRoot x) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt hfr_le_one
    _ = 1 := Real.sqrt_one

/--
For `x ≤ 1`, the fourth root is at most the eighth root: with `y = mrFourthRoot x ∈ [0,1]`,
`y ≤ sqrt y`.
-/
theorem mrFourthRoot_le_mrEighthRoot_of_le_one {x : ℝ}
    (hx_le_one : x ≤ 1) :
    mrFourthRoot x ≤ mrEighthRoot x := by
  have hfr_nonneg : 0 ≤ mrFourthRoot x := mrFourthRoot_nonneg
  have hfr_le_one : mrFourthRoot x ≤ 1 := by
    have : mrFourthRoot x ≤ mrFourthRoot 1 := mrFourthRoot_le hx_le_one
    simpa [mrFourthRoot, Real.sqrt_one] using this
  unfold mrEighthRoot
  rw [Real.le_sqrt hfr_nonneg hfr_nonneg]
  nlinarith [hfr_nonneg, hfr_le_one]

/--
For `x ∈ [0,1]`, `sqrt x` is at most the fourth root of `x`.
-/
theorem sqrt_le_mrFourthRoot_of_le_one {x : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_le_one : x ≤ 1) :
    Real.sqrt x ≤ mrFourthRoot x := by
  unfold mrFourthRoot
  have hx_le_sqrt : x ≤ Real.sqrt x := by
    rw [Real.le_sqrt hx_nonneg hx_nonneg]
    nlinarith
  rw [Real.le_sqrt (Real.sqrt_nonneg x) (Real.sqrt_nonneg x)]
  rw [Real.sq_sqrt hx_nonneg]
  exact hx_le_sqrt

/-- If `0 ≤ x ≤ c^8` with `c ≥ 0`, then the eighth root of `x` is at most `c`.  For example,
`|K| ≥ N^8` gives `mrEighthRoot (1/|K|) ≤ 1/N`. -/
theorem mrEighthRoot_le_of_le_pow_eight {x c : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ (8 : ℕ)) :
    mrEighthRoot x ≤ c := by
  have hpow : (mrEighthRoot x) ^ (8 : ℕ) = x := mrEighthRoot_pow_eight hx
  have hle : (mrEighthRoot x) ^ (8 : ℕ) ≤ c ^ (8 : ℕ) := by rw [hpow]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) hc hle

/-- If `0 ≤ x ≤ c^4` with `c ≥ 0`, then the fourth root of `x` is at most `c`.  For example,
`|F| ≥ N^4 · m · d` gives `mrFourthRoot (m·d/|F|) ≤ 1/N`. -/
theorem mrFourthRoot_le_of_le_pow_four {x c : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ (4 : ℕ)) :
    mrFourthRoot x ≤ c := by
  have hpow : (mrFourthRoot x) ^ (4 : ℕ) = x := mrFourthRoot_pow_four hx
  have hle : (mrFourthRoot x) ^ (4 : ℕ) ≤ c ^ (4 : ℕ) := by rw [hpow]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) hc hle

end

end
end PCP.MRLowDegree
