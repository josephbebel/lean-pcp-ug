import Gaussian.Bivariate.Basic

/-!
# Clamping to the unit interval

The clamp `clamp01 x = max 0 (min x 1)` and its pointwise lift `clampFunction`, and the clamped
square `clampedSq` (`0` below `0`, `x²` on `[0, 1]`, `1` above `1`) of
Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*), with their bounds, Lipschitz
constants and measurability.
-/

open Finset
namespace Gaussian

open BigOperators Real MeasureTheory

variable {n r : ℕ}

/-- The clamp of a real number to `[0, 1]`: `max 0 (min x 1)`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

/-- `clamp01` takes values in `[0, 1]`. -/
lemma clamp01_bounded (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_right x 1)

/-- `clamp01` is `1`-Lipschitz. -/
lemma clamp01_lipschitz : LipschitzWith 1 clamp01 := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold clamp01
  simp only [NNReal.coe_one, one_mul]
  rw [Real.dist_eq, Real.dist_eq]
  -- |max(0, min(x,1)) - max(0, min(y,1))| ≤ |x - y|
  rw [max_comm 0 (min x 1), max_comm 0 (min y 1)]
  calc |max (min x 1) 0 - max (min y 1) 0|
      ≤ |min x 1 - min y 1| := abs_max_sub_max_le_abs (min x 1) (min y 1) 0
    _ ≤ max |x - y| |1 - 1| := abs_min_sub_min_le_max x 1 y 1
    _ = |x - y| := by simp

/-- The pointwise clamp `x ↦ clamp01 (f x)` of a function `f : ℝⁿ → ℝ`. -/
noncomputable def clampFunction (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => clamp01 (f x)

/-- `clampFunction f` takes values in `[0, 1]`. -/
lemma clampFunction_bounded (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ clampFunction f x ∧ clampFunction f x ≤ 1 := clamp01_bounded (f x)

/-- The clamped square function of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the
slice*):

  Sq(x) = 0 if x ≤ 0, x² if 0 ≤ x ≤ 1, 1 if x ≥ 1

It is used in the proof of Majority is Stablest to bound noise stability. -/
noncomputable def clampedSq (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ 1 then x^2
  else 1

/-- `clampedSq` takes values in `[0, 1]`. -/
lemma clampedSq_bounded (x : ℝ) : 0 ≤ clampedSq x ∧ clampedSq x ≤ 1 := by
  unfold clampedSq
  split_ifs with h1 h2
  · exact ⟨le_refl 0, zero_le_one⟩
  · push Not at h1
    constructor
    · exact sq_nonneg x
    · calc x^2 ≤ 1^2 := sq_le_sq' (by linarith) h2
        _ = 1 := one_pow 2
  · exact ⟨zero_le_one, le_refl 1⟩

/-- `clampedSq` is `2`-Lipschitz (stated without proof by Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*).

The proof splits on the positions of `x` and `y` relative to `0` and `1`; on `[0, 1]` it uses
`|x² - y²| = |x + y| |x - y| ≤ 2 |x - y|`. -/
lemma clampedSq_lipschitz : LipschitzWith 2 clampedSq := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_ofNat]
  unfold clampedSq
  rw [Real.dist_eq, Real.dist_eq]
  by_cases hx0 : x ≤ 0
  · -- x ≤ 0
    by_cases hy0 : y ≤ 0
    · -- x ≤ 0, y ≤ 0: |0 - 0| = 0
      simp [hx0, hy0]
    · push Not at hy0
      by_cases hy1 : y ≤ 1
      · -- x ≤ 0, 0 < y ≤ 1: |0 - y²| = y² ≤ y ≤ |x - y|
        simp only [hx0, not_le.mpr hy0, hy1, ↓reduceIte]
        have h1 : y^2 ≤ y := by nlinarith
        have h2 : y ≤ |x - y| := by
          rw [abs_sub_comm]
          calc y ≤ y - x := by linarith
            _ ≤ |y - x| := le_abs_self _
        have h3 : |0 - y^2| = y^2 := by simp only [zero_sub, abs_neg, abs_sq]
        linarith [abs_nonneg (x - y)]
      · -- x ≤ 0, y > 1: |0 - 1| = 1 ≤ |x - y|
        push Not at hy1
        simp only [hx0, not_le.mpr hy0, not_le.mpr hy1, ↓reduceIte]
        have h : 1 ≤ |x - y| := by
          rw [abs_sub_comm]
          calc 1 ≤ y - x := by linarith
            _ ≤ |y - x| := le_abs_self _
        norm_num
        linarith [abs_nonneg (x - y)]
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · -- 0 < x ≤ 1
      by_cases hy0 : y ≤ 0
      · -- 0 < x ≤ 1, y ≤ 0: |x² - 0| = x² ≤ x ≤ |x - y|
        simp only [not_le.mpr hx0, hx1, hy0, ↓reduceIte]
        have h1 : x^2 ≤ x := by nlinarith
        have h2 : x ≤ |x - y| := by
          calc x ≤ x - y := by linarith
            _ ≤ |x - y| := le_abs_self _
        have h3 : |x^2 - 0| = x^2 := by simp only [sub_zero, abs_sq]
        linarith [abs_nonneg (x - y)]
      · push Not at hy0
        by_cases hy1 : y ≤ 1
        · -- 0 < x ≤ 1, 0 < y ≤ 1: |x² - y²| = |x+y||x-y| ≤ 2|x-y|
          simp only [not_le.mpr hx0, hx1, not_le.mpr hy0, hy1, ↓reduceIte]
          calc |x^2 - y^2| = |x + y| * |x - y| := by rw [sq_sub_sq, abs_mul]
            _ ≤ 2 * |x - y| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              rw [abs_of_pos (by linarith : 0 < x + y)]; linarith
        · -- 0 < x ≤ 1, y > 1: |x² - 1| ≤ 2(y - x)
          push Not at hy1
          simp only [not_le.mpr hx0, hx1, not_le.mpr hy0, not_le.mpr hy1, ↓reduceIte]
          have h1 : |x^2 - 1| = 1 - x^2 := by
            rw [abs_sub_comm, abs_of_nonneg]; nlinarith
          have h2 : 1 - x^2 ≤ 2 * (y - x) := by nlinarith
          have h3 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
          linarith
    · -- x > 1
      push Not at hx1
      by_cases hy0 : y ≤ 0
      · -- x > 1, y ≤ 0: |1 - 0| = 1 ≤ |x - y|
        simp only [not_le.mpr hx0, not_le.mpr hx1, hy0, ↓reduceIte]
        have h : 1 ≤ |x - y| := by
          calc 1 ≤ x - y := by linarith
            _ ≤ |x - y| := le_abs_self _
        simp only [sub_zero, abs_one]
        linarith [abs_nonneg (x - y)]
      · push Not at hy0
        by_cases hy1 : y ≤ 1
        · -- x > 1, 0 < y ≤ 1: |1 - y²| ≤ 2(x - y)
          simp only [not_le.mpr hx0, not_le.mpr hx1, not_le.mpr hy0, hy1, ↓reduceIte]
          have h1 : |1 - y^2| = 1 - y^2 := abs_of_nonneg (by nlinarith)
          have h2 : 1 - y^2 ≤ 2 * (x - y) := by nlinarith
          have h3 : x - y ≤ |x - y| := le_abs_self _
          linarith
        · -- x > 1, y > 1: |1 - 1| = 0
          push Not at hy1
          simp only [not_le.mpr hx0, not_le.mpr hx1, not_le.mpr hy0, not_le.mpr hy1, ↓reduceIte]
          simp

/-- On `[0, 1]`, `clampedSq` agrees with squaring. -/
lemma clampedSq_eq_sq_of_mem_Icc01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    clampedSq x = x^2 := by
  unfold clampedSq
  split_ifs with h1
  · have : x = 0 := le_antisymm h1 hx0
    simp [this]
  · rfl

/-- `clampedSq` is continuous, being Lipschitz. -/
lemma continuous_clampedSq : Continuous clampedSq :=
  clampedSq_lipschitz.continuous

/-- `clampedSq` is measurable. -/
lemma measurable_clampedSq : Measurable clampedSq :=
  continuous_clampedSq.measurable

/-- A measurable real function is a.e. strongly measurable with respect to `μ`. -/
lemma aestronglyMeasurable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SFinite μ]
    {f : α → ℝ} (hf_meas : Measurable f) :
    MeasureTheory.AEStronglyMeasurable f μ :=
  hf_meas.aestronglyMeasurable


end Gaussian
