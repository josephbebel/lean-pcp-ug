import Probability.Average.Basic
import Mathlib.Tactic

/-!
# Functions on the Boolean cube

The cube `BooleanCube n = Fin n → Bool` with coordinate flips, and the basic functionals of a
real function on it: influence, mean, `L¹`/`L²` distance and variance, with elementary facts
(nonnegativity, the triangle inequality, `Var f = 4 p (1 - p)` for `±1`-valued `f`), and
half-space indicators.
-/

open Finset

namespace Boolean
open Probability

open BigOperators Real

variable {n r : ℕ}

/-- The Boolean cube `{-1, 1}ⁿ`, represented as `Fin n → Bool`. -/
@[reducible] def BooleanCube (n : ℕ) := Fin n → Bool

/-- Flip coordinate `i` of a point of the Boolean cube. -/
def flipCoord {n : ℕ} (i : Fin n) (x : BooleanCube n) : BooleanCube n :=
  Function.update x i (!x i)

/-- Boolean influence: `Inf_i(f) = E[(f(x) - f(x^[i]))²] / 4`, which measures how much `f`
depends on coordinate `i`. -/
noncomputable def booleanInfluence {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) : ℝ :=
  avg fun x => (f x - f (flipCoord i x))^2 / 4

/-- Mean of a function on the Boolean cube. -/
noncomputable def booleanMean {n : ℕ} (f : BooleanCube n → ℝ) : ℝ := avg f

/-- The `L¹` distance `𝔼|f - g|` on the Boolean cube. -/
noncomputable def booleanL1Distance {n : ℕ} (f g : BooleanCube n → ℝ) : ℝ :=
  avg fun x => |f x - g x|

/-- The `L²` distance `√(𝔼 (f - g)²)` on the Boolean cube. -/
noncomputable def booleanL2Distance {n : ℕ} (f g : BooleanCube n → ℝ) : ℝ :=
  Real.sqrt (avg (fun x => (f x - g x)^2))

/-- Boolean influence is non-negative. -/
lemma booleanInfluence_nonneg {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) :
    0 ≤ booleanInfluence f i := by
  unfold booleanInfluence avg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro x _
    apply div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  · exact Nat.cast_nonneg _

/-- The mean of a `[0, 1]`-valued function lies in `[0, 1]`. -/
lemma booleanMean_bounded {n : ℕ} (f : BooleanCube n → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ booleanMean f ∧ booleanMean f ≤ 1 := by
  unfold booleanMean avg
  constructor
  · apply div_nonneg
    · apply Finset.sum_nonneg
      intro x _
      exact (h x).1
    · exact Nat.cast_nonneg _
  · by_cases hcard : Fintype.card (BooleanCube n) = 0
    · simp only [hcard, CharP.cast_eq_zero, div_zero, zero_le_one]
    · have hcardpos : 0 < (Fintype.card (BooleanCube n) : ℝ) := by
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      exact (div_le_iff₀ hcardpos).2 <| by
        calc ∑ x : BooleanCube n, f x
            ≤ ∑ x : BooleanCube n, (1 : ℝ) := Finset.sum_le_sum (fun x _ => (h x).2)
          _ = Fintype.card (BooleanCube n) := by simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, mul_one]
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_mul, Std.le_refl]

/-- L¹ distance is non-negative. -/
lemma booleanL1Distance_nonneg {n : ℕ} (f g : BooleanCube n → ℝ) :
    0 ≤ booleanL1Distance f g := by
  unfold booleanL1Distance avg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro x _
    exact abs_nonneg _
  · exact Nat.cast_nonneg _

/-- L¹ distance is symmetric. -/
lemma booleanL1Distance_symm {n : ℕ} (f g : BooleanCube n → ℝ) :
    booleanL1Distance f g = booleanL1Distance g f := by
  unfold booleanL1Distance
  congr 1
  ext x
  rw [abs_sub_comm]

/-- L¹ distance satisfies triangle inequality. -/
lemma booleanL1Distance_triangle {n : ℕ} (f g h : BooleanCube n → ℝ) :
    booleanL1Distance f h ≤ booleanL1Distance f g + booleanL1Distance g h := by
  unfold booleanL1Distance avg
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  calc |f x - h x| = |(f x - g x) + (g x - h x)| := by ring_nf
    _ ≤ |f x - g x| + |g x - h x| := abs_add_le (f x - g x) (g x - h x)

/-- Variance of a function on the Boolean cube. -/
noncomputable def booleanVariance {n : ℕ} (f : BooleanCube n → ℝ) : ℝ :=
  avg (fun x => (f x - booleanMean f)^2)

/-- The variance of a `±1`-valued function `f` is `4p(1 - p)`, where `p = Pr[f = 1]`.

Since `f = 2·1_{f=1} - 1`, `𝔼 f = 2p - 1`, and `Var f = 𝔼 f² - (𝔼 f)² = 1 - (2p - 1)²`. -/
lemma boolean_variance_eq {n : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let p := booleanMean (fun x => if f x = 1 then (1 : ℝ) else 0)
    booleanVariance f = 4 * p * (1 - p) := by
  intro p
  -- First, note that f² = 1 everywhere
  have hfsq : ∀ x, (f x)^2 = 1 := fun x => by
    rcases hf x with h | h <;> simp only [h, one_pow, neg_one_sq]
  -- f = 2·indicator - 1
  have hf_ind : ∀ x, f x = 2 * (if f x = 1 then (1 : ℝ) else 0) - 1 := fun x => by
    rcases hf x with h | h
    · simp only [h, ↓reduceIte, mul_one]; norm_num
    · simp only [h]; norm_num
  -- Mean: E[f] = 2p - 1
  have hmean : booleanMean f = 2 * p - 1 := by
    unfold booleanMean p avg
    have h1 : (∑ x : BooleanCube n, f x) = ∑ x, (2 * (if f x = 1 then (1 : ℝ) else 0) - 1) :=
      Finset.sum_congr rfl (fun x _ => hf_ind x)
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul, mul_one]
    have hN : (Fintype.card (BooleanCube n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := BooleanCube n))
    rw [sub_div, mul_div_assoc]
    congr 1
    rw [div_self hN]
  -- E[f²] = 1
  have hEfsq : avg (fun x => (f x)^2) = 1 := by
    unfold avg
    have h1 : (∑ x : BooleanCube n, (f x)^2) = ∑ _ : BooleanCube n, (1 : ℝ) :=
      Finset.sum_congr rfl (fun x _ => hfsq x)
    rw [h1, Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul, mul_one]
    rw [div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := BooleanCube n)))]
  -- Variance formula: Var[f] = E[f²] - E[f]² = 1 - (2p-1)² = 4p(1-p)
  unfold booleanVariance
  -- E[(f - μ)²] = E[f²] - 2μE[f] + μ² = E[f²] - μ² (since μ = E[f])
  have hvar_formula : avg (fun x => (f x - booleanMean f)^2) =
      avg (fun x => (f x)^2) - (booleanMean f)^2 := by
    unfold avg booleanMean
    set N : ℕ := Fintype.card (BooleanCube n)
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := BooleanCube n))
    set μ := (∑ y : BooleanCube n, f y) / (N : ℝ)
    have hμ : μ = (∑ y : BooleanCube n, f y) / (N : ℝ) := rfl
    -- Expand (f x - μ)² and use linearity of sum
    have key : ∀ x, (f x - μ)^2 = (f x)^2 - 2 * f x * μ + μ^2 := fun x => by ring
    have h1 : (∑ x : BooleanCube n, (f x - μ)^2) =
        ∑ x, ((f x)^2 - 2 * f x * μ + μ^2) :=
      Finset.sum_congr rfl (fun x _ => key x)
    have h2 : (∑ x : BooleanCube n, 2 * f x * μ) = 2 * μ * (∑ x, f x) := by
      rw [Finset.mul_sum]; congr 1; ext x; ring
    have h3 : (∑ x : BooleanCube n, ((f x)^2 - 2 * f x * μ + μ^2)) =
        (∑ x : BooleanCube n, (f x)^2) - (∑ x : BooleanCube n, 2 * f x * μ) + (∑ x : BooleanCube n, μ^2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    calc (∑ x : BooleanCube n, (f x - μ)^2) / (N : ℝ)
        = (∑ x, ((f x)^2 - 2 * f x * μ + μ^2)) / N := by rw [h1]
      _ = ((∑ x, (f x)^2) - (∑ x, 2 * f x * μ) + (∑ x, μ^2)) / N := by rw [h3]
      _ = ((∑ x, (f x)^2) - 2 * μ * (∑ x, f x) + N * μ^2) / N := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [h2]
      _ = ((∑ x, (f x)^2) - 2 * (∑ x, f x)^2 / N + (∑ x, f x)^2 / N) / N := by
          rw [hμ]; field_simp
      _ = (∑ x, (f x)^2) / N - (∑ x, f x)^2 / N^2 := by
          field_simp; ring
      _ = (∑ x, (f x)^2) / N - μ^2 := by
          rw [hμ]; ring
  rw [hvar_formula, hEfsq, hmean]
  ring

/-- The half-space indicator `x ↦ 1[⟨a, x⟩ ≥ ⟨a, b⟩]` with normal vector `a` through the point
`b`, where a Boolean point is read as a `±1` vector (`true ↦ 1`, `false ↦ -1`). -/
noncomputable def halfspaceIndicator {n : ℕ} (a b : Fin n → ℝ) : BooleanCube n → ℝ :=
  fun x =>
    let xVal : Fin n → ℝ := fun i => if x i then 1 else -1
    if ∑ i, a i * xVal i ≥ ∑ i, a i * b i then 1 else 0

/-- Half-space indicators take values in `[0, 1]`. -/
lemma halfspaceIndicator_bounded {n : ℕ} (a b : Fin n → ℝ) (x : BooleanCube n) :
    0 ≤ halfspaceIndicator a b x ∧ halfspaceIndicator a b x ≤ 1 := by
  unfold halfspaceIndicator
  simp only
  split_ifs <;> norm_num

/-- Half-space indicators are `{0, 1}`-valued. -/
lemma halfspaceIndicator_indicator {n : ℕ} (a b : Fin n → ℝ) (x : BooleanCube n) :
    halfspaceIndicator a b x = 0 ∨ halfspaceIndicator a b x = 1 := by
  unfold halfspaceIndicator
  simp only
  split_ifs <;> simp


end Boolean
