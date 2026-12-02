import Mathlib

/-!
# Rounding rational weights to unary multiplicities

Exact common denominators of rational probability weights are exponential, so the polynomial-time
reductions round the weights at a polynomial precision `N`: `roundMult N w i = ⌊N * w i⌋₊`.
The total-variation error is at most `2 * card ι / N` (when `card ι < N`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Hardness.BhangaleKhot.Poly.Apps

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The unary multiplicity `⌊N · w i⌋₊` of weight `w i` at precision `N`. -/
def roundMult (N : ℕ) (w : ι → ℚ) (i : ι) : ℕ := ⌊(N : ℚ) * w i⌋₊

/-- The total rounded multiplicity `∑ i, roundMult N w i`. -/
def roundTotal (N : ℕ) (w : ι → ℚ) : ℕ := ∑ i, roundMult N w i

/-- The rounded probability weight `roundMult N w i / roundTotal N w`. -/
def roundWeight (N : ℕ) (w : ι → ℚ) (i : ι) : ℝ :=
  (roundMult N w i : ℝ) / (roundTotal N w : ℝ)

section
variable {N : ℕ} {w : ι → ℚ}

theorem roundMult_le (hw : ∀ i, 0 ≤ w i) (i : ι) :
    (roundMult N w i : ℚ) ≤ N * w i :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))

theorem lt_roundMult_add_one (i : ι) :
    (N : ℚ) * w i < roundMult N w i + 1 :=
  Nat.lt_floor_add_one _

theorem roundTotal_le (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : roundTotal N w ≤ N := by
  have : ((roundTotal N w : ℕ) : ℚ) ≤ N := by
    unfold roundTotal
    push_cast
    calc ∑ i, (roundMult N w i : ℚ) ≤ ∑ i, (N : ℚ) * w i := sum_le_sum fun i _ => roundMult_le hw i
      _ = N := by rw [← mul_sum, h1, mul_one]
  exact_mod_cast this

theorem sub_card_le_roundTotal (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    N - Fintype.card ι ≤ roundTotal N w := by
  have : (N : ℚ) ≤ (roundTotal N w : ℕ) + Fintype.card ι := by
    unfold roundTotal
    push_cast
    calc (N : ℚ) = ∑ i, (N : ℚ) * w i := by rw [← mul_sum, h1, mul_one]
      _ ≤ ∑ i, ((roundMult N w i : ℚ) + 1) :=
          sum_le_sum fun i _ => (lt_roundMult_add_one i).le
      _ = _ := by simp [sum_add_distrib]
  have : N ≤ roundTotal N w + Fintype.card ι := by exact_mod_cast this
  omega

theorem roundTotal_pos (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hN : Fintype.card ι < N) :
    0 < roundTotal N w := by
  have := sub_card_le_roundTotal (N := N) hw h1
  omega

/-- Rounding only deletes support: a nonzero rounded multiplicity comes from a nonzero weight. -/
theorem ne_zero_of_roundMult_ne_zero {i : ι}
    (h : roundMult N w i ≠ 0) : w i ≠ 0 := by
  intro h0
  apply h
  unfold roundMult
  rw [h0, mul_zero]; simp

theorem roundMult_eq_zero_of_eq_zero {i : ι} (h : w i = 0) : roundMult N w i = 0 := by
  unfold roundMult; rw [h, mul_zero]; simp

/-- Total-variation bound: for a probability vector `w` and `card ι < N`,
`∑ i, |w i - roundWeight N w i| ≤ 2 · card ι / N`. -/
theorem tv_roundWeight_le (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hN : Fintype.card ι < N) :
    ∑ i, |(w i : ℝ) - roundWeight N w i| ≤ 2 * Fintype.card ι / N := by
  have hRpos : (0 : ℝ) < roundTotal N w := by exact_mod_cast roundTotal_pos hw h1 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hRN : (roundTotal N w : ℝ) ≤ N := by exact_mod_cast roundTotal_le hw h1
  have hcard : (N : ℝ) - roundTotal N w ≤ Fintype.card ι := by
    have := sub_card_le_roundTotal (N := N) hw h1
    have : N ≤ roundTotal N w + Fintype.card ι := by omega
    have : (N : ℝ) ≤ roundTotal N w + Fintype.card ι := by exact_mod_cast this
    linarith
  have hm : ∀ i, (roundMult N w i : ℝ) ≤ N * (w i : ℝ) := fun i => by
    exact_mod_cast roundMult_le hw i
  have hw' : ∀ i, (0 : ℝ) ≤ w i := fun i => by exact_mod_cast hw i
  have h1' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast h1
  have hR : ∑ i, (roundMult N w i : ℝ) = roundTotal N w := by simp [roundTotal]
  have key : ∀ i, |(w i : ℝ) - roundWeight N w i| ≤
      ((w i : ℝ) - roundMult N w i / N) + (roundMult N w i / (roundTotal N w : ℝ) - roundMult N w i / N) := by
    intro i
    have a : (roundMult N w i : ℝ) / N ≤ roundMult N w i / (roundTotal N w : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hRpos hRN
    have b : (roundMult N w i : ℝ) / N ≤ w i := by
      rw [div_le_iff₀ hNpos]; linarith [hm i]
    unfold roundWeight
    rw [abs_le]; constructor <;> linarith
  have s1 : ∑ i, ((w i : ℝ) - roundMult N w i / N) = 1 - roundTotal N w / N := by
    rw [sum_sub_distrib, h1', ← sum_div, hR]
  have s2 : ∑ i, ((roundMult N w i : ℝ) / (roundTotal N w : ℝ) - roundMult N w i / N)
      = 1 - roundTotal N w / N := by
    rw [sum_sub_distrib, ← sum_div, ← sum_div, hR, div_self hRpos.ne']
  calc ∑ i, |(w i : ℝ) - roundWeight N w i|
      ≤ ∑ i, (((w i : ℝ) - roundMult N w i / N) +
          (roundMult N w i / (roundTotal N w : ℝ) - roundMult N w i / N)) :=
        sum_le_sum fun i _ => key i
    _ = 2 * (1 - roundTotal N w / N) := by rw [sum_add_distrib, s1, s2]; ring
    _ ≤ 2 * Fintype.card ι / N := by
        have : 1 - (roundTotal N w : ℝ) / N = (N - roundTotal N w) / N := by
          field_simp
        rw [this, mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hNpos.le

/-- The total-variation bound in the form `4 · card ι / N`, under `2 · card ι ≤ N` and
`0 < card ι`. -/
theorem tv_roundWeight_le_four (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hN : 2 * Fintype.card ι ≤ N) (hpos : 0 < Fintype.card ι) :
    ∑ i, |(w i : ℝ) - roundWeight N w i| ≤ 4 * Fintype.card ι / N := by
  refine (tv_roundWeight_le hw h1 (by omega)).trans ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _)]) hNpos.le

/-- Rounding changes the expectation of a `[0,1]`-valued function by at most `2 · card ι / N`. -/
theorem abs_sum_sub_roundWeight_le (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hN : Fintype.card ι < N) (f : ι → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    |∑ i, (w i : ℝ) * f i - ∑ i, roundWeight N w i * f i| ≤ 2 * Fintype.card ι / N := by
  refine le_trans ?_ (tv_roundWeight_le hw h1 hN)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hf0 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf1 i)

/-- Rounding changes the mass of a subset by at most `2 · card ι / N`. -/
theorem abs_sum_subset_sub_roundWeight_le (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hN : Fintype.card ι < N) (S : Finset ι) :
    |∑ i ∈ S, (w i : ℝ) - ∑ i ∈ S, roundWeight N w i| ≤ 2 * Fintype.card ι / N := by
  classical
  have := abs_sum_sub_roundWeight_le hw h1 hN (fun i => if i ∈ S then 1 else 0)
    (fun i => by split_ifs <;> simp) (fun i => by split_ifs <;> simp)
  simpa [mul_ite, sum_ite_mem] using this

end

/-! ### Natural-number presentation -/

/-- The rational weights `num i / den i`. -/
def fracWeight (num den : ι → ℕ) (i : ι) : ℚ := (num i : ℚ) / den i

theorem roundMult_frac (N : ℕ) (num den : ι → ℕ) (i : ι) :
    roundMult N (fracWeight num den) i = N * num i / den i := by
  unfold roundMult fracWeight
  rw [← mul_div_assoc]
  have : ((N : ℚ) * num i) = ((N * num i : ℕ) : ℚ) := by push_cast; ring
  rw [this, Nat.floor_div_eq_div]

theorem roundTotal_frac (N : ℕ) (num den : ι → ℕ) :
    roundTotal N (fracWeight num den) = ∑ i, N * num i / den i := by
  simp [roundTotal, roundMult_frac]

theorem fracWeight_nonneg (num den : ι → ℕ) (i : ι) : 0 ≤ fracWeight num den i := by
  unfold fracWeight; positivity

theorem tv_roundWeight_frac_le (num den : ι → ℕ) (h1 : ∑ i, fracWeight num den i = 1)
    {N : ℕ} (hN : Fintype.card ι < N) :
    ∑ i, |(fracWeight num den i : ℝ) -
      ((N * num i / den i : ℕ) : ℝ) / ((∑ j, N * num j / den j : ℕ) : ℝ)| ≤
      2 * Fintype.card ι / N := by
  have := tv_roundWeight_le (fracWeight_nonneg num den) h1 hN
  simpa [roundWeight, roundTotal_frac, roundMult_frac] using this

/-! ### Choosing the precision -/

/-- The precision `⌈2M/η⌉₊ + M + 1` used for size bound `M` and error `η`. -/
def precision (M : ℕ) (η : ℚ) : ℕ := ⌈2 * (M : ℚ) / η⌉₊ + M + 1

theorem lt_precision (M : ℕ) (η : ℚ) : M < precision M η := by
  unfold precision; omega

theorem two_mul_div_precision_le (M : ℕ) {η : ℚ} (hη : 0 < η) :
    2 * (M : ℚ) / precision M η ≤ η := by
  have hp : (0 : ℚ) < precision M η := by exact_mod_cast (show 0 < precision M η by unfold precision; omega)
  rw [div_le_iff₀ hp]
  have h1 : 2 * (M : ℚ) / η ≤ ⌈2 * (M : ℚ) / η⌉₊ := Nat.le_ceil _
  have h2 : (⌈2 * (M : ℚ) / η⌉₊ : ℚ) ≤ precision M η := by
    unfold precision; push_cast; linarith [(Nat.cast_nonneg M : (0:ℚ) ≤ M)]
  rw [div_le_iff₀ hη] at h1
  nlinarith

/-- With `N = precision M η` and `card ι ≤ M`, the TV error is at most `η`. -/
theorem tv_roundWeight_precision_le {w : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {M : ℕ} (hM : Fintype.card ι ≤ M) {η : ℚ} (hη : 0 < η) :
    ∑ i, |(w i : ℝ) - roundWeight (precision M η) w i| ≤ η := by
  have hN : Fintype.card ι < precision M η := lt_of_le_of_lt hM (lt_precision M η)
  refine (tv_roundWeight_le hw h1 hN).trans ?_
  have hpos : (0 : ℝ) < precision M η := by exact_mod_cast (show 0 < precision M η by omega)
  have h := two_mul_div_precision_le M hη
  have h'' : ((2 * (M : ℚ) / precision M η : ℚ) : ℝ) ≤ (η : ℝ) := by exact_mod_cast h
  have h' : (2 * (M : ℝ) / precision M η) ≤ η := by push_cast at h''; exact h''
  refine le_trans ?_ h'
  exact div_le_div_of_nonneg_right (by have : (Fintype.card ι : ℝ) ≤ M := by exact_mod_cast hM
                                       linarith) hpos.le

end

end Hardness.BhangaleKhot.Poly.Apps
