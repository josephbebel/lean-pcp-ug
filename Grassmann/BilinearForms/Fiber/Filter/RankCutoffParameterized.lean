import Grassmann.BilinearForms.Fiber.Filter.SoftTensorFilter

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The parameterized rank cutoff polynomial from Theorem 2.1. -/
def rankCutoffPolynomialAt (d : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range (d + 1), (1 - (2 : ℝ) ^ j * t)

/-- Adding one cutoff rank appends exactly its new root factor. -/
theorem rankCutoffPolynomialAt_succ (d : ℕ) (t : ℝ) :
    rankCutoffPolynomialAt (d + 1) t =
      rankCutoffPolynomialAt d t * (1 - (2 : ℝ) ^ (d + 1) * t) := by
  simp [rankCutoffPolynomialAt, Finset.prod_range_succ, Nat.add_assoc]

/-- The elementary finite-product estimate used in the retained-rank bound. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hxa0 := hx0 a (Finset.mem_insert_self a s)
      have hxa1 := hx1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, x i :=
        Finset.sum_nonneg (fun i hi => hx0 i (Finset.mem_insert_of_mem hi))
      have hfactor : 0 ≤ 1 - x a := sub_nonneg.mpr hxa1
      calc
        1 - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by
          nlinarith [mul_nonneg hxa0 hs0]
        _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := by
          apply mul_le_mul_of_nonneg_left
          · exact ih
              (fun i hi => hx0 i (Finset.mem_insert_of_mem hi))
              (fun i hi => hx1 i (Finset.mem_insert_of_mem hi))
          · exact hfactor

/-- Every rank at most `d` hits a literal root of the cutoff polynomial. -/
theorem rankCutoffPolynomialAt_low (d n : ℕ) (hn : n ≤ d) :
    rankCutoffPolynomialAt d (((2 : ℝ) ^ n)⁻¹) = 0 := by
  unfold rankCutoffPolynomialAt
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega) : n ∈ Finset.range (d + 1))
  simp

/-- Above the cutoff, the parameterized polynomial is uniformly in `[1/4,1]`. -/
theorem rankCutoffPolynomialAt_high (d n : ℕ) (hn : d < n) :
    1 / 4 ≤ rankCutoffPolynomialAt d (((2 : ℝ) ^ n)⁻¹) ∧
      rankCutoffPolynomialAt d (((2 : ℝ) ^ n)⁻¹) ≤ 1 := by
  let x : ℕ → ℝ := fun j => (2 : ℝ) ^ j * ((2 : ℝ) ^ n)⁻¹
  have hx0 (j : ℕ) : 0 ≤ x j := by
    dsimp [x]
    positivity
  have hxhalf (j : ℕ) (hj : j ≤ d) : x j ≤ 1 / 2 := by
    have hjn : j + 1 ≤ n := by omega
    have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hjn
    have hn0 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ ((2 : ℝ) ^ n)⁻¹ by positivity)
    simp [pow_succ, hn0] at hp'
    dsimp [x]
    nlinarith
  have hx1 (j : ℕ) (hj : j ≤ d) : x j ≤ 1 := (hxhalf j hj).trans (by norm_num)
  have hsum : ∑ j ∈ Finset.range d, x j ≤ 1 / 2 := by
    have hgeom : (∑ j ∈ Finset.range d, (2 : ℝ) ^ j) = (2 : ℝ) ^ d - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    have hsum_eq : (∑ j ∈ Finset.range d, x j) =
        ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ n)⁻¹ := by
      dsimp [x]
      rw [← Finset.sum_mul, hgeom]
    rw [hsum_eq]
    calc
      ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ n)⁻¹ ≤
          (2 : ℝ) ^ d * ((2 : ℝ) ^ n)⁻¹ := by
        apply mul_le_mul_of_nonneg_right
        · linarith
        · positivity
      _ ≤ 1 / 2 := hxhalf d le_rfl
  have htail : 1 / 2 ≤ ∏ j ∈ Finset.range d, (1 - x j) := by
    calc
      1 / 2 ≤ 1 - ∑ j ∈ Finset.range d, x j := by linarith
      _ ≤ ∏ j ∈ Finset.range d, (1 - x j) := by
        apply one_sub_sum_le_prod_one_sub
        · intro j _
          exact hx0 j
        · intro j hj
          exact hx1 j (Nat.le_of_lt (Finset.mem_range.mp hj))
  have htop : 1 / 2 ≤ 1 - x d := by
    linarith [hxhalf d le_rfl]
  have hfactor0 (j : ℕ) (hj : j ∈ Finset.range (d + 1)) : 0 ≤ 1 - x j := by
    apply sub_nonneg.mpr
    exact hx1 j (by simp only [Finset.mem_range] at hj ⊢; omega)
  have hprodUpper : (∏ j ∈ Finset.range (d + 1), (1 - x j)) ≤ 1 := by
    calc
      (∏ j ∈ Finset.range (d + 1), (1 - x j)) ≤
          ∏ j ∈ Finset.range (d + 1), (1 : ℝ) :=
        Finset.prod_le_prod₀ hfactor0 (fun j _ => sub_le_self _ (hx0 j))
      _ = 1 := by simp
  have hprodLower : 1 / 4 ≤ ∏ j ∈ Finset.range (d + 1), (1 - x j) := by
    rw [Finset.prod_range_succ]
    nlinarith [mul_le_mul htail htop (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (hx1 j (Nat.le_of_lt (Finset.mem_range.mp hj))))]
  change 1 / 4 ≤ (∏ j ∈ Finset.range (d + 1), (1 - x j)) ∧
    (∏ j ∈ Finset.range (d + 1), (1 - x j)) ≤ 1
  exact ⟨hprodLower, hprodUpper⟩

/-- The product of the three parameterized flattening-rank cutoffs. -/
def tensorRankCutoffMultiplier {p q r : ℕ} (d : ℕ) (A : TensorSpace p q r) : ℝ :=
  rankCutoffPolynomialAt d (((2 : ℝ) ^ (tensorFlattenU p q r A).rank)⁻¹) *
  rankCutoffPolynomialAt d (((2 : ℝ) ^ (tensorFlattenV p q r A).rank)⁻¹) *
  rankCutoffPolynomialAt d (((2 : ℝ) ^ (tensorFlattenUV p q r A).rank)⁻¹)

/-- The parameterized multiplier at cutoff four is the existing soft multiplier. -/
theorem tensorRankCutoffMultiplier_four {p q r : ℕ} (A : TensorSpace p q r) :
    tensorRankCutoffMultiplier 4 A = tensorSoftMultiplier A := by
  simp [tensorRankCutoffMultiplier, tensorSoftMultiplier, rankCutoffPolynomialAt,
    rankCutoffPolynomial]

/-- Raising the cutoff appends one explicit factor for each flattening. -/
theorem tensorRankCutoffMultiplier_succ {p q r : ℕ} (d : ℕ) (A : TensorSpace p q r) :
    tensorRankCutoffMultiplier (d + 1) A = tensorRankCutoffMultiplier d A *
      (1 - (2 : ℝ) ^ (d + 1) *
        ((2 : ℝ) ^ (tensorFlattenU p q r A).rank)⁻¹) *
      (1 - (2 : ℝ) ^ (d + 1) *
        ((2 : ℝ) ^ (tensorFlattenV p q r A).rank)⁻¹) *
      (1 - (2 : ℝ) ^ (d + 1) *
        ((2 : ℝ) ^ (tensorFlattenUV p q r A).rank)⁻¹) := by
  simp only [tensorRankCutoffMultiplier, rankCutoffPolynomialAt_succ]
  ring

/-- A low rank in any flattening annihilates the tensor multiplier exactly. -/
theorem tensorRankCutoffMultiplier_low {p q r : ℕ} (d : ℕ) (A : TensorSpace p q r)
    (h : (tensorFlattenU p q r A).rank ≤ d ∨
      (tensorFlattenV p q r A).rank ≤ d ∨ (tensorFlattenUV p q r A).rank ≤ d) :
    tensorRankCutoffMultiplier d A = 0 := by
  rcases h with h | h | h <;>
    simp [tensorRankCutoffMultiplier, rankCutoffPolynomialAt_low _ _ h]

/-- If all three flattening ranks exceed `d`, the multiplier lies in `[1/64,1]`. -/
theorem tensorRankCutoffMultiplier_high {p q r : ℕ} (d : ℕ) (A : TensorSpace p q r)
    (hU : d < (tensorFlattenU p q r A).rank)
    (hV : d < (tensorFlattenV p q r A).rank)
    (hR : d < (tensorFlattenUV p q r A).rank) :
    1 / 64 ≤ tensorRankCutoffMultiplier d A ∧ tensorRankCutoffMultiplier d A ≤ 1 := by
  have hu := rankCutoffPolynomialAt_high d _ hU
  have hv := rankCutoffPolynomialAt_high d _ hV
  have hr := rankCutoffPolynomialAt_high d _ hR
  have huv := mul_le_mul hu.1 hv.1 (by norm_num) (by linarith)
  have huv' := mul_le_mul hu.2 hv.2 (by linarith) zero_le_one
  have hall := mul_le_mul huv hr.1 (by norm_num) (by nlinarith)
  have hall' := mul_le_mul huv' hr.2 (by linarith) (by norm_num)
  unfold tensorRankCutoffMultiplier
  constructor <;> nlinarith

end Grassmann.BilinearForms
