import ForMathlib.Algebra.Order.ProductDeficit
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full-row-rank matrices over a finite field

Count matrices with independent rows and bound their density among all matrices.
Choosing coordinates identifies spanning tuples with full-row-rank matrices.
-/

namespace ForMathlib

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The number of `a × b` matrices with linearly independent rows, `a ≤ b`.  This is the
exact count behind A.17's independent-row probability estimate. -/
theorem card_rowIndependent_matrices {a b : ℕ} (hab : a ≤ b) :
    Nat.card {M : Matrix (Fin a) (Fin b) K // LinearIndependent K (fun i => M i)} =
      ∏ i : Fin a, (Fintype.card K ^ b - Fintype.card K ^ (i : ℕ)) := by
  change Nat.card {s : Fin a → (Fin b → K) // LinearIndependent K s} = _
  simpa [Module.finrank_fintype_fun_eq_card] using
    (card_linearIndependent (K := K) (V := Fin b → K)
      (by simpa [Module.finrank_fintype_fun_eq_card] using hab))

theorem sum_range_powers_lt {q : ℝ} (hq : 2 ≤ q) (a : ℕ) :
    ∑ i ∈ Finset.range a, q ^ i < q ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hpow : 0 ≤ q ^ a := by positivity
      nlinarith [mul_nonneg hpow (by linarith : 0 ≤ q - 2)]

theorem geometric_product_half {q : ℝ} (hq : 2 ≤ q) {a b : ℕ} (hab : a < b) :
    (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range a, (1 - q ^ i / q ^ b) := by
  have hq0 : 0 < q := by linarith
  have hqb : 0 < q ^ b := by positivity
  have hq1 : 1 ≤ q := by linarith
  have hpow : q ^ a ≤ q ^ (b - 1) := by
    exact pow_le_pow_right₀ hq1 (by omega)
  have hhalf : q ^ a / q ^ b ≤ (1 / 2 : ℝ) := by
    calc
      q ^ a / q ^ b ≤ q ^ (b - 1) / q ^ b := by
        exact div_le_div_of_nonneg_right hpow (le_of_lt hqb)
      _ = 1 / q := by
        have hbpow : q ^ b = q ^ (b - 1) * q := by
          have hb : b - 1 + 1 = b := by omega
          rw [← hb, pow_succ]
          simp only [Nat.add_sub_cancel]
        rw [hbpow]
        field_simp
      _ ≤ 1 / 2 := by
        exact one_div_le_one_div_of_le (by norm_num) hq
  have hsum : (∑ i ∈ Finset.range a, q ^ i) / q ^ b ≤ (1 / 2 : ℝ) := by
    have hs : ∑ i ∈ Finset.range a, q ^ i < q ^ a := sum_range_powers_lt hq a
    exact (div_le_div_of_nonneg_right hs.le hqb.le).trans hhalf
  apply le_trans ?_ (one_sub_sum_le_prod (Finset.range a)
    (fun i => q ^ i / q ^ b) (by intro i hi; positivity)
    (by intro i hi
        exact (div_le_one hqb).2
          (pow_le_pow_right₀ hq1 (by have := Finset.mem_range.mp hi; omega))))
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simp only [div_eq_mul_inv] at hsum
  linarith only [hsum]

/-- The exact fraction of matrices with full row rank. -/
theorem independent_row_density_eq_prod {a b : ℕ} :
    (Nat.card {M : Matrix (Fin a) (Fin b) K // LinearIndependent K (fun i => M i)} : ℝ) /
        (Fintype.card K : ℝ) ^ (a * b) =
      ∏ i ∈ Finset.range a, (1 - (Fintype.card K : ℝ) ^ i / (Fintype.card K : ℝ) ^ b) := by
  classical
  by_cases hab : a ≤ b
  swap
  · haveI : IsEmpty {M : Matrix (Fin a) (Fin b) K // LinearIndependent K (fun i => M i)} :=
      ⟨fun M => hab (by
        simpa [Module.finrank_fintype_fun_eq_card] using M.property.fintype_card_le_finrank)⟩
    have hzero : (∏ i ∈ Finset.range a,
        (1 - (Fintype.card K : ℝ) ^ i / (Fintype.card K : ℝ) ^ b)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hab)) ?_
      rw [div_self (pow_ne_zero _ (by positivity)), sub_self]
    simp [Nat.card_eq_fintype_card, hzero]
  rw [card_rowIndependent_matrices (K := K) hab]
  have hfactor : ∀ i : Fin a,
      ((Fintype.card K ^ b - Fintype.card K ^ (i : ℕ) : ℕ) : ℝ) /
          (Fintype.card K : ℝ) ^ b =
        1 - (Fintype.card K : ℝ) ^ (i : ℕ) / (Fintype.card K : ℝ) ^ b := by
    intro i
    have hi : (i : ℕ) ≤ b := i.isLt.le.trans hab
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [Nat.cast_sub (pow_le_pow_right₀ hq hi), Nat.cast_pow, Nat.cast_pow,
      sub_div, div_self (pow_ne_zero _ (by positivity))]
  have hden : (∏ _i : Fin a, (Fintype.card K : ℝ) ^ b) =
      (Fintype.card K : ℝ) ^ (a * b) := by
    simp [← pow_mul, Nat.mul_comm]
  rw [Nat.cast_prod, ← hden, ← Finset.prod_div_distrib]
  simp_rw [hfactor]
  exact Fin.prod_univ_eq_prod_range
    (fun i : ℕ => 1 - (Fintype.card K : ℝ) ^ i / (Fintype.card K : ℝ) ^ b) a

/-- A uniformly random `a × b` matrix over the finite field `K` has linearly independent rows
with probability at least `1/2` when `a < b`. -/
theorem independent_row_probability_half {a b : ℕ} (hab : a < b) :
    (1 / 2 : ℝ) ≤
      (Nat.card {M : Matrix (Fin a) (Fin b) K // LinearIndependent K (fun i => M i)} : ℝ) /
        (Fintype.card K : ℝ) ^ (a * b) := by
  have hqNat : 2 ≤ Fintype.card K := Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hqNat
  rw [independent_row_density_eq_prod]
  exact geometric_product_half hq hab

variable {J : Type*} [AddCommGroup J] [Module K J]

theorem card_spanning_tuples_top_eq [Fintype J] {b : ℕ} :
    Nat.card {y : Fin b → J // Submodule.span K (Set.range y) = ⊤} =
      Nat.card {M : Matrix (Fin (Module.finrank K J)) (Fin b) K //
      LinearIndependent K (fun i => M i)} := by
  let e : J ≃ₗ[K] (Fin (Module.finrank K J) → K) :=
    (Module.finBasis K J).equiv (Pi.basisFun K (Fin (Module.finrank K J))) (Equiv.refl _)
  let p : (Fin b → J) ≃ Matrix (Fin (Module.finrank K J)) (Fin b) K :=
    (Equiv.piCongrRight (fun _ => (e : J ≃ (Fin (Module.finrank K J) → K)))).trans
      (Equiv.piComm (fun _ _ => K))
  let f : {y : Fin b → J // Submodule.span K (Set.range y) = ⊤} ≃
      {M : Matrix (Fin (Module.finrank K J)) (Fin b) K //
        LinearIndependent K (fun i => M i)} := by
    refine Equiv.subtypeEquiv p ?_
    intro y
    let M : Matrix (Fin (Module.finrank K J)) (Fin b) K :=
      fun i k => e (y k) i
    have hcols : M.col = (fun k => e (y k)) := by
      funext k i
      rfl
    constructor
    · intro hy
      change LinearIndependent K (fun i => (fun k => e (y k) i))
      have hspan : Submodule.span K (Set.range (fun k => e (y k))) = ⊤ := by
        have hm : Submodule.map e.toLinearMap
            (Submodule.span K (Set.range y)) = ⊤ :=
          Submodule.map_eq_top_iff.mpr hy
        rw [Submodule.map_span] at hm
        have himage : (e : J → (Fin (Module.finrank K J) → K)) '' Set.range y =
            Set.range (fun k => e (y k)) := by
          ext z
          constructor
          · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩
            exact ⟨y k, ⟨k, rfl⟩, rfl⟩
        rw [← himage]
        exact hm
      have hrank : M.rank = Module.finrank K J := by
        rw [← Matrix.rank_eq_finrank_span_cols, hcols, hspan]
        simp [Module.finrank_fintype_fun_eq_card]
      rw [linearIndependent_iff_card_eq_finrank_span]
      change Fintype.card (Fin (Module.finrank K J)) =
        Module.finrank K (Submodule.span K (Set.range M.row))
      have hrow : Module.finrank K (Submodule.span K (Set.range M.row)) =
          Module.finrank K J := by
        rw [← Matrix.rank_eq_finrank_span_row M]
        exact hrank
      simpa [Fintype.card_fin, M] using hrow.symm
    · intro hlin
      change LinearIndependent K (fun i => (fun k => e (y k) i)) at hlin
      have hrank : M.rank = Module.finrank K J := by
        have hh := LinearIndependent.rank_matrix (M := M) hlin
        simpa [Fintype.card_fin] using hh
      have hspan : Submodule.span K (Set.range M.col) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Matrix.rank_eq_finrank_span_cols M, hrank]
        simp [Module.finrank_fintype_fun_eq_card]
      have hspan' : Submodule.span K (Set.range (fun k => e (y k))) = ⊤ := by
        rwa [hcols] at hspan
      have hm : Submodule.map e.toLinearMap
          (Submodule.span K (Set.range y)) = ⊤ := by
        rw [Submodule.map_span]
        change Submodule.span K
          ((e : J → (Fin (Module.finrank K J) → K)) '' Set.range y) = ⊤
        have himage : (e : J → (Fin (Module.finrank K J) → K)) '' Set.range y =
            Set.range (fun k => e (y k)) := by
          ext z
          constructor
          · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩
            exact ⟨y k, ⟨k, rfl⟩, rfl⟩
        rw [himage]
        exact hspan'
      exact (Submodule.map_eq_top_iff.mp hm)
  exact Nat.card_congr f

theorem geometric_product_quarter {q : ℝ} (hq : 2 ≤ q) {a b : ℕ}
    (hab : a ≤ b) :
    (1 / 4 : ℝ) ≤ ∏ i ∈ Finset.range a, (1 - q ^ i / q ^ b) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have h := geometric_product_half hq hlt
    linarith
  cases a with
  | zero => norm_num
  | succ a =>
    rw [Finset.prod_range_succ]
    have hh := geometric_product_half hq (Nat.lt_succ_self a)
    have hq0 : 0 < q := by linarith
    have heq : q ^ a / q ^ (a + 1) = 1 / q := by
      rw [pow_succ]
      field_simp
    rw [heq]
    have hlast : (1 / 2 : ℝ) ≤ 1 - 1 / q := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hlast)]

/-- A uniformly random `a × b` matrix over `K` has linearly independent rows with probability
at least `1/4` when `a ≤ b`. -/
theorem independent_row_probability_quarter {a b : ℕ} (hab : a ≤ b) :
    (1 / 4 : ℝ) ≤
      (Nat.card {M : Matrix (Fin a) (Fin b) K // LinearIndependent K (fun i => M i)} : ℝ) /
        (Fintype.card K : ℝ) ^ (a * b) := by
  have hqNat : 2 ≤ Fintype.card K := Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hqNat
  rw [independent_row_density_eq_prod]
  exact geometric_product_quarter hq hab

end

end ForMathlib
