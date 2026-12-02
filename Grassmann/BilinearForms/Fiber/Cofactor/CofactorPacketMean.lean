import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorPacketBudget

/-! HR3.22b: the actual cofactor packets' total L2 budget. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Parseval charges each original coefficient square to at most32 actual
rank-five row-matched cofactors, with no signed cross-cofactor square. -/
theorem tensorCofactorPacketSquareFunction_mean_le_coefficient_energy {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    (∑ B : MatrixSpace q r, if B.rank = 5 then Probability.avg (tensorCofactorPacketSquareFunction B f) else 0) ≤
      32 * ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, ∑ A : TensorSpace p q r,
        tensorFourierCoeff (softTensorProjection Finset.univ
          (tensorCenteredStripProjection a b f)) A ^ 2 := by
  let d (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r) :=
    tensorFourierCoeff (softTensorProjection Finset.univ (tensorCenteredStripProjection a b f)) A
  let P (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r) (B : MatrixSpace q r) :=
    (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) =
        Submodule.span F2 (Set.range B.row)
  have hmean (B : MatrixSpace q r) (hB : B.rank = 5) :
      Probability.avg (tensorCofactorPacketSquareFunction B f) =
      ∑ b : NonzeroVector q, if b.val ∈ Submodule.span F2 (Set.range B.col) then
        ∑ a : NonzeroVector p, ∑ A : TensorSpace p q r,
          if P a b A B then d a b A ^ 2 else 0
      else 0 := by
    unfold tensorCofactorPacketSquareFunction
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b.val ∈ Submodule.span F2 (Set.range B.col)
    · simp only [hb, ite_true]
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [tensorFourier_parseval]
      apply Finset.sum_congr rfl
      intro A _
      rw [tensorFourierCoeff_cofactorPacket B hB a b f A]
      change (if P a b A B then d a b A else 0) ^ 2 = _
      split_ifs <;> simp
    · simp [hb, Probability.avg]
  have hdrop : (∑ B : MatrixSpace q r,
      if B.rank = 5 then Probability.avg (tensorCofactorPacketSquareFunction B f) else 0) ≤
      ∑ B : MatrixSpace q r, ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        ∑ A : TensorSpace p q r, if B.rank = 5 ∧ P a b A B then d a b A ^ 2 else 0 := by
    apply Finset.sum_le_sum
    intro B _
    by_cases hB : B.rank = 5
    · simp only [hB, ite_true, true_and]
      rw [hmean B hB, Finset.sum_comm (γ := NonzeroVector p) (α := NonzeroVector q)]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : b.val ∈ Submodule.span F2 (Set.range B.col)
      · simp [hb]
      · simp only [hb, ite_false]
        apply Finset.sum_nonneg
        intro a _
        apply Finset.sum_nonneg
        intro A _
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    · simp [hB]
  have hcount (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r) :
      (∑ B : MatrixSpace q r, if B.rank = 5 ∧ P a b A B then d a b A ^ 2 else 0) ≤
      32 * d a b A ^ 2 := by
    have hc : ((Finset.univ.filter fun B : MatrixSpace q r => B.rank = 5 ∧ P a b A B).card : ℝ) ≤ 32 := by
      exact_mod_cast tensor_rankFive_rowMatched_cofactors_card_le a b A
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  simp_rw [Finset.sum_comm (γ := MatrixSpace q r) (α := NonzeroVector p),
    Finset.sum_comm (γ := MatrixSpace q r) (α := NonzeroVector q),
    Finset.sum_comm (γ := MatrixSpace q r) (α := TensorSpace p q r)] at hdrop
  apply hdrop.trans
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro A _
  exact hcount a b A

/-- The total mean of all rank-five cofactor square functions is at most
96 times the original indicator density. -/
theorem tensorCofactorPacketSquareFunction_mean_sum_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) :
    (∑ B : MatrixSpace q r,
      if B.rank = 5 then Probability.avg (tensorCofactorPacketSquareFunction B (Probability.boolIndicator S)) else 0) ≤
      96 * Probability.avg (Probability.boolIndicator S) := by
  have h := tensorCofactorPacketSquareFunction_mean_le_coefficient_energy (Probability.boolIndicator S)
  have hframe := tensorSoftCentered_total_coefficient_energy_le S
  calc
    _ ≤ _ := h
    _ ≤ 32 * (3 * Probability.avg (Probability.boolIndicator S)) :=
      mul_le_mul_of_nonneg_left hframe (by norm_num)
    _ = _ := by ring

end Grassmann.BilinearForms
