import Boolean.FiniteGroup.Cayley
import ForMathlib.LinearAlgebra.Matrix.RankOnePairCount
import Probability.Average.Basic
import Probability.Average.Lemmas
import UniqueGames.Walk.DictatorSubspaces
import UniqueGames.Walk.DotPairingNondegenerate
import Grassmann.BilinearForms.RankOne.MatrixSpace
import Grassmann.BilinearForms.ConditionalRulingIdentification
import Grassmann.BilinearForms.Cross.TransposeInduction

/-!
# The rank-one convolution sector

The exact signed row/column partition in `next_proofs.md`, equation (3.5).
This is one step of Theorem 1.1, not the complete fourth-moment estimate.
-/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms
open Boolean
open scoped BigOperators

/-- The decompositions of a nonzero rank-one output have either its left
factor in common or its right factor in common. -/
theorem outerProduct_add_eq_nonzero_outerProduct_iff {p q : ℕ}
    (u x a : NonzeroVector p) (v y b : NonzeroVector q) :
    outerProduct u.1 v.1 + outerProduct x.1 y.1 = outerProduct a.1 b.1 ↔
      (u = a ∧ x = a ∧ v.1 + y.1 = b.1) ∨
      (v = b ∧ y = b ∧ u.1 + x.1 = a.1) := by
  constructor
  · intro h
    by_cases hux : u = x
    · subst x
      have heq : outerProduct u.1 (v.1 + y.1) = outerProduct a.1 b.1 := by
        rw [← h]
        ext i j
        simp [outerProduct, mul_add]
      have hsum : v.1 + y.1 ≠ 0 := by
        intro hzero
        have hz : outerProduct a.1 b.1 = 0 := by
          rw [← heq, hzero]
          ext i j
          simp [outerProduct]
        exact outerProduct_ne_zero a.2 b.2 hz
      obtain ⟨hua, hvy⟩ :=
        (outerProduct_eq_outerProduct_iff u.2 a.2 hsum b.2).mp heq
      exact Or.inl ⟨Subtype.ext hua, Subtype.ext hua, hvy⟩
    · have hvy : v = y := by
        by_contra hvy
        have hlo := rank_outerProduct_add_outerProduct_ge_two u x v y hux hvy
        rw [h] at hlo
        have hhi := rank_outerProduct_le_one a.1 b.1
        omega
      subst y
      have heq : outerProduct (u.1 + x.1) v.1 = outerProduct a.1 b.1 := by
        rw [← h]
        ext i j
        simp [outerProduct, add_mul]
      have hsum : u.1 + x.1 ≠ 0 := by
        intro hzero
        have hz : outerProduct a.1 b.1 = 0 := by
          rw [← heq, hzero]
          ext i j
          simp [outerProduct]
        exact outerProduct_ne_zero a.2 b.2 hz
      obtain ⟨huxa, hvb⟩ :=
        (outerProduct_eq_outerProduct_iff hsum a.2 v.2 b.2).mp heq
      exact Or.inr ⟨Subtype.ext hvb, Subtype.ext hvb, huxa⟩
  · rintro (⟨rfl, rfl, hsum⟩ | ⟨rfl, rfl, hsum⟩)
    · rw [← hsum]
      ext i j
      simp [outerProduct, mul_add]
    · rw [← hsum]
      ext i j
      simp [outerProduct, add_mul]

/-- Number of ordered vector-factor contributions to the convolution at
a rank-one output over the binary field. -/
theorem card_rankOne_pair_sum_rank_one {p q : ℕ} (A : MatrixSpace p q) (hA : A.rank = 1) :
    Fintype.card {z : (NonzeroVector p × NonzeroVector q) ×
        (NonzeroVector p × NonzeroVector q) //
      outerProduct z.1.1.1 z.1.2.1 + outerProduct z.2.1.1 z.2.2.1 = A} =
      2 ^ p + 2 ^ q - 4 := by
  classical
  let e : NonzeroVector p × NonzeroVector q ≃ {M : MatrixSpace p q // M.rank = 1} :=
    (nonzeroOuterEquivRankOne p q).trans (Equiv.subtypeEquivRight (fun B => by
      rw [ne_eq, ← Matrix.rank_eq_zero_iff_eq_zero]
      omega))
  let e₂ := (finTwoArrowEquiv (NonzeroVector p × NonzeroVector q)).symm.trans
    (Equiv.piCongrRight fun _ => e)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (e₂.subtypeEquiv
    (q := fun B => ∑ i, (B i).val = A) (fun z => by
      rw [Fin.sum_univ_two]
      rfl)),
    Matrix.natCard_rankOneTwoSums_of_rank_one A hA]
  simp only [F2, Boolean.F2, ZMod.card, Fintype.card_fin]
  omega

/-- At a nonzero rank-one output, convolution splits exactly into the squared
row packet and squared column packet coefficients. -/
theorem rankOneConvolution_eq_row_add_column {p q : ℕ}
    (c : NonzeroVector p → NonzeroVector q → ℝ)
    (a : NonzeroVector p) (b : NonzeroVector q) :
    (∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
      ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
        if outerProduct u.1 v.1 + outerProduct x.1 y.1 = outerProduct a.1 b.1
        then c u v * c x y else 0) =
      (∑ v : NonzeroVector q, ∑ y : NonzeroVector q,
        if v.1 + y.1 = b.1 then c a v * c a y else 0) +
      (∑ u : NonzeroVector p, ∑ x : NonzeroVector p,
        if u.1 + x.1 = a.1 then c u b * c x b else 0) := by
  classical
  have hterm (u x : NonzeroVector p) (v y : NonzeroVector q) :
      (if outerProduct u.1 v.1 + outerProduct x.1 y.1 = outerProduct a.1 b.1
        then c u v * c x y else 0) =
      (if u = a ∧ x = a ∧ v.1 + y.1 = b.1 then c u v * c x y else 0) +
      (if v = b ∧ y = b ∧ u.1 + x.1 = a.1 then c u v * c x y else 0) := by
    simp only [outerProduct_add_eq_nonzero_outerProduct_iff]
    by_cases hr : u = a ∧ x = a ∧ v.1 + y.1 = b.1
    · have hc : ¬(v = b ∧ y = b ∧ u.1 + x.1 = a.1) := by
        rintro ⟨hvb, hyb, _⟩
        apply b.2
        funext j
        have hj := congrFun hr.2.2 j
        rw [hvb, hyb] at hj
        simp only [Pi.add_apply, f2_add_self] at hj
        exact hj.symm
      rw [ite_eq_left (Or.inl hr), ite_eq_left hr, ite_eq_right hc, add_zero]
    · simp only [hr, false_or, ite_false, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · simp_rw [ite_and]
    simp [Finset.sum_ite_irrel]
  · simp_rw [ite_and]
    simp [Finset.sum_ite_irrel]

/-- Parseval within one row packet, without any coefficient sign assumption. -/
theorem avg_rowRulingMarginal_sq {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (a : NonzeroVector p) :
    Probability.avg (fun z => rowRulingMarginal f a z ^ 2) =
      ∑ b : NonzeroVector q, matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2 := by
  classical
  rw [← avg_comp_nonzeroRowReadout (q := q) a]
  have hexp (T : MatrixSpace p q) :
      rowRulingMarginal f a (rowReadout a.1 T) =
      ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) *
          matrixCharacter (outerProduct a.1 b.1) T := by
    simp [rowRulingMarginal, matrixCharacter_outerProduct]
  simp_rw [hexp, pow_two, Finset.sum_mul, Finset.mul_sum]
  have hmul (b d : NonzeroVector q) (T : MatrixSpace p q) :
      matrixFourierCoeff f (outerProduct a.1 b.1) *
          matrixCharacter (outerProduct a.1 b.1) T *
        (matrixFourierCoeff f (outerProduct a.1 d.1) *
          matrixCharacter (outerProduct a.1 d.1) T) =
      (matrixFourierCoeff f (outerProduct a.1 b.1) *
        matrixFourierCoeff f (outerProduct a.1 d.1)) *
        (matrixCharacter (outerProduct a.1 b.1) T *
          matrixCharacter (outerProduct a.1 d.1) T) := by ring
  simp_rw [hmul, Probability.avg_sum_comm, Probability.avg_mul_left,
    avg_matrixCharacter_mul_matrixCharacter]
  have hinj (b d : NonzeroVector q) :
      outerProduct a.1 b.1 = outerProduct a.1 d.1 ↔ b = d := by
    rw [outerProduct_eq_outerProduct_iff a.2 a.2 b.2 d.2]
    simp [Subtype.ext_iff]
  simp_rw [hinj]
  simp

/-- The row-packet bound in equation (3.2), with `Delta` bounding the actual
conditional densities and global mean. -/
theorem sum_rowRulingMarginal_fourth_le {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hf : ∀ T, 0 ≤ f T) (Delta : ℝ)
    (hmean : Probability.avg f ≤ Delta)
    (hconditional : ∀ (a : NonzeroVector p) z,
      conditionalRowAverage a.1 f z ≤ Delta) :
    (∑ a : NonzeroVector p, Probability.avg (fun z => rowRulingMarginal f a z ^ 4)) ≤
      Delta ^ 2 * ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2 := by
  classical
  have hmu : 0 ≤ Probability.avg f := Probability.avg_nonneg hf
  have hDelta : 0 ≤ Delta := hmu.trans hmean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc
    Probability.avg (fun z => rowRulingMarginal f a z ^ 4) ≤
        Probability.avg (fun z => Delta ^ 2 * rowRulingMarginal f a z ^ 2) := by
      apply Probability.avg_le_avg
      intro z
      have hc0 : 0 ≤ conditionalRowAverage a.1 f z := by
        unfold conditionalRowAverage Probability.avg
        apply div_nonneg
        · exact Finset.sum_nonneg (fun T _ => hf T.1)
        · positivity
      have hcle := hconditional a z
      have habs : |rowRulingMarginal f a z| ≤ Delta := by
        rw [rowRulingMarginal_eq_conditionalRowAverage_sub_avg]
        apply abs_le.mpr
        constructor <;> linarith
      have hsq : rowRulingMarginal f a z ^ 2 ≤ Delta ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_of_nonneg hDelta]
        exact habs
      calc
        rowRulingMarginal f a z ^ 4 =
            rowRulingMarginal f a z ^ 2 * rowRulingMarginal f a z ^ 2 := by ring
        _ ≤ Delta ^ 2 * rowRulingMarginal f a z ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = Delta ^ 2 * ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2 := by
      rw [Probability.avg_mul_left, avg_rowRulingMarginal_sq]

/-- The nonzero convolution coefficients of a vector packet are bounded
by its fourth moment; the omitted zero coefficient has a nonnegative square. -/
theorem nonzero_vectorConvolution_sq_sum_le_fourth {q : ℕ}
    (d : NonzeroVector q → ℝ) :
    (∑ b : NonzeroVector q, (∑ v : NonzeroVector q, ∑ y : NonzeroVector q,
      if v.1 + y.1 = b.1 then d v * d y else 0) ^ 2) ≤
      Probability.avg (fun z : Fin q → F2 =>
        (∑ v : NonzeroVector q, d v * f2Sign (dotProduct v.1 z)) ^ 4) := by
  classical
  let g (z : Fin q → F2) :=
    ∑ v : NonzeroVector q, d v * f2Sign (dotProduct v.1 z)
  have horth (v w : Fin q → F2) :
      Probability.avg (fun z => f2Sign (dotProduct v z) * f2Sign (dotProduct w z)) =
        if v = w then 1 else 0 := by
    have h := Boolean.sum_chi_mul_chi
      (B := UniqueGames.dotPairing (ι := Fin q))
      UniqueGames.dotPairing_flip_nondegenerate v w
    change (∑ z, f2Sign (dotProduct z v) * f2Sign (dotProduct z w)) = _ at h
    simp_rw [dotProduct_comm] at h
    unfold Probability.avg
    rw [h]
    split <;> simp
  have hcoeff (b : Fin q → F2) :
      vectorFourierCoeff (fun z => g z ^ 2) b =
      ∑ v : NonzeroVector q, ∑ y : NonzeroVector q,
        if v.1 + y.1 = b then d v * d y else 0 := by
    unfold vectorFourierCoeff Boolean.fourierCoeff
    change Probability.avg (fun z => g z ^ 2 * f2Sign (dotProduct b z)) = _
    dsimp [g]
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    have hprod (v y : NonzeroVector q) (z : Fin q → F2) :
        d v * f2Sign (dotProduct v.1 z) * (d y * f2Sign (dotProduct y.1 z)) *
          f2Sign (dotProduct b z) =
        (d v * d y) * (f2Sign (dotProduct (v.1 + y.1) z) *
          f2Sign (dotProduct b z)) := by
      rw [add_dotProduct, f2Sign_add]
      ring
    simp_rw [Finset.sum_mul, hprod, Probability.avg_sum_comm, Probability.avg_mul_left, horth]
    simp [mul_ite]
  have hparseval : Probability.avg (fun z => g z ^ 4) =
      ∑ b : Fin q → F2, (vectorFourierCoeff (fun z => g z ^ 2) b) ^ 2 := by
    have h := Boolean.parseval
      (B := UniqueGames.dotPairing (ι := Fin q))
      UniqueGames.dotPairing_flip_nondegenerate (fun z => g z ^ 2)
    change Probability.avg (fun z => g z ^ 2 * g z ^ 2) =
      ∑ b : Fin q → F2, (vectorFourierCoeff (fun z => g z ^ 2) b) ^ 2 at h
    rw [← h]
    apply Probability.avg_eq_of_const
    intro z
    ring
  change _ ≤ Probability.avg (fun z => g z ^ 4)
  rw [hparseval]
  simp_rw [hcoeff]
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun b : Fin q → F2 => (∑ v : NonzeroVector q, ∑ y : NonzeroVector q,
      if v.1 + y.1 = b then d v * d y else 0) ^ 2) 0]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The rank-one sector of the fourth moment is bounded by the actual row
and column packet fourth moments, as in equation (3.5). -/
theorem rankOneConvolution_sq_sum_le_packets {p q : ℕ}
    (c : NonzeroVector p → NonzeroVector q → ℝ) :
    (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
        ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
          if outerProduct u.1 v.1 + outerProduct x.1 y.1 = outerProduct a.1 b.1
          then c u v * c x y else 0) ^ 2) ≤
      2 * (∑ a : NonzeroVector p, Probability.avg (fun z : Fin q → F2 =>
        (∑ v : NonzeroVector q, c a v * f2Sign (dotProduct v.1 z)) ^ 4)) +
      2 * (∑ b : NonzeroVector q, Probability.avg (fun z : Fin p → F2 =>
        (∑ u : NonzeroVector p, c u b * f2Sign (dotProduct u.1 z)) ^ 4)) := by
  classical
  let R (a : NonzeroVector p) (b : NonzeroVector q) :=
    ∑ v : NonzeroVector q, ∑ y : NonzeroVector q,
      if v.1 + y.1 = b.1 then c a v * c a y else 0
  let C (a : NonzeroVector p) (b : NonzeroVector q) :=
    ∑ u : NonzeroVector p, ∑ x : NonzeroVector p,
      if u.1 + x.1 = a.1 then c u b * c x b else 0
  have hcomm : (∑ a, ∑ b, C a b ^ 2) = ∑ b, ∑ a, C a b ^ 2 :=
    Finset.sum_comm
  simp_rw [rankOneConvolution_eq_row_add_column]
  calc
    _ ≤ ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        (2 * R a b ^ 2 + 2 * C a b ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      change (R a b + C a b) ^ 2 ≤ 2 * R a b ^ 2 + 2 * C a b ^ 2
      nlinarith only [sq_nonneg (R a b - C a b)]
    _ = 2 * (∑ a, ∑ b, R a b ^ 2) + 2 * (∑ b, ∑ a, C a b ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]
    _ ≤ _ := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro a _
        exact nonzero_vectorConvolution_sq_sum_le_fourth (c a)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro b _
        exact nonzero_vectorConvolution_sq_sum_le_fourth (fun u => c u b)

/-- The rank-one contribution to Theorem 1.1 is at most `4 Delta^2 E`,
under bounds on the two genuine families of conditional densities. -/
theorem sum_rankOne_convolution_sq_le_four_delta_sq_energy {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hf : ∀ T, 0 ≤ f T) (Delta : ℝ)
    (hmean : Probability.avg f ≤ Delta)
    (hrow : ∀ (a : NonzeroVector p) z, conditionalRowAverage a.1 f z ≤ Delta)
    (hcol : ∀ (b : NonzeroVector q) z,
      conditionalRowAverage b.1 (fun T : MatrixSpace q p => f T.transpose) z ≤ Delta) :
    (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
        ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
          if outerProduct u.1 v.1 + outerProduct x.1 y.1 = outerProduct a.1 b.1
          then matrixFourierCoeff f (outerProduct u.1 v.1) *
            matrixFourierCoeff f (outerProduct x.1 y.1) else 0) ^ 2) ≤
      4 * Delta ^ 2 * (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2) := by
  classical
  let c (a : NonzeroVector p) (b : NonzeroVector q) :=
    matrixFourierCoeff f (outerProduct a.1 b.1)
  have htrans (a : NonzeroVector p) (b : NonzeroVector q) :
      matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose)
        (outerProduct b.1 a.1) = c a b := by
    rw [← outerProduct_transpose, matrixFourierCoeff_transpose]
  have hrows : (∑ a : NonzeroVector p, Probability.avg (fun z : Fin q → F2 =>
      (∑ v : NonzeroVector q, c a v * f2Sign (dotProduct v.1 z)) ^ 4)) ≤
      Delta ^ 2 * ∑ a, ∑ b, c a b ^ 2 :=
    sum_rowRulingMarginal_fourth_le f hf Delta hmean hrow
  have hcols : (∑ b : NonzeroVector q, Probability.avg (fun z : Fin p → F2 =>
      (∑ u : NonzeroVector p, c u b * f2Sign (dotProduct u.1 z)) ^ 4)) ≤
      Delta ^ 2 * ∑ a, ∑ b, c a b ^ 2 := by
    have hmeanT : Probability.avg (fun T : MatrixSpace q p => f T.transpose) ≤ Delta := by
      rw [avg_comp_matrixTranspose]
      exact hmean
    have h := sum_rowRulingMarginal_fourth_le
      (fun T : MatrixSpace q p => f T.transpose) (fun T => hf T.transpose)
      Delta hmeanT hcol
    simp_rw [rowRulingMarginal, htrans] at h
    rw [Finset.sum_comm (f := fun b a => c a b ^ 2)] at h
    exact h
  have hsector := rankOneConvolution_sq_sum_le_packets c
  change _ ≤ 4 * Delta ^ 2 * (∑ a, ∑ b, c a b ^ 2)
  nlinarith only [hsector, hrows, hcols]

end Grassmann.BilinearForms
