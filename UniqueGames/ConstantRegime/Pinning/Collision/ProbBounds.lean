import UniqueGames.Walk.CollisionBias
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# ConstantRegime: bounds for `collisionProb`

This file records basic facts about `collisionProb (μ := μ) = ∑ x, (μ x : ℝ)^2` when `μ` is a
probability distribution in the lightweight sense `IsProbDist`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section

variable {G : Type*} [Fintype G]
variable (μ : G → NNReal)

lemma collisionProb_nonneg :
    0 ≤ collisionProb (μ := μ) := by
  classical
  unfold collisionProb
  refine Finset.sum_nonneg ?_
  intro x _hx
  exact sq_nonneg (μ x : ℝ)

lemma coe_le_one_of_isProbDist (hμ : IsProbDist (G := G) μ) (x : G) :
    (μ x : ℝ) ≤ 1 := by
  classical
  have hnonneg : ∀ y : G, 0 ≤ (μ y : ℝ) := fun y => NNReal.coe_nonneg (μ y)
  have hx :
      (μ x : ℝ) ≤ ∑ y : G, (μ y : ℝ) := by
    -- A single term is bounded by the total sum.
    simpa using
      (Finset.single_le_sum (f := fun y : G => (μ y : ℝ))
        (fun y _hy => hnonneg y) (Finset.mem_univ x))
  simpa [IsProbDist] using hx.trans_eq hμ

lemma sq_le_coe_of_isProbDist (hμ : IsProbDist (G := G) μ) (x : G) :
    ((μ x : ℝ) ^ 2) ≤ (μ x : ℝ) := by
  have hx0 : 0 ≤ (μ x : ℝ) := NNReal.coe_nonneg (μ x)
  have hx1 : (μ x : ℝ) ≤ 1 := coe_le_one_of_isProbDist (μ := μ) hμ x
  -- `a^2 = a*a ≤ a*1 = a` when `0 ≤ a` and `a ≤ 1`.
  simpa [pow_two, mul_one] using (mul_le_mul_of_nonneg_left hx1 hx0)

lemma collisionProb_le_one_of_isProbDist (hμ : IsProbDist (G := G) μ) :
    collisionProb (μ := μ) ≤ 1 := by
  classical
  unfold collisionProb
  have hterm : ∀ x : G, ((μ x : ℝ) ^ 2) ≤ (μ x : ℝ) := sq_le_coe_of_isProbDist (μ := μ) hμ
  have hsum : (∑ x : G, ((μ x : ℝ) ^ 2)) ≤ ∑ x : G, (μ x : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    exact hterm x
  simpa [IsProbDist] using hsum.trans_eq hμ

lemma one_sub_collisionProb_nonneg_of_isProbDist (hμ : IsProbDist (G := G) μ) :
    0 ≤ (1 : ℝ) - collisionProb (μ := μ) := by
  exact sub_nonneg.2 (collisionProb_le_one_of_isProbDist (μ := μ) hμ)

end

end

end UniqueGames.ConstantRegime
