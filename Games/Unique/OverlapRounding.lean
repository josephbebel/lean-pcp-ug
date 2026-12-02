import ForMathlib.Analysis.SqrtSumBound
import Games.Projection.Edge.IndependentRounding
import Games.Unique.Basic
import Probability.FDist.Completion

/-!
# Rounding square-root label overlap in weighted unique games

The edge average of square-root overlaps of left and right label subprobabilities
is at most the square root of the alphabet size times the game value.
-/

namespace Games.EdgeUniqueGame

open Probability

noncomputable section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

theorem sqrt_overlap_le_sqrt_card_mul_value [Nonempty S]
    (G : EdgeUniqueGame X Y S E)
    (u : X → S → NNReal) (v : Y → S → NNReal)
    (hu : ∀ x, ∑ a, u x a ≤ 1)
    (hv : ∀ y, ∑ b, v y b ≤ 1) :
    (∑ e, (G.q.p e : ℝ) *
      ∑ a, Real.sqrt ((u (G.left e) a : ℝ) * (v (G.right e) ((G.perm e).symm a) : ℝ))) ≤
      Real.sqrt (Fintype.card S * G.value) := by
  classical
  let s₀ : S := Classical.choice inferInstance
  let μ (x : X) := FDist.completeAt (u x) (hu x) s₀
  let ν (y : Y) := FDist.completeAt (v y) (hv y) s₀
  let w (e : E) : ℝ := G.q.p e
  let f (e : E) (a : S) : ℝ := (u (G.left e) a : ℝ) * (v (G.right e) ((G.perm e).symm a) : ℝ)
  have hw (e : E) : 0 ≤ w e := NNReal.coe_nonneg _
  have hf (e : E) (a : S) : 0 ≤ f e a := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hsum : ∑ e, w e = 1 := by
    change (∑ e, (G.q.p e : ℝ)) = 1
    exact_mod_cast G.q.mass_one
  have hprod : (∑ e, w e * ∑ a, f e a) ≤ G.value := by
    refine le_trans ?_ (G.toEdgeProjectionGame.independent_rounding_le_value μ ν)
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
    have hperm :
        (∑ a, f e a) = ∑ b, (u (G.left e) (G.perm e b) : ℝ) * (v (G.right e) b : ℝ) := by
      apply Fintype.sum_equiv (G.perm e).symm
      intro a
      simp [f]
    rw [hperm]
    refine Finset.sum_le_sum fun b _ => ?_
    have ha : (u (G.left e) (G.perm e b) : ℝ) ≤ (μ (G.left e)).p (G.perm e b) := by
      exact_mod_cast FDist.le_completeAt (u (G.left e)) (hu (G.left e)) s₀ (G.perm e b)
    have hb : (v (G.right e) b : ℝ) ≤ (ν (G.right e)).p b := by
      exact_mod_cast FDist.le_completeAt (v (G.right e)) (hv (G.right e)) s₀ b
    exact mul_le_mul ha hb (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hcs := ForMathlib.sum_sum_sqrt_product_le
    (Finset.univ : Finset E) (fun _ => Finset.univ)
    (fun e (_ : S) => w e) (fun e a => w e * f e a)
    (fun e _ => hw e) (fun e a => mul_nonneg (hw e) (hf e a))
  have hl : (∑ e, ∑ a : S, Real.sqrt (w e * (w e * f e a))) =
      ∑ e, w e * ∑ a, Real.sqrt (f e a) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (hw e) (hw e)), Real.sqrt_mul_self (hw e)]
  have hc : (∑ e, ∑ _a : S, w e) = Fintype.card S := by
    rw [Finset.sum_comm]
    simp [hsum]
  have hd : (∑ e, ∑ a : S, w e * f e a) = ∑ e, w e * ∑ a, f e a := by
    simp only [Finset.mul_sum]
  rw [hl, hc, hd] at hcs
  exact hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))

end

end Games.EdgeUniqueGame
