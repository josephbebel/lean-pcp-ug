import ForMathlib.LinearAlgebra.AffineFiberSums
import Grassmann.BilinearForms.Fiber.Gauge.TwoCellMaskCases
import Mathlib.Algebra.Order.Chebyshev

/-! The actual affine two-cell rank mask is controlled by five coset energies. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The five complete coordinate, diagonal, and point coset energies. -/
def twoCellCosetEnergy {r : ℕ}
    (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) : ℝ :=
  (∑ z : Fin r → F2, ∑ w : Fin r → F2, v (z, w)) ^ 2 +
    (∑ z : Fin r → F2, (∑ w : Fin r → F2, v (z, w)) ^ 2) +
    (∑ w : Fin r → F2, (∑ z : Fin r → F2, v (z, w)) ^ 2) +
    (∑ t : Fin r → F2, (∑ z : Fin r → F2, v (z, t + z)) ^ 2) +
    ∑ z : Fin r → F2, ∑ w : Fin r → F2, v (z, w) ^ 2

/-- Cauchy--Schwarz on an actual affine subspace selects at most its cardinality
many complete fiber sums. The ambient number of fibers does not enter. -/
theorem sum_affineSubspace_sq_le {r d : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W ≤ d)
    (a : Fin r → F2) (g : (Fin r → F2) → ℝ) :
    (∑ z : Fin r → F2, if a + z ∈ W then g z else 0) ^ 2 ≤
      (2 : ℝ) ^ d * ∑ z : Fin r → F2, g z ^ 2 := by
  have h := ForMathlib.sum_affinePreimage_sq_le W (LinearMap.id (R := F2)) a g
  have hrank : Module.finrank F2 (W.comap (LinearMap.id (R := F2))) =
      Module.finrank F2 W :=
    congrArg (fun S : Submodule F2 (Fin r → F2) => Module.finrank F2 S) (Submodule.comap_id W)
  rw [hrank] at h
  have h₂ :
      (∑ z : Fin r → F2, if a + z ∈ W then g z else 0) ^ 2 ≤
        (2 : ℝ) ^ Module.finrank F2 W * ∑ z : Fin r → F2, g z ^ 2 := by
    simpa [F2, Nat.card_eq_fintype_card] using h
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hW) (by positivity))

/-- Two successive selected-fiber inequalities control an affine point block. -/
theorem sum_affineBlock_sq_le {r d : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W ≤ d)
    (a b : Fin r → F2) (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then v (z, w) else 0) ^ 2 ≤
      (2 : ℝ) ^ d * (2 : ℝ) ^ d * ∑ z, ∑ w, v (z, w) ^ 2 := by
  have hout := sum_affineSubspace_sq_le W hW a
    (fun z => ∑ w, if b + w ∈ W then v (z, w) else 0)
  have hin := Finset.sum_le_sum (s := Finset.univ) (fun z _ =>
    sum_affineSubspace_sq_le W hW b (fun w => v (z, w)))
  have heq : (∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then v (z, w) else 0) =
      ∑ z, if a + z ∈ W then (∑ w, if b + w ∈ W then v (z, w) else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : a + z ∈ W <;> simp [h]
  rw [heq]
  calc
    _ ≤ (2 : ℝ) ^ d * ∑ z, (∑ w, if b + w ∈ W then v (z, w) else 0) ^ 2 := hout
    _ ≤ (2 : ℝ) ^ d * ∑ z, (2 : ℝ) ^ d * ∑ w, v (z, w) ^ 2 :=
      mul_le_mul_of_nonneg_left hin (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The binary diagonal shear retains every complete diagonal fiber once. -/
theorem sum_affineDiagonal_sq_le {r d : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W ≤ d)
    (a b : Fin r → F2) (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, if (a + z) + (b + w) ∈ W then v (z, w) else 0) ^ 2 ≤
      (2 : ℝ) ^ d * ∑ t, (∑ z, v (z, t + z)) ^ 2 := by
  have heq : (∑ z, ∑ w, if (a + z) + (b + w) ∈ W then v (z, w) else 0) =
      ∑ t, if (a + b) + t ∈ W then (∑ z, v (z, t + z)) else 0 := by
    calc
      _ = ∑ z, ∑ t, if (a + b) + t ∈ W then v (z, t + z) else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        have hh := Equiv.sum_comp (Equiv.addRight z)
          (fun w => if (a + z) + (b + w) ∈ W then v (z, w) else 0)
        simp only [Equiv.coe_addRight] at hh
        rw [← hh]
        have hz2 : z + z = 0 := by ext k; exact f2_add_self _
        have hsum : ∀ t, (a + z) + (b + (t + z)) = (a + b) + t := by
          intro t
          calc
            _ = ((a + b) + t) + (z + z) := by abel
            _ = _ := by rw [hz2, add_zero]
        simp only [hsum]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t ht
        by_cases h : (a + b) + t ∈ W <;> simp [h]
  rw [heq]
  exact sum_affineSubspace_sq_le W hW (a + b) _

/-- The dimension-three case retains the signed diagonal exclusion before
applying Cauchy--Schwarz to its complete diagonal fibers. -/
theorem twoCellHigh_affine_mask_sq_le_dim_three {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (hBW : B ≤ W) (hGW : G ≤ W)
    (hB : Module.finrank F2 B = 3) (hG : Module.finrank F2 G = 3)
    (hW : Module.finrank F2 W = 3) (a b : Fin r → F2)
    (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) *
      v (z, w)) ^ 2 ≤ (529 : ℝ) ^ 2 * twoCellCosetEnergy v := by
  let F := ∑ z, ∑ w, v (z, w)
  let R := ∑ z, ∑ w, if a + z ∈ W then v (z, w) else 0
  let C := ∑ z, ∑ w, if b + w ∈ W then v (z, w) else 0
  let D := ∑ z, ∑ w, if (a + z) + (b + w) ∈ W then v (z, w) else 0
  let P := ∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then v (z, w) else 0
  have hr : R ^ 2 ≤ 8 * ∑ z, (∑ w, v (z, w)) ^ 2 := by
    have h := sum_affineSubspace_sq_le W hW.le a (fun z => ∑ w, v (z, w))
    norm_num at h
    dsimp only [R]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact h
  have hc : C ^ 2 ≤ 8 * ∑ w, (∑ z, v (z, w)) ^ 2 := by
    have h := sum_affineSubspace_sq_le W hW.le b (fun w => ∑ z, v (z, w))
    norm_num at h
    dsimp only [C]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact h
  have hd := sum_affineDiagonal_sq_le W hW.le a b v
  have hp := sum_affineBlock_sq_le W hW.le a b v
  norm_num at hd hp
  change D ^ 2 ≤ _ at hd
  change P ^ 2 ≤ _ at hp
  have heq : (∑ z, ∑ w,
      (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) * v (z, w)) =
      F - R - C - D + 2 * P := by
    have point (z w : Fin r → F2) :
        (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) * v (z, w) =
        v (z, w) - (if a + z ∈ W then v (z, w) else 0) -
          (if b + w ∈ W then v (z, w) else 0) -
          (if (a + z) + (b + w) ∈ W then v (z, w) else 0) +
          2 * (if a + z ∈ W ∧ b + w ∈ W then v (z, w) else 0) := by
      rw [twoCellHighIndicator_dim_three B G W hBW hGW hB hG hW]
      by_cases hz : a + z ∈ W <;> by_cases hw : b + w ∈ W <;>
        by_cases hd : (a + z) + (b + w) ∈ W <;> simp [hz, hw, hd] <;> ring
    simp_rw [point]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [heq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := ![F, -R, -C, -D, 2 * P])
  norm_num [Fin.sum_univ_succ] at hcs
  have er : 0 ≤ ∑ z, (∑ w, v (z, w)) ^ 2 := by positivity
  have ec : 0 ≤ ∑ w, (∑ z, v (z, w)) ^ 2 := by positivity
  have ed : 0 ≤ ∑ t, (∑ z, v (z, t + z)) ^ 2 := by positivity
  have ep : 0 ≤ ∑ z, ∑ w, v (z, w) ^ 2 := by positivity
  dsimp only [twoCellCosetEnergy]
  change (F - R - C - D + 2 * P) ^ 2 ≤ (529 : ℝ) ^ 2 * (F ^ 2 + _ + _ + _ + _)
  nlinarith [sq_nonneg F]

/-- A bounded multiplier on an affine point block preserves its cardinality
bound; this controls the actual signed inclusion-exclusion intersections. -/
theorem sum_affineBlock_mul_sq_le {r d : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W ≤ d)
    (a b : Fin r → F2) (m v : ((Fin r → F2) × (Fin r → F2)) → ℝ)
    (hm : ∀ x, m x ^ 2 ≤ 1) :
    (∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then m (z, w) * v (z, w) else 0) ^ 2 ≤
      (2 : ℝ) ^ d * (2 : ℝ) ^ d * ∑ z, ∑ w, v (z, w) ^ 2 := by
  have h := sum_affineBlock_sq_le W hW a b (fun x => m x * v x)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro z hz
  apply Finset.sum_le_sum
  intro w hw
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (hm (z, w)) (sq_nonneg _)).trans_eq (one_mul _)

/-- Only dimension-three arms contribute a coordinate exclusion tube. -/
theorem sum_affineArm_sq_le {r : ℕ}
    (B : Submodule F2 (Fin r → F2)) (a : Fin r → F2)
    (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, if Module.finrank F2 B = 3 ∧ a + z ∈ B then v (z, w) else 0) ^ 2 ≤
      8 * ∑ z, (∑ w, v (z, w)) ^ 2 := by
  by_cases hB : Module.finrank F2 B = 3
  · simp only [hB, true_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
    have h := sum_affineSubspace_sq_le B hB.le a (fun z => ∑ w, v (z, w))
    norm_num at h
    exact h
  · simp only [hB, false_and, ite_false, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity

/-- The dimension-four case has two affine tubes and three signed block
terms. All six signed sums remain intact until finite Cauchy--Schwarz. -/
theorem twoCellHigh_affine_mask_sq_le_dim_four {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (hBW : B ≤ W) (hGW : G ≤ W)
    (hB : 3 ≤ Module.finrank F2 B) (hG : 3 ≤ Module.finrank F2 G)
    (hW : Module.finrank F2 W = 4) (a b : Fin r → F2)
    (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) *
      v (z, w)) ^ 2 ≤ (529 : ℝ) ^ 2 * twoCellCosetEnergy v := by
  let F := ∑ z, ∑ w, v (z, w)
  let R := ∑ z, ∑ w, if Module.finrank F2 B = 3 ∧ a + z ∈ B then v (z, w) else 0
  let C := ∑ z, ∑ w, if Module.finrank F2 G = 3 ∧ b + w ∈ G then v (z, w) else 0
  let P := ∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then v (z, w) else 0
  let mR : ((Fin r → F2) × (Fin r → F2)) → ℝ :=
    fun x => if Module.finrank F2 B = 3 ∧ a + x.1 ∈ B then 1 else 0
  let mC : ((Fin r → F2) × (Fin r → F2)) → ℝ :=
    fun x => if Module.finrank F2 G = 3 ∧ b + x.2 ∈ G then 1 else 0
  let PR := ∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then mR (z, w) * v (z, w) else 0
  let PC := ∑ z, ∑ w, if a + z ∈ W ∧ b + w ∈ W then mC (z, w) * v (z, w) else 0
  have hr := sum_affineArm_sq_le B a v
  change R ^ 2 ≤ _ at hr
  have hc : C ^ 2 ≤ 8 * ∑ w, (∑ z, v (z, w)) ^ 2 := by
    dsimp only [C]
    rw [Finset.sum_comm]
    exact sum_affineArm_sq_le G b (fun x => v (x.2, x.1))
  have hp := sum_affineBlock_sq_le W hW.le a b v
  have hpr := sum_affineBlock_mul_sq_le W hW.le a b mR v
    (by intro x; dsimp only [mR]; split_ifs <;> norm_num)
  have hpc := sum_affineBlock_mul_sq_le W hW.le a b mC v
    (by intro x; dsimp only [mC]; split_ifs <;> norm_num)
  norm_num at hp hpr hpc
  change P ^ 2 ≤ _ at hp
  change PR ^ 2 ≤ _ at hpr
  change PC ^ 2 ≤ _ at hpc
  have heq : (∑ z, ∑ w,
      (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) * v (z, w)) =
      F - R - C - P + PR + PC := by
    have point (z w : Fin r → F2) :
        (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) * v (z, w) =
        v (z, w) - (if Module.finrank F2 B = 3 ∧ a + z ∈ B then v (z, w) else 0) -
          (if Module.finrank F2 G = 3 ∧ b + w ∈ G then v (z, w) else 0) -
          (if a + z ∈ W ∧ b + w ∈ W then v (z, w) else 0) +
          (if a + z ∈ W ∧ b + w ∈ W then mR (z, w) * v (z, w) else 0) +
          (if a + z ∈ W ∧ b + w ∈ W then mC (z, w) * v (z, w) else 0) := by
      rw [twoCellHighIndicator_dim_four B G W hBW hGW hB hG hW]
      dsimp only [mR, mC]
      split_ifs <;> ring
    simp_rw [point]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl
  rw [heq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := ![F, -R, -C, -P, PR, PC])
  norm_num [Fin.sum_univ_succ] at hcs
  have er : 0 ≤ ∑ z, (∑ w, v (z, w)) ^ 2 := by positivity
  have ec : 0 ≤ ∑ w, (∑ z, v (z, w)) ^ 2 := by positivity
  have ed : 0 ≤ ∑ t, (∑ z, v (z, t + z)) ^ 2 := by positivity
  have ep : 0 ≤ ∑ z, ∑ w, v (z, w) ^ 2 := by positivity
  dsimp only [twoCellCosetEnergy]
  change (F - R - C - P + PR + PC) ^ 2 ≤ (529 : ℝ) ^ 2 * (F ^ 2 + _ + _ + _ + _)
  nlinarith [sq_nonneg F]

/-- Above core dimension four, the mask is the product of the two coordinate
tube complements. Its rectangular intersection has at most 64 points. -/
theorem twoCellHigh_affine_mask_sq_le_dim_at_least_five {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2))
    (hB : 3 ≤ Module.finrank F2 B) (hG : 3 ≤ Module.finrank F2 G)
    (hW : 5 ≤ Module.finrank F2 W) (a b : Fin r → F2)
    (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) *
      v (z, w)) ^ 2 ≤ (529 : ℝ) ^ 2 * twoCellCosetEnergy v := by
  let F := ∑ z, ∑ w, v (z, w)
  let R := ∑ z, ∑ w, if Module.finrank F2 B = 3 ∧ a + z ∈ B then v (z, w) else 0
  let C := ∑ z, ∑ w, if Module.finrank F2 G = 3 ∧ b + w ∈ G then v (z, w) else 0
  let P := ∑ z, ∑ w,
    if (Module.finrank F2 B = 3 ∧ a + z ∈ B) ∧
      (Module.finrank F2 G = 3 ∧ b + w ∈ G) then v (z, w) else 0
  have hr := sum_affineArm_sq_le B a v
  change R ^ 2 ≤ _ at hr
  have hc : C ^ 2 ≤ 8 * ∑ w, (∑ z, v (z, w)) ^ 2 := by
    dsimp only [C]
    rw [Finset.sum_comm]
    exact sum_affineArm_sq_le G b (fun x => v (x.2, x.1))
  have hp : P ^ 2 ≤ 64 * ∑ z, ∑ w, v (z, w) ^ 2 := by
    by_cases hG3 : Module.finrank F2 G = 3
    · let vg : ((Fin r → F2) × (Fin r → F2)) → ℝ :=
        fun x => if b + x.2 ∈ G then v x else 0
      have hout := sum_affineArm_sq_le B a vg
      have heq : P = ∑ z, ∑ w,
          if Module.finrank F2 B = 3 ∧ a + z ∈ B then vg (z, w) else 0 := by
        dsimp only [P, vg]
        apply Finset.sum_congr rfl
        intro z hz
        apply Finset.sum_congr rfl
        intro w hw
        by_cases hbz : Module.finrank F2 B = 3 ∧ a + z ∈ B <;>
          by_cases hgw : b + w ∈ G <;> simp [hG3, hbz, hgw]
      rw [heq]
      have hin : (∑ z, (∑ w, vg (z, w)) ^ 2) ≤ 8 * ∑ z, ∑ w, v (z, w) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro z hz
        have h := sum_affineSubspace_sq_le G hG3.le b (fun w => v (z, w))
        norm_num at h
        exact h
      exact hout.trans (by nlinarith)
    · simp only [P, hG3, false_and, and_false, ite_false, Finset.sum_const_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have heq : (∑ z, ∑ w,
      (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) * v (z, w)) =
      F - R - C + P := by
    have point (z w : Fin r → F2) :
        (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) * v (z, w) =
        v (z, w) - (if Module.finrank F2 B = 3 ∧ a + z ∈ B then v (z, w) else 0) -
          (if Module.finrank F2 G = 3 ∧ b + w ∈ G then v (z, w) else 0) +
          (if (Module.finrank F2 B = 3 ∧ a + z ∈ B) ∧
            (Module.finrank F2 G = 3 ∧ b + w ∈ G) then v (z, w) else 0) := by
      rw [twoCellHighIndicator_dim_at_least_five B G W hB hG hW]
      by_cases hbz : Module.finrank F2 B = 3 ∧ a + z ∈ B <;>
        by_cases hgw : Module.finrank F2 G = 3 ∧ b + w ∈ G <;> simp [hbz, hgw]
    simp_rw [point]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl
  rw [heq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![F, -R, -C, P])
  norm_num [Fin.sum_univ_succ] at hcs
  have er : 0 ≤ ∑ z, (∑ w, v (z, w)) ^ 2 := by positivity
  have ec : 0 ≤ ∑ w, (∑ z, v (z, w)) ^ 2 := by positivity
  have ed : 0 ≤ ∑ t, (∑ z, v (z, t + z)) ^ 2 := by positivity
  have ep : 0 ≤ ∑ z, ∑ w, v (z, w) ^ 2 := by positivity
  dsimp only [twoCellCosetEnergy]
  change (F - R - C + P) ^ 2 ≤ (529 : ℝ) ^ 2 * (F ^ 2 + _ + _ + _ + _)
  nlinarith [sq_nonneg F]

/-- The actual affine two-cell high-rank mask is controlled by five complete
coset energies, with no ambient-dimension factor and no mask hypothesis. -/
theorem twoCellHigh_affine_mask_sq_le {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (hBW : B ≤ W) (hGW : G ≤ W)
    (a b : Fin r → F2) (v : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
    (∑ z, ∑ w, (if twoCellHigh B G W (a + z) (b + w) then (1 : ℝ) else 0) *
      v (z, w)) ^ 2 ≤ (529 : ℝ) ^ 2 * twoCellCosetEnergy v := by
  by_cases hsmall : Module.finrank F2 B ≤ 2 ∨ Module.finrank F2 G ≤ 2
  · have hzero : ∀ z w, ¬twoCellHigh B G W (a + z) (b + w) :=
      fun z w => not_twoCellHigh_of_arm_finrank_le_two B G W _ _ hsmall
    simp only [hzero, ite_false, zero_mul, Finset.sum_const_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    dsimp only [twoCellCosetEnergy]
    positivity
  have hB : 3 ≤ Module.finrank F2 B := by omega
  have hG : 3 ≤ Module.finrank F2 G := by omega
  have hW : 3 ≤ Module.finrank F2 W := hB.trans (Submodule.finrank_mono hBW)
  by_cases hW3 : Module.finrank F2 W = 3
  · have hB3 : Module.finrank F2 B = 3 := by
      have := Submodule.finrank_mono hBW
      omega
    have hG3 : Module.finrank F2 G = 3 := by
      have := Submodule.finrank_mono hGW
      omega
    exact twoCellHigh_affine_mask_sq_le_dim_three B G W hBW hGW hB3 hG3 hW3 a b v
  by_cases hW4 : Module.finrank F2 W = 4
  · exact twoCellHigh_affine_mask_sq_le_dim_four B G W hBW hGW hB hG hW4 a b v
  exact twoCellHigh_affine_mask_sq_le_dim_at_least_five B G W hB hG (by omega) a b v

end Grassmann.BilinearForms
