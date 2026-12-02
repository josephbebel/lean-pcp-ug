import Gaussian.Perimeter.Hausdorff
import Gaussian.Calculus.Gradient.Basic

/-!
# Level sets and normalized gradient fields

This file defines level sets of a scalar function `f : ℝⁿ → ℝ` and the normalized gradient field
`∇f/‖∇f‖` (zero where `∇f = 0`), expressed via the coordinate gradient `gradient'`, and proves that
the field has norm at most one and is measurable when each gradient component is.

The norm on `Fin n → ℝ` is mathlib's sup norm, so `levelSetNormal` has sup norm one (not Euclidean
norm one) where `∇f ≠ 0`; it is parallel to the Euclidean unit normal.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- The level set `{x | f x = s}`. -/
def levelSet (f : Rn(n) → ℝ) (s : ℝ) : Set (Rn(n)) :=
  {x | f x = s}

/-- The gradient of `f` normalized by its norm, `∇f/‖∇f‖`, and `0` where `∇f = 0`. Here `‖·‖` is
the sup norm on `Fin n → ℝ`, so for `n ≥ 2` this is a positive multiple of the Euclidean unit
normal, not the Euclidean unit normal itself. -/
def levelSetNormal (f : Rn(n) → ℝ) (x : Rn(n)) : Rn(n) :=
  let g : Rn(n) := fun i => gradient' f x i
  if ‖g‖ = 0 then 0 else (‖g‖)⁻¹ • g

lemma levelSetNormal_of_norm_ne_zero
    (f : Rn(n) → ℝ) (x : Rn(n)) (h : ‖(fun i => gradient' f x i : Rn(n))‖ ≠ 0) :
    levelSetNormal (n := n) f x =
      (‖(fun i => gradient' f x i : Rn(n))‖)⁻¹ • (fun i => gradient' f x i : Rn(n)) := by
  simp only [levelSetNormal, h, ↓reduceIte]

lemma norm_levelSetNormal_le_one (f : Rn(n) → ℝ) (x : Rn(n)) :
    ‖levelSetNormal (n := n) f x‖ ≤ 1 := by
  classical
  set g : Rn(n) := fun i => gradient' f x i
  by_cases h : ‖g‖ = 0
  · have hzero : ‖levelSetNormal (n := n) f x‖ = 0 := by
      simp only [levelSetNormal, h, ↓reduceIte, norm_eq_zero, g]
    rw [hzero]
    norm_num
  · have hg : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm h)
    have : ‖(‖g‖)⁻¹ • g‖ = (‖g‖)⁻¹ * ‖g‖ := by
      have ha : 0 ≤ (‖g‖)⁻¹ := inv_nonneg.2 (le_of_lt hg)
      calc
        ‖(‖g‖)⁻¹ • g‖ = ‖(‖g‖)⁻¹‖ * ‖g‖ := by simp [norm_smul]
        _ = |(‖g‖)⁻¹| * ‖g‖ := by simp
        _ = (‖g‖)⁻¹ * ‖g‖ := by simp [abs_of_nonneg ha]
    simp only [levelSetNormal, h, ↓reduceIte, this, ne_eq, not_false_eq_true, inv_mul_cancel₀, le_refl, g]

lemma measurable_levelSetNormal
    (f : Rn(n) → ℝ)
    (hgrad : ∀ i : Fin n, Measurable (fun x : Rn(n) => gradient' f x i)) :
    Measurable (levelSetNormal (n := n) f) := by
  classical
  -- the gradient vector field
  let g : Rn(n) → Rn(n) := fun x => fun i => gradient' f x i
  have hg : Measurable g := by
    refine Measurable.of_eval ?_
    intro i
    simpa only using hgrad i
  have hnorm : Measurable fun x : Rn(n) => ‖g x‖ := (measurable_norm.comp hg)
  have hpred : MeasurableSet {x : Rn(n) | ‖g x‖ = 0} := by
    -- preimage of `{0}` under the measurable map `x ↦ ‖g x‖`
    simpa only [norm_eq_zero, measurableSet_setOfPred, Set.preimage, Set.mem_singleton_iff] using
      (measurableSet_singleton (0 : ℝ)).preimage hnorm
  have hinv : Measurable fun x : Rn(n) => (‖g x‖)⁻¹ := measurable_inv.comp hnorm
  have hsmul : Measurable fun x : Rn(n) => (‖g x‖)⁻¹ • g x :=
    hinv.smul hg
  classical
  have hEq :
      levelSetNormal (n := n) f =
        (fun x : Rn(n) => if ‖g x‖ = 0 then (0 : Rn(n)) else (‖g x‖)⁻¹ • g x) := by
    funext x
    simp only [levelSetNormal, norm_eq_zero, g]
  have hite :
      Measurable (fun x : Rn(n) => if ‖g x‖ = 0 then (0 : Rn(n)) else (‖g x‖)⁻¹ • g x) :=
    by
      intro s hs
      set A : Set (Rn(n)) := {x : Rn(n) | ‖g x‖ = 0}
      have hA : MeasurableSet A := by simpa [A] using hpred
      have hAcompl : MeasurableSet Aᶜ := hA.compl
      have h0 : Measurable (fun _ : Rn(n) => (0 : Rn(n))) := measurable_const
      have h0pre : MeasurableSet ((fun _ : Rn(n) => (0 : Rn(n))) ⁻¹' s) := h0 hs
      have hsmul_pre : MeasurableSet ((fun x : Rn(n) => (‖g x‖)⁻¹ • g x) ⁻¹' s) := hsmul hs
      have hpre :
          (fun x : Rn(n) => if ‖g x‖ = 0 then (0 : Rn(n)) else (‖g x‖)⁻¹ • g x) ⁻¹' s =
            (A ∩ ((fun _ : Rn(n) => (0 : Rn(n))) ⁻¹' s)) ∪ (Aᶜ ∩ ((fun x : Rn(n) => (‖g x‖)⁻¹ • g x) ⁻¹' s)) := by
        ext x
        by_cases hx : ‖g x‖ = 0
        · have hxg : g x = 0 := by simpa [norm_eq_zero] using hx
          simp only [norm_eq_zero, Set.mem_preimage, hxg, ↓reduceIte, Set.mem_union,
            Set.mem_inter_iff, Set.mem_ofPred_eq, true_and, Set.mem_compl_iff, not_true_eq_false,
            smul_zero, false_and, or_false, A]
        · have hxg : g x ≠ 0 := by
            intro hxg0
            apply hx
            simp only [hxg0, norm_eq_zero]
          simp only [norm_eq_zero, Set.mem_preimage, hxg, ↓reduceIte, Set.mem_union,
            Set.mem_inter_iff, Set.mem_ofPred_eq, false_and, Set.mem_compl_iff, not_false_eq_true,
            true_and, false_or, A]
      have hleft : MeasurableSet (A ∩ ((fun _ : Rn(n) => (0 : Rn(n))) ⁻¹' s)) := hA.inter h0pre
      have hright :
          MeasurableSet (Aᶜ ∩ ((fun x : Rn(n) => (‖g x‖)⁻¹ • g x) ⁻¹' s)) := hAcompl.inter hsmul_pre
      rw [hpre]
      exact hleft.union hright
  simpa [hEq] using hite

end

end Gaussian
