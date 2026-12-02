import Mathlib.Topology.Algebra.Support
import ForMathlib.Analysis.CauchySchwarzTriangle
import Gaussian.RobustBorell.Slope.PoincareBridge

/-!
# Compact support of sums and coordinates, and `slopeNorm` estimates

Elementary lemmas used for functions of bounded variation on Gaussian space:

* the coordinate functions and finite sums of compactly supported functions are compactly
  supported;
* the Euclidean norm `slopeNorm v = √(∑ i, v i ²)` satisfies `slopeNorm v ≤ √n · ‖v‖` (sup norm)
  and is continuous;
* Cauchy–Schwarz in the form `|∑ i, a i * b i| ≤ slopeNorm a * slopeNorm b`.

The variation bound linking `gaussianVariation` to gradient norms is in
`Gaussian.Perimeter.BoundSmooth`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV
open Gaussian.RobustBorell

/-! ## Compact support of coordinates and sums -/

lemma HasCompactSupport.pi_apply {α : Type*} {ι : Type*} {E : Type*}
    [TopologicalSpace α] [TopologicalSpace E] [Zero E]
    (F : α → ι → E) (hF : HasCompactSupport F) (i : ι) :
    HasCompactSupport (fun x : α => F x i) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hF ⊢
  refine hF.mono ?_
  intro x hx
  simp only [hx, Pi.zero_apply]

lemma HasCompactSupport.add {α : Type*} {E : Type*}
    [TopologicalSpace α] [AddZeroClass E]
    {f g : α → E} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => f x + g x) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hf hg ⊢
  filter_upwards [hf, hg] with x hx hy
  simp only [hx, Pi.zero_apply, hy, add_zero]

lemma HasCompactSupport.finset_sum {α : Type*} {ι : Type*} {E : Type*}
    [TopologicalSpace α] [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => Finset.sum s (fun i => f i x)) := by
  classical
  revert hf
  refine Finset.induction_on s (motive := fun s =>
    (∀ hf : ∀ i ∈ s, HasCompactSupport (f i),
      HasCompactSupport (fun x => Finset.sum s (fun i => f i x)))) ?_ ?_
  · intro _hf
    rw [hasCompactSupport_iff_eventuallyEq]
    simpa using (Eq.eventuallyEq (by
      funext x
      simp))
  · intro a s ha hs hf
    have hfa : HasCompactSupport (f a) := hf a (by simp only [Finset.mem_insert, ha, or_false])
    have hfs : ∀ i ∈ s, HasCompactSupport (f i) := by
      intro i hi
      exact hf i (by simp only [Finset.mem_insert, hi, or_true])
    have hs' : HasCompactSupport (fun x => Finset.sum s (fun i => f i x)) := hs hfs
    simpa [ha, Finset.sum_insert] using (HasCompactSupport.add hfa hs')

/-! ## Relating `slopeNorm` to the sup norm on `Fin n → ℝ` -/

lemma slopeNorm_nonneg (v : Rn(n)) : 0 ≤ slopeNorm (n := n) v := by
  simp only [slopeNorm, sqrt_nonneg]

lemma slopeNorm_le_sqrt_mul_norm (v : Rn(n)) :
    slopeNorm (n := n) v ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
  classical
  -- `|v i| ≤ ‖v‖` for each coordinate
  have hcoord : ∀ i : Fin n, |v i| ≤ ‖v‖ := by
    intro i
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i)
  -- square and sum
  have hsq : ∀ i : Fin n, (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    intro i
    have habs : |v i| ≤ ‖v‖ := hcoord i
    have hmul : |v i| * |v i| ≤ ‖v‖ * ‖v‖ :=
      mul_le_mul habs habs (abs_nonneg _) (norm_nonneg _)
    simpa [pow_two, sq_abs, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hsum :
      (∑ i : Fin n, (v i) ^ 2) ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    have hle :
        (∑ i : Fin n, (v i) ^ 2) ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _hi
      exact hsq i
    simpa [Finset.sum_const_nat, Finset.card_univ, Nat.cast_id, mul_assoc, mul_left_comm, mul_comm] using hle
  have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hsqrt :
      Real.sqrt ((n : ℝ) * ‖v‖ ^ 2) = Real.sqrt (n : ℝ) * ‖v‖ := by
    calc
      Real.sqrt ((n : ℝ) * ‖v‖ ^ 2)
          = Real.sqrt (n : ℝ) * Real.sqrt (‖v‖ ^ 2) := by
              simp only [Real.sqrt_mul hn, norm_nonneg, sqrt_sq]
      _ = Real.sqrt (n : ℝ) * ‖v‖ := by
            simp only [norm_nonneg, sqrt_sq]
  -- take square roots
  have := Real.sqrt_le_sqrt hsum
  simpa [slopeNorm, hsqrt] using this

lemma continuous_slopeNorm : Continuous (fun x : Rn(n) => slopeNorm (n := n) x) := by
  classical
  have hsum : Continuous (fun x : Rn(n) => ∑ i : Fin n, (x i) ^ 2) := by
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact (continuous_apply i).pow 2
  change Continuous ((fun y : ℝ => Real.sqrt y) ∘
    (fun x : Rn(n) => ∑ i : Fin n, (x i) ^ 2))
  exact continuous_sqrt.comp hsum

lemma continuous_slopeNorm_comp {α : Type*} [TopologicalSpace α]
    (f : α → Rn(n)) (hf : Continuous f) :
    Continuous (fun x : α => slopeNorm (n := n) (f x)) := by
  classical
  have hsum : Continuous (fun x : α => ∑ i : Fin n, (f x i) ^ 2) := by
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact ((continuous_apply i).comp hf).pow 2
  change Continuous ((fun y : ℝ => Real.sqrt y) ∘
    (fun x : α => ∑ i : Fin n, (f x i) ^ 2))
  exact continuous_sqrt.comp hsum

/-! ## Cauchy–Schwarz in `slopeNorm` form -/

lemma abs_sum_mul_le_slopeNorm_mul_slopeNorm (a b : Rn(n)) :
    |∑ i : Fin n, a i * b i| ≤ slopeNorm (n := n) a * slopeNorm (n := n) b := by
  simpa [slopeNorm] using (ForMathlib.CauchySchwarzHelpers.abs_sum_mul_le_sqrt_sum_sq (n := n) a b)

end BV

end

end Gaussian
