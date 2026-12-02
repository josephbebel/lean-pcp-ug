import Boolean.Fourier.Basic
import Boolean.Noise.ConditionalExpectation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Jensen's inequality for powers on the Boolean cube

Jensen's inequality for the power functions `t^p` with respect to the uniform average on the
cube and the one-coordinate conditional expectation `C₁ i`.

## Main results

* `rpow_concaveOn_Ici`: `t^p` is concave on `[0, ∞)` for `0 ≤ p ≤ 1`;
* `avg_rpow_le_rpow_avg`: concave Jensen, `avg(f^p) ≤ (avg f)^p` for `0 < p ≤ 1`;
* `rpow_avg_le_avg_rpow`: convex Jensen, `(avg f)^p ≤ avg(f^p)` for `p ≥ 1`;
* `C₁_concave_Jensen`, `C₁_convex_Jensen`: the same for `C₁ i`, pointwise.
-/

namespace Boolean.Cube

open scoped BigOperators
open Classical Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Concavity of Power Functions -/

/-- The function t^p is concave on [0, ∞) for 0 ≤ p ≤ 1. -/
lemma rpow_concaveOn_Ici (p : ℝ) (hp_nonneg : 0 ≤ p) (hp_le : p ≤ 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => t ^ p) :=
  Real.concaveOn_rpow hp_nonneg hp_le

/-- The function t^p is concave on [0, 1] for 0 ≤ p ≤ 1. -/
lemma rpow_concaveOn_Icc (p : ℝ) (hp_nonneg : 0 ≤ p) (hp_le : p ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => t ^ p) := by
  have h := rpow_concaveOn_Ici p hp_nonneg hp_le
  exact h.subset (Set.Icc_subset_Ici_self) (convex_Icc 0 1)

/-! ## Jensen's Inequality for Finite Averages -/

/-- Jensen's inequality for a concave function `φ` and the uniform average on the cube:
`avg (φ ∘ f) ≤ φ (avg f)` when `f` takes values in the domain `s` of concavity. -/
lemma avg_concave_le [Nonempty (Ω ι)]
    (φ : ℝ → ℝ) (s : Set ℝ) (hφ : ConcaveOn ℝ s φ)
    (f : Ω ι → ℝ) (hf : ∀ a, f a ∈ s) :
    avg (φ ∘ f) ≤ φ (avg f) := by
  classical
  unfold avg
  set n := Fintype.card (Ω ι)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- Use uniform weights w_i = 1/n
  set w := fun (_ : Ω ι) => (1 : ℝ) / n
  have hw_nonneg : ∀ a ∈ Finset.univ, 0 ≤ w a := fun _ _ => div_nonneg zero_le_one (le_of_lt hn_pos)
  have hw_sum : ∑ a ∈ Finset.univ, w a = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_ne]
  have hmem : ∀ a ∈ Finset.univ, f a ∈ s := fun a _ => hf a
  have jensen := ConcaveOn.le_map_sum hφ hw_nonneg hw_sum hmem
  -- Jensen gives: ∑ (1/n) • φ(f a) ≤ φ(∑ (1/n) • f a)
  have lhs_eq : 1 / ↑n * ∑ x, (φ ∘ f) x = ∑ i, w i • φ (f i) := by
    simp only [w, smul_eq_mul, Function.comp_apply]
    rw [Finset.mul_sum]
  have rhs_eq : φ (1 / ↑n * ∑ x, f x) = φ (∑ i, w i • f i) := by
    congr 1
    simp only [w, smul_eq_mul]
    rw [Finset.mul_sum]
  rw [lhs_eq, rhs_eq]
  exact jensen

/-- **Concave Jensen for power functions**: For 0 < p ≤ 1 and nonnegative f,
    avg(f^p) ≤ (avg f)^p. -/
lemma avg_rpow_le_rpow_avg (p : ℝ) (hp_pos : 0 < p) (hp_le : p ≤ 1)
    (f : Ω ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    avg (fun x => (f x) ^ p) ≤ (avg f) ^ p := by
  by_cases h_empty : IsEmpty (Ω ι)
  · -- Empty cube case
    simp only [avg, Fintype.sum_empty, mul_zero]
    exact Real.rpow_nonneg (le_refl 0) p
  push Not at h_empty
  have : Nonempty (Ω ι) := h_empty
  -- Apply Jensen for concave t^p
  have hconc := rpow_concaveOn_Ici p (le_of_lt hp_pos) hp_le
  have hmem : ∀ x, f x ∈ Set.Ici (0 : ℝ) := fun x => hf x
  exact avg_concave_le (fun t => t ^ p) (Set.Ici 0) hconc f hmem

/-! ## Convex Jensen -/

/-- The function t^p is convex on [0, ∞) for p ≥ 1. -/
lemma rpow_convexOn_Ici (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => t ^ p) :=
  convexOn_rpow hp

/-- **Convex Jensen for power functions**: For p ≥ 1 and nonnegative f,
    (avg f)^p ≤ avg(f^p). -/
lemma rpow_avg_le_avg_rpow (p : ℝ) (hp : 1 ≤ p)
    (f : Ω ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (avg f) ^ p ≤ avg (fun x => (f x) ^ p) := by
  by_cases h_empty : IsEmpty (Ω ι)
  · simp only [avg, Fintype.sum_empty, mul_zero]
    -- Both sides are 0^p = 0 for p ≥ 1 > 0
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    simp only [Real.zero_rpow (ne_of_gt hp_pos), le_refl]
  push Not at h_empty
  have : Nonempty (Ω ι) := h_empty
  -- Apply Jensen for convex t^p
  have hconv_fn := rpow_convexOn_Ici p hp
  have hmem : ∀ x, f x ∈ Set.Ici (0 : ℝ) := fun x => hf x
  -- Jensen for convex: φ(avg f) ≤ avg(φ ∘ f)
  classical
  unfold avg
  set n := Fintype.card (Ω ι)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  set w := fun (_ : Ω ι) => (1 : ℝ) / n
  have hw_nonneg : ∀ a ∈ Finset.univ, 0 ≤ w a := fun _ _ => div_nonneg zero_le_one (le_of_lt hn_pos)
  have hw_sum : ∑ a ∈ Finset.univ, w a = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_ne]
  have hmem' : ∀ a ∈ Finset.univ, f a ∈ Set.Ici (0 : ℝ) := fun a _ => hmem a
  have jensen := ConvexOn.map_sum_le hconv_fn hw_nonneg hw_sum hmem'
  -- Jensen gives: (∑ w i • f i)^p ≤ ∑ w i • (f i)^p
  have lhs_eq : (1 / ↑n * ∑ x, f x) ^ p = (∑ i, w i • f i) ^ p := by
    congr 1
    simp only [w, smul_eq_mul]
    rw [Finset.mul_sum]
  have rhs_eq : 1 / ↑n * ∑ x, (fun x => f x ^ p) x = ∑ i, w i • f i ^ p := by
    simp only [w, smul_eq_mul]
    rw [Finset.mul_sum]
  rw [lhs_eq, rhs_eq]
  exact jensen

/-! ## Application to Conditional Expectations -/

omit [Fintype ι] in
/-- Concave Jensen for `C₁`: for `0 < p ≤ 1` and nonnegative `u`,
`C₁ i (u^p) ≤ (C₁ i u)^p` pointwise, since `(a^p + b^p)/2 ≤ ((a+b)/2)^p`. -/
lemma C₁_concave_Jensen (p : ℝ) (hp_pos : 0 < p) (hp_le : p ≤ 1)
    (i : ι) (u : Ω ι → ℝ) (hu : ∀ x, 0 ≤ u x) :
    ∀ x, C₁ i (fun y => (u y) ^ p) x ≤ (C₁ i u x) ^ p := by
  intro x
  unfold C₁
  have ha_nonneg : 0 ≤ u x := hu x
  have hb_nonneg : 0 ≤ u (flipAt i x) := hu (flipAt i x)
  -- By concavity of t^p for 0 < p ≤ 1: (a^p + b^p)/2 ≤ ((a+b)/2)^p
  have hconc := rpow_concaveOn_Ici p (le_of_lt hp_pos) hp_le
  have h := hconc.2 ha_nonneg hb_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 + 1/2 = 1)
  simp only [smul_eq_mul] at h
  calc (u x ^ p + u (flipAt i x) ^ p) / 2
      = 1 / 2 * (u x) ^ p + 1 / 2 * (u (flipAt i x)) ^ p := by ring
    _ ≤ (1 / 2 * u x + 1 / 2 * u (flipAt i x)) ^ p := h
    _ = ((u x + u (flipAt i x)) / 2) ^ p := by ring_nf

omit [Fintype ι] in
/-- Convex Jensen for C₁: For p ≥ 1 and nonnegative u,
    (C₁ i u)^p ≤ C₁ i (u^p) pointwise. -/
lemma C₁_convex_Jensen (p : ℝ) (hp : 1 ≤ p)
    (i : ι) (u : Ω ι → ℝ) (hu : ∀ x, 0 ≤ u x) :
    ∀ x, (C₁ i u x) ^ p ≤ C₁ i (fun y => (u y) ^ p) x := by
  intro x
  unfold C₁
  have ha_nonneg : 0 ≤ u x := hu x
  have hb_nonneg : 0 ≤ u (flipAt i x) := hu (flipAt i x)
  -- By convexity of t^p for p ≥ 1: ((a+b)/2)^p ≤ (a^p + b^p)/2
  have hconv := rpow_convexOn_Ici p hp
  have h := hconv.2 ha_nonneg hb_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 + 1/2 = 1)
  simp only [smul_eq_mul] at h
  calc ((u x + u (flipAt i x)) / 2) ^ p
      = (1 / 2 * u x + 1 / 2 * u (flipAt i x)) ^ p := by ring_nf
    _ ≤ 1 / 2 * (u x) ^ p + 1 / 2 * (u (flipAt i x)) ^ p := h
    _ = (u x ^ p + u (flipAt i x) ^ p) / 2 := by ring

end Boolean.Cube
