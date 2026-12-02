import Slice.Harmonic.DegreeProjection
import Slice.Johnson.SpectralUtils
import Slice.YoungBasis.Basic
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
open Finset

/-!
# Orthogonality and norm-comparison lemmas on the slice

Lemmas on orthogonal sums, norm comparison, Lipschitz approximation, finite-set counts, and
degree-projection reconstruction on the slice.

1. Pythagorean identities: for a pairwise orthogonal family under a bilinear form B,
   B(∑_s u_s, ∑_t c_t u_t) = ∑_s c_s B(u_s, u_s).
2. Basic algebra of the slice `L²` inner product.
3. Norm-ratio transfer: if `|A_s/B_s - 1| ≤ ε` for each `s`, then the same bound holds for the
   weighted sums `∑ a_s² A_s` and `∑ a_s² B_s`.
4. Lipschitz approximation of indicator functions, as used for CDF-distance bounds.
5. Counting lemmas for swapping an element of a set `S` with an element outside it.
6. Orthogonality of distinct degree projections, and reconstruction of a function and its
   squared norm from them.
-/

namespace Slice
open Probability

open BigOperators Real MeasureTheory Slice.Fourier SpectralUtils YoungBasis

variable {n r : ℕ}

/-! ### Section 1: Pythagorean Identity for Bilinear Forms

For orthogonal families, double sums collapse to single sums. -/

section PythagoreanIdentity

/-- **Pythagorean identity for orthogonal families (scalar version)**

If (u_s)_{s ∈ S} are pairwise orthogonal under a bilinear form B,
then B(∑_s u_s, ∑_t u_t) = ∑_s B(u_s, u_s). -/
lemma bilinear_sum_orthogonal {α : Type*} [DecidableEq α] {S : Finset α}
    {V : Type*} [AddCommMonoid V]
    (B : V → V → ℝ)
    (hB_linear_left : ∀ (u v w : V), B (u + v) w = B u w + B v w)
    (hB_linear_right : ∀ (u v w : V), B u (v + w) = B u v + B u w)
    (u : α → V)
    (hortho : ∀ s t : α, s ∈ S → t ∈ S → s ≠ t → B (u s) (u t) = 0) :
    B (∑ s ∈ S, u s) (∑ t ∈ S, u t) = ∑ s ∈ S, B (u s) (u s) := by
  -- Derive B(0, v) = 0 and B(v, 0) = 0 from bilinearity.
  have hB_zero_left : ∀ v : V, B 0 v = 0 := by
    intro v
    have h : B (0 + 0) v = B 0 v + B 0 v := hB_linear_left 0 0 v
    simp only [add_zero] at h
    linarith
  have hB_zero_right : ∀ v : V, B v 0 = 0 := by
    intro v
    have h : B v (0 + 0) = B v 0 + B v 0 := hB_linear_right v 0 0
    simp only [add_zero] at h
    linarith
  -- Expand B(∑ u_s, v) = ∑_s B(u_s, v) by bilinearity (left argument).
  have hleft : ∀ (T : Finset α) (v : V), B (∑ s ∈ T, u s) v = ∑ s ∈ T, B (u s) v := by
    intro T v
    induction T using Finset.induction_on with
    | empty => simp [hB_zero_left]
    | insert a T' ha ih =>
      rw [Finset.sum_insert ha, hB_linear_left, ih, Finset.sum_insert ha]
  -- Expand B(w, ∑ u_t) = ∑_t B(w, u_t) by bilinearity (right argument).
  have hright : ∀ (w : V) (T : Finset α), B w (∑ t ∈ T, u t) = ∑ t ∈ T, B w (u t) := by
    intro w T
    induction T using Finset.induction_on with
    | empty => simp [hB_zero_right]
    | insert a T' ha ih =>
      rw [Finset.sum_insert ha, hB_linear_right, ih, Finset.sum_insert ha]
  rw [hleft S]
  -- ∑_s B(u_s, ∑_t u_t) = ∑_s ∑_t B(u_s, u_t)
  conv_lhs =>
    arg 2
    ext s
    rw [hright (u s) S]
  -- ∑_s ∑_t B(u_s, u_t) = ∑_s B(u_s, u_s) by orthogonality.
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [Finset.sum_eq_single s]
  · -- Off-diagonal terms: t ≠ s contributes 0.
    intro t ht hne
    exact hortho s t hs ht (Ne.symm hne)
  · -- s ∉ S is impossible
    intro hns
    exact absurd hs hns

/-- **Weighted Pythagorean identity**

If (u_s)_{s ∈ S} are pairwise orthogonal, then
B(∑_s u_s, ∑_t c_t u_t) = ∑_s c_s B(u_s, u_s). -/
lemma bilinear_sum_weighted_orthogonal {α : Type*} [DecidableEq α] {S : Finset α}
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (B : V → V → ℝ)
    (hB_linear_left : ∀ (u v w : V), B (u + v) w = B u w + B v w)
    (hB_linear_right : ∀ (u v w : V), B u (v + w) = B u v + B u w)
    (hB_scalar_right : ∀ (c : ℝ) (u v : V), B u (c • v) = c * B u v)
    (u : α → V) (c : α → ℝ)
    (hortho : ∀ s t : α, s ∈ S → t ∈ S → s ≠ t → B (u s) (u t) = 0) :
    B (∑ s ∈ S, u s) (∑ t ∈ S, c t • u t) = ∑ s ∈ S, c s * B (u s) (u s) := by
  -- Derive B(0, v) = 0 and B(v, 0) = 0 from bilinearity.
  have hB_zero_left : ∀ v : V, B 0 v = 0 := by
    intro v
    have h : B (0 + 0) v = B 0 v + B 0 v := hB_linear_left 0 0 v
    simp only [add_zero] at h
    linarith
  have hB_zero_right : ∀ v : V, B v 0 = 0 := by
    intro v
    have h : B v (0 + 0) = B v 0 + B v 0 := hB_linear_right v 0 0
    simp only [add_zero] at h
    linarith
  -- Expand B(∑ u_s, v) = ∑_s B(u_s, v) by bilinearity (left argument).
  have hleft : ∀ (T : Finset α) (v : V), B (∑ s ∈ T, u s) v = ∑ s ∈ T, B (u s) v := by
    intro T v
    induction T using Finset.induction_on with
    | empty => simp [hB_zero_left]
    | insert a T' ha ih =>
      rw [Finset.sum_insert ha, hB_linear_left, ih, Finset.sum_insert ha]
  -- Expand B(w, ∑ c_t • u_t) = ∑_t c_t * B(w, u_t) by bilinearity (right argument).
  have hright : ∀ (w : V) (T : Finset α), B w (∑ t ∈ T, c t • u t) = ∑ t ∈ T, c t * B w (u t) := by
    intro w T
    induction T using Finset.induction_on with
    | empty => simp [hB_zero_right]
    | insert a T' ha ih =>
      rw [Finset.sum_insert ha, hB_linear_right, hB_scalar_right, ih, Finset.sum_insert ha]
  rw [hleft S]
  -- ∑_s B(u_s, ∑_t c_t • u_t) = ∑_s ∑_t c_t * B(u_s, u_t)
  conv_lhs =>
    arg 2
    ext s
    rw [hright (u s) S]
  -- ∑_s ∑_t c_t * B(u_s, u_t) = ∑_s c_s * B(u_s, u_s) by orthogonality.
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [Finset.sum_eq_single s]
  · intro t ht hne
    rw [hortho s t hs ht (Ne.symm hne), mul_zero]
  · intro hns
    exact absurd hs hns

end PythagoreanIdentity

/-! ### Section 2: L² Inner Product Lemmas -/

section L2InnerProduct

/-- The L² inner product is symmetric. -/
lemma l2Inner_comm {n r : ℕ} (f g : Slice n r → ℝ) :
    l2Inner (n := n) (m := r) f g = l2Inner (n := n) (m := r) g f := by
  simp only [l2Inner, mul_comm]

/-- The slice `L²` inner product is linear in scalar multiplication on the right. -/
lemma l2Inner_smul_right {n r : ℕ} (f g : Slice n r → ℝ) (c : ℝ) :
    l2Inner (n := n) (m := r) f (fun S => c * g S) = c * l2Inner (n := n) (m := r) f g := by
  simp only [l2Inner, avg]
  have h1 : ∑ x : Slice n r, f x * (c * g x) = c * ∑ S : Slice n r, f S * g S := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [h1, mul_div_assoc]

/-- Addition on the left distributes. -/
lemma l2Inner_add_left {n r : ℕ} (f g h : Slice n r → ℝ) :
    l2Inner (n := n) (m := r) (fun S => f S + g S) h =
      l2Inner (n := n) (m := r) f h + l2Inner (n := n) (m := r) g h := by
  simp only [l2Inner, avg, add_mul]
  rw [← add_div, Finset.sum_add_distrib]

/-- Addition on the right distributes. -/
lemma l2Inner_add_right {n r : ℕ} (f g h : Slice n r → ℝ) :
    l2Inner (n := n) (m := r) f (fun S => g S + h S) =
      l2Inner (n := n) (m := r) f g + l2Inner (n := n) (m := r) f h := by
  simp only [l2Inner, avg, mul_add]
  rw [← add_div, Finset.sum_add_distrib]

/-- L² norm squared is nonnegative. -/
lemma l2NormSq_nonneg {n r : ℕ} (f : Slice n r → ℝ) :
    0 ≤ l2NormSq (n := n) (m := r) f := by
  simp only [l2NormSq, l2Inner, avg]
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro S _
    exact mul_self_nonneg (f S)
  · exact Nat.cast_nonneg _

/-- L² norm squared equals self inner product. -/
lemma l2NormSq_eq_l2Inner {n r : ℕ} (f : Slice n r → ℝ) :
    l2NormSq (n := n) (m := r) f = l2Inner (n := n) (m := r) f f := by
  simp only [l2NormSq, l2Inner]

end L2InnerProduct

/-! ### Section 3: Norm-ratio transfer

Norm comparability for basis elements transfers to functions expanded in the basis. -/

section OrthogonalityTransfer

/-- **Norm comparison via orthogonal decomposition**

If `normB_s > 0` and `|normA_s / normB_s - 1| ≤ ε` for each `s ∈ S`, and some `a_s ≠ 0`, then
`totalA = ∑_s a_s² normA_s` and `totalB = ∑_s a_s² normB_s` satisfy `|totalA / totalB - 1| ≤ ε`.

Applied to `f = ∑_s a_s u_s` with orthogonal `u_s` and `normA_s, normB_s` the squared norms of
`u_s` in two inner products, this transfers slice-cube norm comparison from a basis to all
functions. -/
lemma norm_ratio_of_orthogonal_decomposition
    {α : Type*} [DecidableEq α] {S : Finset α}
    (normA normB : α → ℝ)
    (hnormB_pos : ∀ s ∈ S, 0 < normB s)
    (ε : ℝ)
    (hratio : ∀ s ∈ S, |normA s / normB s - 1| ≤ ε)
    (a : α → ℝ)
    (ha_nonzero : ∃ s ∈ S, a s ≠ 0) :
    let totalA := ∑ s ∈ S, (a s)^2 * normA s
    let totalB := ∑ s ∈ S, (a s)^2 * normB s
    |totalA / totalB - 1| ≤ ε := by
  intro totalA totalB
  -- totalA / totalB is a weighted average of normA_s / normB_s with weights a_s² normB_s ≥ 0.

  have htotalB_pos : 0 < totalB := by
    apply Finset.sum_pos'
    · intro s hs
      have h1 : 0 ≤ (a s)^2 := sq_nonneg _
      have h2 : 0 < normB s := hnormB_pos s hs
      exact mul_nonneg h1 (le_of_lt h2)
    · rcases ha_nonzero with ⟨s, hs, hne⟩
      refine ⟨s, hs, ?_⟩
      have h1 : 0 < (a s)^2 := sq_pos_of_ne_zero hne
      have h2 : 0 < normB s := hnormB_pos s hs
      exact mul_pos h1 h2

  have hweighted : totalA / totalB =
      (∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s)) / totalB := by
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    have hB_ne : normB s ≠ 0 := ne_of_gt (hnormB_pos s hs)
    field_simp [hB_ne]

  rw [hweighted]
  have hbound : ∀ s ∈ S, 1 - ε ≤ normA s / normB s ∧ normA s / normB s ≤ 1 + ε := by
    intro s hs
    have h := hratio s hs
    rw [abs_le] at h
    constructor <;> linarith

  -- The weighted sum is between (1-ε) * totalB and (1+ε) * totalB.
  have hlower : (1 - ε) * totalB ≤ ∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s) := by
    calc (1 - ε) * totalB
        = (1 - ε) * (∑ s ∈ S, (a s)^2 * normB s) := rfl
      _ = ∑ s ∈ S, (1 - ε) * ((a s)^2 * normB s) := by rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s) := by
          apply Finset.sum_le_sum
          intro s hs
          have h1 : 0 ≤ (a s)^2 := sq_nonneg _
          have h2 : 0 ≤ normB s := le_of_lt (hnormB_pos s hs)
          have h3 : 0 ≤ (a s)^2 * normB s := mul_nonneg h1 h2
          have hb := (hbound s hs).1
          calc (1 - ε) * ((a s)^2 * normB s)
              = (a s)^2 * normB s * (1 - ε) := by ring
            _ ≤ (a s)^2 * normB s * (normA s / normB s) := by
                exact mul_le_mul_of_nonneg_left hb h3

  have hupper : ∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s) ≤ (1 + ε) * totalB := by
    calc ∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s)
        ≤ ∑ s ∈ S, (a s)^2 * normB s * (1 + ε) := by
          apply Finset.sum_le_sum
          intro s hs
          have h1 : 0 ≤ (a s)^2 := sq_nonneg _
          have h2 : 0 ≤ normB s := le_of_lt (hnormB_pos s hs)
          have h3 : 0 ≤ (a s)^2 * normB s := mul_nonneg h1 h2
          exact mul_le_mul_of_nonneg_left (hbound s hs).2 h3
      _ = (∑ s ∈ S, (a s)^2 * normB s) * (1 + ε) := by
          rw [Finset.sum_mul]
      _ = (1 + ε) * totalB := by ring

  have htotalB_ne : totalB ≠ 0 := ne_of_gt htotalB_pos
  have hdiv_lower : 1 - ε ≤ (∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s)) / totalB := by
    rw [le_div_iff₀ htotalB_pos]
    exact hlower
  have hdiv_upper : (∑ s ∈ S, (a s)^2 * normB s * (normA s / normB s)) / totalB ≤ 1 + ε := by
    rw [div_le_iff₀ htotalB_pos]
    exact hupper
  rw [abs_le]
  constructor <;> linarith

end OrthogonalityTransfer

/-! ### Lipschitz functions and Cauchy–Schwarz for averages -/

/-- Monotonicity of avg: if f ≤ g pointwise then avg f ≤ avg g. -/
lemma avg_le_avg_of_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, a ∈ Finset.univ → f a ≤ g a) :
    avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum h
  · exact Nat.cast_nonneg _

/-- Jensen's inequality for square root: E[|X|] ≤ √E[X²]. -/
lemma avg_abs_le_sqrt_avg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    avg (fun a => |f a|) ≤ Real.sqrt (avg (fun a => (f a)^2)) := by
  classical
  unfold avg
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := hcard_pos.ne'
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |f a|) (fun _ => (1 : ℝ))
  simp only [one_pow, Finset.sum_const, Finset.card_univ, mul_one] at hCS
  have h_abs_sq : ∀ a : α, |f a| ^ 2 = (f a) ^ 2 := fun a => sq_abs (f a)
  simp only [h_abs_sq] at hCS
  simp only [nsmul_eq_mul, mul_one] at hCS
  have h_sum_nonneg : 0 ≤ ∑ a : α, |f a| := Finset.sum_nonneg (fun a _ => abs_nonneg (f a))
  have h_sq_nonneg : 0 ≤ ∑ a : α, f a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg (f a))
  have h_div_nonneg : 0 ≤ (∑ a : α, f a ^ 2) / Fintype.card α :=
    div_nonneg h_sq_nonneg (le_of_lt hcard_pos)
  rw [Real.le_sqrt (div_nonneg h_sum_nonneg (le_of_lt hcard_pos)) h_div_nonneg]
  rw [div_pow]
  rw [div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
  calc (∑ a ∈ Finset.univ, |f a|) ^ 2 * ↑(Fintype.card α)
      ≤ (∑ a ∈ Finset.univ, f a ^ 2) * ↑(Fintype.card α) * ↑(Fintype.card α) := by
          have := mul_le_mul_of_nonneg_right hCS (le_of_lt hcard_pos)
          linarith
    _ = (∑ a ∈ Finset.univ, f a ^ 2) * ↑(Fintype.card α) ^ 2 := by ring

/-- **Lipschitz–Cauchy–Schwarz**: if `ψ` is `C`-Lipschitz, then
`|E[ψ(f)] - E[ψ(g)]| ≤ C · √E[(f - g)²]` for averages over a finite nonempty type. -/
lemma lipschitz_cs {α : Type*} [Fintype α] [Nonempty α]
    (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ C * |x - y|)
    (f g : α → ℝ) :
    |avg (fun a => ψ (f a)) - avg (fun a => ψ (g a))| ≤
      C * Real.sqrt (avg (fun a => (f a - g a)^2)) := by
  have h_diff : avg (fun a => ψ (f a)) - avg (fun a => ψ (g a)) =
      avg (fun a => ψ (f a) - ψ (g a)) := by
    unfold avg
    simp only [Finset.sum_sub_distrib, sub_div]
  rw [h_diff]
  have h_bound : ∀ a, |ψ (f a) - ψ (g a)| ≤ C * |f a - g a| := fun a => hψ (f a) (g a)
  have h_avg_abs : |avg (fun a => ψ (f a) - ψ (g a))| ≤
      avg (fun a => |ψ (f a) - ψ (g a)|) := by
    unfold avg
    have hN_nonneg : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    rw [abs_div, abs_of_nonneg hN_nonneg]
    apply div_le_div_of_nonneg_right
    · exact Finset.abs_sum_le_sum_abs (fun a => ψ (f a) - ψ (g a)) Finset.univ
    · exact hN_nonneg
  calc |avg (fun a => ψ (f a) - ψ (g a))|
      ≤ avg (fun a => |ψ (f a) - ψ (g a)|) := h_avg_abs
    _ ≤ avg (fun a => C * |f a - g a|) := by
        apply avg_le_avg_of_mono
        intro a _
        exact h_bound a
    _ = C * avg (fun a => |f a - g a|) := by
        unfold avg
        rw [← Finset.mul_sum]
        ring
    _ ≤ C * Real.sqrt (avg (fun a => (f a - g a)^2)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact avg_abs_le_sqrt_avg_sq (fun a => f a - g a)

/-! ### Section 4: Lipschitz Approximation of Indicators

These lemmas are used for CDF-distance bounds (`Invariance.FKMW.LevyDistance`). -/

section LipschitzApproximation

/-- A piecewise-linear approximation of the indicator function 1_{x ≤ t}.

φ_δ(x) equals:
- 1 when x ≤ t - δ
- 0 when x ≥ t
- (t - x)/δ in between

For δ > 0 it is (1/δ)-Lipschitz. -/
noncomputable def smoothIndicatorLE (t δ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ t - δ then 1
  else if x ≥ t then 0
  else (t - x) / δ

lemma smoothIndicatorLE_le_one (t δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    smoothIndicatorLE t δ x ≤ 1 := by
  simp only [smoothIndicatorLE]
  split_ifs with h1 h2
  · linarith
  · linarith
  · have hx1 : t - δ < x := by linarith [h1]
    have hx2 : x < t := by linarith [h2]
    have hnum : t - x < δ := by linarith
    have hnum_pos : 0 < t - x := by linarith
    rw [div_le_one hδ]
    linarith

lemma smoothIndicatorLE_nonneg (t δ : ℝ) (x : ℝ) :
    0 ≤ smoothIndicatorLE t δ x := by
  simp only [smoothIndicatorLE]
  split_ifs with h1 h2
  · linarith
  · linarith
  · have hx2 : x < t := by linarith [h2]
    apply div_nonneg <;> linarith

/-- The smooth indicator agrees with the true indicator when |x - t| > δ. -/
lemma smoothIndicatorLE_eq_indicator_of_far (t δ : ℝ) (hδ : 0 < δ) (x : ℝ)
    (hfar : |x - t| > δ) :
    smoothIndicatorLE t δ x = if x ≤ t then 1 else 0 := by
  simp only [smoothIndicatorLE]
  rw [abs_sub_comm] at hfar
  rcases lt_or_ge x t with hlt | hge
  · -- x < t, so |t - x| = t - x > δ, so x < t - δ
    have : t - x > δ := by
      rw [abs_of_pos (by linarith : t - x > 0)] at hfar
      exact hfar
    simp [ite_eq_left (by linarith : x ≤ t - δ), ite_eq_left (le_of_lt hlt)]
  · -- x ≥ t, so |t - x| = x - t > δ, so x > t
    have : x - t > δ := by
      rw [abs_of_nonpos (by linarith : t - x ≤ 0)] at hfar
      linarith
    have hgt : x > t := by linarith
    simp only [ite_eq_right (by linarith : ¬(x ≤ t - δ)), ite_eq_left (le_of_lt hgt),
               ite_eq_right (not_le.mpr hgt)]

/-- For `δ > 0`, the smooth indicator differs from the true indicator `1_{x ≤ t}` by at most
`1_{|x - t| ≤ δ}`. -/
lemma smoothIndicatorLE_error_bound (t δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    |smoothIndicatorLE t δ x - (if x ≤ t then 1 else 0)| ≤ if |x - t| ≤ δ then 1 else 0 := by
  by_cases hfar : |x - t| > δ
  · rw [smoothIndicatorLE_eq_indicator_of_far t δ hδ x hfar]
    simp [ite_eq_right (not_le.mpr hfar)]
  · push Not at hfar
    simp only [ite_eq_left hfar]
    have h1 := smoothIndicatorLE_le_one t δ hδ x
    have h2 := smoothIndicatorLE_nonneg t δ x
    rcases le_or_gt x t with hle | hgt
    · simp only [ite_eq_left hle]
      rw [abs_le]
      constructor <;> linarith
    · simp only [ite_eq_right (not_le.mpr hgt)]
      rw [abs_le]
      constructor <;> linarith

end LipschitzApproximation

/-! ### Section 5: Swap counting -/

section InfluenceCombinatorics

/-- The number of elements `j ∉ S`, i.e. of swaps replacing a fixed `i ∈ S` by some `j ∉ S`, is
`n - |S|`. -/
lemma swap_count_eq_card_compl {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (_hi : i ∈ S) :
    (Finset.univ.filter (fun j : Fin n => j ∉ S)).card = n - S.card := by
  have h1 : (Finset.univ.filter (fun j : Fin n => j ∉ S)) = Finset.univ \ S := by
    ext j; simp [Finset.mem_sdiff]
  rw [h1]
  have h2 : S ⊆ Finset.univ := Finset.subset_univ S
  have h3 : S ∩ Finset.univ = S := Finset.inter_eq_left.mpr h2
  rw [Finset.card_sdiff, h3, Finset.card_fin]

/-- Summing `a` over the complement of `S` gives `(n - |S|) · a`. -/
lemma sum_indicator_compl {n : ℕ} (S : Finset (Fin n)) (a : ℝ) :
    (∑ j : Fin n, if j ∈ S then 0 else a) = ((n - S.card : ℕ) : ℝ) * a := by
  have hfilter : (Finset.univ.filter (fun j : Fin n => j ∉ S)) = Finset.univ \ S := by
    ext j
    simp [Finset.mem_sdiff]
  calc ∑ j : Fin n, (if j ∈ S then 0 else a)
      = ∑ j ∈ Finset.univ, (if j ∉ S then a else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ S <;> simp [hj]
    _ = (Finset.univ.filter (fun j : Fin n => j ∉ S)).sum (fun _ => a) := by
          simp only [Finset.sum_filter]
    _ = (Finset.univ \ S).sum (fun _ => a) := by rw [hfilter]
    _ = (Finset.univ \ S).card • a := Finset.sum_const a
    _ = ((n - S.card : ℕ) : ℝ) * a := by
          have h2 : S ⊆ Finset.univ := Finset.subset_univ S
          have h3 : S ∩ Finset.univ = S := Finset.inter_eq_left.mpr h2
          rw [Finset.card_sdiff, h3, Finset.card_fin]
          simp only [nsmul_eq_mul]

/-- For insert/erase operations: |insert j (S \ {i})| = |S| when i ∈ S, j ∉ S. -/
lemma card_insert_erase_eq {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hj : j ∉ S) :
    (insert j (S.erase i)).card = S.card := by
  have hj_not_in_erase : j ∉ S.erase i := by
    simp [Finset.mem_erase]
    intro _
    exact hj
  rw [Finset.card_insert_of_notMem hj_not_in_erase, Finset.card_erase_of_mem hi]
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  exact Nat.sub_add_cancel hcard_pos

end InfluenceCombinatorics

/-! ### Section 6: Degree Projection Orthogonality -/

section DegreeProjectionOrthogonality

/-- **Degree projections are orthogonal for different degrees**: for `0 < r < n` and `d ≠ d'`,
⟨f^{=d}, f^{=d'}⟩ = 0.

For `d, d' ≤ maxDeg n r` this is `sliceInner_Edeg_orthogonal`; otherwise one of the
projections is zero. -/
lemma degreeProj_orthogonal_of_ne {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) (d d' : ℕ) (hne : d ≠ d') :
    l2Inner (n := n) (m := r) (degreeProj d f) (degreeProj d' f) = 0 := by
  classical
  -- Handle case where d or d' is beyond maxDeg (then degreeProj = 0).
  by_cases hd : d ≤ maxDeg n r
  · by_cases hd' : d' ≤ maxDeg n r
    · -- Both d, d' ≤ maxDeg: use eigenspace orthogonality.
      have hmem_d : degreeProj d f ∈ _root_.Slice.Fourier.Edeg n r d :=
        degreeProj_mem_Edeg hr hrn d hd f
      have hmem_d' : degreeProj d' f ∈ _root_.Slice.Fourier.Edeg n r d' :=
        degreeProj_mem_Edeg hr hrn d' hd' f
      -- Degrees are in valid range: d, d' ≤ min r (n-r)
      have hd_valid : d ≤ min r (n - r) := by
        unfold maxDeg at hd
        exact hd
      have hd'_valid : d' ≤ min r (n - r) := by
        unfold maxDeg at hd'
        exact hd'
      have h_slice : sliceInner (n := n) (r := r)
          (degreeProj d f) (degreeProj d' f) = 0 :=
        sliceInner_Edeg_orthogonal hrn hd_valid hd'_valid hne hmem_d hmem_d'
      have h_rel : sliceInner (n := n) (r := r) (degreeProj d f) (degreeProj d' f) =
          Fintype.card (Slice n r) * l2Inner (n := n) (m := r)
            (degreeProj d f) (degreeProj d' f) :=
        sliceInner_eq_card_mul_l2Inner (le_of_lt hrn) _ _
      rw [h_slice] at h_rel
      have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr hrn⟩⟩
      have hcard_pos : 0 < Fintype.card (Slice n r) := Fintype.card_pos
      have hcard_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
      have hmul_zero := h_rel.symm
      rcases mul_eq_zero.mp hmul_zero with hcard_zero | hinner_zero
      · exact absurd hcard_zero hcard_ne
      · exact hinner_zero
    · -- d' > maxDeg: degreeProj d' f = 0
      push Not at hd'
      have h_zero : degreeProj (m := n) (k := r) d' f = 0 :=
        degreeProj_eq_zero_of_gt_maxDeg hr hrn d' hd' f
      simp only [l2Inner, avg, h_zero, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_div]
  · -- d > maxDeg: degreeProj d f = 0
    push Not at hd
    have h_zero : degreeProj (m := n) (k := r) d f = 0 :=
      degreeProj_eq_zero_of_gt_maxDeg hr hrn d hd f
    simp only [l2Inner, avg, h_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_div]

/-- **Completeness of degree decomposition**: for `0 < r < n`,
f = ∑_{d=0}^{maxDeg} degreeProj d f
(`Slice.Fourier.degreeProj_complete`, stated in the opposite direction). -/
lemma degreeProj_sum_eq {n r : ℕ} [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    (fun S => ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj d f S) = f :=
  (_root_.Slice.Fourier.degreeProj_complete (n := n) (m := r) hr hrn f).symm

/-- **Pythagorean theorem for degree decomposition**: for `0 < r < n`,

‖f‖² = ∑_d ‖f^{=d}‖²

by completeness and orthogonality of the degree projections. -/
lemma l2NormSq_eq_sum_degreeProj_l2NormSq {n r : ℕ} [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    l2NormSq (n := n) (m := r) f =
      ∑ d ∈ Finset.range (maxDeg n r + 1), l2NormSq (n := n) (m := r) (degreeProj d f) := by
  classical
  -- By completeness: f = ∑_d f^{=d}
  have hcomplete := degreeProj_sum_eq hr hrn f
  let D := Finset.range (maxDeg n r + 1)
  have hf_eq : ∀ S, f S = ∑ d ∈ D, degreeProj d f S := by
    intro S; exact (congrFun hcomplete S).symm
  simp only [l2NormSq_eq_l2Inner, l2Inner, avg]
  rw [← Finset.sum_div]
  have hcard_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  congr 1
  -- LHS: ∑_S f S * f S = ∑_S (∑_d f^{=d} S) * (∑_d' f^{=d'} S)
  have hlhs_f : ∑ S : Slice n r, f S * f S =
      ∑ S : Slice n r, (∑ d ∈ D, degreeProj d f S) * (∑ d' ∈ D, degreeProj d' f S) := by
    congr 1
    ext S
    simp only [hf_eq]
  rw [hlhs_f]
  have hlhs_expand : ∑ S : Slice n r, (∑ d ∈ D, degreeProj d f S) * (∑ d' ∈ D, degreeProj d' f S) =
      ∑ S : Slice n r, ∑ d ∈ D, ∑ d' ∈ D, degreeProj d f S * degreeProj d' f S := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_mul_sum]
  rw [hlhs_expand]
  rw [Finset.sum_comm]
  have hswap2 : ∑ d ∈ D, ∑ S : Slice n r, ∑ d' ∈ D, degreeProj d f S * degreeProj d' f S =
      ∑ d ∈ D, ∑ d' ∈ D, ∑ S : Slice n r, degreeProj d f S * degreeProj d' f S := by
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
  rw [hswap2]
  -- Use orthogonality to collapse: only d = d' contributes.
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.sum_eq_single d]
  · -- Off-diagonal: d' ≠ d gives 0.
    intro d' _hd'_mem hd'_ne
    have hortho := degreeProj_orthogonal_of_ne hr hrn f d d' hd'_ne.symm
    simp only [l2Inner, avg] at hortho
    convert div_eq_zero_iff.mp hortho |>.resolve_right hcard_ne
  · -- d ∉ D: degreeProj d f = 0.
    intro hd_not
    have hd_ge : d ≥ maxDeg n r + 1 := by
      simp only [D, Finset.mem_range] at hd_not
      exact Nat.not_lt.mp hd_not
    have hd_gt : d > maxDeg n r := Nat.lt_of_succ_le hd_ge
    have hzero := degreeProj_eq_zero_of_gt_maxDeg hr hrn d hd_gt f
    apply Finset.sum_eq_zero
    intro S _
    simp only [mul_eq_zero]
    left
    simpa using congrFun hzero S

end DegreeProjectionOrthogonality

end Slice
