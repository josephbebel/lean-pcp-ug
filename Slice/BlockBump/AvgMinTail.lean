import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Probability.Average.Lemmas
import Slice.Basic
import Slice.Conditional.Mean
import Slice.Fiber.MeanThreshold
import Slice.BlockBump.BlockAverage
import Slice.BlockBump.FiberIdentity

/-!
# Block bump argument: averages of the min-tail

Estimates for the tail term `avgMinTail n r m hr T`, the average over blocks `A` of size `m` of
`min(T, |A \ F|)`, which appears in the block-average identity for left-compressed families.
The file proves monotonicity and concavity of the tail in `T` (via the real-valued variant
`avgMinTailR`), a Jensen-type bound that evaluates the tail at the ceiling `⌈μ N⌉` of the
average threshold, and the resulting two-sided estimate `master_sandwich_for_Xi_ceiling` for the
global average of `Ξ`. It also collects small algebraic lemmas about `avg`.
-/

noncomputable section
open BigOperators

namespace Slice
section
open Slice.UniqueTester
open Probability

/-- `Slice n (r - 1)` is nonempty when `r ≤ n`. -/
lemma _root_.Slice.UniqueTester.slice_r_minus_one_nonempty {n r : ℕ} (hrn : r ≤ n) : Nonempty (Slice n (r - 1)) := by
  have hr1_le_n : r - 1 ≤ n := by omega
  classical
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr1_le_n)
  have hS : S.card = r - 1 := by
    simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr1_le_n)]
    exact Fintype.card_fin (r - 1)
  exact ⟨⟨S, hS⟩⟩

/-- The cardinality of `Slice n (r - 1)` is positive (as a real number) when `r ≤ n`. -/
lemma _root_.Slice.UniqueTester.slice_r_minus_one_card_pos {n r : ℕ} (hrn : r ≤ n) :
    (0 : ℝ) < (Fintype.card (Slice n (r - 1)) : ℝ) := by
  have : 0 < Fintype.card (Slice n (r - 1)) := by
    have := slice_r_minus_one_nonempty hrn
    exact Fintype.card_pos
  exact_mod_cast this

/-- `N = n - r + 1` is positive (as a real number) when `r < n`. -/
lemma _root_.Slice.UniqueTester.N_pos_of_r_lt_n {n r N : ℕ} (hrn : r < n) (hN : N = n - r + 1) :
    (0 : ℝ) < (N : ℝ) := by
  rw [hN]
  have : 0 < n - r + 1 := by
    have : r ≤ n := le_of_lt hrn
    omega
  exact_mod_cast this

/-! ### Algebraic lemmas about `avg` -/

/-- Multiplying an average by a constant: `avg f * c = avg (f * c)`. -/
lemma _root_.Probability.avg_mul_const {α : Type*} [Fintype α] [Nonempty α]
  (f : α → ℝ) (c : ℝ) :
  avg f * c = avg (fun x => f x * c) := by
  unfold avg
  rw [div_mul_eq_mul_div, Finset.sum_mul]

/-- Dividing an average by a constant: avg(f / c) * c = avg(f) when c ≠ 0. -/
lemma _root_.Slice.UniqueTester.avg_div_mul {α : Type*} [Fintype α] [Nonempty α]
  (f : α → ℝ) (c : ℝ) (hc : c ≠ 0) :
  avg (fun x => f x / c) * c = avg f := by
  unfold avg
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact div_mul_cancel₀ (f x) hc

/-! ### The average threshold and the global average of `Ξ` -/

/-- The average of the fiber thresholds equals `μ N`, where `μ` is the mean of `1_U` and
`N = n - r + 1`; a rearrangement of `mean_threshold_identity`. -/
lemma _root_.Slice.UniqueTester.avg_fiberCount_eq_mean_times_N
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (N : ℕ) (hN : N = n - r + 1) :
  avg (fun F : Slice n (r - 1) =>
    (fiberCount hr U F : ℝ)) = μ * (N : ℝ) := by
  -- `mean_threshold_identity`: `μ = avg (T/N)`
  have hμT : μ = avg (fun F : Slice n (r - 1) =>
    (fiberCount hr U F : ℝ) / (N : ℝ)) := by
    simpa [hμ, hN] using (mean_threshold_identity hr (le_of_lt hrn) U N hN)
  unfold avg at hμT ⊢
  have hcard_ne : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 :=
    (slice_r_minus_one_card_pos (le_of_lt hrn)).ne'
  have hN_ne : (N : ℝ) ≠ 0 :=
    (N_pos_of_r_lt_n hrn hN).ne'
  calc
    (∑ F, (fiberCount hr U F : ℝ)) / (Fintype.card (Slice n (r - 1)) : ℝ)
      = (μ * (Fintype.card (Slice n (r - 1)) : ℝ) * (N : ℝ))
          / (Fintype.card (Slice n (r - 1)) : ℝ) := by
        have step1 :
          μ * (Fintype.card (Slice n (r - 1)) : ℝ)
            = ∑ F, (fiberCount hr U F : ℝ) / (N : ℝ) := by
          rw [hμT]
          exact div_mul_cancel₀ _ hcard_ne
        have step2 : μ * (Fintype.card (Slice n (r - 1)) : ℝ) * (N : ℝ)
            = ∑ F, (fiberCount hr U F : ℝ) := by
          rw [step1, Finset.sum_mul]
          congr 1
          ext F
          exact div_mul_cancel₀ _ hN_ne
        rw [← step2]
    _ = μ * (N : ℝ) := by field_simp [hcard_ne]

/-- The global `Ξ` identity: averaging `Ξ` first over blocks and then over `(r-1)`-sets `F`
gives `(m(r-1)/n) · avg T + avg_F avgMinTail(T(F))`. -/
lemma _root_.Slice.UniqueTester.avg_over_blocks_Xi_global
  (U : Finset (Slice n r)) (hr : 0 < r)
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n) (hrn : r ≤ n)
  :
  let T := fiberCount hr U
  (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
   * (∑ F : Slice n (r - 1),
        (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)))
  =
  ( (m : ℝ) * (r - 1 : ℝ) / (n : ℝ) ) * avg (fun F => (T F : ℝ))
  +
  avg (fun F => avgMinTail n r m hrn (T F)) := by
    classical
    intro T
    -- `avg_over_blocks_Xi` for each fiber `F`
    have h_expand : ∀ F : Slice n (r - 1),
        (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)
        = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ)
          + avgMinTail n r m hrn (T F) := by
      intro F
      exact avg_over_blocks_Xi U hr F m hm_pos hmn hrn
    have step1 : ∑ F : Slice n (r - 1),
          (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)
        = ∑ F : Slice n (r - 1),
          (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ)
           + avgMinTail n r m hrn (T F)) := by
      congr 1
      funext F
      exact h_expand F
    have step2 : ∑ F : Slice n (r - 1),
          (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ)
           + avgMinTail n r m hrn (T F))
        = ∑ F : Slice n (r - 1), (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ))
          + ∑ F : Slice n (r - 1), avgMinTail n r m hrn (T F) := by
      exact Finset.sum_add_distrib
    have step3 : ∑ F : Slice n (r - 1), (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ))
        = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * ∑ F : Slice n (r - 1), (T F : ℝ) := by
      rw [← Finset.mul_sum]
    calc (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
         * (∑ F : Slice n (r - 1),
              (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ))
        = (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
          * (∑ F : Slice n (r - 1),
              (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ)
               + avgMinTail n r m hrn (T F))) := by
            rw [step1]
      _ = (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
          * (∑ F : Slice n (r - 1), (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (T F : ℝ))
             + ∑ F : Slice n (r - 1), avgMinTail n r m hrn (T F)) := by
            rw [step2]
      _ = (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
          * (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * ∑ F : Slice n (r - 1), (T F : ℝ)
             + ∑ F : Slice n (r - 1), avgMinTail n r m hrn (T F)) := by
            rw [step3]
      _ = (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
          * (((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * ∑ F : Slice n (r - 1), (T F : ℝ))
          + (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
            * (∑ F : Slice n (r - 1), avgMinTail n r m hrn (T F)) := by
            ring
      _ = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ)
          * ((1 / (Fintype.card (Slice n (r - 1)) : ℝ)) * ∑ F : Slice n (r - 1), (T F : ℝ))
          + (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
            * (∑ F : Slice n (r - 1), avgMinTail n r m hrn (T F)) := by
            ring
      _ = ((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * avg (fun F => (T F : ℝ))
          + avg (fun F => avgMinTail n r m hrn (T F)) := by
            unfold avg
            simp only [Nat.cast_sub (Nat.one_le_of_lt hr)]
            ring

/-- For fixed `k`, `T ↦ min(T, k)` is monotone. -/
lemma _root_.Slice.UniqueTester.monotone_min_const (k : ℕ) : Monotone (fun T : ℕ => min T k) := by
  intro T₁ T₂ hT
  exact min_le_min hT (le_refl k)

/-- For fixed `k`, `T ↦ (min T k : ℝ)` is monotone. -/
lemma _root_.Slice.UniqueTester.monotone_min_const_real (k : ℕ) (T₁ T₂ : ℕ) (hT : T₁ ≤ T₂) :
    (min T₁ k : ℝ) ≤ (min T₂ k : ℝ) := by
  have h := monotone_min_const k hT
  exact min_le_min (Nat.cast_le.mpr hT) (le_refl (k : ℝ))

/-- `avgMinTail` is monotone in `T`. -/
lemma _root_.Slice.UniqueTester.avgMinTail_monotone_nat (hr : r ≤ n) (m : ℕ) :
    Monotone (fun T : ℕ => avgMinTail n r m hr T) := by
  intro T₁ T₂ hT
  unfold avgMinTail
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro A _
  convert monotone_min_const_real ((A \ (avgMinTail_refFiber n r hr).1).card) T₁ T₂ hT

/-- `avgMinTail` is nondecreasing in `T`, as a function of a real argument through `⌊T⌋₊`. -/
lemma _root_.Slice.UniqueTester.avgMinTail_monotone
  (hr : r ≤ n) (m : ℕ) :
  Monotone (fun T : ℝ => avgMinTail n r m hr ⌊T⌋₊) := by
  intro x y hxy
  apply avgMinTail_monotone_nat hr m
  exact Nat.floor_mono hxy

/-- Real-valued variant of `avgMinTail`: the minimum is taken over `ℝ`, with the count
`(A \ F).card` cast to `ℝ`. -/
def _root_.Slice.UniqueTester.avgMinTailR (n r m : ℕ) (hr : r ≤ n) (T : ℝ) : ℝ :=
  let F := avgMinTail_refFiber n r hr
  ((∑ A ∈ blocks n m, min T ((A \ F.1).card : ℝ)) : ℝ) / (Nat.choose n m : ℝ)

lemma _root_.Slice.UniqueTester.avgMinTailR_monotone (hr : r ≤ n) (m : ℕ) :
  Monotone (fun T : ℝ => avgMinTailR n r m hr T) := by
  intro T₁ T₂ hT
  classical
  unfold avgMinTailR
  set F := avgMinTail_refFiber n r hr
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast (Nat.zero_le _))
  -- termwise monotonicity: min is monotone in its left argument
  refine Finset.sum_le_sum ?_
  intro A hA
  exact min_le_min hT (le_rfl)

/-- `avgMinTailR` is nonnegative when applied to nonnegative inputs. -/
lemma _root_.Slice.UniqueTester.avgMinTailR_nonneg {n r m : ℕ} (hr : r ≤ n) {T : ℝ} (hT : 0 ≤ T) :
  0 ≤ avgMinTailR n r m hr T := by
  unfold avgMinTailR
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro A hA
    exact le_min hT (Nat.cast_nonneg _)
  · exact Nat.cast_nonneg _

/-- `avgMinTailR T ≤ max T 0`, since each `min(T, k) ≤ max(T, 0)` for `k ≥ 0`. -/
lemma _root_.Slice.UniqueTester.avgMinTailR_le_max_t_zero {n r m : ℕ} (hr : r ≤ n) (T : ℝ) :
    avgMinTailR n r m hr T ≤ max T 0 := by
  unfold avgMinTailR
  by_cases hT : 0 ≤ T
  · -- case `T ≥ 0`: every `min(T, k) ≤ T`
    have hmax : max T 0 = T := max_eq_left hT
    rw [hmax]
    apply div_le_of_le_mul₀ (Nat.cast_nonneg _) hT
    calc (∑ A ∈ blocks n m, min T ((A \ _).card : ℝ))
        ≤ ∑ A ∈ blocks n m, T := by
          apply Finset.sum_le_sum; intro A _; exact min_le_left _ _
      _ = (blocks n m).card • T := Finset.sum_const _
      _ = (blocks n m).card * T := by rw [nsmul_eq_mul]
      _ = T * (blocks n m).card := by ring
      _ = T * (Nat.choose n m : ℝ) := by rw [card_blocks]
  · -- case `T < 0`: `min(T, k) = T < 0` for `k ≥ 0`, so the sum is nonpositive
    push Not at hT
    have hmax : max T 0 = 0 := max_eq_right (le_of_lt hT)
    rw [hmax]
    apply div_nonpos_of_nonpos_of_nonneg
    · apply Finset.sum_nonpos; intro A _
      calc min T ((A \ _).card : ℝ) ≤ T := min_le_left _ _
        _ ≤ 0 := le_of_lt hT
    · exact Nat.cast_nonneg _

/-- Two-point concavity of `T ↦ min T k`:
`min(a x + b y, k) ≥ a min(x,k) + b min(y,k)` for `a, b ≥ 0` with `a + b = 1`. -/
lemma _root_.Slice.UniqueTester.concave_min_const_real (k : ℝ) :
  ConcaveOn ℝ Set.univ (fun T => min T k) :=
  ⟨convex_univ, fun x _hx y _hy a b ha hb hab => by
  by_cases hxk : x ≤ k
  · by_cases hyk : y ≤ k
    -- both `≤ k`: equality
    · have : min (a*x + b*y) k = a*x + b*y := by
        have hk' : a*x + b*y ≤ a*k + b*k := by
          have hx' : a*x ≤ a*k := by exact mul_le_mul_of_nonneg_left hxk ha
          have hy' : b*y ≤ b*k := by exact mul_le_mul_of_nonneg_left hyk hb
          exact add_le_add hx' hy'
        have hle : a*x + b*y ≤ k := by
          calc a*x + b*y ≤ a*k + b*k := hk'
            _ = (a + b) * k := by ring
            _ = 1 * k := by rw [hab]
            _ = k := by ring
        exact min_eq_left hle
      simp [this, min_eq_left hxk, min_eq_left hyk]
    -- `x ≤ k ≤ y`
    · have hyk' : k ≤ y := le_of_not_ge hyk
      have hx_part : a*x + b*k ≤ k := by
        have hax : a*x ≤ a*k := by exact mul_le_mul_of_nonneg_left hxk ha
        calc a*x + b*k ≤ a*k + b*k := add_le_add hax le_rfl
          _ = (a + b) * k := by ring
          _ = 1 * k := by rw [hab]
          _ = k := by ring
      have hy_part : a*x + b*y ≥ a*x + b*k := by
        have : b*y ≥ b*k := by exact mul_le_mul_of_nonneg_left hyk' hb
        exact add_le_add le_rfl this
      have : min (a*x + b*y) k ≥ a*x + b*k := by
        have h1 : k ≥ a*x + b*k := by exact hx_part
        have h2 : a*x + b*y ≥ a*x + b*k := by exact hy_part
        exact le_min h2 h1
      have hxk' : min x k = x := by exact min_eq_left hxk
      have hyk'' : min y k = k := by exact min_eq_right hyk'
      calc a * min x k + b * min y k
          = a * x + b * k := by rw [hxk', hyk'']
        _ ≤ min (a*x + b*y) k := this
  -- `k ≤ x`
  · have hxk' : k ≤ x := le_of_not_ge hxk
    by_cases hyk : y ≤ k
    -- `y ≤ k ≤ x` (symmetric to the previous case)
    · have hyk' : min y k = y := by exact min_eq_left hyk
      have hxk'' : min x k = k := by exact min_eq_right hxk'
      have hk_part : a*k + b*y ≤ k := by
        have hby : b*y ≤ b*k := by exact mul_le_mul_of_nonneg_left hyk hb
        calc a*k + b*y ≤ a*k + b*k := add_le_add le_rfl hby
          _ = (a + b) * k := by ring
          _ = 1 * k := by rw [hab]
          _ = k := by ring
      have hx_part : a*x + b*y ≥ a*k + b*y := by
        have : a*x ≥ a*k := by exact mul_le_mul_of_nonneg_left hxk' ha
        exact add_le_add this le_rfl
      have : min (a*x + b*y) k ≥ a*k + b*y := by
        have h1 : k ≥ a*k + b*y := hk_part
        have h2 : a*x + b*y ≥ a*k + b*y := hx_part
        exact le_min h2 h1
      calc a * min x k + b * min y k
          = a * k + b * y := by rw [hxk'', hyk']
        _ ≤ min (a*x + b*y) k := this
    -- `k ≤ y` and `k ≤ x`
    · have hyk' : k ≤ y := le_of_not_ge hyk
      have : min (a*x + b*y) k = k := by
        have hx' : a*x ≥ a*k := by exact mul_le_mul_of_nonneg_left hxk' ha
        have hy' : b*y ≥ b*k := by exact mul_le_mul_of_nonneg_left hyk' hb
        have h1 : a*x + b*y ≥ a*k + b*k := add_le_add hx' hy'
        have h2 : a*x + b*y ≥ k := by
          calc a*x + b*y ≥ a*k + b*k := h1
            _ = (a + b) * k := by ring
            _ = 1 * k := by rw [hab]
            _ = k := by ring
        exact min_eq_right h2
      have hxk'' : min x k = k := by exact min_eq_right hxk'
      have hyk'' : min y k = k := by exact min_eq_right hyk'
      calc a * min x k + b * min y k
          = a * k + b * k := by rw [hxk'', hyk'']
        _ = (a + b) * k := by ring
        _ = 1 * k := by rw [hab]
        _ = k := by ring
        _ = min (a*x + b*y) k := by rw [this]
        _ ≤ min (a • x + b • y) k := by simp only [smul_eq_mul]; rfl⟩

lemma _root_.Slice.UniqueTester.avgMinTailR_concave (hr : r ≤ n) (m : ℕ) :
  ConcaveOn ℝ Set.univ (fun T => avgMinTailR n r m hr T) :=
  ⟨convex_univ, fun x _hx y _hy a b ha hb hab => by
  unfold avgMinTailR
  set F := avgMinTail_refFiber n r hr
  set denom := (Nat.choose n m : ℝ)
  simp only [smul_eq_mul]
  by_cases hdenom : denom = 0
  · simp [hdenom]
  · have denom_pos : 0 < denom := by
      have h1 : 0 ≤ denom := Nat.cast_nonneg _
      exact lt_of_le_of_ne h1 (Ne.symm hdenom)
    have key_ineq : (a * ∑ A ∈ blocks n m, min x ((A \ F.1).card : ℝ) +
                     b * ∑ A ∈ blocks n m, min y ((A \ F.1).card : ℝ)) ≤
                    ∑ A ∈ blocks n m, min (a * x + b * y) ((A \ F.1).card : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro A hA
      -- concavity of `min · k` for each block `A`
      have conc := concave_min_const_real ((A \ F.1).card : ℝ)
      simp only [ConcaveOn, smul_eq_mul] at conc
      exact conc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [mul_div_assoc']
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt denom_pos)
    convert key_ineq⟩

/-- For fixed `k`, `avg_F min(T(F), k) ≤ min(avg_F T(F), k)` (uniform average). -/
lemma _root_.Slice.UniqueTester.avg_min_le_min_avg
  {ι : Type*} [Fintype ι] [Nonempty ι]
  (T : ι → ℝ) (k : ℝ) :
  avg (fun i : ι => min (T i) k) ≤ min (avg T) k := by
  classical
  unfold avg
  -- split on whether `avg T ≤ k`
  by_cases h : Finset.univ.sum T / (Fintype.card ι : ℝ) ≤ k
  · rw [min_eq_left h]
    have hpt : ∀ i, min (T i) k ≤ T i := fun i => by exact min_le_left _ _
    have hsum : (∑ i, min (T i) k) ≤ (∑ i, T i) :=
      Finset.sum_le_sum (fun i _ => hpt i)
    have hden : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos)
    exact div_le_div_of_nonneg_right hsum (le_of_lt hden)
  · rw [min_eq_right (le_of_not_ge h)]
    have hpt : ∀ i, min (T i) k ≤ k := fun _ => by exact min_le_right _ _
    have hsum : (∑ i, min (T i) k) ≤ (∑ _i, k) :=
      Finset.sum_le_sum (fun i _ => hpt i)
    have hden : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos)
    have hcard_ne_zero : (Fintype.card ι : ℝ) ≠ 0 := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      exact_mod_cast (Nat.ne_of_gt this)
    have hrhs : (∑ _i : ι, k) = (Fintype.card ι : ℝ) * k := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    calc (∑ i, min (T i) k) / (Fintype.card ι : ℝ)
        ≤ ((Fintype.card ι : ℝ) * k) / (Fintype.card ι : ℝ) := by
          rw [← hrhs]
          exact div_le_div_of_nonneg_right hsum (le_of_lt hden)
      _ = k := by
          rw [mul_div_cancel_left₀ _ hcard_ne_zero]

/-- Jensen for the real-valued min-tail: averaging over fibers then blocks. -/
lemma _root_.Slice.UniqueTester.avgMinTailR_Jensen
  (hr : r ≤ n) (m : ℕ) (T : Slice n (r - 1) → ℝ) :
  avg (fun F => avgMinTailR n r m hr (T F))
  ≤ avgMinTailR n r m hr (avg T) := by
  classical
  unfold avg
  -- Jensen's inequality for concave functions, with uniform weights
  have conc := avgMinTailR_concave hr m
  have hcard_pos : (0 : ℝ) < (Fintype.card (Slice n (r - 1)) : ℝ) :=
    slice_r_minus_one_card_pos hr
  have hcard_ne : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  set card := (Fintype.card (Slice n (r - 1)) : ℝ)
  set w := fun (_ : Slice n (r - 1)) => 1 / card
  have hw_nonneg : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i hi
    exact div_nonneg zero_le_one (le_of_lt hcard_pos)
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hcard_ne]
  have hmem : ∀ i ∈ Finset.univ, T i ∈ Set.univ := by
    intro i hi
    exact Set.mem_univ (T i)
  have jensen := conc.le_map_sum hw_nonneg hw_sum hmem
  calc
    (∑ F, avgMinTailR n r m hr (T F)) / card =
        ∑ i, w i • avgMinTailR n r m hr (T i) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [w, smul_eq_mul, div_eq_mul_inv]
      ring
    _ ≤ avgMinTailR n r m hr (∑ i, w i • T i) := jensen
    _ = avgMinTailR n r m hr ((∑ i, T i) / card) := by
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [w, smul_eq_mul, div_eq_mul_inv]
      ring

/-- Floor–real comparison: `avgMinTail` at `⌊T⌋₊` is ≤ the real-valued version at `T`. -/
lemma _root_.Slice.UniqueTester.avgMinTail_floor_le_real
  (hr : r ≤ n) (m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
  avgMinTail n r m hr ⌊T⌋₊ ≤ avgMinTailR n r m hr T := by
  classical
  unfold avgMinTail avgMinTailR
  set F := avgMinTail_refFiber n r hr
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast (Nat.zero_le _))
  refine Finset.sum_le_sum ?_
  intro A hA
  -- `min(⌊T⌋₊, k) ≤ min(T, k)` since (⌊T⌋₊ : ℝ) ≤ T
  have hfloor : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le hT
  exact min_le_min hfloor le_rfl

/-- Real–ceiling comparison: the real-valued version at `T` is ≤ `avgMinTail` at `⌈T⌉₊`. -/
lemma _root_.Slice.UniqueTester.avgMinTail_real_le_ceil
  (hr : r ≤ n) (m : ℕ) (T : ℝ) :
  avgMinTailR n r m hr T ≤ avgMinTail n r m hr ⌈T⌉₊ := by
  classical
  unfold avgMinTail avgMinTailR
  set F := avgMinTail_refFiber n r hr
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast (Nat.zero_le _))
  refine Finset.sum_le_sum ?_
  intro A hA
  -- `min(T, k) ≤ min(⌈T⌉₊, k)` since T ≤ (⌈T⌉₊ : ℝ)
  have hceil : T ≤ ((⌈T⌉₊ : ℕ) : ℝ) := Nat.le_ceil T
  exact min_le_min hceil le_rfl

lemma _root_.Slice.UniqueTester.avgMinTailR_Lipschitz_in_T (hr : r ≤ n) (m : ℕ) :
  ∀ {T₁ T₂}, |avgMinTailR n r m hr T₁ - avgMinTailR n r m hr T₂| ≤ |T₁ - T₂| := by
  classical
  intro T₁ T₂
  unfold avgMinTailR
  set F := avgMinTail_refFiber n r hr
  by_cases hdenom : (Nat.choose n m : ℝ) = 0
  · simp [hdenom]
  have denom_pos : 0 < (Nat.choose n m : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hdenom (by simp [h])))
  show |(∑ A ∈ blocks n m, min T₁ ((A \ F.1).card : ℝ)) / (Nat.choose n m : ℝ) -
        (∑ A ∈ blocks n m, min T₂ ((A \ F.1).card : ℝ)) / (Nat.choose n m : ℝ)| ≤ |T₁ - T₂|
  rw [div_sub_div_same]
  rw [abs_div]
  have : |(Nat.choose n m : ℝ)| = (Nat.choose n m : ℝ) := abs_of_nonneg (by exact_mod_cast Nat.zero_le _)
  rw [this]
  rw [div_le_iff₀ denom_pos]
  rw [mul_comm]
  -- `|∑ min T₁ k - ∑ min T₂ k| ≤ card · |T₁ - T₂|`
  calc |∑ A ∈ blocks n m, min T₁ ((A \ F.1).card : ℝ) - ∑ A ∈ blocks n m, min T₂ ((A \ F.1).card : ℝ)|
    _ = |∑ A ∈ blocks n m, (min T₁ ((A \ F.1).card : ℝ) - min T₂ ((A \ F.1).card : ℝ))| := by
      rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ A ∈ blocks n m, |min T₁ ((A \ F.1).card : ℝ) - min T₂ ((A \ F.1).card : ℝ)| := by
      apply Finset.abs_sum_le_sum_abs
    _ ≤ ∑ A ∈ blocks n m, |T₁ - T₂| := by
      refine Finset.sum_le_sum ?_
      intro A hA
      have := abs_min_sub_min_le_max T₁ ((A \ F.1).card : ℝ) T₂ ((A \ F.1).card : ℝ)
      calc |min T₁ ((A \ F.1).card : ℝ) - min T₂ ((A \ F.1).card : ℝ)|
        _ ≤ max |T₁ - T₂| |((A \ F.1).card : ℝ) - ((A \ F.1).card : ℝ)| := this
        _ = max |T₁ - T₂| 0 := by rw [sub_self, abs_zero]
        _ = |T₁ - T₂| := max_eq_left (abs_nonneg _)
    _ = (Finset.card (blocks n m)) * |T₁ - T₂| := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose n m : ℝ) * |T₁ - T₂| := by rw [card_blocks]

/-- The block average of conditional means over `A_m = [0, m)`, scaled by `1/θ` with `θ = r/n`,
equals `1/(θ² N m)` times the fiber average of `Ξ` over the same block, for a left-compressed
`U`, `0 < r < n` and `N = n - r + 1`.  This is a rearrangement of
`sum_conditionalMean_block_identity`. -/
lemma _root_.Slice.UniqueTester.Xi_singleBlock_controls_blockAvgConditional
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n) :
  let N := n - r + 1
  let θ : ℝ := r / n
  let A_m := block n m hmn
  let T := fiberCount hr U
  (1 / θ) * ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hmn i)) / (m : ℝ))
  =
  (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
    avg (fun F : Slice n (r - 1) =>
      ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ) + (min (T F) ((A_m \ F.1).card) : ℝ)) := by
  classical
  intro N θ A_m T
  have hθ : θ = (r : ℝ) / (n : ℝ) := rfl
  have hN : N = n - r + 1 := rfl
  have h_block := sum_conditionalMean_block_identity hr hrn U hLC m hmn N hN θ hθ
  calc (1 / θ) * ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hmn i)) / (m : ℝ))
      = (1 / (θ * m)) * (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hmn i)) := by
          field_simp
    _ = (1 / (θ * m)) * (1 / (θ * N)) * avg (fun F => ((F.1 ∩ A_m).card : ℝ) * (fiberCount hr U F : ℝ)
                                                         + ((min (fiberCount hr U F) ((A_m \ F.1).card)) : ℝ)) := by
          rw [h_block]; simp_all [A_m]; ring_nf
    _ = (1 / (θ^2 * N * m)) * avg (fun F => ((F.1 ∩ A_m).card : ℝ) * (fiberCount hr U F : ℝ)
                                               + ((min (fiberCount hr U F) ((A_m \ F.1).card)) : ℝ)) := by
          simp only [pow_two]; field_simp
    _ = (1 / (θ^2 * N * m)) * avg (fun F => ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
                                               + (min (T F) ((A_m \ F.1).card) : ℝ)) := by
          rfl

/-- The average of floors is bounded by the Nat ceiling of the average (used in
`avgMinTail_Jensen_ceiling`). -/
lemma _root_.Slice.UniqueTester.avg_floor_le_natCeil_avg
  {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  (W : α → ℝ) (hW : ∀ x, 0 ≤ W x) :
  avg (fun x => (⌊W x⌋₊ : ℝ)) ≤ (⌈avg W⌉₊ : ℝ) := by
  classical
  -- `avg ⌊W⌋ ≤ avg W`, since `⌊w⌋ ≤ w` pointwise
  have h1 : avg (fun x => (⌊W x⌋₊ : ℝ)) ≤ avg W := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (by exact_mod_cast (Nat.zero_le (Fintype.card α)))
    apply Finset.sum_le_sum
    intro x _
    exact Nat.floor_le (hW x)
  -- `avg W ≤ ⌈avg W⌉₊`
  have h2 : avg W ≤ (⌈avg W⌉₊ : ℝ) := by
    exact Nat.le_ceil (avg W)
  exact h1.trans h2


/-- Jensen-type ceiling inequality for `avgMinTail`: averaging the tail over fibers, after
taking floors on each fiber, is bounded by evaluating the tail at the Nat ceiling of the average.

The ceiling is needed: the corresponding bound with the floor of the average fails in general. -/
lemma _root_.Slice.UniqueTester.avgMinTail_Jensen_ceiling
  (hr : r ≤ n) (m : ℕ)
  (T : Slice n (r - 1) → ℝ) (hT : ∀ F, 0 ≤ T F)
  [Nonempty (Slice n (r - 1))] :
  avg (fun F => avgMinTail n r m hr ⌊T F⌋₊)
  ≤ avgMinTail n r m hr ⌈avg (fun F => T F)⌉₊ := by
  classical
  let F0 : Slice n (r - 1) := avgMinTail_refFiber n r hr
  have h_expand :
      ∀ F, avgMinTail n r m hr ⌊T F⌋₊
          = (∑ A ∈ blocks n m,
               (min ⌊T F⌋₊ ((A \ F0.1).card) : ℝ)) / (Nat.choose n m : ℝ) := by
    intro F
    simpa using
      (sum_min_div_eq_avgMinTail (n:=n) (r:=m) (m:=r) (hm_bound:=hr)
        (T:=⌊T F⌋₊) (F:=F0)).symm
  have hLHS :
      avg (fun F => avgMinTail n r m hr ⌊T F⌋₊)
      =
      (∑ A ∈ blocks n m,
         avg (fun F => (min ⌊T F⌋₊ ((A \ F0.1).card) : ℝ)))
      / (Nat.choose n m : ℝ) := by
    unfold avg
    simp only [h_expand, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [div_div]
    apply Finset.sum_congr rfl
    intro x _
    ring

  -- for each block `A`: `avg_F min(⌊T(F)⌋, K_A) ≤ min(avg_F ⌊T(F)⌋, K_A)`
  have h_eachA :
      ∀ A ∈ blocks n m,
        avg (fun F => (min ⌊T F⌋₊ ((A \ F0.1).card) : ℝ))
        ≤ min (avg (fun F => (⌊T F⌋₊ : ℝ)))
               ((A \ F0.1).card : ℝ) := by
    intro A hA
    simpa using
      (avg_min_le_min_avg (T := fun F => (⌊T F⌋₊ : ℝ))
                          (k := ((A \ F0.1).card : ℝ)))

  -- sum over all blocks and divide by `choose n m`
  have h_sumA :
      (∑ A ∈ blocks n m,
         avg (fun F => (min ⌊T F⌋₊ ((A \ F0.1).card) : ℝ)))
      ≤
      (∑ A ∈ blocks n m,
         min (avg (fun F => (⌊T F⌋₊ : ℝ)))
             ((A \ F0.1).card : ℝ)) := by
    exact Finset.sum_le_sum (by intro A hA; exact h_eachA A hA)

  -- upgrade `min(avg ⌊T⌋, K_A)` to `min(⌈avg T⌉, K_A)` using `avg_floor_le_natCeil_avg`
  have h_promote :
      (∑ A ∈ blocks n m,
         min (avg (fun F => (⌊T F⌋₊ : ℝ)))
             ((A \ F0.1).card : ℝ))
      ≤
      (∑ A ∈ blocks n m,
         (min ⌈avg (fun F => T F)⌉₊ ((A \ F0.1).card) : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro A hA
    have hbase :
        avg (fun F => (⌊T F⌋₊ : ℝ))
        ≤ (⌈avg (fun F => T F)⌉₊ : ℝ) :=
      avg_floor_le_natCeil_avg (W := T) hT
    exact min_le_min hbase (le_rfl)

  have h_tail :
      (∑ A ∈ blocks n m,
         avg (fun F => (min ⌊T F⌋₊ ((A \ F0.1).card) : ℝ)))
      / (Nat.choose n m : ℝ)
      ≤
      (∑ A ∈ blocks n m,
         (min ⌈avg (fun F => T F)⌉₊ ((A \ F0.1).card) : ℝ))
      / (Nat.choose n m : ℝ) := by
    exact div_le_div_of_nonneg_right (h_sumA.trans h_promote)
      (by exact_mod_cast (Nat.zero_le (Nat.choose n m)))

  have h_rhs :
      (∑ A ∈ blocks n m,
         (min ⌈avg (fun F => T F)⌉₊ ((A \ F0.1).card) : ℝ))
      / (Nat.choose n m : ℝ)
      =
      avgMinTail n r m hr ⌈avg (fun F => T F)⌉₊ := by
    simpa using
      (sum_min_div_eq_avgMinTail (n:=n) (r:=m) (m:=r)
        (hm_bound:=hr) (T:=⌈avg (fun F => T F)⌉₊) (F:=F0))

  simpa [hLHS, h_rhs]

/-- Pulling a left constant out of an average: `avg (c * f) = c * avg f`. -/
lemma _root_.Probability.avg_const_mul [Fintype α] (f : α → ℝ) (c : ℝ) :
  avg (fun x : α => c * f x) = c * avg f := by
  classical
  unfold avg
  have hsum : (∑ x : α, c * f x) = (∑ x : α, f x) * c := by
    have : (∑ x : α, c * f x) = (∑ x : α, f x * c) := by
      refine Finset.sum_congr rfl ?_
      intro x _; ring
    rw [this, Finset.sum_mul]
  calc
    (∑ x : α, c * f x) / (Fintype.card α : ℝ)
        = ((∑ x : α, f x) * c) / (Fintype.card α : ℝ) := by simp [hsum]
    _ = c * ((∑ x : α, f x) / (Fintype.card α : ℝ)) := by
          ring
    _ = c * avg f := rfl

/-- Divide by a constant under the average (no nonzero hypothesis needed). -/
lemma _root_.Slice.UniqueTester.avg_div_const [Fintype α] (f : α → ℝ) (b : ℝ) :
  avg (fun x : α => f x / b) = avg f / b := by
  classical
  simp only [avg, Finset.sum_div, div_div, mul_comm b]

/-- Combine the previous two: `avg (c * (f/b)) = (c/b) * avg f`. -/
lemma _root_.Slice.UniqueTester.avg_const_mul_div [Fintype α] (f : α → ℝ) (c b : ℝ) :
  avg (fun x : α => c * (f x / b)) = (c / b) * avg f := by
  classical
  calc
    avg (fun x : α => c * (f x / b))
        = c * avg (fun x : α => f x / b) := by
            rw [avg_const_mul]
    _ = c * (avg f / b) := by
            rw [avg_div_const]
    _ = (c / b) * avg f := by
          field_simp

lemma _root_.Slice.UniqueTester.avg_const_mul_cancel_div
  [Fintype α] (f : α → ℝ) {N c : ℝ} (hN : N ≠ 0) :
  avg (fun x : α => c * N * (f x / N)) = c * avg f := by
  classical
  have hfun : (fun x : α => c * N * (f x / N)) = (fun x : α => c * f x) := by
    funext x
    have : c * N * (f x / N) = c * ((f x / N) * N) := by ring
    have hcancel :
        (f x / N) * N = f x := by
      field_simp
    simp [this, hcancel]
  simpa [hfun] using avg_const_mul (α := α) (f := f) c

/-- Average is monotone with respect to pointwise inequalities. -/
lemma _root_.Probability.avg_le_of_pointwise {α : Type*} [Fintype α] [Nonempty α]
  (f g : α → ℝ) (h : ∀ i, f i ≤ g i) :
  avg f ≤ avg g := by
  unfold avg
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
  exact Finset.sum_le_sum (fun i _ => h i)

/-- Sum of constant over finset equals card times constant. -/
lemma _root_.Slice.UniqueTester.sum_const_over_finset {α : Type*} (s : Finset α) (c : ℝ) :
  ∑ _a ∈ s, c = (s.card : ℝ) * c := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- When summing a constant over a finset and dividing by its cardinality, we get the constant back. -/
lemma _root_.Slice.UniqueTester.sum_const_div_card {α : Type*} (s : Finset α) (c : ℝ) (hs : s.card ≠ 0) :
  (∑ _a ∈ s, c) / (s.card : ℝ) = c := by
  rw [sum_const_over_finset, mul_div_cancel_left₀]
  exact_mod_cast hs

/-- Summing a constant over a `Fintype` and dividing by its cardinality yields the constant. -/
lemma _root_.Slice.UniqueTester.sum_const_div_fintype_card {α : Type*} [Fintype α] (c : ℝ) (hs : Fintype.card α ≠ 0) :
  (∑ _a : α, c) / (Fintype.card α : ℝ) = c := by
  have : (∑ _a : α, c) = (Fintype.card α : ℝ) * c := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [this]
  exact mul_div_cancel_left₀ c (by exact_mod_cast hs)

/-- Sum interchange: if `avg_i f_i(a) ≤ g_a` for each `a ∈ s`, then
`avg_i ((∑_{a ∈ s} f_i(a)) / c) ≤ (∑_{a ∈ s} g_a) / c` for `c > 0`. -/
lemma _root_.Slice.UniqueTester.avg_sum_div_le_sum_div_of_pointwise
  {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
  (s : Finset α) (f : ι → α → ℝ) (g : α → ℝ) (c : ℝ)
  (hc : 0 < c)
  (h : ∀ a ∈ s, avg (fun i => f i a) ≤ g a) :
  avg (fun i => (∑ a ∈ s, f i a) / c) ≤ (∑ a ∈ s, g a) / c := by
  unfold avg
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_step1 : (∑ i : ι, (∑ a ∈ s, f i a) / c) / (Fintype.card ι : ℝ) =
      (∑ i : ι, ∑ a ∈ s, f i a) / (c * (Fintype.card ι : ℝ)) := by
    calc (∑ i : ι, (∑ a ∈ s, f i a) / c) / (Fintype.card ι : ℝ)
        = (∑ i : ι, (∑ a ∈ s, f i a) / (c * (Fintype.card ι : ℝ))) := by
            rw [Finset.sum_div]
            congr 1
            ext1 i
            rw [div_div]
      _ = (∑ i : ι, ∑ a ∈ s, f i a) / (c * (Fintype.card ι : ℝ)) := by
            rw [← Finset.sum_div]
  rw [h_step1]
  -- exchange the two sums
  have h_step2 : (∑ i : ι, ∑ a ∈ s, f i a) / (c * (Fintype.card ι : ℝ)) =
      (∑ a ∈ s, ∑ i : ι, f i a) / (c * (Fintype.card ι : ℝ)) := by
    congr 1
    exact Finset.sum_comm
  rw [h_step2]
  have h_bound : ∀ a ∈ s, (∑ i : ι, f i a) ≤ (Fintype.card ι : ℝ) * g a := by
    intro a ha
    have := h a ha
    unfold avg at this
    calc (∑ i : ι, f i a)
        = (∑ i : ι, f i a) / (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hcard_pos)]
      _ ≤ g a * (Fintype.card ι : ℝ) := by
            exact mul_le_mul_of_nonneg_right this (by exact_mod_cast Nat.zero_le _)
      _ = (Fintype.card ι : ℝ) * g a := by ring
  calc (∑ a ∈ s, ∑ i : ι, f i a) / (c * (Fintype.card ι : ℝ))
      ≤ (∑ a ∈ s, (Fintype.card ι : ℝ) * g a) / (c * (Fintype.card ι : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum (fun a ha => h_bound a ha)
    _ = ((Fintype.card ι : ℝ) * (∑ a ∈ s, g a)) / (c * (Fintype.card ι : ℝ)) := by
        congr 1
        simp only [Finset.mul_sum]
    _ = (∑ a ∈ s, g a) / c := by
        have h1 : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
        have h2 : c ≠ 0 := ne_of_gt hc
        calc ((Fintype.card ι : ℝ) * (∑ a ∈ s, g a)) / (c * (Fintype.card ι : ℝ))
            = ((Fintype.card ι : ℝ) * (∑ a ∈ s, g a)) / ((Fintype.card ι : ℝ) * c) := by ring_nf
          _ = (∑ a ∈ s, g a) / c := by rw [mul_div_mul_left _ _ h1]

/-- The fiber average of the block-averaged tail `∑_A min(T(F), |A \ F0|) / C(n, m)` is at most
the average of `T`, since `min` is at most its first argument. -/
lemma _root_.Slice.UniqueTester.avg_min_le_avg_first
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (m : ℕ) (hmn : m ≤ n)
  (F0 : Slice n (r - 1)) :
  avg (fun F : Slice n (r - 1) =>
    (∑ A ∈ blocks n m,
       (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
    / (Nat.choose n m : ℝ))
  ≤
  (∑ _ ∈ blocks n m,
    avg (fun F => (fiberCount hr U F : ℝ)))
  / (Nat.choose n m : ℝ) := by
  have h_pointwise : ∀ F : Slice n (r - 1),
      (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
      / (Nat.choose n m : ℝ)
      ≤
      (∑ A ∈ blocks n m, (fiberCount hr U F : ℝ))
      / (Nat.choose n m : ℝ) := by
    intro F
    apply div_le_div_of_nonneg_right _ (by exact_mod_cast (Nat.zero_le _))
    apply Finset.sum_le_sum
    intro _ _
    exact_mod_cast (min_le_left _ _)
  have h_blocks_card : (blocks n m).card = Nat.choose n m := card_blocks
  have h_rhs_rewrite :
      (∑ A ∈ blocks n m, avg (fun F => (fiberCount hr U F : ℝ)))
      / (Nat.choose n m : ℝ)
    = avg (fun F => (fiberCount hr U F : ℝ)) := by
    have : (∑ A ∈ blocks n m, avg (fun F => (fiberCount hr U F : ℝ)))
        = ((blocks n m).card : ℝ) * avg (fun F => (fiberCount hr U F : ℝ)) := by
      rw [sum_const_over_finset]
    rw [this, h_blocks_card]
    have h_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast (Nat.choose_pos hmn)
    field_simp [h_pos.ne']
  rw [h_rhs_rewrite]
  have := slice_r_minus_one_nonempty (le_of_lt hrn)
  apply avg_le_of_pointwise
  intro F
  calc
    (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
        / (Nat.choose n m : ℝ)
      ≤ (∑ A ∈ blocks n m, (fiberCount hr U F : ℝ))
        / (Nat.choose n m : ℝ) := h_pointwise F
    _ = ((blocks n m).card : ℝ) * (fiberCount hr U F : ℝ)
        / (Nat.choose n m : ℝ) := by
      rw [sum_const_over_finset]
    _ = (fiberCount hr U F : ℝ) := by
      rw [h_blocks_card]
      have h_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast (Nat.choose_pos hmn)
      field_simp [h_pos.ne']

/-- The fiber average of the block-averaged tail `∑_A min(T(F), |A \ F0|) / C(n, m)` is at most
the block average of `|A \ F0|`, since `min` is at most its second argument. -/
lemma _root_.Slice.UniqueTester.avg_min_le_second
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (m : ℕ) (hmn : m ≤ n)
  (F0 : Slice n (r - 1)) :
  avg (fun F : Slice n (r - 1) =>
    (∑ A ∈ blocks n m,
       (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
    / (Nat.choose n m : ℝ))
  ≤
  (∑ A ∈ blocks n m, ((A \ F0.1).card : ℝ)) / (Nat.choose n m : ℝ) := by
  unfold avg
  have hcard_pos : (0 : ℝ) < (Fintype.card (Slice n (r - 1)) : ℝ) :=
    slice_r_minus_one_card_pos (le_of_lt hrn)
  have hchoose_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := by
    exact_mod_cast (Nat.choose_pos hmn)
  have h_step1 : (∑ F, (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / (Nat.choose n m : ℝ)) /
        (Fintype.card (Slice n (r - 1)) : ℝ) =
      (∑ F, ∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
    calc (∑ F, (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / (Nat.choose n m : ℝ)) /
           (Fintype.card (Slice n (r - 1)) : ℝ)
        = (∑ F, (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ))) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [div_div]
      _ = (∑ F, ∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
            ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
            rw [← Finset.sum_div]
  have h_step2 : (∑ F, ∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) =
      (∑ A ∈ blocks n m, ∑ F : Slice n (r - 1), (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
    congr 1
    exact Finset.sum_comm
  have h_step3 : (∑ A ∈ blocks n m, ∑ F : Slice n (r - 1), (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) ≤
      (∑ A ∈ blocks n m, ∑ F : Slice n (r - 1), ((A \ F0.1).card : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun A _ => ?_
    refine Finset.sum_le_sum fun F _ => ?_
    exact_mod_cast (min_le_right _ _)
  have h_step4 : (∑ A ∈ blocks n m, ∑ F : Slice n (r - 1), ((A \ F0.1).card : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) =
      (∑ A ∈ blocks n m, ((A \ F0.1).card : ℝ)) / (Nat.choose n m : ℝ) := by
    have : ∀ A, ∑ F : Slice n (r - 1), ((A \ F0.1).card : ℝ) = (Fintype.card (Slice n (r - 1)) : ℝ) * ((A \ F0.1).card : ℝ) := by
      intro A
      rw [Finset.sum_const, Finset.card_univ]
      simp
    simp_rw [this]
    rw [← Finset.mul_sum]
    rw [mul_comm (Nat.choose n m : ℝ) (Fintype.card (Slice n (r - 1)) : ℝ)]
    rw [mul_div_mul_left _ _ hcard_pos.ne']
  calc (∑ F, (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / (Nat.choose n m : ℝ)) /
        (Fintype.card (Slice n (r - 1)) : ℝ)
      = (∑ F, ∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := h_step1
    _ = (∑ A ∈ blocks n m, ∑ F : Slice n (r - 1), (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := h_step2
    _ ≤ (∑ A ∈ blocks n m, ∑ F : Slice n (r - 1), ((A \ F0.1).card : ℝ)) /
        ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := h_step3
    _ = (∑ A ∈ blocks n m, ((A \ F0.1).card : ℝ)) / (Nat.choose n m : ℝ) := h_step4

/-- Jensen-type inequality for `avgMinTail` with ceiling: if the fiber thresholds average to
`μ N`, the fiber average of the block-averaged tail is at most `avgMinTail` at `⌈μ N⌉`.  The proof
combines `avg(min) ≤ min(avg)` with the monotonicity of `min` in its first argument. -/
lemma _root_.Slice.UniqueTester.jensen_for_avgMinTail_ceiling
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (μ : ℝ) (m : ℕ) (N : ℕ)
  (F0 : Slice n (r - 1))
  (hTavg : avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)) = μ * (N : ℝ)) :
  avg (fun F =>
    (∑ A ∈ blocks n m,
       (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
    / (Nat.choose n m : ℝ))
  ≤
  avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
  -- for each block, `avg(min) ≤ min(avg U, K)`
  have h_min_avg :
    avg (fun F =>
      (∑ A ∈ blocks n m,
         (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
      / (Nat.choose n m : ℝ))
    ≤
    (∑ A ∈ blocks n m,
      min (avg (fun F => (fiberCount hr U F : ℝ)))
          ((A \ F0.1).card : ℝ))
    / (Nat.choose n m : ℝ) := by
    have hpt :
      ∀ A, (avg (fun F =>
        (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)))
      ≤
      min (avg (fun F => (fiberCount hr U F : ℝ)))
          ((A \ F0.1).card : ℝ) := by
      intro A
      apply le_min
      · unfold avg
        have : (∑ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
               ≤ (∑ F, (fiberCount hr U F : ℝ)) := by
          apply Finset.sum_le_sum
          intro F _
          exact_mod_cast (min_le_left _ _)
        have hpos : (0 : ℝ) ≤ (Fintype.card (Slice n (r - 1)) : ℝ) := by exact_mod_cast Nat.zero_le _
        exact div_le_div_of_nonneg_right this hpos
      · have : (∑ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
                ≤ (Fintype.card (Slice n (r - 1)) : ℝ) * ((A \ F0.1).card : ℝ) := by
          have hpt' :
            ∀ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)
                 ≤ ((A \ F0.1).card : ℝ) := by
            intro _; exact_mod_cast (min_le_right _ _)
          calc
            (∑ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
                ≤ (∑ F, ((A \ F0.1).card : ℝ)) := by
                      exact Finset.sum_le_sum (by intro _ _; exact hpt' _)
            _ = (Fintype.card (Slice n (r - 1)) : ℝ) * ((A \ F0.1).card : ℝ) := by
                      simp
        unfold avg
        have hpos : (0 : ℝ) < (Fintype.card (Slice n (r - 1)) : ℝ) :=
          slice_r_minus_one_card_pos (le_of_lt hrn)
        calc (∑ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / (Fintype.card (Slice n (r - 1)) : ℝ)
            ≤ ((Fintype.card (Slice n (r - 1)) : ℝ) * ((A \ F0.1).card : ℝ)) / (Fintype.card (Slice n (r - 1)) : ℝ) := by
              exact div_le_div_of_nonneg_right this hpos.le
          _ = ((A \ F0.1).card : ℝ) := by
              field_simp
    unfold avg
    calc (∑ F, (∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / (Nat.choose n m : ℝ)) /
           (Fintype.card (Slice n (r - 1)) : ℝ)
        = (∑ F, ∑ A ∈ blocks n m, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
           ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
            simp only [Finset.sum_div, div_div]
      _ = (∑ A ∈ blocks n m, ∑ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) /
           ((Nat.choose n m : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
            congr 1
            exact Finset.sum_comm
      _ = (∑ A ∈ blocks n m, (∑ F, (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ)) / (Fintype.card (Slice n (r - 1)) : ℝ)) /
           (Nat.choose n m : ℝ) := by
            rw [← Finset.sum_div]
            rw [div_div, mul_comm]
      _ ≤ (∑ A ∈ blocks n m, min (avg (fun F => (fiberCount hr U F : ℝ))) ((A \ F0.1).card : ℝ)) /
           (Nat.choose n m : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by exact_mod_cast Nat.zero_le _)
            exact Finset.sum_le_sum (by intro A _; exact hpt A)

  -- upgrade `min(avg T, K_A)` to `min(⌈avg T⌉, K_A)` by monotonicity in the first argument
  have hceil :
    (∑ A ∈ blocks n m,
      min (avg (fun F => (fiberCount hr U F : ℝ))) ((A \ F0.1).card : ℝ))
    ≤
    (∑ A ∈ blocks n m,
      (min ⌈μ * (N : ℝ)⌉₊ ((A \ F0.1).card) : ℝ)) := by
    have hpt :
      ∀ A, min (avg (fun F => (fiberCount hr U F : ℝ)))
                 ((A \ F0.1).card : ℝ)
          ≤ (min ⌈μ * (N : ℝ)⌉₊ ((A \ F0.1).card) : ℝ) := by
      intro A
      have : (avg (fun F => (fiberCount hr U F : ℝ)))
             ≤ (⌈μ * (N : ℝ)⌉₊ : ℝ) := by
        have := Nat.ceil_le.mp (le_refl (⌈μ * (N : ℝ)⌉₊))
        simpa [hTavg] using this
      exact min_le_min_right _ this
    exact Finset.sum_le_sum (by intro _ _; exact hpt _)

  -- the right-hand side is `avgMinTail` at `⌈μN⌉` (`sum_min_div_eq_avgMinTail`)
  have h_right :
    (∑ A ∈ blocks n m,
      min (avg (fun F => (fiberCount hr U F : ℝ))) ((A \ F0.1).card : ℝ))
    / (Nat.choose n m : ℝ)
    ≤
    avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
    have : (∑ A ∈ blocks n m, (min ⌈μ * (N : ℝ)⌉₊ ((A \ F0.1).card) : ℝ))
            / (Nat.choose n m : ℝ)
            = avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
      simpa using
        (sum_min_div_eq_avgMinTail (n:=n) (r:=m) (m:=r)
          (hm_bound:=by exact le_of_lt hrn) (T:=⌈μ * (N : ℝ)⌉₊) (F:=F0))
    calc
      (∑ A ∈ blocks n m, min (avg (fun F => (fiberCount hr U F : ℝ))) ((A \ F0.1).card : ℝ))
        / (Nat.choose n m : ℝ)
      ≤ (∑ A ∈ blocks n m, (min ⌈μ * (N : ℝ)⌉₊ ((A \ F0.1).card) : ℝ))
        / (Nat.choose n m : ℝ) := by
          apply div_le_div_of_nonneg_right hceil (by exact_mod_cast Nat.zero_le _)
      _ = avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := this

  exact h_min_avg.trans h_right

/-- Two-sided estimate ("master sandwich") for the global average of `Ξ`: it lies between the
linear term `(m (r-1) / n) · μ N` and that term plus the tail evaluated at `⌈μ N⌉`. -/
lemma _root_.Slice.UniqueTester.master_sandwich_for_Xi_ceiling
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n)
  (N : ℕ) (hN : N = n - r + 1) :
  ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
  ≤
  (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
   * (∑ F : Slice n (r - 1),
        (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)))
  ∧
  (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
   * (∑ F : Slice n (r - 1),
        (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)))
  ≤ ( (m : ℝ) * (r - 1 : ℝ) / (n : ℝ) ) * (μ * (N : ℝ))
    + avgMinTail n r m (by exact le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
  classical
  -- expand the global average of `Ξ` via `avg_over_blocks_Xi`
  have hXi :
    (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
     * (∑ F : Slice n (r - 1),
          (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)))
    =
    avg (fun F : Slice n (r - 1) =>
      ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
        (fiberCount hr U F : ℝ)
      +
      avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := by
    unfold avg
    rw [mul_div_right_comm, one_div, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro F _
    have h := avg_over_blocks_Xi U hr F m hm_pos hmn (le_of_lt hrn)
    calc (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)
        = ↑m * ↑(r - 1) / ↑n * (fiberCount hr U F : ℝ) +
          avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F) := h
      _ = ↑m / ↑n * ↑(r - 1) * (fiberCount hr U F : ℝ) +
          avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F) := by ring

  -- lower bound: drop the nonnegative tail and use `mean_threshold_identity`
  have hμT :
    μ = avg (fun F : Slice n (r - 1) =>
      (fiberCount hr U F : ℝ) / (N : ℝ)) := by
    simpa [hμ, hN] using
      (mean_threshold_identity hr (by exact le_of_lt hrn)
                               U N hN)
  have h_lower :
    ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
    ≤
    avg (fun F : Slice n (r - 1) =>
      ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
        (fiberCount hr U F : ℝ)
      +
      avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := by
    have hdrop :
      avg (fun F : Slice n (r - 1) =>
        ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
          (fiberCount hr U F : ℝ))
      ≤
      avg (fun F : Slice n (r - 1) =>
        ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
          (fiberCount hr U F : ℝ)
        +
        avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := by
      unfold avg
      apply div_le_div_of_nonneg_right _ (by exact_mod_cast (Nat.zero_le _))
      apply Finset.sum_le_sum
      intro F _
      exact le_add_of_nonneg_right (by
        unfold avgMinTail
        apply div_nonneg
        · exact Finset.sum_nonneg (by intro _ _; exact_mod_cast Nat.zero_le _)
        · exact_mod_cast Nat.zero_le _)
    have hcard_pos : (0 : ℝ) < (Fintype.card (Slice n (r - 1)) : ℝ) :=
      slice_r_minus_one_card_pos (le_of_lt hrn)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      N_pos_of_r_lt_n hrn hN
    calc
      ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
          = ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (N : ℝ) * μ := by ring
      _ = ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (N : ℝ)
            * avg (fun F => (fiberCount hr U F : ℝ) / (N : ℝ)) := by
            simp [hμT]
      _ = ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) *
           avg (fun F => (fiberCount hr U F : ℝ)) := by
            have hN_ne : (N : ℝ) ≠ 0 := by
              have : 0 < (N : ℝ) := by
                rw [hN]
                have : 0 < n - r + 1 := by
                  have : r ≤ n := le_of_lt hrn; omega
                exact_mod_cast this
              exact this.ne'
            rw [← avg_const_mul (α := Slice n (r - 1))
                (c := ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (N : ℝ))
                (f := fun F => (fiberCount hr U F : ℝ) / (N : ℝ))]
            rw [avg_const_mul_cancel_div
              (α := Slice n (r - 1))
              (f := fun F => (fiberCount hr U F : ℝ))
              (N := (N : ℝ))
              (c := ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)))
              hN_ne]
      _ ≤ avg (fun F =>
            ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) *
              (fiberCount hr U F : ℝ)
            + avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := by
            rw [← avg_const_mul (α := Slice n (r - 1))
              (c := ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)))
              (f := fun F => (fiberCount hr U F : ℝ))]
            exact hdrop

  -- upper bound for the tail: average of the minimum ≤ minimum of the averages, then the ceiling
  have hTavg :
    avg (fun F : Slice n (r - 1) =>
      (fiberCount hr U F : ℝ)) = μ * (N : ℝ) :=
    avg_fiberCount_eq_mean_times_N hr hrn U μ hμ N hN

  have h_upper_tail :
    avg (fun F : Slice n (r - 1) =>
      avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F))
    ≤
    avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
    let F0 : Slice n (r - 1) := avgMinTail_refFiber n r (le_of_lt hrn)
    have h_rewrite :
      ∀ F : Slice n (r - 1),
        avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)
          =
        (∑ A ∈ blocks n m,
           (min (fiberCount hr U F) ((A \ F0.1).card) : ℝ))
        / (Nat.choose n m : ℝ) := by
      intro F
      simpa using
        (sum_min_div_eq_avgMinTail (n:=n) (r:=m) (m:=r)
           (hm_bound:=by exact le_of_lt hrn)
           (T:=fiberCount hr U F) (F:=F0)).symm
    simp_rw [h_rewrite]
    exact jensen_for_avgMinTail_ceiling hr hrn U μ m N F0 hTavg

  -- combine the lower and upper bounds
  constructor
  · calc ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
        ≤ avg (fun F : Slice n (r - 1) =>
            ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
              (fiberCount hr U F : ℝ)
            +
            avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := h_lower
      _ = (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
           * (∑ F : Slice n (r - 1),
                (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ))) := hXi.symm
  · have :
      avg (fun F : Slice n (r - 1) =>
        ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
          (fiberCount hr U F : ℝ)
        +
        avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F))
      ≤ ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
        + avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
      have hlin :
        avg (fun F =>
          ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) *
            (fiberCount hr U F : ℝ))
        = ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) := by
        calc avg (fun F => ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (fiberCount hr U F : ℝ))
            = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * avg (fun F => (fiberCount hr U F : ℝ)) := by
              exact avg_const_mul (c := ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ))
                                  (f := fun F => (fiberCount hr U F : ℝ))
          _ = ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (μ * (N : ℝ)) := by
              rw [hTavg]
      calc avg (fun F => ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (fiberCount hr U F : ℝ)
                        + avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F))
          = avg (fun F => ((m : ℝ) * ((r - 1 : ℕ) : ℝ)) / (n : ℝ) * (fiberCount hr U F : ℝ))
            + avg (fun F => avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := by
              unfold avg
              rw [← add_div]
              congr 1
              exact Finset.sum_add_distrib
        _ = ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
            + avg (fun F => avgMinTail n r m (le_of_lt hrn) (fiberCount hr U F)) := by
              rw [hlin]
        _ ≤ ((m : ℝ) * ((r - 1 : ℕ) : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
            + avgMinTail n r m (le_of_lt hrn) ⌈μ * (N : ℝ)⌉₊ := by
              gcongr
    rw [hXi]
    convert this using 1
    congr 1
    have hr_pos : 1 ≤ r := Nat.one_le_of_lt hr
    norm_cast

/-- Nested division simplification: `(1/a) * ((1/(a*b)) * X / c) = X / (a² * b * c)`. -/
lemma _root_.Slice.UniqueTester.nested_div_simplify (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (X : ℝ) :
  (1 / a) * ((1 / (a * b)) * X / c) = X / (a^2 * b * c) := by
  field_simp

/-- Coefficient bound: if `r² (n-r+1) m ≥ n²`, then `1/(θ² N m) ≤ 1`, for `θ = r/n` and
`N = n-r+1`; the hypothesis is `θ² N m ≥ 1`. -/
lemma _root_.Slice.UniqueTester.coeff_bound_from_hypothesis
  (hr : 0 < r) (hrn : r < n)
  (m : ℕ) (hm_pos : 0 < m)
  (hcoeff : r ^ 2 * (n - r + 1) * m ≥ n ^ 2)
  (N : ℕ) (hN : N = n - r + 1)
  (θ : ℝ) (hθ : θ = (r : ℝ) / (n : ℝ)) :
  1 / (θ^2 * ↑N * ↑m) ≤ 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_trans hr hrn)
  have hN_pos : 0 < (N : ℝ) := by
    rw [hN]
    exact N_pos_of_r_lt_n hrn rfl
  have hm_pos_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hθ_pos : 0 < θ := by
    rw [hθ]
    exact div_pos hr_pos hn_pos
  have hθ_sq_pos : 0 < θ^2 := sq_pos_of_pos hθ_pos
  have h_prod_pos : 0 < θ^2 * ↑N * ↑m := by
    apply mul_pos
    apply mul_pos hθ_sq_pos hN_pos
    exact hm_pos_real
  rw [div_le_one h_prod_pos]
  have hn_sq_pos : 0 < (n : ℝ)^2 := sq_pos_of_pos hn_pos
  calc (1 : ℝ)
      = (n : ℝ)^2 / (n : ℝ)^2 := by field_simp
    _ ≤ (r : ℝ)^2 * ↑(n - r + 1) * ↑m / (n : ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn_sq_pos)
        exact_mod_cast hcoeff
    _ = ((r : ℝ) / n)^2 * ↑(n - r + 1) * ↑m := by field_simp
    _ = θ^2 * ↑N * ↑m := by simp only [hθ, hN]
