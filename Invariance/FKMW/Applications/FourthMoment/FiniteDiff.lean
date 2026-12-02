import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite differences of level polynomials

Arithmetic input for the low-degree fourth-moment bound on the slice
(`slice_fourth_moment_uniform`).

If `L : ℕ → ℝ` is (on the relevant nodes) a linear combination of descending factorials
`k ↦ k.descFactorial m` with `m < N`, then its `N`-th finite difference with any step `s`
vanishes:  `∑_{j ≤ N} (-1)^(N-j) C(N,j) L(r + j s) = 0` (`sum_fd_descFactorial`). If moreover
`L ≥ 0`, isolating the `j = 0` term gives `L r ≤ ∑_{1 ≤ j ≤ N} C(N,j) L(r + j s)`
(`le_sum_choose_of_fd`), and averaging over the step `s ∈ [1, S]` against weights `b ≥ β` on
`(r, r + N S]` gives `S β L r ≤ 2^N ∑_k b k L k` (`mul_le_of_fd_avg`).
-/

namespace Invariance.FKMW

section

namespace Applications

namespace FourthMoment

open Finset Polynomial

/-- The `N`-th finite difference (step `s`, base `r`) of `k ↦ k.descFactorial m` vanishes when
`m < N`. -/
lemma sum_fd_descFactorial {N m : ℕ} (hm : m < N) (r s : ℕ) :
    ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) *
      (((r + j * s).descFactorial m : ℕ) : ℝ) = 0 := by
  set P : ℝ[X] := (descPochhammer ℝ m).comp (C (r : ℝ) + C (s : ℝ) * X) with hP
  have hlin : (C (r : ℝ) + C (s : ℝ) * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    simp only [natDegree_C, zero_le, max_le_iff, true_and]
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hdeg : P.natDegree < N := by
    refine lt_of_le_of_lt ?_ hm
    rw [hP, natDegree_comp, descPochhammer_natDegree]
    calc m * (C (r : ℝ) + C (s : ℝ) * X).natDegree ≤ m * 1 := Nat.mul_le_mul_left _ hlin
      _ = m := mul_one m
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  refine Eq.trans ?_ h0
  refine sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul]
  push_cast
  congr 1
  rw [hP, eval_comp]
  have : eval (0 + j • (1 : ℝ)) (C (r : ℝ) + C (s : ℝ) * X) = ((r + j * s : ℕ) : ℝ) := by
    simp only [nsmul_eq_mul, mul_one, zero_add, eval_add, eval_C, eval_mul, eval_X]
    push_cast; ring
  rw [this, descPochhammer_eval_eq_descFactorial]

/-- If the `N`-th finite difference of `L` (step `s`, base `r`) vanishes and `L ≥ 0` at the
nodes `r + j s`, `1 ≤ j ≤ N`, then `L r ≤ ∑_{1 ≤ j ≤ N} C(N,j) L(r + j s)`. -/
lemma le_sum_choose_of_fd {N : ℕ} {L : ℕ → ℝ} {r s : ℕ}
    (hfd : ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) * L (r + j * s) = 0)
    (hL : ∀ j ∈ range N, 0 ≤ L (r + (j + 1) * s)) :
    L r ≤ ∑ j ∈ range N, (N.choose (j + 1) : ℝ) * L (r + (j + 1) * s) := by
  rw [sum_range_succ'] at hfd
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, zero_mul, add_zero, Nat.sub_zero]
    at hfd
  have habs : |L r| = |∑ j ∈ range N, ((-1 : ℝ) ^ (N - (j + 1)) * (N.choose (j + 1) : ℝ)) *
      L (r + (j + 1) * s)| := by
    have e : (-1 : ℝ) ^ N * L r = -∑ j ∈ range N, ((-1 : ℝ) ^ (N - (j + 1)) *
        (N.choose (j + 1) : ℝ)) * L (r + (j + 1) * s) := by linarith
    have e2 := congrArg abs e
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg] at e2
    exact e2
  refine (le_abs_self _).trans ?_
  rw [habs]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun j hj => ?_
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hL j hj),
    Nat.abs_cast]

lemma sum_range_choose_succ_le (N : ℕ) :
    ∑ j ∈ range N, (N.choose (j + 1) : ℝ) ≤ 2 ^ N := by
  have h := Nat.sum_range_choose N
  have h' : ∑ j ∈ range (N + 1), (N.choose j : ℝ) = 2 ^ N := by exact_mod_cast h
  rw [sum_range_succ'] at h'
  simp only [Nat.choose_zero_right, Nat.cast_one] at h'
  linarith

/-- **Averaged finite-difference bound.** If the `N`-th finite difference of `L` at base `r`
vanishes for every step `s ∈ [1, S]`, `L, b ≥ 0` on `[0, n]`, `b ≥ β > 0` on `(r, r + N S]` and
`r + N S ≤ n`, then `S β L r ≤ 2^N ∑_{k ≤ n} b k L k`. -/
lemma mul_le_of_fd_avg {N n r S : ℕ} {L b : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hfd : ∀ s ∈ Icc 1 S,
      ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) * L (r + j * s) = 0)
    (hL : ∀ k, k ≤ n → 0 ≤ L k) (hb : ∀ k, k ≤ n → 0 ≤ b k)
    (hβb : ∀ k, r < k → k ≤ r + N * S → β ≤ b k) (hn : r + N * S ≤ n) :
    (S : ℝ) * β * L r ≤ 2 ^ N * ∑ k ∈ range (n + 1), b k * L k := by
  set M : ℝ := ∑ k ∈ range (n + 1), b k * L k with hM
  have hM0 : 0 ≤ M := sum_nonneg fun k hk =>
    mul_nonneg (hb k (Nat.lt_succ_iff.1 (mem_range.1 hk))) (hL k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  -- node bounds
  have hnode : ∀ s ∈ Icc 1 S, ∀ j ∈ range N, r < r + (j + 1) * s ∧ r + (j + 1) * s ≤ r + N * S := by
    intro s hs j hj
    rw [mem_Icc] at hs
    rw [mem_range] at hj
    constructor
    · have : 1 ≤ (j + 1) * s := Nat.one_le_iff_ne_zero.2 (by
        apply Nat.mul_ne_zero <;> omega)
      omega
    · have : (j + 1) * s ≤ N * S := Nat.mul_le_mul (by omega) hs.2
      omega
  have hstep : ∀ s ∈ Icc 1 S, β * L r ≤
      ∑ j ∈ range N, (N.choose (j + 1) : ℝ) * (b (r + (j + 1) * s) * L (r + (j + 1) * s)) := by
    intro s hs
    have h1 := le_sum_choose_of_fd (hfd s hs) (fun j hj =>
      hL _ (((hnode s hs j hj).2).trans hn))
    calc β * L r ≤ β * ∑ j ∈ range N, (N.choose (j + 1) : ℝ) * L (r + (j + 1) * s) :=
          mul_le_mul_of_nonneg_left h1 hβ.le
      _ = ∑ j ∈ range N, (N.choose (j + 1) : ℝ) * (β * L (r + (j + 1) * s)) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hk := hnode s hs j hj
          exact mul_le_mul_of_nonneg_right (hβb _ hk.1 hk.2) (hL _ (hk.2.trans hn))
  have hinner : ∀ j ∈ range N,
      ∑ s ∈ Icc 1 S, b (r + (j + 1) * s) * L (r + (j + 1) * s) ≤ M := by
    intro j hj
    have hinj : Set.InjOn (fun s => r + (j + 1) * s) (Icc 1 S : Finset ℕ) := by
      intro a _ c _ h
      simp only at h
      have : (j + 1) * a = (j + 1) * c := by omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) this
    rw [← sum_image (f := fun k => b k * L k) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro k hk
      rw [mem_image] at hk
      obtain ⟨s, hs, rfl⟩ := hk
      rw [mem_range, Nat.lt_succ_iff]
      exact ((hnode s hs j hj).2).trans hn
    · intro k hk _
      have := Nat.lt_succ_iff.1 (mem_range.1 hk)
      exact mul_nonneg (hb k this) (hL k this)
  calc (S : ℝ) * β * L r = ∑ s ∈ Icc 1 S, β * L r := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring
    _ ≤ ∑ s ∈ Icc 1 S, ∑ j ∈ range N,
          (N.choose (j + 1) : ℝ) * (b (r + (j + 1) * s) * L (r + (j + 1) * s)) :=
        sum_le_sum hstep
    _ = ∑ j ∈ range N, (N.choose (j + 1) : ℝ) *
          ∑ s ∈ Icc 1 S, b (r + (j + 1) * s) * L (r + (j + 1) * s) := by
        rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
    _ ≤ ∑ j ∈ range N, (N.choose (j + 1) : ℝ) * M :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hinner j hj) (Nat.cast_nonneg _)
    _ = (∑ j ∈ range N, (N.choose (j + 1) : ℝ)) * M := by rw [sum_mul]
    _ ≤ 2 ^ N * M := mul_le_mul_of_nonneg_right (sum_range_choose_succ_le N) hM0

end FourthMoment

end Applications

end

end Invariance.FKMW
