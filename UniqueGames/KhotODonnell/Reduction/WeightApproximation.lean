import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Approximating a finite probability distribution by multiplicities

`UniqueGames.longCodeOuterValue` is a `Probability.avg` — a *uniform* average over
(left vertex, slot) pairs — so a `UniqueGames.LongCodeOuter` can only express edge probabilities
in multiples of `1/(|U| · D)`.  A `UniqueGames.DKKMS.WeightedGame` carries `weight : Ed → ℝ`, an
arbitrary real probability distribution.  Passing from one to the other therefore needs the
distribution replaced by a multiplicity vector, and this file supplies that replacement together
with the error bound the value transfer has to carry.

`exists_mult_approx` is the whole content: every finite probability distribution is within total
variation `η` of one of the form `e ↦ mult e / M` with `mult : α → ℕ`.

## The proof

Take `mult e := ⌊w e · N⌋₊` for a large `N` and `M := ∑ mult`.  Flooring loses less than `1` per
atom, so `N - |s| < M ≤ N`, and

  `∑ |mult e / M − w e| ≤ ∑ (mult e / M − mult e / N) + ∑ (w e − mult e / N) = 2(1 − M/N)`

because `mult e ≤ w e · N` makes both differences one-signed.  That is at most `2|s|/N`, so any
`N > max(|s|, 2|s|/η)` works.

## The two error scales

The bound is used at two very different scales, which is why the Khot–O'Donnell YES constant can
be a clean `ε/9`:

* **YES side**: `UniqueGames.KhotODonnell.koCutFraction_dictatorCut_ge` is parameterized by the
  *square of* the outer value, so an outer value of `1/2 − η` still gives a cut of
  `1/2 + ε(1/2−η)²/2`.  Reaching `1/2 + ε/9` needs only `(1/2−η)² ≥ 2/9`, i.e. a constant
  `η ≤ 1/40`.
* **NO side**: the soundness contrapositive needs the outer value below `koGamma ε`, and the NO
  case of the source unique game only promises `koGamma ε / 2`, so here `η ≤ koGamma ε / 2`, which
  is `ε`-dependent and tiny.

Both are instances of `exists_mult_approx` with different `η`.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

variable {α : Type*}

/-- Flooring `w e * N` loses less than one per atom, so the total is within `|s|` of `N`. -/
lemma sum_floor_bounds (s : Finset α) (w : α → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hsum : ∑ e ∈ s, w e = 1) (N : ℕ) :
    ((∑ e ∈ s, (⌊w e * N⌋₊ : ℝ)) ≤ N) ∧ ((N : ℝ) - s.card ≤ ∑ e ∈ s, (⌊w e * N⌋₊ : ℝ)) := by
  constructor
  · calc ∑ e ∈ s, (⌊w e * N⌋₊ : ℝ)
        ≤ ∑ e ∈ s, w e * N :=
          Finset.sum_le_sum fun e he =>
            Nat.floor_le (mul_nonneg (hw e he) (Nat.cast_nonneg N))
      _ = (∑ e ∈ s, w e) * N := by rw [Finset.sum_mul]
      _ = N := by rw [hsum, one_mul]
  · have hlow : ∀ e ∈ s, w e * N - 1 ≤ (⌊w e * N⌋₊ : ℝ) := by
      intro e _
      have := Nat.lt_floor_add_one (w e * N)
      linarith
    calc (N : ℝ) - s.card
        = (∑ e ∈ s, w e * N) - ∑ _e ∈ s, (1 : ℝ) := by
          rw [← Finset.sum_mul, hsum, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ e ∈ s, (w e * N - 1) := by rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ e ∈ s, (⌊w e * N⌋₊ : ℝ) := Finset.sum_le_sum hlow

/-- **Every finite probability distribution is a multiplicity vector, up to total variation `η`.**

The `mult e / M` form is exactly what a uniform average over `M` samples can express, which is what
`UniqueGames.longCodeOuterValue` is. -/
theorem exists_mult_approx (s : Finset α) (w : α → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hsum : ∑ e ∈ s, w e = 1) {eta : ℝ} (heta : 0 < eta) :
    ∃ (mult : α → ℕ) (M : ℕ), 0 < M ∧ (∑ e ∈ s, mult e) = M ∧
      ∑ e ∈ s, |(mult e : ℝ) / M - w e| ≤ eta := by
  classical
  -- choose the granularity
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (s.card : ℝ) < N ∧ 2 * s.card / eta ≤ (N : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (s.card : ℝ) (2 * s.card / eta))
    exact ⟨N, lt_of_le_of_lt (le_max_left _ _) hN, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN)⟩
  set mult : α → ℕ := fun e => ⌊w e * N⌋₊ with hmult
  set M : ℕ := ∑ e ∈ s, mult e with hM
  obtain ⟨hMle, hMge⟩ := sum_floor_bounds s w hw hsum N
  have hMcast : (M : ℝ) = ∑ e ∈ s, (mult e : ℝ) := by rw [hM]; push_cast; rfl
  have hMleN : (M : ℝ) ≤ N := by rw [hMcast]; exact hMle
  have hMgeN : (N : ℝ) - s.card ≤ (M : ℝ) := by rw [hMcast]; exact hMge
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
  refine ⟨mult, M, hMpos, rfl, ?_⟩
  -- each term is bounded by two one-signed pieces
  have hterm : ∀ e ∈ s, |(mult e : ℝ) / M - w e|
      ≤ ((mult e : ℝ) / M - (mult e : ℝ) / N) + (w e - (mult e : ℝ) / N) := by
    intro e he
    have hfl : (mult e : ℝ) ≤ w e * N :=
      Nat.floor_le (mul_nonneg (hw e he) (Nat.cast_nonneg N))
    have h1 : (mult e : ℝ) / N ≤ w e := by
      rw [div_le_iff₀ hNposR]; exact hfl
    have h2 : (mult e : ℝ) / N ≤ (mult e : ℝ) / M := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMposR hMleN
    rcases abs_cases ((mult e : ℝ) / M - w e) with ⟨heq, -⟩ | ⟨heq, -⟩ <;> rw [heq] <;> linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  -- both pieces telescope to `1 - M/N`
  have hA : ∑ e ∈ s, ((mult e : ℝ) / M - (mult e : ℝ) / N) = 1 - (M : ℝ) / N := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hMcast,
      div_self (ne_of_gt hMposR)]
  have hB : ∑ e ∈ s, (w e - (mult e : ℝ) / N) = 1 - (M : ℝ) / N := by
    rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_div, ← hMcast]
  rw [hA, hB]
  -- `1 - M/N ≤ |s|/N`, so the total is at most `2|s|/N ≤ η`
  have hfrac : 1 - (M : ℝ) / N ≤ (s.card : ℝ) / N := by
    have hsplit : (s.card : ℝ) / N + (M : ℝ) / N = ((s.card : ℝ) + M) / N := by ring
    rw [sub_le_iff_le_add, hsplit, le_div_iff₀ hNposR, one_mul]
    linarith
  have hcard : 2 * ((s.card : ℝ) / N) ≤ eta := by
    have hmul : 2 * (s.card : ℝ) ≤ (N : ℝ) * eta := (div_le_iff₀ heta).mp hN2
    have hrw : 2 * ((s.card : ℝ) / N) = (2 * s.card) / N := by ring
    rw [hrw, div_le_iff₀ hNposR]
    linarith
  linarith

end

end UniqueGames.KhotODonnell
