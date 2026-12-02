import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Slice.Influence.Coordinate
import Slice.Harmonic.CharacterNorm.PLike
import Boolean.Cube.Influence
import Boolean.Cube.Completeness
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.StepC
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.Derivative
import ForMathlib.Algebra.Order.AbsSubConvexComb
import Invariance.FKMW.SliceToCube.BinomialMixture
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Probability Slice ForMathlib Boolean

open BigOperators Real Slice.Fourier

variable {n : ℕ}

/-!
# Slice-to-cube comparison by binomial mixture and telescoping

The `p`-biased cube measure `μ_p` is the binomial mixture `∑ₖ binomWeight n p k · ν_k` of the
uniform slice measures. Comparing `ν_r` with `μ_p` therefore reduces to comparing `ν_r` with each
`ν_k`, which `slice_avg_telescope_bound` does by telescoping over adjacent slices with
`similar_slices_expectation_close`; the binomial average of `|r - k|` is at most `√(np(1-p))`.

## Main results

* `slice_avg_telescope_bound`: `|E_{ν_r} ψ(f̃) - E_{ν_k} ψ(f̃)| ≤ |r - k| · C · √(stepArg)` when
  every level between `k` and `r` is `p`-like.
* `slice_to_cube_lipschitz_close`: the coarse bound, from `|ψ| ≤ 1` alone.
* `slice_to_cube_lipschitz_close_mixture_bound` and
  `slice_to_cube_lipschitz_close_mixture_bound_no_plike_all`: the mixture bound
  `C √(stepArg) √(np(1-p)) + 2`.
-/

/-! ### Mixture helpers

The mixture argument
1. rewrites slice averages as `sliceAvgBool`,
2. expands `cubeMeanP` as a binomial mixture of slice averages, and
3. applies a triangle inequality to pull an absolute value inside the mixture.

This section states each step as a separate lemma.
-/

/-- Rewrite a slice average in terms of `sliceAvgBool` applied to a cube function `g`. -/
lemma avg_eq_sliceAvgBool {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hr_pos : 0 < r) (hr_lt : r < n)
    (g : (Fin n → Bool) → ℝ) :
    avg (fun S : Slice n r => g (fun i => i ∈ S.1)) = sliceAvgBool n r g := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance to avoid definitional-equality issues in `decide`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr_pos hr_lt⟩⟩
  have hchoose_ne : n.choose r ≠ 0 := by
    have : (Fintype.card (Slice n r)) ≠ 0 := Nat.ne_of_gt Fintype.card_pos
    simpa [card_slice n r] using this
  -- Unfold `sliceAvgBool`; the `r ≤ n` branch is active and the slice is nonempty.
  unfold sliceAvgBool
  simp [hrn, hchoose_ne]

/-- The slice expectation of `ψ ∘ f` equals `sliceAvgBool` of `ψ ∘ harmonicExtensionBool f`. -/
lemma avg_psi_eq_sliceAvgBool_harmonicExtensionBool {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) :
    avg (fun S : Slice n r => ψ (f S))
      =
    sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance to avoid definitional-equality issues in `decide`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst this
    simp [hp] at hp_pos
  have hr_lt : r < n := by
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have : (r : ℝ) / n < 1 := by simpa [hp] using hp_lt_one
    exact Nat.cast_lt.1 ((div_lt_one hn_posR).1 this)
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr_pos hr_lt⟩⟩
  have hchoose_ne : n.choose r ≠ 0 := by
    have : (Fintype.card (Slice n r)) ≠ 0 := Nat.ne_of_gt Fintype.card_pos
    simpa [card_slice n r] using this
  -- Unfold `sliceAvgBool`; the `r ≤ n` branch is active and the slice is nonempty.
  unfold sliceAvgBool
  simp [hrn, hchoose_ne]
  congr 1
  funext S
  -- Expand `harmonicExtensionBool` and identify the membership indicator with `sliceIndicator`.
  simp only [harmonicExtensionBool]
  have heq : boolToReal (fun i : Fin n => decide (i ∈ S.1)) = sliceIndicator S := by
    funext i
    simp [boolToReal, sliceIndicator, decide_eq_true_eq]
  -- `harmonicExtension` agrees with `f` on slice indicators.
  calc
    ψ (f S) = ψ (harmonicExtension f (sliceIndicator S)) := by
      simpa using (congrArg ψ (harmonicExtension_sliceIndicator_eq (f := f) (S := S))).symm
    _ = ψ (harmonicExtension f (boolToReal fun i : Fin n => decide (i ∈ S.1))) := by
      simp only [heq]

/-- `abs_sub_sum_mul_le_sum_mul_abs_sub` for the binomial weights `binomWeight n p` on
`range (n+1)`: `|a_r - ∑ₖ wₖ aₖ| ≤ ∑ₖ wₖ |a_r - aₖ|` for the slice averages
`aₖ = sliceAvgBool n k g`. -/
lemma abs_sub_cubeMeanP_mixture_le
    (n r : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) :
    |sliceAvgBool n r g -
        ∑ k ∈ Finset.range (n + 1), binomWeight n p k * sliceAvgBool n k g|
      ≤
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |sliceAvgBool n r g - sliceAvgBool n k g| := by
  have hw_nonneg : ∀ k, 0 ≤ binomWeight n p k :=
    binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one)
  have hsum_one : (∑ k ∈ Finset.range (n + 1), binomWeight n p k) = 1 := by
    simpa using binomWeight_sum_eq_one n p
  have h :=
    abs_sub_sum_mul_le_sum_mul_abs_sub (s := Finset.range (n + 1))
      (w := fun k => binomWeight n p k) (b := fun k => sliceAvgBool n k g) (a := sliceAvgBool n r g)
      hw_nonneg (by simpa using hsum_one)
  simpa using h

/-- Reduce the slice-vs-cube difference to a binomial-mixture of slice differences. -/
lemma abs_sub_sliceAvgBool_cubeMeanP_le_sum_binomWeight_mul_abs_sub
    (n r : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) :
    |sliceAvgBool n r g - cubeMeanP n p g| ≤
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |sliceAvgBool n r g - sliceAvgBool n k g| := by
  have hmix :
      cubeMeanP n p g = ∑ k ∈ Finset.range (n + 1), binomWeight n p k * sliceAvgBool n k g := by
    simpa using cubeMeanP_eq_sum_binomWeight_sliceAvg (n := n) (p := p) hp_pos (g := g)
  simpa [hmix] using
    (abs_sub_cubeMeanP_mixture_le (n := n) (r := r) (p := p) hp_pos hp_lt_one (g := g))

/-- If `|g| ≤ 1` pointwise then all slice averages `sliceAvgBool n k g` are bounded by `1`
whenever `k ≤ n`. -/
lemma abs_sliceAvgBool_le_one_of_forall_abs_le_one {n k : ℕ} [DecidableEq (Fin n)]
    (g : (Fin n → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) (hk : k ≤ n) :
    |sliceAvgBool n k g| ≤ 1 := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance so the `decide` terms match up.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  by_cases hchoose0 : n.choose k = 0
  · unfold sliceAvgBool
    simp [hk, hchoose0]
  · -- Nonempty slice, so `sliceAvgBool` is an `avg`.
    have hcard_ne : Fintype.card (Slice n k) ≠ 0 := by
      simpa [card_slice n k] using hchoose0
    have hpos : 0 < Fintype.card (Slice n k) := Nat.pos_of_ne_zero hcard_ne
    have : Nonempty (Slice n k) := (Fintype.card_pos_iff.1 hpos)
    unfold sliceAvgBool
    simp [hk, hchoose0]
    have h1 :
        |avg (fun S : Slice n k => g (fun i : Fin n => decide (i ∈ S.1)))| ≤
          avg (fun S : Slice n k => |g (fun i : Fin n => decide (i ∈ S.1))|) :=
      abs_avg_le_avg_abs (fun S : Slice n k => g (fun i : Fin n => decide (i ∈ S.1)))
    have h2 :
        avg (fun S : Slice n k => |g (fun i : Fin n => decide (i ∈ S.1))|) ≤ 1 := by
      apply avg_le_of_forall_le
      intro S
      exact hg (fun i : Fin n => decide (i ∈ S.1))
    exact le_trans h1 h2

/-- If `|g| ≤ 1` pointwise then `|sliceAvgBool n r g - sliceAvgBool n k g| ≤ 2`
for any `r, k ≤ n`. -/
lemma abs_sub_sliceAvgBool_le_two_of_forall_abs_le_one {n r k : ℕ} [DecidableEq (Fin n)]
    (g : (Fin n → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) (hr : r ≤ n) (hk : k ≤ n) :
    |sliceAvgBool n r g - sliceAvgBool n k g| ≤ 2 := by
  have hAr : |sliceAvgBool n r g| ≤ 1 := abs_sliceAvgBool_le_one_of_forall_abs_le_one (n := n)
    (k := r) (g := g) hg hr
  have hAk : |sliceAvgBool n k g| ≤ 1 := abs_sliceAvgBool_le_one_of_forall_abs_le_one (n := n)
    (k := k) (g := g) hg hk
  have htri :
      |sliceAvgBool n r g - sliceAvgBool n k g| ≤ |sliceAvgBool n r g| + |sliceAvgBool n k g| := by
    -- `|a-b| = |a + (-b)| ≤ |a| + |b|`.
    simpa [sub_eq_add_neg] using
      (abs_add_le (sliceAvgBool n r g) (-(sliceAvgBool n k g)))
  linarith

/-- Mixture bound in "factored" form: if each slice difference is bounded by a `|r-k|*stepConst`
term plus a uniform `2`, then the overall slice-vs-cube difference is bounded by the corresponding
binomial weighted sums. -/
lemma abs_sub_sliceAvgBool_cubeMeanP_le_sum_abs_dev_mul_stepConst_add_two
    (n r : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) (stepConst : ℝ)
    (hstep :
      ∀ k, k ≤ n →
        |sliceAvgBool n r g - sliceAvgBool n k g| ≤ |(r : ℝ) - (k : ℝ)| * stepConst + 2) :
    |sliceAvgBool n r g - cubeMeanP n p g| ≤
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst +
        2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) := by
  have hmix :=
    abs_sub_sliceAvgBool_cubeMeanP_le_sum_binomWeight_mul_abs_sub
      (n := n) (r := r) (p := p) hp_pos hp_lt_one (g := g)
  have hterm :
      ∀ k : ℕ, k ∈ Finset.range (n + 1) →
        binomWeight n p k * |sliceAvgBool n r g - sliceAvgBool n k g| ≤
          binomWeight n p k * (|(r : ℝ) - (k : ℝ)| * stepConst + 2) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hw_nonneg : 0 ≤ binomWeight n p k :=
      binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one) k
    exact mul_le_mul_of_nonneg_left (hstep k hk_le) hw_nonneg
  have hsum' :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |sliceAvgBool n r g - sliceAvgBool n k g|) ≤
        ∑ k ∈ Finset.range (n + 1),
          binomWeight n p k * (|(r : ℝ) - (k : ℝ)| * stepConst + 2) := by
    exact Finset.sum_le_sum (fun k hk => hterm k hk)
  refine le_trans hmix (le_trans hsum' ?_)
  -- Factor the constants out of the sum.
  refine le_of_eq ?_
  classical
  calc
    (∑ k ∈ Finset.range (n + 1),
        binomWeight n p k * (|(r : ℝ) - (k : ℝ)| * stepConst + 2))
        =
        (∑ k ∈ Finset.range (n + 1),
            (binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst) +
          (∑ k ∈ Finset.range (n + 1), (binomWeight n p k) * 2) := by
          simp only [mul_comm, add_mul, mul_assoc, Finset.sum_add_distrib]
    _ =
        (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst +
          2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) := by
          have h1 :
              (∑ k ∈ Finset.range (n + 1),
                    (binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst)
                =
                (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (Finset.sum_mul (s := Finset.range (n + 1))
                (f := fun k => binomWeight n p k * |(r : ℝ) - (k : ℝ)|) (a := stepConst)).symm
          have h2 :
              (∑ k ∈ Finset.range (n + 1), binomWeight n p k * 2)
                =
                2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (Finset.sum_mul (s := Finset.range (n + 1))
                (f := fun k => binomWeight n p k) (a := (2 : ℝ))).symm
          simp only [h1, h2, add_comm]

/-- Turn a pointwise `|A r - A k| ≤ |r-k|*stepConst` bound into a binomial-weighted bound. -/
lemma sum_binomWeight_mul_abs_sub_le_stepConst_mul_binomial_abs_dev
    (n r : ℕ) (hn_pos : 0 < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (A : ℕ → ℝ) (stepConst : ℝ)
    (hstepConst_nonneg : 0 ≤ stepConst)
    (hA : ∀ k, |A r - A k| ≤ |(r : ℝ) - (k : ℝ)| * stepConst) :
    (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |A r - A k|)
      ≤ stepConst * Real.sqrt (n * p * (1 - p)) := by
  have hdev :
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p|
        ≤ Real.sqrt (n * p * (1 - p)) :=
    binomial_expected_abs_deviation n p hp_pos hp_lt_one
  have hdev' :
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|
        ≤ Real.sqrt (n * p * (1 - p)) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
    have hnp : (n : ℝ) * p = (r : ℝ) := by
      -- `p = r/n` implies `n*p = r`.
      calc
        (n : ℝ) * p = (n : ℝ) * ((r : ℝ) / (n : ℝ)) := by simp [hp]
        _ = (r : ℝ) := by
              have h := (mul_div_cancel_left₀ (M₀ := ℝ) (b := (r : ℝ)) (a := (n : ℝ)) hn_ne)
              simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using h
    -- Rewrite `|r - k|` as `|k - n*p|`.
    have : (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|)
        = ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p| := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp [abs_sub_comm, hnp]
    simpa [this] using hdev
  calc
    (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |A r - A k|)
        ≤ ∑ k ∈ Finset.range (n + 1),
            binomWeight n p k * (|(r : ℝ) - (k : ℝ)| * stepConst) := by
              refine Finset.sum_le_sum ?_
              intro k hk
              have hw : 0 ≤ binomWeight n p k :=
                binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one) k
              exact mul_le_mul_of_nonneg_left (hA k) hw
    _ = stepConst * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) := by
          classical
          have :
              (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (|(r : ℝ) - (k : ℝ)| * stepConst)) =
                stepConst * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) := by
            simp only [mul_comm, mul_assoc, Finset.mul_sum]
          simp only [this]
    _ ≤ stepConst * Real.sqrt (n * p * (1 - p)) := by
          exact mul_le_mul_of_nonneg_left hdev' hstepConst_nonneg

/-- Convert `p = r/n` into the identity `r = n*p` in `ℝ`. -/
lemma cast_r_eq_n_mul_p_of_hp {n r : ℕ} (hn_pos : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n) :
    (r : ℝ) = (n : ℝ) * p := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
  -- `p = r/n` implies `n*p = r`, then commute.
  have hnp : (n : ℝ) * p = (r : ℝ) := by
    calc
      (n : ℝ) * p = (n : ℝ) * ((r : ℝ) / (n : ℝ)) := by simp [hp]
      _ = (r : ℝ) := by
            have h := (mul_div_cancel_left₀ (M₀ := ℝ) (b := (r : ℝ)) (a := (n : ℝ)) hn_ne)
            simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using h
  simpa [mul_comm] using hnp.symm

/-- Expected deviation re-centered at `r` when `p = r/n`. -/
lemma binomial_expected_abs_deviation_center
    (n r : ℕ) (hn_pos : 0 < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) ≤
      Real.sqrt (n * p * (1 - p)) := by
  have hdev :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p|) ≤
        Real.sqrt (n * p * (1 - p)) :=
    binomial_expected_abs_deviation (n := n) (p := p) hp_pos hp_lt_one
  have hrnp : (r : ℝ) = (n : ℝ) * p := cast_r_eq_n_mul_p_of_hp (n := n) (r := r) hn_pos hp
  simpa [hrnp, abs_sub_comm] using hdev

/-- If `p = r/n` and `p > 0` (with `n > 0`), then `r > 0`. -/
lemma r_pos_of_hp_pos {n r : ℕ} {p : ℝ} (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) : 0 < r := by
  by_contra hr0
  have : r = 0 := Nat.eq_zero_of_not_pos hr0
  subst this
  simp [hp] at hp_pos

/-- If `p = r/n` and `p < 1` (with `n > 0`), then `r < n`. -/
lemma r_lt_of_hp_lt_one {n r : ℕ} (hn_pos : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n)
    (hp_lt_one : p < 1) : r < n := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have : (r : ℝ) / n < 1 := by simpa [hp] using hp_lt_one
  exact Nat.cast_lt.1 ((div_lt_one hn_posR).1 this)

/-- Upgrade a global p-likeness supply `∀ ℓ, 0 < ℓ → ℓ < n → ...` to the "between" form
`∀ ℓ, min k r ≤ ℓ → ℓ ≤ max k r → ...` needed for telescoping. -/
lemma plike_between_of_plike_all {n r k : ℕ} {p : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < n) (hr_pos : 0 < r) (hr_lt : r < n)
    (hplike_all : ∀ ℓ : ℕ, 0 < ℓ → ℓ < n → isPLikeSlice n ℓ p) :
    ∀ ℓ : ℕ, min k r ≤ ℓ → ℓ ≤ max k r → isPLikeSlice n ℓ p := by
  intro ℓ hmin hmax
  have hmin_pos : 0 < min k r := Nat.lt_min.mpr ⟨hk_pos, hr_pos⟩
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le hmin_pos hmin
  have hmax_lt : max k r < n := Nat.max_lt.mpr ⟨hk_lt, hr_lt⟩
  have hℓ_lt : ℓ < n := Nat.lt_of_le_of_lt hmax hmax_lt
  exact hplike_all ℓ hℓ_pos hℓ_lt

/-- If `ℓ` lies between `k` and `r`, then its distance to `r` is bounded by the distance of `k`
to `r`. -/
lemma abs_sub_cast_le_abs_sub_cast_of_between {k r ℓ : ℕ}
    (hmin : min k r ≤ ℓ) (hmax : ℓ ≤ max k r) :
    |(r : ℝ) - (ℓ : ℝ)| ≤ |(r : ℝ) - (k : ℝ)| := by
  by_cases hkr : k ≤ r
  · have hmin' : k ≤ ℓ := by simpa [min_eq_left hkr] using hmin
    have hmax' : ℓ ≤ r := by simpa [max_eq_right hkr] using hmax
    have hkr' : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
    have hkℓ' : (k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hmin'
    have hℓr' : (ℓ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmax'
    have hnonneg1 : 0 ≤ (r : ℝ) - (ℓ : ℝ) := sub_nonneg.mpr hℓr'
    have hnonneg2 : 0 ≤ (r : ℝ) - (k : ℝ) := sub_nonneg.mpr hkr'
    -- In this case `r - ℓ ≤ r - k` since `k ≤ ℓ`.
    have hle : (r : ℝ) - (ℓ : ℝ) ≤ (r : ℝ) - (k : ℝ) := by
      linarith
    simpa [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2] using hle
  · have hrk : r ≤ k := le_of_not_ge hkr
    have hmin' : r ≤ ℓ := by simpa [min_eq_right hrk] using hmin
    have hmax' : ℓ ≤ k := by simpa [max_eq_left hrk] using hmax
    have hrk' : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
    have hrℓ' : (r : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hmin'
    have hℓk' : (ℓ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmax'
    have hnonneg1 : 0 ≤ (ℓ : ℝ) - (r : ℝ) := sub_nonneg.mpr hrℓ'
    have hnonneg2 : 0 ≤ (k : ℝ) - (r : ℝ) := sub_nonneg.mpr hrk'
    -- In this case `ℓ - r ≤ k - r` since `ℓ ≤ k`.
    have hle : (ℓ : ℝ) - (r : ℝ) ≤ (k : ℝ) - (r : ℝ) := by
      linarith
    have habs1 : |(r : ℝ) - (ℓ : ℝ)| = (ℓ : ℝ) - (r : ℝ) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hnonneg1
    have habs2 : |(r : ℝ) - (k : ℝ)| = (k : ℝ) - (r : ℝ) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hnonneg2
    simpa [habs1, habs2] using hle

/-- Mixture bound: if `|sliceAvgBool r - sliceAvgBool k|` is bounded by
`|r-k|*stepConst + 2` for all `k`, then the slice-vs-cube difference is
`≤ stepConst * sqrt(n*p*(1-p)) + 2`. -/
lemma abs_sub_sliceAvgBool_cubeMeanP_le_stepConst_mul_sqrt_add_two
    (n r : ℕ) (hn_pos : 0 < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) (stepConst : ℝ) (hstepConst_nonneg : 0 ≤ stepConst)
    (hstep :
      ∀ k, k ≤ n →
        |sliceAvgBool n r g - sliceAvgBool n k g| ≤ |(r : ℝ) - (k : ℝ)| * stepConst + 2) :
    |sliceAvgBool n r g - cubeMeanP n p g| ≤
      stepConst * Real.sqrt (n * p * (1 - p)) + 2 := by
  have hmix :
      |sliceAvgBool n r g - cubeMeanP n p g| ≤
        (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst +
          2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) :=
    abs_sub_sliceAvgBool_cubeMeanP_le_sum_abs_dev_mul_stepConst_add_two
      (n := n) (r := r) (p := p) hp_pos hp_lt_one (g := g) (stepConst := stepConst) hstep
  have hdev :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) ≤
        Real.sqrt (n * p * (1 - p)) :=
    binomial_expected_abs_deviation_center (n := n) (r := r) hn_pos (p := p) (hp := hp) hp_pos hp_lt_one
  have hsum_one : (∑ k ∈ Finset.range (n + 1), binomWeight n p k) = 1 := by
    simpa using binomWeight_sum_eq_one n p
  have hmain_term :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst ≤
        Real.sqrt (n * p * (1 - p)) * stepConst := by
    exact mul_le_mul_of_nonneg_right hdev hstepConst_nonneg
  have htail : 2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) = (2 : ℝ) := by
    simp [hsum_one]
  have hreorder : Real.sqrt (n * p * (1 - p)) * stepConst = stepConst * Real.sqrt (n * p * (1 - p)) := by
    ring
  calc
    |sliceAvgBool n r g - cubeMeanP n p g|
        ≤ (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(r : ℝ) - (k : ℝ)|) * stepConst +
            2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) := hmix
    _ ≤ Real.sqrt (n * p * (1 - p)) * stepConst + 2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) := by
          exact add_le_add hmain_term (le_rfl)
    _ = stepConst * Real.sqrt (n * p * (1 - p)) + 2 := by
          simp only [hreorder, htail, add_comm]

/-- If `p = r/n` and `|ℓ - r| ≤ √(p(1-p)n)` then `ℓ` is p-like. -/
lemma isPLikeSlice_of_abs_sub_le_sqrt_mul {n r ℓ : ℕ} (hn_pos : 0 < n)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hclose : |(ℓ : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n)) :
    isPLikeSlice n ℓ p := by
  -- Rewrite `p*n` as `r` and apply `isPLikeSlice_of_close_of_pos`.
  have hrnp : (r : ℝ) = (n : ℝ) * p := cast_r_eq_n_mul_p_of_hp (n := n) (r := r) hn_pos hp
  have hclose' : |(ℓ : ℝ) - p * n| ≤ Real.sqrt (p * (1 - p) * n) := by
    have : (p : ℝ) * n = (r : ℝ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hrnp.symm
    simpa [this, mul_comm, mul_left_comm, mul_assoc] using hclose
  exact isPLikeSlice_of_close_of_pos (n := n) (ℓ := ℓ) (p := p)
    (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_pos hclose'

/-- If `|k-r| ≤ √(p(1-p)n)` then every `ℓ` between `k` and `r` is p-like. -/
lemma plike_between_of_abs_sub_le_sqrt_mul {n r k : ℕ} (hn_pos : 0 < n)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hclose : |(k : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n)) :
    ∀ ℓ : ℕ, min k r ≤ ℓ → ℓ ≤ max k r → isPLikeSlice n ℓ p := by
  intro ℓ hmin hmax
  have hdist : |(r : ℝ) - (ℓ : ℝ)| ≤ |(r : ℝ) - (k : ℝ)| :=
    abs_sub_cast_le_abs_sub_cast_of_between (k := k) (r := r) (ℓ := ℓ) hmin hmax
  have hdist' : |(ℓ : ℝ) - (r : ℝ)| ≤ |(k : ℝ) - (r : ℝ)| := by
    simpa [abs_sub_comm] using hdist
  have hcloseℓ : |(ℓ : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n) :=
    le_trans hdist' hclose
  exact isPLikeSlice_of_abs_sub_le_sqrt_mul (n := n) (r := r) (ℓ := ℓ) hn_pos
    (p := p) hp hp_pos hp_lt_one hcloseℓ

/-- If `|sliceAvgBool n r g - sliceAvgBool n k g| ≤ |r - k| · stepConst` for every `k`, then
`|sliceAvgBool n r g - cubeMeanP n p g| ≤ stepConst · √(np(1-p))`: the binomial mixture combined
with the bound on the binomial absolute deviation. -/
lemma abs_sub_sliceAvgBool_cubeMeanP_le_stepConst_mul_sqrt
    (n r : ℕ) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) (stepConst : ℝ)
    (hstepConst_nonneg : 0 ≤ stepConst)
    (hstep : ∀ k, |sliceAvgBool n r g - sliceAvgBool n k g| ≤ |(r : ℝ) - (k : ℝ)| * stepConst) :
    |sliceAvgBool n r g - cubeMeanP n p g| ≤ stepConst * Real.sqrt (n * p * (1 - p)) := by
  have hmix :=
    abs_sub_sliceAvgBool_cubeMeanP_le_sum_binomWeight_mul_abs_sub
      (n := n) (r := r) (p := p) hp_pos hp_lt_one (g := g)
  have hsum :=
    sum_binomWeight_mul_abs_sub_le_stepConst_mul_binomial_abs_dev
      (n := n) (r := r) (hn_pos := by
        -- `0 < n` follows from `0 < p` and `p = r/n`.
        by_contra hn
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        have hp0 : p = 0 := by simpa using hp
        exact (lt_irrefl (0 : ℝ)) (by simp only [hp0, lt_self_iff_false] at hp_pos)) (p := p) (hp := hp) hp_pos hp_lt_one
      (A := fun k => sliceAvgBool n k g) (stepConst := stepConst)
      (hstepConst_nonneg := hstepConst_nonneg)
      (hA := by intro k; simpa [abs_sub_comm] using hstep k)
  exact hmix.trans hsum

/-- Telescoping over adjacent slices: for `0 < k < n` with every level between `k` and `r`
`p`-like, `|E_{ν_r} ψ(f̃) - E_{ν_k} ψ(f̃)| ≤ |r - k| · C · √(stepArg)`, where
`stepArg = (4/n) · (plikeScalarFactor n p d · d/(p(1-p))) · 2(1 + 4d²/(p(1-p)n))`.

Each step `ℓ → ℓ + 1` is bounded by `similar_slices_expectation_close`, with `1/(n-ℓ) ≤ 4/n` for
`p`-like `ℓ` and `p ≤ 1/2`. The `p`-likeness hypothesis holds when `|k - r| ≤ √(p(1-p)n)`
(`plike_between_of_abs_sub_le_sqrt_mul`). -/
lemma slice_avg_telescope_bound {n r : ℕ} (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (hn_large : n ≥ d^2 / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (k : ℕ) (hk_le : k ≤ n) (hk_pos : 0 < k) (hk_lt : k < n)
    -- All intermediate slices are p-like.
  (hplike_all : ∀ ℓ : ℕ, min k r ≤ ℓ → ℓ ≤ max k r → isPLikeSlice n ℓ p) :
  |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
   sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤
    |(r : ℝ) - (k : ℝ)| * C *
      Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))) := by
  classical
  -- Helper: explicit form of `sliceAvgBool` when `k ≤ n` and the slice is nonempty.
  have sliceAvgBool_eq_avg {m : ℕ} (hmn : m ≤ n) (hmpos : 0 < m) (hmlt : m < n) :
      sliceAvgBool n m (fun x => ψ (harmonicExtensionBool f x)) =
        avg (fun S : Slice n m => ψ (harmonicExtension f (sliceIndicator S))) := by
    -- `sliceAvgBool` is the average over the slice, and `harmonicExtensionBool` at the indicator
    -- of `S` is `harmonicExtension` at `sliceIndicator S`.
    have hcard_ne : Fintype.card (Slice n m) ≠ 0 := by
      have : Nonempty (Slice n m) := ⟨⟨baseSet n m, baseSet_card n m hmpos hmlt⟩⟩
      exact Nat.cast_ne_zero.1 (ne_of_gt (Fintype.card_pos))
    unfold sliceAvgBool
    simp only [hmn, dite_true, hcard_ne, dite_false]
    congr 1
    funext S
    simp only [harmonicExtensionBool]
    have harg : boolToReal (fun i : Fin n => decide (i ∈ S.1)) = sliceIndicator S := by
      funext i
      simp only [boolToReal, sliceIndicator, decide_eq_true_eq]
    simp only [harg]
  -- Set A(ℓ) = avg over ℓ-slices of ψ(harmonicExtension f).
  let A : ℕ → ℝ := fun ℓ =>
    avg (fun S : Slice n ℓ => ψ (harmonicExtension f (sliceIndicator S)))
  have hA_r : A r = sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) := by
    have hr_pos : 0 < r := by
      -- from `p = r/n` and `0 < p`
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
      by_contra hr0
      have : r = 0 := Nat.eq_zero_of_not_pos hr0
      subst this
      simp [hp] at hp_pos
    have hr_lt : r < n := by
      -- `p = r/n ≤ 1/2` implies `r < n` (since `n>0`)
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have : (r : ℝ) / n ≤ (1 / 2 : ℝ) := by simpa [hp] using hp_lt_half
      have : (r : ℝ) < n := by
        have : (r : ℝ) / n < 1 := lt_of_le_of_lt this (by norm_num)
        exact (div_lt_one hn_posR).1 this
      exact Nat.cast_lt.1 this
    simpa [A] using (sliceAvgBool_eq_avg (m := r) (hmn := hrn) (hmpos := hr_pos) (hmlt := hr_lt)).symm
  have hA_k : A k = sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x)) := by
    simpa [A] using (sliceAvgBool_eq_avg (m := k) (hmn := hk_le) (hmpos := hk_pos) (hmlt := hk_lt)).symm

  -- A uniform step bound obtained from `similar_slices_expectation_close` by bounding `1/(n-ℓ)`
  -- by `4/n` for all p-like intermediate slices ℓ (this recovers the correct 1/√n scaling).
  let stepArg : ℝ :=
      (4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
  let stepConst : ℝ := C * Real.sqrt stepArg

  have hstep_coarsen (ℓ : ℕ) (hℓn : ℓ < n) (hℓ_pos : 0 < ℓ) (hℓ_plike : isPLikeSlice n ℓ p) :
      |A ℓ - A (ℓ + 1)| ≤ stepConst := by
    have h :=
      similar_slices_expectation_close (n := n) (r := r) (ℓ := ℓ)
        (hrn := hrn) (hℓn := hℓn) (hℓ_pos := hℓ_pos) (hn_pos := hn_pos)
        (f := f) (d := d) hd hdeg (p := p) hp hp_pos hp_lt_half
        (hn_large := by simpa using hn_large) (hℓ_plike := hℓ_plike)
        (ψ := ψ) (C := C) hC_pos hψ hVar hMean
    -- For p-like ℓ (with p ≤ 1/2), we have the uniform bound `1/(n-ℓ) ≤ 4/n`.
    have hp_lt_one : p < 1 := lt_of_le_of_lt hp_lt_half (by norm_num)
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have hnℓ_pos : 0 < n - ℓ := Nat.sub_pos_of_lt hℓn
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_posR
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
    have hnℓ_posR : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast hnℓ_pos
    have hnℓ_nonneg : (0 : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := le_of_lt hnℓ_posR
    have hnℓ_ne : ((n - ℓ : ℕ) : ℝ) ≠ 0 := ne_of_gt hnℓ_posR
    have hplike_nonneg : 0 ≤ plikeScalarFactor n p d :=
      plikeScalarFactor_nonneg n p d hp_pos hp_lt_one
    have ha_nonneg : 0 ≤ (plikeScalarFactor n p d * (d : ℝ)) / (p * (1 - p)) := by
      have hnum_nonneg : 0 ≤ plikeScalarFactor n p d * (d : ℝ) :=
        mul_nonneg hplike_nonneg (Nat.cast_nonneg d)
      exact div_nonneg hnum_nonneg (le_of_lt hpq_pos)
    have h_inv_sub_le : (1 : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤ (4 : ℝ) / n := by
      by_cases hn_le4 : n ≤ 4
      · -- If n ≤ 4 then 4/n ≥ 1 and 1/(n-ℓ) ≤ 1 (since n-ℓ ≥ 1).
        have hnℓ_ge1N : 1 ≤ n - ℓ := Nat.succ_le_iff.2 hnℓ_pos
        have hnℓ_ge1 : (1 : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast hnℓ_ge1N
        have h_one_div_le1 : (1 : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤ 1 := by
          exact (div_le_iff₀ hnℓ_posR).2 (by simpa [one_mul] using hnℓ_ge1)
        have hn_le4R : (n : ℝ) ≤ 4 := by exact_mod_cast hn_le4
        have h1_le_4div : (1 : ℝ) ≤ (4 : ℝ) / n := by
          exact (le_div_iff₀ hn_posR).2 (by simpa [one_mul] using hn_le4R)
        exact le_trans h_one_div_le1 h1_le_4div
      · -- If n > 4 then p-like implies ℓ/n ≤ 3/4, hence n-ℓ ≥ n/4.
        have hn_gt4 : 4 < n := lt_of_not_ge hn_le4
        have hn_ge4 : (4 : ℝ) ≤ n := by exact_mod_cast (le_of_lt hn_gt4)
        have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := by
          have hsq : 0 ≤ (p - (1 / 2 : ℝ)) ^ 2 := sq_nonneg (p - (1 / 2 : ℝ))
          nlinarith [hp_lt_half, hsq]
        have hq_le : (ℓ : ℝ) / n ≤ p + Real.sqrt (p * (1 - p) / n) := by
          have habs := hℓ_plike
          have := sub_le_iff_le_add'.1 (le_trans (le_abs_self ((ℓ : ℝ) / n - p)) habs)
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
        have hsqrt_le_quarter : Real.sqrt (p * (1 - p) / n) ≤ (1 / 4 : ℝ) := by
          have hdiv1 : p * (1 - p) / n ≤ (1 / 4 : ℝ) / n :=
            div_le_div_of_nonneg_right hp1p_le hn_nonneg
          have hone_div : (1 : ℝ) / n ≤ (1 : ℝ) / 4 := by
            simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hn_ge4)
          have hdiv2 : (1 / 4 : ℝ) / n ≤ (1 / 16 : ℝ) := by
            have hmul' : (1 / 4 : ℝ) * ((1 : ℝ) / n) ≤ (1 / 4 : ℝ) * ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left hone_div (by norm_num)
            have h44 : (1 / 4 : ℝ) * ((1 : ℝ) / 4) = (1 / 16 : ℝ) := by norm_num
            have hmul16 : (1 / 4 : ℝ) * ((1 : ℝ) / n) ≤ (1 / 16 : ℝ) := by
              calc
                (1 / 4 : ℝ) * ((1 : ℝ) / n) ≤ (1 / 4 : ℝ) * ((1 : ℝ) / 4) := hmul'
                _ = (1 / 16 : ℝ) := h44
            simpa [div_eq_mul_inv] using hmul16
          have hdiv_le : p * (1 - p) / n ≤ (1 / 16 : ℝ) := le_trans hdiv1 hdiv2
          have hsqrt116 : Real.sqrt (1 / 16 : ℝ) = (1 / 4 : ℝ) := by
            have h : (1 / 4 : ℝ) ^ 2 = (1 / 16 : ℝ) := by norm_num
            rw [← h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))]
          have : Real.sqrt (p * (1 - p) / n) ≤ Real.sqrt (1 / 16 : ℝ) :=
            Real.sqrt_le_sqrt hdiv_le
          linarith [this, hsqrt116]
        have hℓ_over_le : (ℓ : ℝ) / n ≤ (3 / 4 : ℝ) := by
          have : (ℓ : ℝ) / n ≤ p + (1 / 4 : ℝ) := le_trans hq_le (by gcongr)
          linarith [hp_lt_half, this, hsqrt_le_quarter]
        have hℓ_le : (ℓ : ℝ) ≤ (3 / 4 : ℝ) * n := by
          have := (div_le_iff₀ hn_posR).1 hℓ_over_le
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hℓ_le_n : ℓ ≤ n := Nat.le_of_lt hℓn
        have h4nℓ_ge : (n : ℝ) ≤ (4 : ℝ) * ((n - ℓ : ℕ) : ℝ) := by
          have hsub : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := by
            simp [Nat.cast_sub hℓ_le_n]
          -- from ℓ ≤ (3/4)n, we get 4(n-ℓ) ≥ n
          have : (n : ℝ) ≤ (4 : ℝ) * ((n : ℝ) - (ℓ : ℝ)) := by
            linarith
          simpa [hsub] using this
        -- Turn `n ≤ 4*(n-ℓ)` into `1/(n-ℓ) ≤ 4/n` by dividing by positive denominators.
        have h1_le : (1 : ℝ) ≤ (4 : ℝ) / n * ((n - ℓ : ℕ) : ℝ) := by
          have := div_le_div_of_nonneg_right h4nℓ_ge hn_nonneg
          simpa [hn_ne, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
        exact (div_le_iff₀ hnℓ_posR).2 (by simpa [one_mul, mul_assoc, mul_left_comm, mul_comm] using h1_le)
    have hfrac_le :
        (plikeScalarFactor n p d * (d : ℝ)) / (((n - ℓ : ℕ) : ℝ) * (p * (1 - p))) ≤
          (4 / n) * ((plikeScalarFactor n p d * (d : ℝ)) / (p * (1 - p))) := by
      have hlhs :
          (plikeScalarFactor n p d * (d : ℝ)) / (((n - ℓ : ℕ) : ℝ) * (p * (1 - p))) =
            ((plikeScalarFactor n p d * (d : ℝ)) / (p * (1 - p))) * ((1 : ℝ) / ((n - ℓ : ℕ) : ℝ)) := by
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      have hmul := mul_le_mul_of_nonneg_left h_inv_sub_le ha_nonneg
      simpa [hlhs, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hmul
    have hinner_nonneg : 0 ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) := by
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hden_pos : 0 < p * (1 - p) * n := mul_pos hpq_pos hn_posR
      have hterm_nonneg : 0 ≤ 4 * (d^2 : ℝ) / (p * (1 - p) * n) := by
        exact div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)) (le_of_lt hden_pos)
      exact add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hterm_nonneg
    have hfac_nonneg : 0 ≤ ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
      exact mul_nonneg hinner_nonneg (by norm_num)
    have harg_le :
        ((plikeScalarFactor n p d * d / (((n - ℓ : ℕ) : ℝ) * (p * (1 - p)))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
          ≤
        ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))) := by
      have := mul_le_mul_of_nonneg_right (by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hfrac_le) hfac_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm, left_distrib] using this
    have hsqrt_le :
        Real.sqrt ((plikeScalarFactor n p d * d / (((n - ℓ : ℕ) : ℝ) * (p * (1 - p)))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
          ≤
        Real.sqrt stepArg := by
      simpa [stepArg] using (Real.sqrt_le_sqrt harg_le)
    have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
    -- Combine: `|Aℓ - A(ℓ+1)| ≤ C*sqrt(argℓ) ≤ C*sqrt(stepArg)`.
    calc
      |A ℓ - A (ℓ + 1)|
          ≤ C * Real.sqrt ((plikeScalarFactor n p d * d / (((n - ℓ : ℕ) : ℝ) * (p * (1 - p)))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
                have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
                simpa [A, Nat.cast_sub hℓ_le, mul_assoc, mul_left_comm, mul_comm] using h
      _ ≤ C * Real.sqrt stepArg := by
            exact mul_le_mul_of_nonneg_left hsqrt_le hC_nonneg
      _ = stepConst := by simp [stepConst]

  -- Telescoping inequality for a sequence on ℕ.
  have abs_sub_le_sum_abs_sub_add_one (a : ℕ → ℝ) (m t : ℕ) :
      |a (m + t) - a m| ≤ ∑ j ∈ Finset.range t, |a (m + j + 1) - a (m + j)| := by
    classical
    induction t with
    | zero =>
        simp
    | succ t ih =>
        -- Triangle inequality on `a(m+t+1) - a(m) = (a(m+t+1) - a(m+t)) + (a(m+t) - a(m))`,
        -- then the induction hypothesis.
        have hsplit : a (m + t.succ) - a m = (a (m + t.succ) - a (m + t)) + (a (m + t) - a m) := by
          ring
        have htri := abs_add_le (a (m + t.succ) - a (m + t)) (a (m + t) - a m)
        have hstep1 : |a (m + t.succ) - a m| ≤ |a (m + t.succ) - a (m + t)| + ∑ j ∈ Finset.range t, |a (m + j + 1) - a (m + j)| := by
          calc
            |a (m + t.succ) - a m|
                = |(a (m + t.succ) - a (m + t)) + (a (m + t) - a m)| := by rw [hsplit]
            _ ≤ |a (m + t.succ) - a (m + t)| + |a (m + t) - a m| := htri
            _ ≤ |a (m + t.succ) - a (m + t)| + ∑ j ∈ Finset.range t, |a (m + j + 1) - a (m + j)| := by
                    gcongr
        have hsucc_eq : m + t.succ = m + t + 1 := by omega
        have hrange_succ : Finset.range t.succ = insert t (Finset.range t) := Finset.range_add_one
        rw [hrange_succ, Finset.sum_insert (Finset.notMem_range_self)]
        have heq : |a (m + t + 1) - a (m + t)| = |a (m + t.succ) - a (m + t)| := by rw [hsucc_eq]
        have h_sum_goal : m + (t + 1) = m + t.succ := by omega
        rw [h_sum_goal] at hstep1
        calc |a (m + t.succ) - a m|
            ≤ |a (m + t.succ) - a (m + t)| + ∑ j ∈ Finset.range t, |a (m + j + 1) - a (m + j)| := hstep1
          _ = |a (m + t + 1) - a (m + t)| + ∑ j ∈ Finset.range t, |a (m + j + 1) - a (m + j)| := by rw [← heq]

  -- Case split on `k ≤ r`.
  by_cases hkr : k ≤ r
  · -- Case `k ≤ r`: telescope from `k` to `r`.
    have hrk : r = k + (r - k) := (Nat.add_sub_of_le hkr).symm
    have habs :
        |A r - A k| ≤ ∑ j ∈ Finset.range (r - k), |A (k + j + 1) - A (k + j)| := by
      have := abs_sub_le_sum_abs_sub_add_one A k (r - k)
      have h_eq : k + (r - k) = r := Nat.add_sub_of_le hkr
      rw [h_eq] at this
      exact this
    -- Bound each step by `similar_slices_expectation_close` (coarsened).
    have hstep (ℓ : ℕ) (hℓ : k ≤ ℓ) (hℓ_lt : ℓ < r) :
        |A (ℓ + 1) - A ℓ| ≤ stepConst := by
      have hℓn : ℓ < n := lt_of_lt_of_le hℓ_lt hrn
      have hℓ_pos' : 0 < ℓ := lt_of_lt_of_le hk_pos hℓ
      have hℓ_plike : isPLikeSlice n ℓ p :=
        hplike_all ℓ (by
          have : min k r = k := by simp [hkr]
          simpa [this] using hℓ) (by
          have : max k r = r := by simp [hkr]
          exact le_trans (Nat.le_of_lt hℓ_lt) (by simp [this]))
      have h := hstep_coarsen (ℓ := ℓ) hℓn hℓ_pos' hℓ_plike
      simpa [abs_sub_comm] using h

    have hsum_bound :
        (∑ j ∈ Finset.range (r - k), |A (k + j + 1) - A (k + j)|) ≤
          (r - k : ℝ) * stepConst := by
      -- Each term ≤ stepConst, so sum ≤ card * stepConst.
      have hterm :
          ∀ j, j ∈ Finset.range (r - k) →
            |A (k + j + 1) - A (k + j)| ≤ stepConst := by
        intro j hj
        have hj_lt : j < r - k := Finset.mem_range.1 hj
        have hℓ : k ≤ k + j := Nat.le_add_right _ _
        have hℓ_lt : k + j < r := by
          have : k + j < k + (r - k) := Nat.add_lt_add_left hj_lt k
          simpa [Nat.add_sub_of_le hkr] using this
        simpa [add_assoc, add_left_comm, add_comm] using hstep (k + j) hℓ hℓ_lt
      have := Finset.sum_le_sum (fun j hj => hterm j hj)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have hcast : (↑(r - k) : ℝ) = (r : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkr]
      rw [hcast] at this
      exact this

    have habs_final : |A r - A k| ≤ (r - k : ℝ) * stepConst :=
      le_trans habs hsum_bound
    have hrk_abs : |(r : ℝ) - (k : ℝ)| = (r : ℝ) - (k : ℝ) := by
      have hkr_real : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
      exact abs_of_nonneg (sub_nonneg.mpr hkr_real)
    simpa [hA_r, hA_k, A, hrk_abs, stepConst, stepArg, mul_assoc, mul_left_comm, mul_comm] using habs_final
  · -- Case `r ≤ k`: telescope from `r` to `k`.
    have hrk : r ≤ k := le_of_not_ge hkr
    have hkr_eq : k = r + (k - r) := (Nat.add_sub_of_le hrk).symm
    have habs' :
        |A k - A r| ≤ ∑ j ∈ Finset.range (k - r), |A (r + j + 1) - A (r + j)| := by
      have := abs_sub_le_sum_abs_sub_add_one A r (k - r)
      have h_eq : r + (k - r) = k := Nat.add_sub_of_le hrk
      rw [h_eq] at this
      exact this
    have hr_pos : 0 < r := by
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
      by_contra hr0
      have : r = 0 := Nat.eq_zero_of_not_pos hr0
      subst this
      simp [hp] at hp_pos
    have hstep' (ℓ : ℕ) (hℓ : r ≤ ℓ) (hℓ_lt : ℓ < k) :
        |A (ℓ + 1) - A ℓ| ≤ stepConst := by
      have hℓn : ℓ < n := lt_of_lt_of_le hℓ_lt (le_of_lt hk_lt)
      have hℓ_pos' : 0 < ℓ := lt_of_lt_of_le hr_pos hℓ
      have hmin : min k r = r := min_eq_right hrk
      have hmax : max k r = k := max_eq_left hrk
      have hℓ_plike : isPLikeSlice n ℓ p :=
        hplike_all ℓ (by simp [hmin, hℓ]) (by simp [hmax]; exact le_of_lt hℓ_lt)
      have h := hstep_coarsen (ℓ := ℓ) hℓn hℓ_pos' hℓ_plike
      simpa [abs_sub_comm] using h
    have hterm' :
        ∀ j, j ∈ Finset.range (k - r) →
          |A (r + j + 1) - A (r + j)| ≤ stepConst := by
      intro j hj
      have hj_lt : j < k - r := Finset.mem_range.1 hj
      have hℓ : r ≤ r + j := Nat.le_add_right _ _
      have hℓ_lt : r + j < k := by
        have : r + j < r + (k - r) := Nat.add_lt_add_left hj_lt r
        simpa [Nat.add_sub_of_le hrk] using this
      simpa [add_assoc, add_left_comm, add_comm] using hstep' (r + j) hℓ hℓ_lt
    have hsum_bound' :
        (∑ j ∈ Finset.range (k - r), |A (r + j + 1) - A (r + j)|) ≤
          (k - r : ℝ) * stepConst := by
      have := Finset.sum_le_sum (fun j hj => hterm' j hj)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have hcast : (↑(k - r) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
      rw [hcast] at this
      exact this
    have habs_final' : |A k - A r| ≤ (k - r : ℝ) * stepConst :=
      le_trans habs' hsum_bound'
    have habs_symm : |A r - A k| = |A k - A r| := abs_sub_comm _ _
    have hrk_abs : |(r : ℝ) - (k : ℝ)| = (k : ℝ) - (r : ℝ) := by
      have hrk_real : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hrk_real)
    rw [← hA_r, ← hA_k, habs_symm, hrk_abs]
    calc |A k - A r|
        ≤ (k - r : ℝ) * stepConst := habs_final'
      _ = ((k : ℝ) - (r : ℝ)) * C * Real.sqrt stepArg := by
            simp [stepConst, stepArg, mul_assoc, mul_left_comm, mul_comm]

/-- Interior-slice comparison: for `0 < k < n`, the slice averages of `ψ ∘ f̃` at levels `r`
and `k` differ by at most `|r - k| · stepConst`. -/
lemma abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst
    {n r k : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hplike_all : ∀ ℓ : ℕ, 0 < ℓ → ℓ < n → isPLikeSlice n ℓ p)
    (hk_le : k ≤ n) (hk_pos : 0 < k) (hk_lt : k < n) :
    |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
        sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤
      |(r : ℝ) - (k : ℝ)| *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance so the `degreeProj` hypothesis matches downstream.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hpR : p = (r : ℝ) / n := by simpa using hp
  have hr_pos : 0 < r := r_pos_of_hp_pos (n := n) (r := r) (p := p) (hp := hpR) hp_pos
  have hr_lt : r < n := r_lt_of_hp_lt_one (n := n) (r := r) hn_pos (p := p) (hp := hpR) hp_lt_one
  have hplike_between :
      ∀ ℓ : ℕ, min k r ≤ ℓ → ℓ ≤ max k r → isPLikeSlice n ℓ p :=
    plike_between_of_plike_all (n := n) (r := r) (k := k) (p := p)
      hk_pos hk_lt hr_pos hr_lt hplike_all
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (slice_avg_telescope_bound (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) hd (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ)
      (hVar := hVar) (hMean := hMean)
      (k := k) (hk_le := hk_le) (hk_pos := hk_pos) (hk_lt := hk_lt)
      (hplike_all := hplike_between))

/-- Comparison at every level: for any `k ≤ n`, the slice averages of `ψ ∘ f̃` at levels `r`
and `k` differ by at most `|r - k| · stepConst + 2`, the `+2` handling the endpoint slices via
`|ψ| ≤ 1`. -/
lemma abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_add_two
    {n r k : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hplike_all : ∀ ℓ : ℕ, 0 < ℓ → ℓ < n → isPLikeSlice n ℓ p)
    (hk_le : k ≤ n) :
    |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
        sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤
      |(r : ℝ) - (k : ℝ)| *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance so the `degreeProj` hypothesis matches downstream.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let g : (Fin n → Bool) → ℝ := fun x => ψ (harmonicExtensionBool f x)
  have hg : ∀ x, |g x| ≤ 1 := by
    intro x
    simpa [g] using hψ_bdd (harmonicExtensionBool f x)
  by_cases hk0 : k = 0
  · subst hk0
    have h2 :
        |sliceAvgBool n r g - sliceAvgBool n 0 g| ≤ 2 :=
      abs_sub_sliceAvgBool_le_two_of_forall_abs_le_one (n := n) (r := r) (k := 0)
        (g := g) hg hrn (by omega)
    have hnonneg :
        0 ≤ |(r : ℝ) - (0 : ℕ)| *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
      apply mul_nonneg (abs_nonneg _)
      apply mul_nonneg (le_of_lt hC_pos)
      exact Real.sqrt_nonneg _
    have hle2 : (2 : ℝ) ≤
        |(r : ℝ) - (0 : ℕ)| *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
      simpa [add_comm, add_left_comm, add_assoc] using (le_add_of_nonneg_right hnonneg : (2 : ℝ) ≤ 2 + _)
    exact le_trans h2 hle2
  · by_cases hkn : k = n
    · have h2 :
          |sliceAvgBool n r g - sliceAvgBool n n g| ≤ 2 :=
        abs_sub_sliceAvgBool_le_two_of_forall_abs_le_one (n := n) (r := r) (k := n)
          (g := g) hg hrn (le_rfl)
      have hnonneg :
          0 ≤ |(r : ℝ) - (n : ℕ)| *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
        apply mul_nonneg (abs_nonneg _)
        apply mul_nonneg (le_of_lt hC_pos)
        exact Real.sqrt_nonneg _
      have hle2 : (2 : ℝ) ≤
          |(r : ℝ) - (n : ℕ)| *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
        simpa [add_comm, add_left_comm, add_assoc] using (le_add_of_nonneg_right hnonneg : (2 : ℝ) ≤ 2 + _)
      simpa [hkn] using (le_trans h2 hle2)
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
      have ht :
          |sliceAvgBool n r g - sliceAvgBool n k g| ≤
            |(r : ℝ) - (k : ℝ)| *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) :=
        abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst
          (n := n) (r := r) (k := k) (hrn := hrn) (hn_pos := hn_pos)
          (f := f) (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
          (hn_large := hn_large)
          (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ)
          (hVar := hVar) (hMean := hMean)
          (hplike_all := hplike_all)
          (hk_le := hk_le) (hk_pos := hk_pos) (hk_lt := hk_lt)
      exact le_trans ht (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))

/-- Interior-slice comparison without any global p-like hypotheses: if `|k-r|` is within one
standard deviation `√(p(1-p)n)` (and `p = r/n`), then telescoping only uses p-like slices. -/
lemma abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_of_abs_sub_le_sqrt_mul
    {n r k : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hk_le : k ≤ n) (hk_pos : 0 < k) (hk_lt : k < n)
    (hclose : |(k : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n)) :
    |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
        sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤
      |(r : ℝ) - (k : ℝ)| *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance so the `degreeProj` hypothesis matches downstream.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hplike_between :
      ∀ ℓ : ℕ, min k r ≤ ℓ → ℓ ≤ max k r → isPLikeSlice n ℓ p :=
    plike_between_of_abs_sub_le_sqrt_mul (n := n) (r := r) (k := k) hn_pos
      (p := p) (hp := by
        simpa using congrArg (fun t : ℝ => t) hp)
      hp_pos hp_lt_one hclose
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (slice_avg_telescope_bound (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) hd (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ)
      (hVar := hVar) (hMean := hMean)
      (k := k) (hk_le := hk_le) (hk_pos := hk_pos) (hk_lt := hk_lt)
      (hplike_all := hplike_between))

/-- Interior/endpoint slice comparison without any global p-like hypotheses:
if `k` lies within one standard deviation of `r`, then telescoping only uses p-like slices;
otherwise, use the coarse endpoint bound `|ψ| ≤ 1` and absorb it into a `+2` term. -/
lemma abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_add_two_no_plike_all
    {n r k : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hk_le : k ≤ n) :
    |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
        sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤
      |(r : ℝ) - (k : ℝ)| *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
  classical
  have hg : ∀ x, |ψ (harmonicExtensionBool f x)| ≤ 1 := by
    intro x
    simpa using hψ_bdd (harmonicExtensionBool f x)
  -- Endpoint slices: directly bounded by `2`.
  by_cases hk0 : k = 0
  · subst hk0
    have h2 :
        |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
            sliceAvgBool n 0 (fun x => ψ (harmonicExtensionBool f x))| ≤ 2 :=
      abs_sub_sliceAvgBool_le_two_of_forall_abs_le_one (n := n) (r := r) (k := 0)
        (g := fun x => ψ (harmonicExtensionBool f x)) hg hrn (by omega)
    have hnonneg :
        0 ≤ |(r : ℝ) - (0 : ℕ)| *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
      apply mul_nonneg (abs_nonneg _)
      exact mul_nonneg (le_of_lt hC_pos) (Real.sqrt_nonneg _)
    have hle2 :
        (2 : ℝ) ≤
          |(r : ℝ) - (0 : ℕ)| *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (le_add_of_nonneg_right hnonneg : (2 : ℝ) ≤ 2 + _)
    exact le_trans h2 hle2
  · by_cases hkn : k = n
    · have h2 :
          |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
              sliceAvgBool n n (fun x => ψ (harmonicExtensionBool f x))| ≤ 2 :=
        abs_sub_sliceAvgBool_le_two_of_forall_abs_le_one (n := n) (r := r) (k := n)
          (g := fun x => ψ (harmonicExtensionBool f x)) hg hrn (le_rfl)
      have hnonneg :
          0 ≤ |(r : ℝ) - (n : ℕ)| *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
        apply mul_nonneg (abs_nonneg _)
        exact mul_nonneg (le_of_lt hC_pos) (Real.sqrt_nonneg _)
      have hle2 :
          (2 : ℝ) ≤
            |(r : ℝ) - (n : ℕ)| *
                (C *
                  Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                    ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
        simpa [add_comm, add_left_comm, add_assoc] using
          (le_add_of_nonneg_right hnonneg : (2 : ℝ) ≤ 2 + _)
      simpa [hkn] using le_trans h2 hle2
    · -- Interior slice: either close enough to telescope, or else use the same uniform `2` bound.
      by_cases hclose : |(k : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n)
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
        have ht :
            |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
                sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤
              |(r : ℝ) - (k : ℝ)| *
                (C *
                  Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                    ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
          simpa [abs_sub_comm] using
            (abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_of_abs_sub_le_sqrt_mul
              (n := n) (r := r) (k := k) (hrn := hrn) (hn_pos := hn_pos)
              (f := f) (d := d) (hd := hd) (hdeg := hdeg)
              (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
              (hn_large := hn_large)
              (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ)
              (hVar := hVar) (hMean := hMean)
              (hk_le := hk_le) (hk_pos := hk_pos) (hk_lt := hk_lt)
              (hclose := hclose))
        exact le_trans ht (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      · have h2 :
            |sliceAvgBool n r (fun x => ψ (harmonicExtensionBool f x)) -
                sliceAvgBool n k (fun x => ψ (harmonicExtensionBool f x))| ≤ 2 :=
          abs_sub_sliceAvgBool_le_two_of_forall_abs_le_one (n := n) (r := r) (k := k)
            (g := fun x => ψ (harmonicExtensionBool f x)) hg hrn hk_le
        have hnonneg :
            0 ≤ |(r : ℝ) - (k : ℝ)| *
                (C *
                  Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                    ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
          apply mul_nonneg (abs_nonneg _)
          exact mul_nonneg (le_of_lt hC_pos) (Real.sqrt_nonneg _)
        have hle2 :
            (2 : ℝ) ≤
              |(r : ℝ) - (k : ℝ)| *
                  (C *
                    Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                      ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
          simpa [add_comm, add_left_comm, add_assoc] using
            (le_add_of_nonneg_right hnonneg : (2 : ℝ) ≤ 2 + _)
        exact le_trans h2 hle2

/-- Coarse slice-to-cube comparison for bounded test functions.

The proof bounds both expectations in `[-1, 1]`, so their difference is at most `2`. The hypotheses
`0 < d` and `1 ≤ C`, together with `0 < p < 1`, make the displayed right-hand side at least `4`, so
it absorbs this bound. This theorem does not use the similar-slices telescope or binomial-mixture
estimates. -/
theorem slice_to_cube_lipschitz_close {n r : ℕ} (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d)
    (hC_ge_one : (1 : ℝ) ≤ C) :
    |avg (fun S : Slice n r => ψ (f S)) -
     cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x))| ≤
      C * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
  classical
  -- Coarse proof: `|ψ| ≤ 1` implies both expectations lie in `[-1,1]`, hence the difference is ≤ 2.
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one

  -- Nonempty slice (since `p = r/n > 0` and `p < 1`).
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst this
    simp [hp] at hp_pos
  have hr_lt : r < n := by
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have : (r : ℝ) / n < 1 := by simpa [hp] using hp_lt_one
    exact Nat.cast_lt.1 ((div_lt_one hn_posR).1 this)
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr_pos hr_lt⟩⟩

  have hA : |avg (fun S : Slice n r => ψ (f S))| ≤ 1 := by
    have h1 :
        |avg (fun S : Slice n r => ψ (f S))| ≤ avg (fun S : Slice n r => |ψ (f S)|) :=
      abs_avg_le_avg_abs (fun S : Slice n r => ψ (f S))
    have h2 : avg (fun S : Slice n r => |ψ (f S)|) ≤ 1 := by
      apply avg_le_of_forall_le
      intro S
      exact hψ_bdd (f S)
    exact le_trans h1 h2

  have hB : |cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x))| ≤ 1 := by
    refine abs_cubeMeanP_le_one_of_forall_abs_le_one (n := n) (p := p) hp_pos hp_lt_one
      (g := fun x => ψ (harmonicExtensionBool f x)) ?_
    intro x
    simpa using hψ_bdd (harmonicExtensionBool f x)

  have hdiff :
      |avg (fun S : Slice n r => ψ (f S)) -
          cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x))| ≤ 2 := by
    exact abs_sub_le_two_of_abs_le_one hA hB

  have hfactor_ge4 : (4 : ℝ) ≤ (1 / p + 1 / (1 - p)) := by
    have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have hpq_le : p * (1 - p) ≤ (1 / 4 : ℝ) := p_mul_one_sub_le_quarter p
    have h : (1 / p + 1 / (1 - p)) = 1 / (p * (1 - p)) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
      ring
    rw [h]
    have : (1 / (p * (1 - p))) ≥ 4 := by
      have := one_div_le_one_div_of_le hpq_pos hpq_le
      simpa [one_div] using this
    exact this
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
    have := Real.sqrt_le_sqrt this
    simpa using this
  have htwo_le : (2 : ℝ) ≤ C * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
    have hC_nonneg : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 1) hC_ge_one
    have hsqrt_nonneg : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hCsd_ge1 : (1 : ℝ) ≤ C * Real.sqrt d := by
      have : (1 : ℝ) * 1 ≤ C * Real.sqrt d := by
        exact mul_le_mul hC_ge_one hsqrt_ge1 (by norm_num) hC_nonneg
      simpa using this
    have h4_le :
        (4 : ℝ) ≤ (1 / p + 1 / (1 - p)) * (C * Real.sqrt d) := by
      have : (4 : ℝ) * 1 ≤ (1 / p + 1 / (1 - p)) * (C * Real.sqrt d) := by
        exact mul_le_mul hfactor_ge4 hCsd_ge1 (by norm_num) (by
          exact add_nonneg (by positivity : 0 ≤ (1 / p)) (by positivity : 0 ≤ (1 / (1 - p))))
      simpa using this
    have h4_le' : (4 : ℝ) ≤ C * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h4_le
    have h24 : (2 : ℝ) ≤ 4 := by norm_num
    exact le_trans h24 h4_le'

  exact le_trans hdiff htwo_le

/-- Slice-to-cube comparison by the binomial mixture argument:
`|E_{ν_r} ψ(f) - E_{μ_p} ψ(f̃)| ≤ C √(stepArg) √(np(1-p)) + 2`, assuming every interior level
`0 < ℓ < n` is `p`-like.

The proof:
1. rewrites slice expectations as `sliceAvgBool`,
2. expands `cubeMeanP` as a binomial mixture of slices,
3. applies the mixture triangle inequality,
4. bounds each slice difference by telescoping over adjacent slices (for `0 < k < n`),
5. controls the binomial average of `|r-k|` by `sqrt(n*p*(1-p))`,
6. uses `|ψ| ≤ 1` only to handle endpoint slices via a uniform `2` bound.

The bound retains the explicit `plikeScalarFactor`/variance-transfer constants coming from
`similar_slices_expectation_close`. The hypothesis `hplike_all` applied to `ℓ = 1` and
`ℓ = n - 1` forces `n ≤ 4`; `slice_to_cube_lipschitz_close_mixture_bound_no_plike_all` proves the
same bound without it.
-/
theorem slice_to_cube_lipschitz_close_mixture_bound {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    -- All intermediate slices are p-like.
    (hplike_all : ∀ ℓ : ℕ, 0 < ℓ → ℓ < n → isPLikeSlice n ℓ p) :
    |avg (fun S : Slice n r => ψ (f S)) -
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x))| ≤
      (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) *
        Real.sqrt (n * p * (1 - p)) + 2 := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance so `degreeProj` hypotheses match.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let g : (Fin n → Bool) → ℝ := fun x => ψ (harmonicExtensionBool f x)
  -- Rewrite the slice expectation as a `sliceAvgBool`.
  have hslice :
      avg (fun S : Slice n r => ψ (f S)) = sliceAvgBool n r g := by
    simpa [g] using
      (avg_psi_eq_sliceAvgBool_harmonicExtensionBool (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (p := p) (hp := by simpa using hp)
        (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (ψ := ψ))

  -- Steps 3-6 are the lemmas
  -- `abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_add_two` and
  -- `abs_sub_sliceAvgBool_cubeMeanP_le_stepConst_mul_sqrt_add_two`.

  have hmain :
      |sliceAvgBool n r g - cubeMeanP n p g| ≤
        (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) *
          Real.sqrt (n * p * (1 - p)) + 2 := by
    have hpR : p = (r : ℝ) / n := by simpa using hp
    have hstepConst_nonneg :
        0 ≤ (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
      apply mul_nonneg (le_of_lt hC_pos)
      exact Real.sqrt_nonneg _
    have hstep :
        ∀ k : ℕ, k ≤ n →
          |sliceAvgBool n r g - sliceAvgBool n k g| ≤
            |(r : ℝ) - (k : ℝ)| *
                (C *
                  Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                    ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
      intro k hk
      simpa [g] using
        (abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_add_two
          (n := n) (r := r) (k := k) (hrn := hrn) (hn_pos := hn_pos)
          (f := f) (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
          (hn_large := hn_large)
          (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ) (hψ_bdd := hψ_bdd)
          (hVar := hVar) (hMean := hMean)
          (hplike_all := hplike_all)
          (hk_le := hk))
    have :=
      abs_sub_sliceAvgBool_cubeMeanP_le_stepConst_mul_sqrt_add_two
        (n := n) (r := r) (hn_pos := hn_pos) (p := p) (hp := hpR)
        (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (g := g)
        (stepConst :=
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))))
        (hstepConst_nonneg := hstepConst_nonneg)
        (hstep := hstep)
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using this

  simpa [hslice, g] using hmain

/-- The bound of `slice_to_cube_lipschitz_close_mixture_bound` without the `p`-likeness
hypothesis: the telescoping step is applied only when the level `k` is within one standard
deviation `√(p(1-p)n)` of `r`, so all intermediate slices are automatically `p`-like; the other
levels are covered by the `|ψ| ≤ 1` bound, giving the additive `+ 2`. -/
theorem slice_to_cube_lipschitz_close_mixture_bound_no_plike_all {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    |avg (fun S : Slice n r => ψ (f S)) -
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x))| ≤
      (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) *
        Real.sqrt (n * p * (1 - p)) + 2 := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance so `degreeProj` hypotheses match.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let g : (Fin n → Bool) → ℝ := fun x => ψ (harmonicExtensionBool f x)
  have hslice :
      avg (fun S : Slice n r => ψ (f S)) = sliceAvgBool n r g := by
    simpa [g] using
      (avg_psi_eq_sliceAvgBool_harmonicExtensionBool (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (p := p) (hp := by simpa using hp)
        (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (ψ := ψ))

  have hpR : p = (r : ℝ) / n := by simpa using hp
  have hstepConst_nonneg :
      0 ≤ (C *
        Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) := by
    apply mul_nonneg (le_of_lt hC_pos)
    exact Real.sqrt_nonneg _

  have hstep :
      ∀ k : ℕ, k ≤ n →
        |sliceAvgBool n r g - sliceAvgBool n k g| ≤
          |(r : ℝ) - (k : ℝ)| *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) + 2 := by
    intro k hk
    simpa [g] using
      (abs_sub_sliceAvgBool_harmonicExtensionBool_le_abs_sub_mul_stepConst_add_two_no_plike_all
        (n := n) (r := r) (k := k) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ := hψ) (hψ_bdd := hψ_bdd)
        (hVar := hVar) (hMean := hMean)
        (hk_le := hk))

  have hmain :
      |sliceAvgBool n r g - cubeMeanP n p g| ≤
        (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) *
          Real.sqrt (n * p * (1 - p)) + 2 := by
    have :=
      abs_sub_sliceAvgBool_cubeMeanP_le_stepConst_mul_sqrt_add_two
        (n := n) (r := r) (hn_pos := hn_pos) (p := p) (hp := hpR)
        (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (g := g)
        (stepConst :=
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))))
        (hstepConst_nonneg := hstepConst_nonneg)
        (hstep := hstep)
    have hsqrt : Real.sqrt (p * (1 - p) * n) = Real.sqrt (n * p * (1 - p)) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    simpa [hsqrt, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using this

  simpa [hslice, g] using hmain



end Invariance.FKMW
