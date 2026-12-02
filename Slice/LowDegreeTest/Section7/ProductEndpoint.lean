import Slice.LowDegreeTest.Section7.PrefixChain
import ForMathlib.Data.Nat.DescFactorialRatio

/-!
# Section 7: the product of the equation-(20) factors

The numerical part of the large distance case of Section 7 of Amireddy–Behera–Srinivasan–Sudan–
Willumsgaard, *Low-Degree Testing Over Boolean Slices* (ECCC TR26-152). The product of the
equation-(20) factors is at least one minus the sum of the losses, and the losses telescope, so
the product is at least `1/2` once the terminal half-size `k` is at least `(d + 1)^C` with
`C ≥ 12` (`section7PathSurvivalFactor_ge_half`). With `section7PrefixChain_completionProbability_ge`
this gives the large distance bound with the corrected equation (21) (`ERRATA.md` E222):
`section7_largeDistance_completionProbability_ge`.
-/

namespace Slice.LowDegreeTest

open Gaussian BigOperators

noncomputable section

/-- The loss `2(20d)² / C(2n, 2)` in one application of equation (20) at residual half-size `n`,
so that `section7StepSurvivalFactor d n = 1 - section7StepLoss d n`. -/
noncomputable def section7StepLoss (d n : ℕ) : ℝ :=
  ((2 * (20 * d) * (20 * d) : ℕ) : ℝ) /
    (((2 * n).choose 2 : ℕ) : ℝ)

/-- The sum of the equation-(20) losses `section7StepLoss d (k + i)` over residual half-sizes
`k + 1, …, k + t`. -/
noncomputable def section7PathLoss (k d t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, section7StepLoss d (k + i + 1)

lemma section7StepSurvivalFactor_eq_one_sub_loss (d n : ℕ) :
    section7StepSurvivalFactor d n = 1 - section7StepLoss d n := by
  rfl

lemma section7PathSurvivalFactor_eq_prod (k d t : ℕ) :
    section7PathSurvivalFactor k d t =
      ∏ i ∈ Finset.range t, (1 - section7StepLoss d (k + i + 1)) := by
  induction t with
  | zero => simp [section7PathSurvivalFactor]
  | succ t iht =>
      rw [section7PathSurvivalFactor, iht, Finset.prod_range_succ]
      rw [section7StepSurvivalFactor_eq_one_sub_loss]
      simp only [Nat.add_assoc]
      ring

/-- A product of equation-(20) survival factors is at least one minus the sum of the losses, for
`d ≥ 1` and `80d ≤ k` (so that each factor lies in `[0, 1]`). -/
lemma section7_one_sub_pathLoss_le_pathSurvivalFactor
    {k d t : ℕ} (hd : 1 ≤ d) (hsize : 80 * d ≤ k) :
    1 - section7PathLoss k d t ≤ section7PathSurvivalFactor k d t := by
  rw [section7PathSurvivalFactor_eq_prod]
  unfold section7PathLoss
  apply ForMathlib.weierstrass_prod_ineq
  · intro i hi
    unfold section7StepLoss
    positivity
  · intro i hi
    have hhalf := section7StepSurvivalFactor_ge_half
      (d := d) (n := k + i + 1) hd (by omega)
    rw [section7StepSurvivalFactor_eq_one_sub_loss] at hhalf
    linarith

/-- For `n ≥ 2`, one equation-(20) loss is at most `400 d² (1 / (n - 1) - 1 / n)`, since
`C(2n, 2) = n (2n - 1)`. -/
lemma section7StepLoss_le_telescope
    {d n : ℕ} (hn : 2 ≤ n) :
    section7StepLoss d n ≤
      (400 : ℝ) * (d : ℝ) ^ 2 *
        (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnmR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  have htwoR : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * n - 1)
  have hstep :
      section7StepLoss d n =
        (800 : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
    rw [section7StepLoss, section7_choose_two_vertices]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    ring
  have hrhs :
      (400 : ℝ) * (d : ℝ) ^ 2 *
          (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        (800 : ℝ) * (d : ℝ) ^ 2 /
          (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    field_simp
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hdenExact : (0 : ℝ) < (n : ℝ) * (2 * (n : ℝ) - 1) := by
    have htwo : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have hnCast : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    positivity
  have hdenTel : (0 : ℝ) < 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    positivity
  rw [hstep, hrhs]
  apply (div_le_div_iff₀ hdenExact hdenTel).2
  have hdenLe :
      2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * (n : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    ring_nf
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  exact mul_le_mul_of_nonneg_left hdenLe (by positivity)

/-- Telescoping: for `k ≥ 1`, the total loss over half-sizes `k + 1, …, k + t` is at most
`400 d² (1 / k - 1 / (k + t))`. -/
lemma section7PathLoss_le_telescope
    {k d t : ℕ} (hk : 1 ≤ k) :
    section7PathLoss k d t ≤
      (400 : ℝ) * (d : ℝ) ^ 2 *
        (1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ)) := by
  induction t with
  | zero => simp [section7PathLoss]
  | succ t iht =>
      rw [section7PathLoss, Finset.sum_range_succ]
      have hstep := section7StepLoss_le_telescope
        (d := d) (n := k + t + 1) (by omega)
      have hktR : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by positivity
      have hktsR : (0 : ℝ) < ((k + t + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((k + t + 1 - 1 : ℕ) : ℝ) = (k + t : ℕ) := by
        norm_num [show k + t + 1 - 1 = k + t by omega]
      rw [hcast] at hstep
      calc
        (∑ i ∈ Finset.range t, section7StepLoss d (k + i + 1)) +
              section7StepLoss d (k + t + 1) ≤
            (400 : ℝ) * (d : ℝ) ^ 2 *
                (1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ)) +
              (400 : ℝ) * (d : ℝ) ^ 2 *
                (1 / ((k + t : ℕ) : ℝ) -
                  1 / ((k + t + 1 : ℕ) : ℝ)) :=
          add_le_add iht hstep
        _ = (400 : ℝ) * (d : ℝ) ^ 2 *
              (1 / (k : ℝ) - 1 / ((k + (t + 1) : ℕ) : ℝ)) := by
          rw [show k + (t + 1) = k + t + 1 by omega]
          ring

lemma section7PathLoss_le_div
    {k d t : ℕ} (hk : 1 ≤ k) :
    section7PathLoss k d t ≤ (400 : ℝ) * (d : ℝ) ^ 2 / k := by
  calc
    section7PathLoss k d t ≤
        (400 : ℝ) * (d : ℝ) ^ 2 *
          (1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ)) :=
      section7PathLoss_le_telescope hk
    _ ≤ (400 : ℝ) * (d : ℝ) ^ 2 * (1 / (k : ℝ)) := by
      have hcoeff : 0 ≤ (400 : ℝ) * (d : ℝ) ^ 2 := by positivity
      have htail : 0 ≤ 1 / ((k + t : ℕ) : ℝ) := by positivity
      gcongr
      linarith
    _ = (400 : ℝ) * (d : ℝ) ^ 2 / k := by ring

/-- For `C ≥ 12` and `d ≥ 1`, `(d + 1)^C ≤ k` implies `800 d² ≤ k`, which makes the total loss at
most `1/2`. -/
lemma section7_paperSize_implies_lossBudget
    {C d k : ℕ} (hC : 12 ≤ C) (hd : 1 ≤ d)
    (hsize : (d + 1) ^ C ≤ k) :
    800 * d ^ 2 ≤ k := by
  have hbase : 2 ≤ d + 1 := by omega
  have h800 : 800 ≤ (d + 1) ^ 10 := by
    calc
      800 ≤ 2 ^ 10 := by norm_num
      _ ≤ (d + 1) ^ 10 := Nat.pow_le_pow_left hbase 10
  have hd2 : d ^ 2 ≤ (d + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc
    800 * d ^ 2 ≤ (d + 1) ^ 10 * (d + 1) ^ 2 :=
      Nat.mul_le_mul h800 hd2
    _ = (d + 1) ^ 12 := by rw [← pow_add]
    _ ≤ (d + 1) ^ C := Nat.pow_le_pow_right (by omega) hC
    _ ≤ k := hsize

/-- For `C ≥ 12`, `d ≥ 1` and `(d + 1)^C ≤ k`, the product `section7PathSurvivalFactor k d t` of
equation-(20) factors is at least `1/2`. -/
theorem section7PathSurvivalFactor_ge_half
    {C k d t : ℕ} (hC : 12 ≤ C) (hd : 1 ≤ d)
    (hsize : (d + 1) ^ C ≤ k) :
    (1 / 2 : ℝ) ≤ section7PathSurvivalFactor k d t := by
  have hbudget : 800 * d ^ 2 ≤ k :=
    section7_paperSize_implies_lossBudget hC hd hsize
  have hlarge : 80 * d ≤ k := by
    calc
      80 * d ≤ 800 * d ^ 2 := by nlinarith
      _ ≤ k := hbudget
  have hprod := section7_one_sub_pathLoss_le_pathSurvivalFactor
    (t := t) hd hlarge
  have hloss := section7PathLoss_le_div (d := d) (t := t)
    (by omega : 1 ≤ k)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hbudgetR : (800 : ℝ) * (d : ℝ) ^ 2 ≤ k := by
    exact_mod_cast hbudget
  have hhalf : (400 : ℝ) * (d : ℝ) ^ 2 / k ≤ 1 / 2 := by
    rw [div_le_iff₀ hkR]
    nlinarith
  linarith

/-- The large distance case of Section 7, with the corrected equation (21). There is `C ≥ 256` such
that for `d ≥ 1`, `(d + 1)^C ≤ k` and `f` on `{0,1}^n₁ × Slice (2 (k + t)) (k + t)` at distance
more than `2^(-(4d+8))` from degree `d`, a uniform perfect matching has restriction distance at
least `2^(-20d) / 4` with probability at least `section7TerminalTailFactor k d / 2`. It combines
`section7PrefixChain_completionProbability_ge` with `section7PathSurvivalFactor_ge_half`. -/
theorem section7_largeDistance_completionProbability_ge :
    ∃ C : ℕ, 256 ≤ C ∧
      ∀ (k t n₁ d : ℕ) (G : Type u) [AddCommGroup G],
        1 ≤ d →
        (d + 1) ^ C ≤ k →
        ∀ f : BooleanCube n₁ → Slice (2 * (k + t)) (k + t) → G,
          1 / (2 : ℝ) ^ (4 * d + 8) <
              (mixedFunctionDistance (d := d) f : ℝ) →
          section7TerminalTailFactor k d / 2 ≤
            Probability.eventProb (fun M : PerfectMatching (k + t) =>
              (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨C, hC, hchain⟩ :=
    section7PrefixChain_completionProbability_ge.{u}
  refine ⟨C, hC, ?_⟩
  intro k t n₁ d G instG hd hsize f hfar
  have hbudget : 800 * d ^ 2 ≤ k :=
    section7_paperSize_implies_lossBudget (by omega) hd hsize
  have hlarge : 80 * d ≤ k := by
    calc
      80 * d ≤ 800 * d ^ 2 := by nlinarith
      _ ≤ k := hbudget
  have hsurvival :
      (1 / 2 : ℝ) ≤ section7PathSurvivalFactor k d t :=
    section7PathSurvivalFactor_ge_half (by omega) hd hsize
  have htail0 : 0 ≤ section7TerminalTailFactor k d :=
    section7TerminalTailFactor_nonneg k d
  calc
    section7TerminalTailFactor k d / 2 =
        section7TerminalTailFactor k d * (1 / 2 : ℝ) := by ring
    _ ≤ section7TerminalTailFactor k d *
          section7PathSurvivalFactor k d t :=
      mul_le_mul_of_nonneg_left hsurvival htail0
    _ ≤ Probability.eventProb (fun M : PerfectMatching (k + t) =>
          (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
            (matchingRestrictionDistance (d := d) M f : ℝ)) :=
      hchain k t n₁ d G hd hlarge hsize f hfar

end

end Slice.LowDegreeTest
