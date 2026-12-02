import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Boolean.Fourier.Basis
import Boolean.Hypercontractivity.RademacherLowerTail
import ForMathlib.Combinatorics.GreedyLoadBalancing

/-!
# The Rademacher lower tail

The soundness half of the discrete-cube Long Code test theorem of Khot–O'Donnell, *SDP gaps
and UGC-hardness for Max-Cut-Gain* (Section 5.3), needs a *lower* bound on the upper tail of a
Rademacher average whose coefficients are all small.  The paper quotes it from Ledoux–Talagrand,
*Probability in Banach Spaces* (1991), p. 92:

> There is a universal constant `C` such that if `∑ αᵢ² = σ²`, `t ≥ σ`, and `|αᵢ| ≤ σ²/(Ct)` for
> all `i`, then `Pr_{x ∈ {±1}ⁿ}[∑ αᵢ xᵢ ≥ t] ≥ exp(-C t²/σ²)`.

It is the discrete-cube replacement for the "heavy tail" property of a mean-zero Gaussian used in
the Gaussian SDP-gap theorem (`Probability.exists_gaussian_linear_lower_tail`); the hypothesis
`|αᵢ| ≤ σ²/(Ct)` is what stops a single coordinate from dominating, i.e. what stops `f` from being
a dictator.

The estimate is proved at the threshold used by the paper, `t = 2`, from three ingredients:

* `Boolean.Hypercontractivity.RademacherLowerTail`: `Boolean.paley_zygmund`, the one-block
  estimate `Boolean.Cube.rademacher_lower_tail_one_block` (`P(∑ᵢaᵢxᵢ > ‖a‖₂/2) ≥ 3/32`, for
  *arbitrary* weights, via the exact fourth moment rather than the `L¹` Khintchine constant), and
  the block combination `Boolean.Cube.rademacher_lower_tail_blocks`.
* `Boolean.Fourier.Restriction`: Fubini and independence on the cube.
* `ForMathlib.exists_balanced_partition`: greedy list scheduling.

The parameters are as follows.  With `m := σ⁴/(4C²)` bounding `maxᵢ αᵢ²` and `k := ⌈32/σ²⌉`:

* `k ≤ 36/σ²` (using `σ ≤ 2`), so `m ≤ σ²/(2k)` once `C² ≥ 18`, hence every bin has weight
  `≥ σ²/(2k)` and standard deviation `wⱼ ≥ 4/k`;
* therefore `∑ⱼ wⱼ ≥ 4`, so the block bound applies at threshold `2`;
* and `(3/32)^k = exp(−k·log(32/3)) ≥ exp(−4C/σ²)` once `9·log(32/3) ≤ C`.

`C := 4 + 9·log(32/3)` satisfies both, and the only fact needed about the logarithm is
`1 < log(32/3)`, from `Real.exp_one_lt_three`.

The statement is phrased over `Fin n` rather than a general index type so that the constant `C` is
quantified once, before the index: the bound is uniform in the number of coordinates.
-/

namespace Probability

open Boolean.Cube

/-- **Ledoux–Talagrand, p. 92**, at `t = 2`: there is `C ≥ 1` such that for every `n`, every
`α : Fin n → ℝ` with `∑ᵢ αᵢ² = σ²`, `0 < σ ≤ 2` and `|αᵢ| ≤ σ²/(2C)` for all `i`, the uniform
probability over `{±1}ⁿ` that `∑ᵢ αᵢxᵢ ≥ 2` is at least `exp(−4C/σ²)`.

The proof partitions the coordinates into `k` blocks of nearly equal weight
(`ForMathlib.exists_balanced_partition`) and applies `Boolean.Cube.rademacher_lower_tail_blocks`;
the parameter choices are described in the module docstring. -/
theorem exists_rademacher_lower_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (α : Fin n → ℝ) (σ : ℝ), 0 < σ → σ ≤ 2 →
      ∑ i, α i ^ 2 = σ ^ 2 → (∀ i, |α i| ≤ σ ^ 2 / (2 * C)) →
      Real.exp (-(4 * C) / σ ^ 2)
        ≤ Boolean.Cube.avg (fun x : Ω (Fin n) =>
            if (2 : ℝ) ≤ ∑ i, α i * sgn (x i) then (1 : ℝ) else 0) := by
  classical
  have hL32 : 1 < Real.log (32 / 3) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_three (by norm_num)
  set L32 : ℝ := Real.log (32 / 3) with hL32def
  refine ⟨4 + 9 * L32, by linarith, ?_⟩
  set C : ℝ := 4 + 9 * L32 with hCdef
  have hC13 : 13 < C := by rw [hCdef]; linarith
  intro n α σ hσ hσ2 hsum hsmall
  have hσsq : (0 : ℝ) < σ ^ 2 := by positivity
  have hσsq4 : σ ^ 2 ≤ 4 := by nlinarith
  -- the number of blocks
  set k : ℕ := ⌈32 / σ ^ 2⌉₊ with hkdef
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hkpos⟩
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  -- a cross-multiplication helper, used four times below
  have hdiv : ∀ A B D E : ℝ, 0 < B → 0 < E → A * E ≤ D * B → A / B ≤ D / E := by
    intro A B D E hB hE h
    rw [div_le_iff₀ hB, show D / E * B = D * B / E by ring, le_div_iff₀ hE]
    exact h
  have hklow : 32 / σ ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk32 : (32 : ℝ) ≤ (k : ℝ) * σ ^ 2 := by
    rw [div_le_iff₀ hσsq] at hklow; linarith
  have hkhigh : (k : ℝ) ≤ 36 / σ ^ 2 := by
    have h1 : (k : ℝ) < 32 / σ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 4 / σ ^ 2 := by rw [le_div_iff₀ hσsq]; linarith
    have h3 : 32 / σ ^ 2 + 4 / σ ^ 2 = 36 / σ ^ 2 := by ring
    linarith
  have hk36 : (k : ℝ) * σ ^ 2 ≤ 36 := by
    rw [le_div_iff₀ hσsq] at hkhigh; linarith
  -- the item weights
  set m : ℝ := σ ^ 4 / (4 * C ^ 2) with hmdef
  have hm0 : (0 : ℝ) ≤ m := by rw [hmdef]; positivity
  have hmle : ∀ i, α i ^ 2 ≤ m := by
    intro i
    have h := hsmall i
    have hden : (0 : ℝ) < 2 * C := by linarith
    have h1 : α i ^ 2 ≤ (σ ^ 2 / (2 * C)) ^ 2 := by
      nlinarith [abs_nonneg (α i), sq_abs (α i), div_nonneg (le_of_lt hσsq) (le_of_lt hden)]
    have h2 : (σ ^ 2 / (2 * C)) ^ 2 = σ ^ 4 / (4 * C ^ 2) := by
      field_simp; ring
    rw [hmdef]; linarith [h1, h2.le, h2.ge]
  -- greedy balanced partition of the squared coefficients
  obtain ⟨part, hpart⟩ := ForMathlib.exists_balanced_partition (k := k) (fun i => α i ^ 2)
    (fun i => sq_nonneg _) hmle hm0
  set W : Fin k → ℝ := fun j => ForMathlib.blockLoad (fun i => α i ^ 2) part Finset.univ j with hWdef
  have hmk : m ≤ σ ^ 2 / (2 * k) := by
    have h1 : σ ^ 4 / 72 ≤ σ ^ 2 / (2 * k) :=
      hdiv _ _ _ _ (by norm_num) (by positivity) (by nlinarith [hk36, hσsq])
    have h2 : m ≤ σ ^ 4 / 72 := by
      have hC2 : (72 : ℝ) ≤ 4 * C ^ 2 := by nlinarith [hC13]
      have hs4 : (0 : ℝ) < σ ^ 4 := pow_pos hσ 4
      rw [hmdef]
      exact hdiv _ _ _ _ (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_left hC2 (le_of_lt hs4))
    linarith
  have hWlow : ∀ j, σ ^ 2 / (2 * k) ≤ W j := by
    intro j
    have h := hpart j
    rw [hsum] at h
    have hsplit : σ ^ 2 / (k : ℝ) - σ ^ 2 / (2 * k) = σ ^ 2 / (2 * k) := by
      field_simp; ring
    rw [hWdef]
    linarith
  have hWpos : ∀ j, (0 : ℝ) < W j := fun j =>
    lt_of_lt_of_le (by positivity) (hWlow j)
  -- the block standard deviations
  set w : Fin k → ℝ := fun j => Real.sqrt (W j) with hwdef
  have hwpos : ∀ j, 0 < w j := fun j => Real.sqrt_pos.mpr (hWpos j)
  have hwsq : ∀ j, w j ^ 2 = ∑ i, blockCoeff α part j i ^ 2 := by
    intro j
    have hbl : ForMathlib.blockLoad (fun i => α i ^ 2) part Finset.univ j
        = ∑ i, blockCoeff α part j i ^ 2 := by
      show ∑ i ∈ Finset.univ.filter (fun i => part i = j), α i ^ 2 = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [blockCoeff]
      split_ifs <;> ring
    have hW : w j ^ 2 = W j := Real.sq_sqrt (le_of_lt (hWpos j))
    rw [hW]
    exact hbl
  -- each block is at least `4/k`, so the thresholds sum to at least `4`
  have hwlow : ∀ j, (4 : ℝ) / k ≤ w j := by
    intro j
    have h1 : (4 : ℝ) / k = Real.sqrt (((4 : ℝ) / k) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    rw [hwdef, h1]
    refine Real.sqrt_le_sqrt (le_trans ?_ (hWlow j))
    rw [div_pow]
    exact hdiv _ _ _ _ (by positivity) (by positivity) (by nlinarith [hk32, hk0])
  have hsumw : (4 : ℝ) ≤ ∑ j : Fin k, w j := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hwlow j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hc : (k : ℝ) * (4 / k) = 4 := by field_simp
    linarith
  have hbig : (2 : ℝ) ≤ ∑ j : Fin k, w j / 2 := by
    rw [← Finset.sum_div]
    linarith
  -- the block tail bound
  have hblocks := Boolean.Cube.rademacher_lower_tail_blocks α part w hwpos hwsq
  -- `exp(-(4C)/σ²) ≤ (3/32)^k`
  have hpow : ((3 : ℝ) / 32) ^ k = Real.exp (-((k : ℝ) * L32)) := by
    have h1 : Real.log ((3 : ℝ) / 32) = -L32 := by
      rw [hL32def, show (3 : ℝ) / 32 = ((32 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv]
    calc ((3 : ℝ) / 32) ^ k = (Real.exp (Real.log ((3 : ℝ) / 32))) ^ k := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((k : ℝ) * Real.log ((3 : ℝ) / 32)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((k : ℝ) * L32)) := by rw [h1]; ring_nf
  have hkL : (k : ℝ) * L32 ≤ 4 * C / σ ^ 2 := by
    have h1 : (k : ℝ) * L32 ≤ (36 / σ ^ 2) * L32 :=
      mul_le_mul_of_nonneg_right hkhigh (by linarith)
    have h2 : (36 / σ ^ 2) * L32 = 36 * L32 / σ ^ 2 := by ring
    have h3 : 36 * L32 / σ ^ 2 ≤ 4 * C / σ ^ 2 := by
      refine hdiv _ _ _ _ hσsq hσsq ?_
      have hnum : 36 * L32 ≤ 4 * C := by rw [hCdef]; linarith
      nlinarith [hσsq]
    linarith
  have hexp : Real.exp (-(4 * C) / σ ^ 2) ≤ ((3 : ℝ) / 32) ^ k := by
    rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  -- assemble
  refine le_trans hexp (le_trans hblocks ?_)
  refine Boolean.Cube.avg_le_avg fun x => ?_
  split_ifs with h1 h2
  · exact le_refl 1
  · exact absurd (le_trans hbig (le_of_lt h1)) h2
  · norm_num
  · exact le_refl 0

end Probability
