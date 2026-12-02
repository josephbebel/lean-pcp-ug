import UniqueGames.LongCodeMOO.Coordinates.LowDegreeWeightedInfluence
import UniqueGames.LongCodeMOO.Zeta.Truncation

/-!
# Influences of a smoothed function: the high-degree tail

For the smoothed long-code function `T_λ h`, the influence of coordinate `i` is the Fourier mass
on frequencies using `i`, weighted by `λ^{2|α|}` (`longCodeWeightedInfluence (λ^2) h i`).
Splitting at degree `d` shows that it is at most the degree-`≤ d` influence of `h` plus the tail
`λ^{2(d+1)} · Var h`, and plus `λ^{2(d+1)}` when `h` is `[0, 1]`-valued. This file proves these
bounds, their consequence for coordinates that have small low-degree influence in one of two
functions, and the summed form over all coordinates. They are used to verify the low-influence
hypotheses of the invariance principle of Mossel, O'Donnell and Oleszkiewicz (MOO) for smoothed
functions.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The full long-code noise operator preserves the uniform mean. -/
theorem longCodeMean_noise_eq_mean
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) :
    longCodeMean (longCodeNoise (q := q) (R := R) ρ h) = longCodeMean h := by
  have hcoeff :
      longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) ρ h) 0
        =
      longCodeFourierCoeffReal (q := q) (R := R) h 0 := by
    unfold longCodeFourierCoeffReal
    rw [← longCodeNoiseC_complexify_eq (q := q) (R := R) ρ h]
    rw [longCodeNoiseC_fourierCoeff_eq]
    simp [longCodeDegree, longCodeSupport]
  apply Complex.ofReal_injective
  calc
    ((longCodeMean (longCodeNoise (q := q) (R := R) ρ h) : ℝ) : ℂ)
        =
      longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) ρ h) 0 := by
        rw [longCodeFourierCoeffReal_zero_eq_mean]
    _ = longCodeFourierCoeffReal (q := q) (R := R) h 0 := hcoeff
    _ = (longCodeMean h : ℂ) := by
        rw [longCodeFourierCoeffReal_zero_eq_mean]

/-- The weighted influence `∑_{α i ≠ 0} ρ^{|α|} |ĥ(α)|^2` of coordinate `i`. With `ρ = λ^2` it is
the influence of `i` in the smoothed function `T_λ h`. -/
def longCodeWeightedInfluence
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R => α i ≠ 0)
    (fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- The high-degree part `∑_{α i ≠ 0, |α| > d} ρ^{|α|} |ĥ(α)|^2` of the weighted influence of
coordinate `i`. -/
def longCodeHighDegreeWeightedInfluence
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ d < longCodeDegree (q := q) α)
    (fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

theorem longCodeWeightedInfluence_eq_lowDegree_add_highDegree
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeWeightedInfluence (q := q) (R := R) ρ h i
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i +
      longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i := by
  unfold longCodeWeightedInfluence longCodeLowDegreeWeightedInfluence
    longCodeHighDegreeWeightedInfluence
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter fun α : LongCodePoint q R => α i ≠ 0)
    (p := fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
    (f := fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))]
  rw [Finset.filter_filter, Finset.filter_filter]
  simp [not_le]

theorem longCodeHighDegreeWeightedInfluence_le_pow_mul_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i
      ≤ ρ ^ (d + 1) * longCodeVariance h := by
  classical
  let coordHigh : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ d < longCodeDegree (q := q) α
  have hweighted :
      longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i
        ≤
      Finset.sum coordHigh
        (fun α =>
          ρ ^ (d + 1) *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
    unfold longCodeHighDegreeWeightedInfluence
    exact Finset.sum_le_sum fun α hα => by
      have hdeg : d < longCodeDegree (q := q) α := by
        exact (Finset.mem_filter.mp hα).2.2
      have hpow : ρ ^ longCodeDegree (q := q) α ≤ ρ ^ (d + 1) :=
        pow_le_pow_of_le_one hρ0 hρ1 (Nat.succ_le_of_lt hdeg)
      exact mul_le_mul_of_nonneg_right hpow (Complex.normSq_nonneg _)
  have hcoordMass :
      Finset.sum coordHigh
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
        ≤ longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
    unfold longCodeHighDegreeFourierMass
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro α hα
        simp [coordHigh] at hα ⊢
        exact hα.2)
      (by
        intro α _hα _hnot
        exact Complex.normSq_nonneg _)
  have htailMass :
      Finset.sum coordHigh
        (fun α =>
          ρ ^ (d + 1) *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
        ≤ ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
    calc
      Finset.sum coordHigh
          (fun α =>
            ρ ^ (d + 1) *
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
          =
        ρ ^ (d + 1) *
          Finset.sum coordHigh
            (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          rw [Finset.mul_sum]
      _ ≤ ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
          exact mul_le_mul_of_nonneg_left hcoordMass (pow_nonneg hρ0 _)
  have htailVariance :
      ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h
        ≤ ρ ^ (d + 1) * longCodeVariance h := by
    exact mul_le_mul_of_nonneg_left
      (longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d h)
      (pow_nonneg hρ0 _)
  exact hweighted.trans (htailMass.trans htailVariance)

/--
For `0 ≤ ρ ≤ 1`, the `ρ`-weighted influence of coordinate `i` is at most its degree-`≤ d`
influence plus the high-degree tail `ρ^(d+1) · Var h`.

Use this with `ρ = λ^2` to obtain
`Inf_i(T_λ h) ≤ Inf_i^{≤ d}(h) + λ^(2(d+1)) * Var(h)`.
-/
theorem longCodeWeightedInfluence_le_lowDegreeInfluence_add_powTail_mul_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeWeightedInfluence (q := q) (R := R) ρ h i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i +
      ρ ^ (d + 1) * longCodeVariance h := by
  rw [longCodeWeightedInfluence_eq_lowDegree_add_highDegree
    (q := q) (R := R) ρ d h i]
  have hlow :
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i
        ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i :=
    longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence
      (q := q) (R := R) hρ0 hρ1 d i h
  have hhigh :
      longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i
        ≤ ρ ^ (d + 1) * longCodeVariance h :=
    longCodeHighDegreeWeightedInfluence_le_pow_mul_variance
      (q := q) (R := R) hρ0 hρ1 d h i
  linarith

/--
The smoothing tail estimate for bounded functions: for `0 ≤ ρ ≤ 1` and `0 ≤ h ≤ 1`, the variance
factor is at most one, so `Inf_i(T_λ h) ≤ Inf_i^{≤ d}(h) + λ^(2(d+1))` after setting `ρ = λ^2`.
-/
theorem longCodeWeightedInfluence_le_lowDegreeInfluence_add_powTail_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeWeightedInfluence (q := q) (R := R) ρ h i
      ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i + ρ ^ (d + 1) := by
  have havg_mono :
      ∀ {f g : LongCodePoint q R → ℝ}, (∀ x, f x ≤ g x) → Probability.avg f ≤ Probability.avg g := by
    intro f g hfg
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _hx => hfg x)
      (Nat.cast_nonneg _)
  have hvar_le_one : longCodeVariance h ≤ 1 := by
    unfold longCodeVariance longCodeMean
    have hsq_avg :
        Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) ≤ 1 := by
      calc
        Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)
            ≤ Probability.avg h := by
              exact havg_mono fun x => sq_le_self_of_unit_interval (hh0 x) (hh1 x)
        _ ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
              exact havg_mono hh1
        _ = 1 := by
              simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))
    have hmean_sq_nonneg : 0 ≤ (Probability.avg h) ^ 2 := sq_nonneg _
    linarith
  have hmain :
      longCodeWeightedInfluence (q := q) (R := R) ρ h i
        ≤
      longCodeLowDegreeInfluence (q := q) (R := R) d h i +
        ρ ^ (d + 1) * longCodeVariance h :=
    longCodeWeightedInfluence_le_lowDegreeInfluence_add_powTail_mul_variance
      (q := q) (R := R) hρ0 hρ1 d h i
  have htail :
      ρ ^ (d + 1) * longCodeVariance h ≤ ρ ^ (d + 1) := by
    calc
      ρ ^ (d + 1) * longCodeVariance h
          ≤ ρ ^ (d + 1) * 1 := by
            exact mul_le_mul_of_nonneg_left hvar_le_one (pow_nonneg hρ0 _)
      _ = ρ ^ (d + 1) := by ring
  linarith

/-- The smoothing tail estimate with `ρ = λ^2`: for `0 ≤ λ ≤ 1` and `[0, 1]`-valued `h`,
`Inf_i(T_λ h) ≤ Inf_i^{≤ d}(h) + λ^(2(d+1))`. -/
theorem longCodeWeightedInfluence_le_lowDegreeInfluence_add_lamTail_of_unitInterval
    {q R : ℕ} [NeZero q] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i
      ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i +
        lam ^ (2 * (d + 1)) := by
  have hρ0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hρ1 : lam ^ 2 ≤ 1 := by nlinarith
  have htail :=
    longCodeWeightedInfluence_le_lowDegreeInfluence_add_powTail_of_unitInterval
      (q := q) (R := R) (ρ := lam ^ 2) hρ0 hρ1 d h i hh0 hh1
  simpa [pow_mul] using htail

/--
If the smaller of the degree-`≤ d` influences of `f` and `g` at coordinate `i` is at most `τ`,
then the smaller of their smoothed influences at `i` is at most `τ + λ^(2(d+1))` (for
`0 ≤ λ ≤ 1` and `[0, 1]`-valued `f`, `g`).
-/
theorem min_longCodeWeightedInfluence_le_tau_add_lamTail_of_noCommon_unitInterval
    {q R : ℕ} [NeZero q] {lam τ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) (i : Fin R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hno :
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d g i)
          ≤ τ) :
    min
      (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f i)
      (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) g i)
        ≤ τ + lam ^ (2 * (d + 1)) := by
  have hf_tail :
      longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f i
        ≤ longCodeLowDegreeInfluence (q := q) (R := R) d f i +
          lam ^ (2 * (d + 1)) :=
    longCodeWeightedInfluence_le_lowDegreeInfluence_add_lamTail_of_unitInterval
      (q := q) (R := R) hlam0 hlam1 d f i hf0 hf1
  have hg_tail :
      longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) g i
        ≤ longCodeLowDegreeInfluence (q := q) (R := R) d g i +
          lam ^ (2 * (d + 1)) :=
    longCodeWeightedInfluence_le_lowDegreeInfluence_add_lamTail_of_unitInterval
      (q := q) (R := R) hlam0 hlam1 d g i hg0 hg1
  have hle :
      min
        (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f i)
        (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) g i)
          ≤
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i +
          lam ^ (2 * (d + 1)))
        (longCodeLowDegreeInfluence (q := q) (R := R) d g i +
          lam ^ (2 * (d + 1))) :=
    min_le_min hf_tail hg_tail
  have hshift :
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i +
          lam ^ (2 * (d + 1)))
        (longCodeLowDegreeInfluence (q := q) (R := R) d g i +
          lam ^ (2 * (d + 1)))
        =
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d g i) +
          lam ^ (2 * (d + 1)) := by
    simpa using
      (min_add_add_right
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d g i)
        (lam ^ (2 * (d + 1))))
  linarith

/--
Summed form of the smoothing tail estimate: the sum of the smoothed influences of a
`[0, 1]`-valued `h` is at most the sum of its degree-`≤ d` influences plus `R · λ^(2(d+1))`.
-/
theorem sum_longCodeWeightedInfluence_le_sum_lowDegreeInfluence_add_card_lamTail
    {q R : ℕ} [NeZero q] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (∑ i : Fin R, longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i)
      ≤
    (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i) +
      (R : ℝ) * lam ^ (2 * (d + 1)) := by
  have hpoint :
      ∀ i : Fin R,
        longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i
          ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i +
            lam ^ (2 * (d + 1)) := by
    intro i
    exact longCodeWeightedInfluence_le_lowDegreeInfluence_add_lamTail_of_unitInterval
      (q := q) (R := R) hlam0 hlam1 d h i hh0 hh1
  calc
    (∑ i : Fin R, longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i)
        ≤ ∑ i : Fin R,
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i +
            lam ^ (2 * (d + 1))) := by
          exact Finset.sum_le_sum fun i _hi => hpoint i
    _ =
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i) +
        (R : ℝ) * lam ^ (2 * (d + 1)) := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]

end

end
end UniqueGames
