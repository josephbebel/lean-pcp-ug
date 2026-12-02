import UniqueGames.LongCodeMOO.Zeta.Truncation

/-!
# Cross Fourier identities for long-code noise correlation

For two `q`-ary long-code functions `f, g`, the noise correlation `⟨f, T_ρ g⟩` equals
`∑_α ρ^{|α|} f̂(α) conj(ĝ(α))` (`longCodeInner_eq_fourierCrossWeightedSumC`). This file splits that
sum at degree `d` and bounds the high-degree tail by `ρ^{d+1} √(Var f) √(Var g)`; for
`[0, 1]`-valued functions the truncation error is at most `ρ^{d+1}`. This is the two-function
version of the truncation in `UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection`, applied
before the Lindeberg replacement theorem.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The low-degree part `∑_{|α| ≤ d} ρ^{|α|} f̂(α) conj(ĝ(α))` of the cross Fourier expansion of
`⟨f, T_ρ g⟩`. -/
def longCodeLowDegreeCrossWeightedFourierSumC
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) : ℂ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
    (fun α =>
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) g α))

/-- The high-degree part `∑_{|α| > d} ρ^{|α|} f̂(α) conj(ĝ(α))` of the cross Fourier expansion of
`⟨f, T_ρ g⟩`. -/
def longCodeHighDegreeCrossWeightedFourierSumC
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) : ℂ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α)
    (fun α =>
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) g α))

/-- Monotonicity of finite uniform averages. -/
theorem avg_le_avg_of_mono_crossFourier
    {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) :
    Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => h a)
    (Nat.cast_nonneg _)

/-- The cross Fourier formula `⟨f, T_ρ g⟩ = ∑_α ρ^{|α|} f̂(α) conj(ĝ(α))` for the long-code noise
operator. -/
theorem longCodeInner_eq_fourierCrossWeightedSumC
    {q R : ℕ} [NeZero q] (ρ : ℝ) (f g : LongCodeRealFunc q R) :
    ((longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ))
      =
    ∑ α : LongCodePoint q R,
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) g α) := by
  have hnoiseC :
      longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g) =
        longCodeComplexify (longCodeNoise (q := q) (R := R) ρ g) :=
    longCodeNoiseC_complexify_eq (q := q) (R := R) ρ g
  have hparseval :=
    longCodeParseval (q := q) (R := R) (longCodeComplexify f)
      (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g))
  have hleft :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeComplexify f x *
            conj (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g) x)
        =
      (longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ) := by
    rw [hnoiseC]
    unfold longCodeInner Probability.avg longCodeComplexify
    simp [div_eq_mul_inv, mul_comm]
  calc
    (longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ)
      =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ x : LongCodePoint q R,
        longCodeComplexify f x *
          conj (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g) x) := by
        rw [hleft]
    _ =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g)) α) := hparseval
    _ =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) α *
        conj (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify g) α) := by
        refine Finset.sum_congr rfl ?_
        intro α _hα
        rw [longCodeNoiseC_fourierCoeff_eq]
    _ =
    ∑ α : LongCodePoint q R,
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) g α) := by
        refine Finset.sum_congr rfl ?_
        intro α _hα
        unfold longCodeFourierCoeffReal
        rw [map_mul]
        simp
        ring

/-- Exact low/high degree split of the cross Fourier noise-correlation expansion. -/
theorem longCodeInner_eq_lowDegreeCrossWeightedFourierSum_add_highDegreeCrossWeightedFourierSumC
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) :
    ((longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ))
      =
    longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g +
      longCodeHighDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g := by
  rw [longCodeInner_eq_fourierCrossWeightedSumC (q := q) (R := R) ρ f g]
  unfold longCodeLowDegreeCrossWeightedFourierSumC
    longCodeHighDegreeCrossWeightedFourierSumC
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ)
    (p := fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)]
  simp [not_le]

/-- Finite Cauchy-Schwarz for complex coefficient norms. -/
theorem sum_norm_mul_norm_le_sqrt_sum_normSq_mul_sqrt_sum_normSq_cross
    {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    (∑ x ∈ s, ‖f x‖ * ‖g x‖)
      ≤
    Real.sqrt (∑ x ∈ s, Complex.normSq (f x)) *
      Real.sqrt (∑ x ∈ s, Complex.normSq (g x)) := by
  classical
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun x => ‖f x‖) (fun x => ‖g x‖)
  simpa [Complex.normSq_eq_norm_sq] using hcs

/--
The high-degree cross Fourier tail is bounded by the high-degree noise factor
times the square-root variances of the two endpoints.
-/
theorem norm_highDegreeCrossWeightedFourierSumC_le_pow_mul_sqrt_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) :
    ‖longCodeHighDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g‖
      ≤
    ρ ^ (d + 1) * Real.sqrt (longCodeVariance f) * Real.sqrt (longCodeVariance g) := by
  classical
  let high : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α
  let cf : LongCodePoint q R → ℂ :=
    fun α => longCodeFourierCoeffReal (q := q) (R := R) f α
  let cg : LongCodePoint q R → ℂ :=
    fun α => longCodeFourierCoeffReal (q := q) (R := R) g α
  let term : LongCodePoint q R → ℂ := fun α =>
    ((ρ : ℂ) ^ longCodeDegree (q := q) α) * cf α * conj (cg α)
  have hnorm_sum :
      ‖Finset.sum high term‖ ≤ Finset.sum high fun α => ‖term α‖ := by
    exact norm_sum_le high term
  have hterm :
      ∀ α ∈ high, ‖term α‖ ≤ ρ ^ (d + 1) * (‖cf α‖ * ‖cg α‖) := by
    intro α hα
    have hdeg : d < longCodeDegree (q := q) α := by
      simpa [high] using hα
    have hpow_le :
        ρ ^ longCodeDegree (q := q) α ≤ ρ ^ (d + 1) :=
      pow_le_pow_of_le_one hρ0 hρ1 (Nat.succ_le_of_lt hdeg)
    have hnormpow :
        ‖((ρ : ℂ) ^ longCodeDegree (q := q) α)‖ =
          ρ ^ longCodeDegree (q := q) α := by
      simp [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hρ0]
    calc
      ‖term α‖ =
          ρ ^ longCodeDegree (q := q) α * ‖cf α‖ * ‖cg α‖ := by
            simp [term, hnormpow, mul_assoc]
      _ ≤ ρ ^ (d + 1) * ‖cf α‖ * ‖cg α‖ := by
            gcongr
      _ = ρ ^ (d + 1) * (‖cf α‖ * ‖cg α‖) := by ring
  have hsum_term :
      Finset.sum high (fun α => ‖term α‖)
        ≤
      Finset.sum high fun α => ρ ^ (d + 1) * (‖cf α‖ * ‖cg α‖) := by
    exact Finset.sum_le_sum fun α hα => hterm α hα
  have hsum_factor :
      Finset.sum high (fun α => ρ ^ (d + 1) * (‖cf α‖ * ‖cg α‖))
        =
      ρ ^ (d + 1) * Finset.sum high (fun α => ‖cf α‖ * ‖cg α‖) := by
    rw [Finset.mul_sum]
  have hcs :
      Finset.sum high (fun α => ‖cf α‖ * ‖cg α‖)
        ≤
      Real.sqrt (Finset.sum high fun α => Complex.normSq (cf α)) *
        Real.sqrt (Finset.sum high fun α => Complex.normSq (cg α)) := by
    simpa using
      (sum_norm_mul_norm_le_sqrt_sum_normSq_mul_sqrt_sum_normSq_cross
        high cf cg)
  have hmass_f :
      Finset.sum high (fun α => Complex.normSq (cf α))
        ≤ longCodeVariance f := by
    simpa [high, cf, longCodeHighDegreeFourierMass] using
      (longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d f)
  have hmass_g :
      Finset.sum high (fun α => Complex.normSq (cg α))
        ≤ longCodeVariance g := by
    simpa [high, cg, longCodeHighDegreeFourierMass] using
      (longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d g)
  have hsqrt :
      Real.sqrt (Finset.sum high fun α => Complex.normSq (cf α)) *
          Real.sqrt (Finset.sum high fun α => Complex.normSq (cg α))
        ≤
      Real.sqrt (longCodeVariance f) * Real.sqrt (longCodeVariance g) := by
    exact mul_le_mul
      (Real.sqrt_le_sqrt hmass_f)
      (Real.sqrt_le_sqrt hmass_g)
      (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have htail_nonneg : 0 ≤ ρ ^ (d + 1) := pow_nonneg hρ0 _
  calc
    ‖longCodeHighDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g‖
        =
      ‖Finset.sum high term‖ := by
        rfl
    _ ≤ Finset.sum high fun α => ‖term α‖ := hnorm_sum
    _ ≤ Finset.sum high fun α => ρ ^ (d + 1) * (‖cf α‖ * ‖cg α‖) := hsum_term
    _ = ρ ^ (d + 1) * Finset.sum high (fun α => ‖cf α‖ * ‖cg α‖) := hsum_factor
    _ ≤ ρ ^ (d + 1) *
          (Real.sqrt (Finset.sum high fun α => Complex.normSq (cf α)) *
            Real.sqrt (Finset.sum high fun α => Complex.normSq (cg α))) := by
          exact mul_le_mul_of_nonneg_left hcs htail_nonneg
    _ ≤ ρ ^ (d + 1) * Real.sqrt (longCodeVariance f) *
          Real.sqrt (longCodeVariance g) := by
          nlinarith [mul_le_mul_of_nonneg_left hsqrt htail_nonneg,
            Real.sqrt_nonneg (longCodeVariance g)]

/--
The full two-function noise correlation differs from its degree-`d` cross
Fourier truncation by the high-degree tail.
-/
theorem norm_longCodeInner_sub_lowDegreeCrossWeightedFourierSumC_le_pow_mul_sqrt_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) :
    ‖((longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ) -
        longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g)‖
      ≤
    ρ ^ (d + 1) * Real.sqrt (longCodeVariance f) * Real.sqrt (longCodeVariance g) := by
  have hsplit :=
    longCodeInner_eq_lowDegreeCrossWeightedFourierSum_add_highDegreeCrossWeightedFourierSumC
      (q := q) (R := R) ρ d f g
  have hdiff :
      ((longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ) -
          longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g)
        =
      longCodeHighDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g := by
    rw [hsplit]
    ring
  rw [hdiff]
  exact norm_highDegreeCrossWeightedFourierSumC_le_pow_mul_sqrt_variance
    (q := q) (R := R) hρ0 hρ1 d f g

/-- For `[0,1]`-valued long-code functions, the variance is at most one. -/
theorem longCodeVariance_le_one_of_unitInterval_crossFourier
    {q R : ℕ} [NeZero q] {h : LongCodeRealFunc q R}
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeVariance h ≤ 1 := by
  unfold longCodeVariance longCodeMean
  have hsq_le_mean :
      Probability.avg (fun x : LongCodePoint q R => h x ^ 2) ≤ Probability.avg h := by
    exact avg_le_avg_of_mono_crossFourier fun x =>
      sq_le_self_of_unit_interval (hh0 x) (hh1 x)
  have hmean_le_one :
      Probability.avg h ≤ 1 := by
    calc
      Probability.avg h ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
        exact avg_le_avg_of_mono_crossFourier fun x => hh1 x
      _ = 1 := by
        simp [Probability.avg]
  have hmean_sq_nonneg : 0 ≤ Probability.avg h ^ 2 := sq_nonneg _
  linarith

/--
The square-root variance factor in the cross tail estimate is at most one for
`[0,1]`-valued long-code functions.
-/
theorem Real.sqrt_longCodeVariance_le_one_of_unitInterval_crossFourier
    {q R : ℕ} [NeZero q] {h : LongCodeRealFunc q R}
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    Real.sqrt (longCodeVariance h) ≤ 1 := by
  have hvar :=
    longCodeVariance_le_one_of_unitInterval_crossFourier
      (q := q) (R := R) (h := h) hh0 hh1
  simpa using Real.sqrt_le_sqrt hvar

/--
For two `[0,1]`-valued long-code functions, the degree-`d` cross Fourier
truncation has error at most `ρ^(d+1)`.
-/
theorem norm_longCodeInner_sub_lowDegreeCrossWeightedFourierSumC_le_pow_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) {f g : LongCodeRealFunc q R}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ‖((longCodeInner (q := q) (R := R) f
          (longCodeNoise (q := q) (R := R) ρ g) : ℂ) -
        longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g)‖
      ≤ ρ ^ (d + 1) := by
  have htail :=
    norm_longCodeInner_sub_lowDegreeCrossWeightedFourierSumC_le_pow_mul_sqrt_variance
      (q := q) (R := R) hρ0 hρ1 d f g
  have hsf :
      Real.sqrt (longCodeVariance f) ≤ 1 :=
    Real.sqrt_longCodeVariance_le_one_of_unitInterval_crossFourier
      (q := q) (R := R) (h := f) hf0 hf1
  have hsg :
      Real.sqrt (longCodeVariance g) ≤ 1 :=
    Real.sqrt_longCodeVariance_le_one_of_unitInterval_crossFourier
      (q := q) (R := R) (h := g) hg0 hg1
  have hsf_nonneg : 0 ≤ Real.sqrt (longCodeVariance f) := Real.sqrt_nonneg _
  have hsg_nonneg : 0 ≤ Real.sqrt (longCodeVariance g) := Real.sqrt_nonneg _
  have hpow_nonneg : 0 ≤ ρ ^ (d + 1) := pow_nonneg hρ0 _
  have hsqrt_prod :
      Real.sqrt (longCodeVariance f) * Real.sqrt (longCodeVariance g) ≤ 1 := by
    nlinarith
  have hfactor :
      ρ ^ (d + 1) * Real.sqrt (longCodeVariance f) *
          Real.sqrt (longCodeVariance g)
        ≤ ρ ^ (d + 1) := by
    calc
      ρ ^ (d + 1) * Real.sqrt (longCodeVariance f) *
          Real.sqrt (longCodeVariance g)
          = ρ ^ (d + 1) *
              (Real.sqrt (longCodeVariance f) * Real.sqrt (longCodeVariance g)) := by
            ring
      _ ≤ ρ ^ (d + 1) * 1 := by
            exact mul_le_mul_of_nonneg_left hsqrt_prod hpow_nonneg
      _ = ρ ^ (d + 1) := by
            ring
  exact le_trans htail hfactor

/--
Real-valued form of the cross-Fourier truncation: the full noisy correlation is
at most the real part of the low-degree truncation plus the high-degree tail.
-/
theorem longCodeInner_le_re_lowDegreeCrossWeightedFourierSumC_add_pow_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) {f g : LongCodeRealFunc q R}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g)
      ≤
    (longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g).re
      + ρ ^ (d + 1) := by
  let z : ℂ :=
    ((longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) ρ g) : ℂ) -
      longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g)
  have hnorm :
      ‖z‖ ≤ ρ ^ (d + 1) := by
    simpa [z] using
      (norm_longCodeInner_sub_lowDegreeCrossWeightedFourierSumC_le_pow_of_unitInterval
        (q := q) (R := R) hρ0 hρ1 d hf0 hf1 hg0 hg1)
  have hre :
      longCodeInner (q := q) (R := R) f
          (longCodeNoise (q := q) (R := R) ρ g) -
        (longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g).re
        ≤ ρ ^ (d + 1) := by
    calc
      longCodeInner (q := q) (R := R) f
          (longCodeNoise (q := q) (R := R) ρ g) -
        (longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g).re
          = z.re := by
            simp [z]
      _ ≤ ‖z‖ := Complex.re_le_norm z
      _ ≤ ρ ^ (d + 1) := hnorm
  linarith

/--
If the selected truncation degree makes `ρ^(d+1) ≤ ε`, the full noisy
correlation is controlled by the low-degree cross Fourier truncation up to
`ε`.
-/
theorem longCodeInner_le_re_lowDegreeCrossWeightedFourierSumC_add_eps_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {d : ℕ} (htail : ρ ^ (d + 1) ≤ ε) {f g : LongCodeRealFunc q R}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g)
      ≤
    (longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) ρ d f g).re
      + ε := by
  have hpow :=
    longCodeInner_le_re_lowDegreeCrossWeightedFourierSumC_add_pow_of_unitInterval
      (q := q) (R := R) hρ0 hρ1 d hf0 hf1 hg0 hg1
  linarith

end

end
end UniqueGames
