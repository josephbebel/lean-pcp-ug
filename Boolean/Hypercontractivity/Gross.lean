import Boolean.Hypercontractivity.LogSobolev
import Boolean.Fourier.NoiseDiagonalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Boolean.Cube

noncomputable section

open Classical
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# Gross hypercontractivity on the Boolean cube

We use the sharp cube log-Sobolev inequality `cube_logSobolev` and Gross's argument to bound
the `q(t)`-norm of `cubeSemigroup t f` by the 2-norm of `f`, where `t ≥ 0` and
`q(t) = 1 + exp(2t)` (`cubeSemigroup_hypercontractive`). For `ρ = exp(-t)`, the output exponent
is `q = 1 + ρ⁻²` and `0 < ρ ≤ 1`.

The ingredients are the generator `cubeGen` and the semigroup ODE `∂ₜ Pₜ f = L(Pₜ f)`, the
Stroock–Varopoulos inequality comparing the energy of `u^(q/2)` with `-E[u^(q-1) L u]`, and the
monotonicity of `Φ(t) = log ‖Pₜ f + ε‖_{q(t)}^{q(t)} / q(t)`.
-/

/-! ## Generator and semigroup -/

/-- Markov generator for the cube noise semigroup (in the `t`-parameter):
`L f = ∑ᵢ (C₁ i f - f)`. On characters, `L(χ_S) = -(S.card) • χ_S`. -/
noncomputable def cubeGen (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ∑ i : ι, (C₁ i f x - f x)

/-- Dirichlet form for the cube generator (sum of squared coordinate gradients). -/
noncomputable def cubeEnergy (f : Ω ι → ℝ) : ℝ :=
  ∑ i : ι, avg (fun x => (f x - C₁ i f x) ^ 2)

lemma cube_logSobolev_energy (f : Ω ι → ℝ) :
    Ent (ι := ι) (fun x => (f x) ^ 2) ≤ 2 * cubeEnergy (ι := ι) f := by
  simpa [cubeEnergy] using (cube_logSobolev (ι := ι) f)

/-! ### Characters and the generator -/

omit [Fintype ι] in
lemma C₁_chi_eq (i : ι) (S : Finset ι) :
    C₁ i (χ S) = fun x => (if i ∈ S then 0 else χ S x) := by
  funext x
  unfold C₁
  by_cases hi : i ∈ S
  · have hflip : χ S (flipAt i x) = -χ S x := χ_flipAt_mem (ι := ι) S i x hi
    have : (χ S x + χ S (flipAt i x)) / 2 = 0 := by
      rw [hflip]
      ring
    simpa [hi, this]
  · have hflip : χ S (flipAt i x) = χ S x := χ_flipAt_not_mem (ι := ι) S i x hi
    have : (χ S x + χ S (flipAt i x)) / 2 = χ S x := by
      rw [hflip]
      ring
    simpa [hi, this]

lemma cubeGen_chi (S : Finset ι) :
    cubeGen (ι := ι) (χ S) = fun x => -(S.card : ℝ) * χ S x := by
  classical
  funext x
  unfold cubeGen
  have hterm :
      (∑ i : ι, (C₁ i (χ S) x - χ S x))
        = ∑ i : ι, (if i ∈ S then (-χ S x) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ S
    · have hC : C₁ i (χ S) x = 0 := by
        simpa [hi] using congrFun (C₁_chi_eq (ι := ι) i S) x
      rw [hC]
      simp only [zero_sub, hi, ↓reduceIte]
    · have hC : C₁ i (χ S) x = χ S x := by
        simpa [hi] using congrFun (C₁_chi_eq (ι := ι) i S) x
      rw [hC]
      simp only [sub_self, hi, ↓reduceIte]
  rw [hterm]
  -- split the sum over `univ` into `S` and its complement
  let f : ι → ℝ := fun i => if i ∈ S then (-χ S x) else 0
  have hsplit :
      (∑ i : ι, f i) = ∑ i ∈ S, (-χ S x) := by
    classical
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, Finset.sum_const,
      nsmul_eq_mul, f]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, Finset.sum_const,
    nsmul_eq_mul, neg_mul]

/-! ### Fourier-spectral semigroup -/

/-- The cube noise semigroup in time parameter `t`:
`Pₜ f = ∑_S exp(-t*|S|) f̂(S) χ_S`. -/
noncomputable def cubeSemigroup (t : ℝ) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ∑ S : Finset ι, Real.exp (-t * (S.card : ℝ)) * fhat f S * χ S x

lemma cubeSemigroup_zero (f : Ω ι → ℝ) : cubeSemigroup (ι := ι) 0 f = f := by
  classical
  funext x
  unfold cubeSemigroup
  -- `exp(0) = 1`
  have :
      (∑ S : Finset ι, Real.exp (-0 * (S.card : ℝ)) * fhat f S * χ S x)
        = ∑ S : Finset ι, fhat f S * χ S x := by
    refine Finset.sum_congr rfl ?_
    intro S _hS
    simp
  -- compare with Fourier expansion of `f`
  simpa [this] using (congrFun (fourier_expand f) x).symm

lemma cubeSemigroup_eq_Tρ_spec (t : ℝ) (f : Ω ι → ℝ) :
    cubeSemigroup (ι := ι) t f = Tρ_spec (ι := ι) (Real.exp (-t)) f := by
  classical
  funext x
  unfold cubeSemigroup Tρ_spec
  refine Finset.sum_congr rfl ?_
  intro S _
  -- `exp (-t*|S|) = (exp (-t))^|S|`
  have hExp : Real.exp (-t * (S.card : ℝ)) = (Real.exp (-t)) ^ (S.card : ℕ) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (Real.exp_natCast_mul S.card (-t))
  rw [hExp]

/-- The cube semigroup is the noise operator: `Pₜ = Tρ` with `ρ = exp(-t)`. -/
lemma cubeSemigroup_eq_Tρ (t : ℝ) (f : Ω ι → ℝ) :
    cubeSemigroup (ι := ι) t f = Tρ (ι := ι) (Real.exp (-t)) f := by
  -- compare Fourier coefficients using `fourier_expand`
  classical
  ext x
  have hx :
      Tρ (ι := ι) (Real.exp (-t)) f x
        = ∑ S : Finset ι, fhat (Tρ (ι := ι) (Real.exp (-t)) f) S * χ S x := by
    simpa using congrFun (fourier_expand (Tρ (ι := ι) (Real.exp (-t)) f)) x
  rw [hx]
  unfold cubeSemigroup
  refine Finset.sum_congr rfl ?_
  intro S _
  -- the Fourier coefficient of `Tρ` at `S` is scaled by `ρ ^ |S|`
  rw [fhat_Tρ]
  -- rewrite `(exp (-t))^|S|` as `exp(-t*|S|)`
  have hExp : (Real.exp (-t)) ^ (S.card : ℕ) = Real.exp (-t * (S.card : ℝ)) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (Real.exp_natCast_mul S.card (-t)).symm
  rw [hExp]

/-! ## A two-point power inequality (Stroock–Varopoulos) -/

open MeasureTheory

lemma integral_restrict_Ioc_eq_intervalIntegral {a b : ℝ} (hab : b ≤ a) (f : ℝ → ℝ) :
    (∫ t, f t ∂(volume.restrict (Set.Ioc b a))) = ∫ t in b..a, f t ∂volume := by
  calc
    (∫ t, f t ∂(volume.restrict (Set.Ioc b a))) = ∫ t in Set.Ioc b a, f t ∂volume := by
      simp only
    _ = ∫ t in b..a, f t ∂volume := by
      simpa using (intervalIntegral.integral_of_le (μ := volume) (f := f) hab).symm

/-- A real two-point inequality used to compare `p`-Dirichlet forms, in the case `b ≤ a`: for
`q > 1` and `0 < b ≤ a`,
`(a^(q/2) - b^(q/2))^2 ≤ (q^2/(4(q-1))) (a-b) (a^(q-1) - b^(q-1))`.

The proof applies Cauchy–Schwarz (Hölder with `p = q = 2`) to the function
`F(t) = (q/2) * t^(q/2 - 1)` on the interval `[b,a]`. -/
lemma twoPoint_pow_sq_le_of_le
    {q a b : ℝ} (hq : 1 < q) (hb : 0 < b) (hab : b ≤ a) :
    (a ^ (q / 2) - b ^ (q / 2)) ^ 2
      ≤ (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
  classical
  by_cases hEq : a = b
  · subst hEq
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_refl]
  have hab_lt : b < a := lt_of_le_of_ne hab (Ne.symm hEq)
  set r : ℝ := q / 2 - 1
  set F : ℝ → ℝ := fun t => (q / 2) * t ^ r

  have hq2_pos : 0 < q / 2 := by nlinarith
  have hq1_pos : 0 < q - 1 := by nlinarith
  have hq1_ne : q - 1 ≠ 0 := ne_of_gt hq1_pos

  -- Cauchy–Schwarz on `[b,a]`: `(∫ F)^2 ≤ (∫ F^2) * (a-b)`.
  have hcs_sq :
      (∫ t in b..a, F t) ^ (2 : ℕ) ≤ (∫ t in b..a, (F t) ^ (2 : ℕ)) * (a - b) := by
    -- Hölder for the restriction of Lebesgue measure to `Ioc b a`
    let μ : Measure ℝ := volume.restrict (Set.Ioc b a)
    have : IsFiniteMeasure μ := by
      refine ⟨by
        simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, Real.volume_Ioc,
          ENNReal.ofReal_lt_top, μ]⟩
    have hμ_eq (f0 : ℝ → ℝ) : (∫ t, f0 t ∂μ) = ∫ t in b..a, f0 t := by
      simpa [μ] using integral_restrict_Ioc_eq_intervalIntegral (a := a) (b := b) hab f0
    have hμ :
        (∫ t, F t ∂μ) = ∫ t in b..a, F t := by
      simpa using hμ_eq F
    have hμ_sq :
        (∫ t, (F t) ^ (2 : ℕ) ∂μ) = ∫ t in b..a, (F t) ^ (2 : ℕ) := by
      simpa using hμ_eq (fun t => (F t) ^ (2 : ℕ))
    have hμ_len : (∫ _t : ℝ, (1 : ℝ) ∂μ) = a - b := by
      have hconst : (∫ t in b..a, (1 : ℝ)) = a - b := by
        simp [intervalIntegral.integral_const, sub_eq_add_neg]
      simpa using (hμ_eq (fun _ => (1 : ℝ))).trans hconst
    have h22 : (2 : ℝ).HolderConjugate 2 := by
      refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hF_meas : AEStronglyMeasurable F μ := by
      -- `F` is continuous on `Ioc b a` (since `b > 0`), hence a.e. strongly measurable.
      have hs : MeasurableSet (Set.Ioc b a) := measurableSet_Ioc
      have hcont : ContinuousOn F (Set.Ioc b a) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hb (le_of_lt ht.1)
        have ht0 : t ≠ 0 := ne_of_gt ht_pos
        have hpow :
            ContinuousWithinAt (fun u : ℝ => u ^ r) (Set.Ioc b a) t :=
          (Real.continuousAt_rpow_const t r (Or.inl ht0)).continuousWithinAt
        have hmul :
            ContinuousWithinAt (fun u : ℝ => (q / 2) * u ^ r) (Set.Ioc b a) t :=
          continuous_const.continuousWithinAt.mul hpow
        simpa [F] using hmul
      simpa [μ] using (hcont.aestronglyMeasurable (μ := volume) hs)
    have hF_memLp : MemLp F (ENNReal.ofReal (2 : ℝ)) μ := by
      -- On a finite interval, `F` is bounded, hence in every `L^p`.
      refine MeasureTheory.MemLp.of_bound (μ := μ) hF_meas (‖q / 2‖ * max (a ^ r) (b ^ r)) ?_
      have hmem : ∀ᵐ t ∂μ, t ∈ Set.Ioc b a := by
        dsimp only [μ]
        exact ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Set.Ioc b a) measurableSet_Ioc
      filter_upwards [hmem] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hb (le_of_lt ht.1)
      have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
      have hrpow_nonneg : 0 ≤ t ^ r := Real.rpow_nonneg ht_nonneg _
      have ht_le_a : t ≤ a := ht.2
      have hb_le_t : b ≤ t := le_of_lt ht.1
      have hrpow_le : t ^ r ≤ max (a ^ r) (b ^ r) := by
        by_cases hr : 0 ≤ r
        · have : t ^ r ≤ a ^ r := Real.rpow_le_rpow ht_nonneg ht_le_a hr
          exact le_trans this (le_max_left _ _)
        · have hr' : r ≤ 0 := le_of_not_ge hr
          have : t ^ r ≤ b ^ r := by
            have := Real.rpow_le_rpow_of_nonpos hb hb_le_t hr'
            simpa using this
          exact le_trans this (le_max_right _ _)
      calc ‖F t‖
          = ‖q / 2‖ * ‖t ^ r‖ := by simp only [norm_mul, norm_div, Real.norm_eq_abs, F]
        _ = ‖q / 2‖ * (t ^ r) := by
            simp only [norm_div, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg]
        _ ≤ ‖q / 2‖ * max (a ^ r) (b ^ r) := by gcongr
    have h1_memLp : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using (memLp_const (μ := μ) (1 : ℝ))
    have hcs :=
      MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
        h22 hF_memLp h1_memLp
    -- Since `F ≥ 0` on `Ioc b a`, `∫ F = ∫ ‖F‖`.
    have hF_nonneg : ∀ᵐ t ∂μ, 0 ≤ F t := by
      have hmem : ∀ᵐ t ∂μ, t ∈ Set.Ioc b a := by
        dsimp only [μ]
        exact ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Set.Ioc b a) measurableSet_Ioc
      filter_upwards [hmem] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hb (le_of_lt ht.1)
      have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
      have : 0 ≤ t ^ r := Real.rpow_nonneg ht_nonneg _
      have : 0 ≤ (q / 2) := le_of_lt hq2_pos
      simpa [F] using mul_nonneg this ‹0 ≤ t ^ r›
    have hI_eq : (∫ t, ‖F t‖ ∂μ) = ∫ t, F t ∂μ := by
      have : (fun t => ‖F t‖) =ᵐ[μ] fun t => F t := by
        filter_upwards [hF_nonneg] with t ht
        simp only [Real.norm_eq_abs, abs_of_nonneg ht]
      simpa using integral_congr_ae this
    have hI_abs : (∫ t, |F t| ∂μ) = ∫ t, F t ∂μ := by
      simpa [Real.norm_eq_abs] using hI_eq
    -- Apply Hölder (p=q=2), then square the resulting inequality.
    have hpowF :
        (∫ t, ‖F t‖ ^ (2 : ℝ) ∂μ) = ∫ t, (F t) ^ (2 : ℕ) ∂μ := by
      have : (fun t => ‖F t‖ ^ (2 : ℝ)) =ᵐ[μ] fun t => (F t) ^ (2 : ℕ) := by
        filter_upwards [hF_nonneg] with t ht
        have hn : ‖F t‖ = F t := by simp only [Real.norm_eq_abs, abs_of_nonneg ht]
        rw [hn]
        simp only [Real.rpow_ofNat, pow_two]
      simp only [Real.norm_eq_abs, Real.rpow_ofNat, sq_abs]
    have hpow1 :
        (∫ t, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) = (∫ _t : ℝ, (1 : ℝ) ∂μ) := by
      simp
    have hcs_sqrt :
        (∫ t, F t ∂μ)
          ≤ Real.sqrt (∫ t, (F t) ^ (2 : ℕ) ∂μ) * Real.sqrt (a - b) := by
      have hcs0 := hcs
      have hcs0' :
          (∫ t, F t ∂μ)
            ≤ (∫ t, ‖F t‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
              * (∫ t, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
        have hcs0a :
            (∫ t, ‖F t‖ ∂μ)
              ≤ (∫ t, ‖F t‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
                * (∫ t, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          simpa using hcs0
        simpa [Real.norm_eq_abs, hI_abs] using hcs0a
      have hab_nonneg : 0 ≤ a - b := sub_nonneg.mpr hab
      simpa [hpowF, hpow1, hμ_len, Real.sqrt_eq_rpow, hab_nonneg] using hcs0'
    have hcs_sqμ :
        (∫ t, F t ∂μ) ^ (2 : ℕ) ≤ (∫ t, (F t) ^ (2 : ℕ) ∂μ) * (a - b) := by
      have hab_nonneg : 0 ≤ a - b := sub_nonneg.mpr hab
      have hI_nonneg : 0 ≤ ∫ t, F t ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hF_nonneg] with t ht using ht
      have hA_nonneg : 0 ≤ ∫ t, (F t) ^ (2 : ℕ) ∂μ := by
        refine integral_nonneg_of_ae ?_
        exact Filter.Eventually.of_forall (fun t => sq_nonneg (F t))
      have hR_nonneg :
          0 ≤ Real.sqrt (∫ t, (F t) ^ (2 : ℕ) ∂μ) * Real.sqrt (a - b) := by positivity
      have hmul := mul_le_mul hcs_sqrt hcs_sqrt hI_nonneg hR_nonneg
      have hmul' :
          (∫ t, F t ∂μ) * (∫ t, F t ∂μ) ≤ (∫ t, (F t) ^ (2 : ℕ) ∂μ) * (a - b) := by
        calc
          (∫ t, F t ∂μ) * (∫ t, F t ∂μ)
              ≤ (Real.sqrt (∫ t, (F t) ^ (2 : ℕ) ∂μ) * Real.sqrt (a - b))
                  * (Real.sqrt (∫ t, (F t) ^ (2 : ℕ) ∂μ) * Real.sqrt (a - b)) := hmul
          _ = (Real.sqrt (∫ t, (F t) ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ t, (F t) ^ (2 : ℕ) ∂μ))
                * (Real.sqrt (a - b) * Real.sqrt (a - b)) := by ring
          _ = (∫ t, (F t) ^ (2 : ℕ) ∂μ) * (a - b) := by
                rw [Real.mul_self_sqrt hA_nonneg, Real.mul_self_sqrt hab_nonneg]
      simpa [pow_two] using hmul'
    simpa [hμ, hμ_sq, hμ_len] using hcs_sqμ

  -- Evaluate `∫ F` and `∫ F^2` and conclude.
  have hI0_eval : (∫ t in b..a, F t) = a ^ (q / 2) - b ^ (q / 2) := by
    have hr : -1 < r := by dsimp only [r]; nlinarith
    calc
      (∫ t in b..a, F t)
          = (q / 2) * ∫ t in b..a, t ^ r := by
              simp only [intervalIntegral.integral_const_mul, F]
      _ = (q / 2) * ((a ^ (r + 1) - b ^ (r + 1)) / (r + 1)) := by
              simp only [integral_rpow (a := b) (b := a) (r := r) (Or.inl hr)]
      _ = a ^ (q / 2) - b ^ (q / 2) := by
              have hr1 : r + 1 = q / 2 := by
                dsimp only [r]
                ring
              have hq2ne : (q / 2 : ℝ) ≠ 0 := ne_of_gt hq2_pos
              simpa [hr1] using (mul_div_cancel₀ (a ^ (q / 2) - b ^ (q / 2)) hq2ne)

  have hI1_eval :
      (∫ t in b..a, (F t) ^ (2 : ℕ))
        = (q / 2) ^ 2 * (a ^ (q - 1) - b ^ (q - 1)) / (q - 1) := by
    have hr : -1 < q - 2 := by nlinarith
    have hEq :
        Set.EqOn (fun t : ℝ => (F t) ^ (2 : ℕ)) (fun t => (q / 2) ^ 2 * t ^ (q - 2))
          (Set.uIcc b a) := by
      intro t ht
      have htIcc : t ∈ Set.Icc b a := by
        simpa [Set.uIcc, hab, min_eq_left hab, max_eq_right hab] using ht
      have ht_pos : 0 < t := lt_of_lt_of_le hb htIcc.1
      have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
      have hpow : (t ^ r) ^ (2 : ℕ) = t ^ (q - 2) := by
        -- `t > 0`, so `t^r * t^r = t^(r+r)`.
        have : (t ^ r) ^ (2 : ℕ) = (t ^ r) * (t ^ r) := by simp only [pow_two]
        rw [this]
        have : (t ^ r) * (t ^ r) = t ^ (r + r) := by
          simpa using (Real.rpow_add ht_pos r r).symm
        rw [this]
        have hrr : r + r = q - 2 := by
          dsimp [r]
          ring
        simp [hrr]
      calc
        (F t) ^ (2 : ℕ) = (q / 2) ^ 2 * (t ^ r) ^ (2 : ℕ) := by
          simp only [F, pow_two, mul_assoc, mul_left_comm, mul_comm]
        _ = (q / 2) ^ 2 * t ^ (q - 2) := by simp only [hpow]
    calc
      (∫ t in b..a, (F t) ^ (2 : ℕ))
          = ∫ t in b..a, (q / 2) ^ 2 * t ^ (q - 2) := by
              simpa using (intervalIntegral.integral_congr (μ := volume) (a := b) (b := a) hEq)
      _ = (q / 2) ^ 2 * ∫ t in b..a, t ^ (q - 2) := by
              simp only [intervalIntegral.integral_const_mul]
      _ = (q / 2) ^ 2 * ((a ^ ((q - 2) + 1) - b ^ ((q - 2) + 1)) / ((q - 2) + 1)) := by
              simp only [integral_rpow (a := b) (b := a) (r := q - 2) (Or.inl hr)]
      _ = (q / 2) ^ 2 * (a ^ (q - 1) - b ^ (q - 1)) / (q - 1) := by
              have h1 : (q - 2) + 1 = q - 1 := by ring
              simp only [div_eq_mul_inv, h1, mul_comm, mul_assoc, mul_left_comm]

  have hcs_sq' :
      (a ^ (q / 2) - b ^ (q / 2)) ^ (2 : ℕ)
        ≤ ((q / 2) ^ 2 * (a ^ (q - 1) - b ^ (q - 1)) / (q - 1)) * (a - b) := by
    simpa [hI0_eval, hI1_eval] using hcs_sq
  have hq1_ne : (q - 1 : ℝ) ≠ 0 := by nlinarith
  have hrewrite :
      ((q / 2) ^ 2 * (a ^ (q - 1) - b ^ (q - 1)) / (q - 1)) * (a - b)
        =
        (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
    field_simp [hq1_ne]
    ring
  simpa [hrewrite] using hcs_sq'

/-- The two-point inequality for `q > 1` and `a, b > 0`:
`(a^(q/2) - b^(q/2))^2 ≤ (q^2/(4(q-1))) (a-b) (a^(q-1) - b^(q-1))`. -/
lemma twoPoint_pow_sq_le
    {q a b : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) :
    (a ^ (q / 2) - b ^ (q / 2)) ^ 2
      ≤ (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
  classical
  rcases le_total b a with hab | hab
  · exact twoPoint_pow_sq_le_of_le (q := q) (a := a) (b := b) hq hb hab
  · have h := twoPoint_pow_sq_le_of_le (q := q) (a := b) (b := a) hq ha hab
    -- swap `a` and `b` back; both sides are invariant under swapping once squared.
    have hL :
        (b ^ (q / 2) - a ^ (q / 2)) ^ 2 = (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
      have : b ^ (q / 2) - a ^ (q / 2) = -(a ^ (q / 2) - b ^ (q / 2)) := by ring
      rw [this]
      simpa using (neg_sq (a ^ (q / 2) - b ^ (q / 2)))
    have hR :
        (q ^ 2 / (4 * (q - 1))) * (b - a) * (b ^ (q - 1) - a ^ (q - 1))
          = (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
      ring
    simpa [hL, hR] using h

/-! ## Stroock–Varopoulos inequality on the cube -/
omit [Fintype ι] in
lemma C₁_mul_of_left_invariant (i : ι) (A u : Ω ι → ℝ) (hA : C₁ i A = A) :
    C₁ i (fun x => A x * u x) = fun x => A x * C₁ i u x := by
  funext x
  have A_inv : A (flipAt i x) = A x := by
    have hx := congrFun hA x
    -- `(A x + A (flipAt i x)) / 2 = A x`
    unfold C₁ at hx
    linarith
  have A_inv' : A (Function.update x i (!x i)) = A x := by
    simpa [flipAt] using A_inv
  unfold C₁
  simp only [flipAt, A_inv']
  ring_nf

omit [Fintype ι] in
lemma C₁_sub_C₁_self (i : ι) (u : Ω ι → ℝ) :
    C₁ i (fun x => u x - C₁ i u x) = fun _ => 0 := by
  funext x
  have hflip : C₁ i u (flipAt i x) = C₁ i u x := by
    simpa using (C₁_flip_invariant (ι := ι) i u x)
  unfold C₁
  simp only [flipAt, sub_eq_add_neg, Function.update_self, Bool.not_not, Function.update_idem,
    Function.update_eq_self, add_comm, add_left_comm, div_eq_zero_iff, OfNat.ofNat_ne_zero,
    or_false]
  ring

lemma avg_zero : avg (fun _ : Ω ι => (0 : ℝ)) = 0 := by
  simp only [avg, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, Nat.cast_ofNat, one_div, Finset.sum_const_zero, mul_zero]

lemma avg_neg (f : Ω ι → ℝ) : avg (fun x => -f x) = -avg f := by
  simp only [avg, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, Nat.cast_ofNat, one_div, Finset.sum_neg_distrib, mul_neg]

lemma sum_avg_eq_avg_sum (g : ι → Ω ι → ℝ) :
    (∑ i : ι, avg (g i)) = avg (fun x => ∑ i : ι, g i x) := by
  unfold avg
  calc
    (∑ i : ι, (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, g i x)
        = (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ i : ι, ∑ x : Ω ι, g i x := by
            simpa [mul_assoc] using
              (Finset.mul_sum (s := (Finset.univ : Finset ι))
                (f := fun i : ι => ∑ x : Ω ι, g i x)
                (a := (1 : ℝ) / (Fintype.card (Ω ι)))).symm
    _ = (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, ∑ i : ι, g i x := by
          congr 1
          simpa using (Finset.sum_comm : (∑ i : ι, ∑ x : Ω ι, g i x) = ∑ x : Ω ι, ∑ i : ι, g i x)
    _ = avg (fun x => ∑ i : ι, g i x) := by
          rfl

lemma avg_mul_C₁_sub_C₁_self_eq_zero (i : ι) (v u : Ω ι → ℝ) :
    avg (fun x => (C₁ i v x) * (u x - C₁ i u x)) = 0 := by
  classical
  have hInv : C₁ i (C₁ i v) = C₁ i v := C₁_self (ι := ι) i v
  have hC₁_prod :
      C₁ i (fun x => (C₁ i v x) * (u x - C₁ i u x)) = fun _ => 0 := by
    -- factor the left-invariant term out of `C₁`
    have hfact :=
      C₁_mul_of_left_invariant (ι := ι) i (C₁ i v) (fun x => u x - C₁ i u x) hInv
    -- `C₁ i (u - C₁ i u) = 0`
    have hmean0 : C₁ i (fun x => u x - C₁ i u x) = fun _ => 0 := C₁_sub_C₁_self (ι := ι) i u
    rw [hfact, hmean0]
    funext x
    simp only [C₁_def, flipAt, mul_zero]
  have havg := C₁_avg_preserve (ι := ι) i (fun x => (C₁ i v x) * (u x - C₁ i u x))
  have : avg (fun _ : Ω ι => (0 : ℝ)) = 0 := avg_zero (ι := ι)
  calc
    avg (fun x => (C₁ i v x) * (u x - C₁ i u x))
        = avg (C₁ i (fun x => (C₁ i v x) * (u x - C₁ i u x))) := by
            exact havg.symm
    _ = avg (fun _ : Ω ι => 0) := by
          rw [hC₁_prod]
    _ = 0 := this

lemma avg_sub_mul_sub_eq_avg_mul_sub (i : ι) (u v : Ω ι → ℝ) :
    avg (fun x => (u x - C₁ i u x) * (v x - C₁ i v x))
      =
    avg (fun x => (u x - C₁ i u x) * v x) := by
  classical
  have h0 : avg (fun x => (u x - C₁ i u x) * (C₁ i v x)) = 0 := by
    -- by commutativity, this is the previous lemma
    have := avg_mul_C₁_sub_C₁_self_eq_zero (ι := ι) i v u
    simpa [mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc] using this
  -- expand and cancel the zero term
  calc
    avg (fun x => (u x - C₁ i u x) * (v x - C₁ i v x))
        = avg (fun x => (u x - C₁ i u x) * v x - (u x - C₁ i u x) * (C₁ i v x)) := by
            congr 1
            funext x
            ring
    _ = avg (fun x => (u x - C₁ i u x) * v x) - avg (fun x => (u x - C₁ i u x) * (C₁ i v x)) := by
          simp only [C₁_def, flipAt, avg_sub]
    _ = avg (fun x => (u x - C₁ i u x) * v x) - 0 := by
          rw [h0]
    _ = avg (fun x => (u x - C₁ i u x) * v x) := by
          ring

omit [Fintype ι] in
lemma sub_C₁_eq_half_sub_flip (i : ι) (u : Ω ι → ℝ) (x : Ω ι) :
    u x - C₁ i u x = (u x - u (flipAt i x)) / 2 := by
  simp only [C₁, flipAt, sub_eq_add_neg]
  ring

omit [Fintype ι] in
lemma sub_C₁_comp_eq_half_sub_flip (i : ι) (u : Ω ι → ℝ) (φ : ℝ → ℝ) (x : Ω ι) :
    φ (u x) - C₁ i (fun y => φ (u y)) x = (φ (u x) - φ (u (flipAt i x))) / 2 := by
  simpa using sub_C₁_eq_half_sub_flip (ι := ι) i (fun y => φ (u y)) x

/-- The two-point inequality along coordinate `i`, averaged: for `q > 1` and `u > 0`, the
`i`-energy of `u^(q/2)` is at most `q²/(4(q-1))` times
`avg ((u - E_i u) (u^(q-1) - E_i u^(q-1)))`. -/
lemma coord_twoPoint_avg_le
    {q : ℝ} (hq : 1 < q) {u : Ω ι → ℝ} (hu : ∀ x, 0 < u x) (i : ι) :
    avg (fun x => ((u x) ^ (q / 2) - C₁ i (fun y => (u y) ^ (q / 2)) x) ^ 2)
      ≤
    (q ^ 2 / (4 * (q - 1))) *
      avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x)) := by
  -- pointwise reduction to `twoPoint_pow_sq_le`
  have hpt :
      ∀ x,
        ((u x) ^ (q / 2) - C₁ i (fun y => (u y) ^ (q / 2)) x) ^ 2
          ≤
        (q ^ 2 / (4 * (q - 1))) *
          ((u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x)) := by
    intro x
    set a : ℝ := u x with ha_def
    set b : ℝ := u (flipAt i x) with hb_def
    have ha : 0 < a := by simpa [ha_def] using hu x
    have hb : 0 < b := by simpa [hb_def] using hu (flipAt i x)
    have htwo := twoPoint_pow_sq_le (q := q) (a := a) (b := b) hq ha hb
    -- rewrite `C₁` expressions into half-differences
    have hC0 :
        a ^ (q / 2) - C₁ i (fun y => (u y) ^ (q / 2)) x = (a ^ (q / 2) - b ^ (q / 2)) / 2 := by
      simpa [ha_def, hb_def] using
        sub_C₁_comp_eq_half_sub_flip (ι := ι) i u (fun z => z ^ (q / 2)) x
    have hC1 : a - C₁ i u x = (a - b) / 2 := by
      simpa [ha_def, hb_def] using sub_C₁_eq_half_sub_flip (ι := ι) i u x
    have hC2 :
        a ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x = (a ^ (q - 1) - b ^ (q - 1)) / 2 := by
      simpa [ha_def, hb_def] using
        sub_C₁_comp_eq_half_sub_flip (ι := ι) i u (fun z => z ^ (q - 1)) x
    -- scale the two-point inequality by `1/4` and substitute.
    have htwo' :
        ((a ^ (q / 2) - b ^ (q / 2)) / 2) ^ 2
          ≤ (q ^ 2 / (4 * (q - 1))) * ((a - b) / 2) * ((a ^ (q - 1) - b ^ (q - 1)) / 2) := by
      have : ((a ^ (q / 2) - b ^ (q / 2)) / 2) ^ 2 = (a ^ (q / 2) - b ^ (q / 2)) ^ 2 / 4 := by
        ring
      nlinarith [htwo]
    rw [hC0, hC1, hC2]
    simpa [mul_assoc, mul_left_comm, mul_comm] using htwo'
  have := avg_le_avg (ι := ι) (f := fun x =>
    ((u x) ^ (q / 2) - C₁ i (fun y => (u y) ^ (q / 2)) x) ^ 2)
    (g := fun x =>
      (q ^ 2 / (4 * (q - 1))) *
        ((u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) hpt
  simpa [avg_mul_const, mul_assoc, mul_left_comm, mul_comm] using this

/-- Summation by parts for the generator:
`∑_i avg ((u - E_i u)(v - E_i v)) = -avg (v · L u)` with `v = u^(q-1)`. -/
lemma sum_avg_sub_mul_sub_eq_neg_avg_mul_cubeGen
    {q : ℝ} (u : Ω ι → ℝ) :
    (∑ i : ι,
        avg (fun x => (u x - C₁ i u x) *
          ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x)))
      =
    -avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x) := by
  classical
  have hsum' :
      (∑ i : ι,
          avg (fun x => (u x - C₁ i u x) *
            ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x)))
        =
      (∑ i : ι, avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1))) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have h0 :
        avg (fun x => (u x - C₁ i u x) * C₁ i (fun y => (u y) ^ (q - 1)) x) = 0 := by
      have hbase := avg_mul_C₁_sub_C₁_self_eq_zero (ι := ι) i (fun y => (u y) ^ (q - 1)) u
      have hswap :
          avg (fun x => (u x - C₁ i u x) * C₁ i (fun y => (u y) ^ (q - 1)) x)
            =
          avg (fun x => C₁ i (fun y => (u y) ^ (q - 1)) x * (u x - C₁ i u x)) := by
        congr 1
        funext x
        ring
      calc
        avg (fun x => (u x - C₁ i u x) * C₁ i (fun y => (u y) ^ (q - 1)) x)
            = avg (fun x => C₁ i (fun y => (u y) ^ (q - 1)) x * (u x - C₁ i u x)) := hswap
        _ = 0 := hbase
    calc
      avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))
          = avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1)
                - (u x - C₁ i u x) * C₁ i (fun y => (u y) ^ (q - 1)) x) := by
              congr 1
              funext x
              ring
      _ = avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1))
            - avg (fun x => (u x - C₁ i u x) * C₁ i (fun y => (u y) ^ (q - 1)) x) := by
            simp [avg_sub]
      _ = avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1)) := by
            rw [h0]
            ring
  have hcubeGen :
      (∑ i : ι, avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1)))
        =
      -avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x) := by
    have hswap :
        (∑ i : ι, avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1)))
          =
        avg (fun x => ∑ i : ι, (u x - C₁ i u x) * (u x) ^ (q - 1)) := by
      simpa using
        (sum_avg_eq_avg_sum (ι := ι)
          (g := fun i x => (u x - C₁ i u x) * (u x) ^ (q - 1)))
    have hpt : ∀ x,
        (∑ i : ι, (u x - C₁ i u x) * (u x) ^ (q - 1))
          = -((u x) ^ (q - 1) * cubeGen (ι := ι) u x) := by
      intro x
      unfold cubeGen
      have hfactor :
          (∑ i : ι, (u x - C₁ i u x) * (u x) ^ (q - 1))
            = (u x) ^ (q - 1) * ∑ i : ι, (u x - C₁ i u x) := by
        calc
          (∑ i : ι, (u x - C₁ i u x) * (u x) ^ (q - 1))
              = ∑ i : ι, (u x) ^ (q - 1) * (u x - C₁ i u x) := by
                    refine Finset.sum_congr rfl ?_
                    intro i _
                    ring
          _ = (u x) ^ (q - 1) * ∑ i : ι, (u x - C₁ i u x) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset ι))
                    (f := fun i : ι => (u x - C₁ i u x)) ((u x) ^ (q - 1))).symm
      have hneg :
          (∑ i : ι, (u x - C₁ i u x)) = -∑ i : ι, (C₁ i u x - u x) := by
        calc
          (∑ i : ι, (u x - C₁ i u x)) = ∑ i : ι, (-(C₁ i u x - u x)) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
          _ = -∑ i : ι, (C₁ i u x - u x) := by
              simp only [C₁_def, flipAt, neg_sub, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
      calc
        (∑ i : ι, (u x - C₁ i u x) * (u x) ^ (q - 1))
            = (u x) ^ (q - 1) * ∑ i : ι, (u x - C₁ i u x) := hfactor
        _ = -((u x) ^ (q - 1) * ∑ i : ι, (C₁ i u x - u x)) := by
              rw [hneg]
              ring
        _ = -((u x) ^ (q - 1) * cubeGen (ι := ι) u x) := by
              rfl
    calc
      (∑ i : ι, avg (fun x => (u x - C₁ i u x) * (u x) ^ (q - 1)))
          = avg (fun x => ∑ i : ι, (u x - C₁ i u x) * (u x) ^ (q - 1)) := hswap
      _ = avg (fun x => -((u x) ^ (q - 1) * cubeGen (ι := ι) u x)) := by
            refine congrArg avg ?_
            funext x
            exact hpt x
      _ = -avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x) := by
            simpa using (avg_neg (ι := ι) (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x))
  exact hsum'.trans hcubeGen

/-- The Stroock–Varopoulos inequality on the cube: for `q > 1` and `u > 0`,
`cubeEnergy (u^(q/2)) ≤ q²/(4(q-1)) · (-avg (u^(q-1) · L u))`. -/
lemma cubeEnergy_rpow_le_neg_avg_mul_cubeGen
    {q : ℝ} (hq : 1 < q) {u : Ω ι → ℝ} (hu : ∀ x, 0 < u x) :
    cubeEnergy (ι := ι) (fun x => (u x) ^ (q / 2))
      ≤ (q ^ 2 / (4 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)) := by
  classical
  have hsum0 :
      (∑ i : ι, avg (fun x => ((u x) ^ (q / 2) - C₁ i (fun y => (u y) ^ (q / 2)) x) ^ 2))
        ≤
      (∑ i : ι,
        (q ^ 2 / (4 * (q - 1))) *
          avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) := by
    exact Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i _ => coord_twoPoint_avg_le (ι := ι) hq hu i)
  have hfact :
      (∑ i : ι,
        (q ^ 2 / (4 * (q - 1))) *
          avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x)))
        =
      (q ^ 2 / (4 * (q - 1))) *
        (∑ i : ι,
          avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) := by
    simpa [mul_assoc] using
      (Finset.mul_sum (s := (Finset.univ : Finset ι))
        (f := fun i : ι =>
          avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x)))
        (a := (q ^ 2 / (4 * (q - 1)) : ℝ))).symm
  have hsum :
      cubeEnergy (ι := ι) (fun x => (u x) ^ (q / 2))
        ≤ (q ^ 2 / (4 * (q - 1))) *
            (∑ i : ι,
              avg (fun x => (u x - C₁ i u x) *
                ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) := by
    calc
      cubeEnergy (ι := ι) (fun x => (u x) ^ (q / 2))
          = ∑ i : ι, avg (fun x => ((u x) ^ (q / 2) - C₁ i (fun y => (u y) ^ (q / 2)) x) ^ 2) := by
              rfl
      _ ≤
        (∑ i : ι,
          (q ^ 2 / (4 * (q - 1))) *
            avg (fun x => (u x - C₁ i u x) * ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) := hsum0
      _ = (q ^ 2 / (4 * (q - 1))) *
          (∑ i : ι,
            avg (fun x => (u x - C₁ i u x) *
              ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) := hfact
  calc
    cubeEnergy (ι := ι) (fun x => (u x) ^ (q / 2))
        ≤ (q ^ 2 / (4 * (q - 1))) *
            (∑ i : ι,
              avg (fun x => (u x - C₁ i u x) *
                ((u x) ^ (q - 1) - C₁ i (fun y => (u y) ^ (q - 1)) x))) := hsum
    _ = (q ^ 2 / (4 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)) := by
          congr 1
          exact sum_avg_sub_mul_sub_eq_neg_avg_mul_cubeGen (ι := ι) (q := q) u

/-- The `L^q` entropy bound: for `q > 1` and `u > 0`,
`Ent(u^q) ≤ q²/(2(q-1)) · (-avg (u^(q-1) · L u))`. It combines `cube_logSobolev_energy` for
`u^(q/2)` with `cubeEnergy_rpow_le_neg_avg_mul_cubeGen`. -/
lemma Ent_rpow_le_neg_avg_mul_cubeGen
    {q : ℝ} (hq : 1 < q) {u : Ω ι → ℝ} (hu : ∀ x, 0 < u x) :
    Ent (ι := ι) (fun x => (u x) ^ q)
      ≤ (q ^ 2 / (2 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)) := by
  -- log-Sobolev on `u^(q/2)`, then Stroock–Varopoulos
  have hLS := cube_logSobolev_energy (ι := ι) (fun x => (u x) ^ (q / 2))
  have hpow :
      (fun x => ((u x) ^ (q / 2)) ^ (2 : ℕ)) = fun x => (u x) ^ q := by
    funext x
    have hx : 0 < u x := hu x
    -- `(u^(q/2))^2 = u^(q/2+q/2) = u^q`
    calc
      ((u x) ^ (q / 2)) ^ (2 : ℕ)
          = (u x) ^ (q / 2) * (u x) ^ (q / 2) := by
              simp only [pow_two]
      _ = (u x) ^ ((q / 2) + (q / 2)) := by
            simpa using (Real.rpow_add hx (q / 2) (q / 2)).symm
      _ = (u x) ^ q := by
            have hqq : q / 2 + q / 2 = q := by ring
            simp [hqq]
  have hSV :
      cubeEnergy (ι := ι) (fun x => (u x) ^ (q / 2))
        ≤ (q ^ 2 / (4 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)) :=
    cubeEnergy_rpow_le_neg_avg_mul_cubeGen (ι := ι) hq hu
  calc
    Ent (ι := ι) (fun x => (u x) ^ q)
        = Ent (ι := ι) (fun x => ((u x) ^ (q / 2)) ^ (2 : ℕ)) := by
              simp only [hpow]
    _ ≤ 2 * cubeEnergy (ι := ι) (fun x => (u x) ^ (q / 2)) := hLS
    _ ≤ 2 * ((q ^ 2 / (4 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x))) := by
          gcongr
    _ = (q ^ 2 / (2 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)) := by
          have hconst :
              (2 : ℝ) * (q ^ 2 / (4 * (q - 1))) = q ^ 2 / (2 * (q - 1)) := by
            have hq1 : (q - 1 : ℝ) ≠ 0 := by nlinarith [hq]
            field_simp [hq1]
            ring
          calc
            (2 : ℝ) * ((q ^ 2 / (4 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)))
                = ((2 : ℝ) * (q ^ 2 / (4 * (q - 1))) *
                    (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x))) := by
                      ring
            _ = (q ^ 2 / (2 * (q - 1))) * (-avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)) := by
                  simp only [hconst, mul_neg]

/-! ## Hypercontractivity from log-Sobolev -/

/-!
Gross's hypercontractivity argument for the cube semigroup `cubeSemigroup t` (equivalently,
`Tρ` with `ρ = exp(-t)`).

The monotone quantity is

`Φ(t) = log (avg ((Pₜ f + ε)^(q(t)))) / q(t)`  with `q(t) = 1 + exp(2t)`.

Using the entropy bound `Ent_rpow_le_neg_avg_mul_cubeGen` and the ODE `∂ₜ Pₜ f = L(Pₜ f)`,
one shows `Φ'(t) ≤ 0` on `[0,∞)`, hence `Φ(t) ≤ Φ(0)`, which gives `‖Pₜ f‖_{q(t)} ≤ ‖f‖₂`.
-/

open scoped BigOperators

/-! ### Auxiliary facts: positivity and absolute value -/

omit [Fintype ι] in
lemma abs_Tρ_coord_le_Tρ_coord_abs (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : ι) (f : Ω ι → ℝ) :
    ∀ x, |Tρ_coord ρ i f x| ≤ Tρ_coord ρ i (fun y => |f y|) x := by
  intro x
  -- coefficients are nonnegative for `|ρ| ≤ 1`
  rcases abs_le.mp hρ with ⟨hL, hU⟩
  have hα : 0 ≤ (1 + ρ) / 2 := by linarith
  have hβ : 0 ≤ (1 - ρ) / 2 := by linarith
  -- triangle inequality with nonnegative coefficients
  have :
      |((1 + ρ) / 2) * f x + ((1 - ρ) / 2) * f (flipAt i x)|
        ≤ ((1 + ρ) / 2) * |f x| + ((1 - ρ) / 2) * |f (flipAt i x)| := by
    calc
      |((1 + ρ) / 2) * f x + ((1 - ρ) / 2) * f (flipAt i x)|
          ≤ |((1 + ρ) / 2) * f x| + |((1 - ρ) / 2) * f (flipAt i x)| := by
                simpa using
                  abs_add_le (((1 + ρ) / 2) * f x) (((1 - ρ) / 2) * f (flipAt i x))
      _ = ((1 + ρ) / 2) * |f x| + ((1 - ρ) / 2) * |f (flipAt i x)| := by
            simp only [abs_mul, abs_of_nonneg hα, flipAt, abs_of_nonneg hβ]
  simpa [Tρ_coord, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ, mul_assoc] using this

omit [Fintype ι] in
lemma Tρ_coord_mono (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : ι) {u v : Ω ι → ℝ}
    (h : ∀ x, u x ≤ v x) : ∀ x, Tρ_coord ρ i u x ≤ Tρ_coord ρ i v x := by
  simpa [Tρ_coord, C₁ρ] using (C₁ρ_mono (ι := ι) ρ hρ i h)

omit [Fintype ι] in
lemma Tρ_list_nonneg (ρ : ℝ) (hρ : |ρ| ≤ 1) (L : List ι) {u : Ω ι → ℝ}
    (hu : ∀ x, 0 ≤ u x) :
    ∀ x, 0 ≤ L.foldl (fun g i => Tρ_coord ρ i g) u x := by
  induction L generalizing u with
  | nil =>
      simpa using hu
  | cons i L ih =>
      have hu' : ∀ x, 0 ≤ Tρ_coord ρ i u x := by
        simpa [Tρ_coord, C₁ρ] using (C₁ρ_nonneg (ι := ι) ρ hρ i hu)
      simpa [List.foldl] using ih hu'

lemma Tρ_nonneg (ρ : ℝ) (hρ : |ρ| ≤ 1) {u : Ω ι → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ∀ x, 0 ≤ Tρ (ι := ι) ρ u x := by
  classical
  unfold Tρ
  simpa using (Tρ_list_nonneg (ι := ι) ρ hρ (Finset.univ : Finset ι).toList hu)

omit [Fintype ι] in
lemma Tρ_list_mono (ρ : ℝ) (hρ : |ρ| ≤ 1) (L : List ι) {u v : Ω ι → ℝ}
    (h : ∀ x, u x ≤ v x) :
    ∀ x, L.foldl (fun g i => Tρ_coord ρ i g) u x ≤ L.foldl (fun g i => Tρ_coord ρ i g) v x := by
  induction L generalizing u v with
  | nil =>
      simpa using h
  | cons i L ih =>
      intro x
      have h' : ∀ x, Tρ_coord ρ i u x ≤ Tρ_coord ρ i v x := Tρ_coord_mono (ι := ι) ρ hρ i h
      -- apply monotonicity at the head, then the IH on the tail
      simpa [List.foldl] using ih h' x

omit [Fintype ι] in
lemma Tρ_list_abs_le (ρ : ℝ) (hρ : |ρ| ≤ 1) (L : List ι) (f : Ω ι → ℝ) :
    ∀ x,
      |L.foldl (fun g i => Tρ_coord ρ i g) f x|
        ≤ L.foldl (fun g i => Tρ_coord ρ i g) (fun y => |f y|) x := by
  induction L generalizing f with
  | nil =>
      intro x
      simp only [List.foldl_nil, le_refl]
  | cons i L ih =>
      intro x
      have hIH1 :
          |L.foldl (fun g j => Tρ_coord ρ j g) (Tρ_coord ρ i f) x|
            ≤ L.foldl (fun g j => Tρ_coord ρ j g) (fun y => |Tρ_coord ρ i f y|) x := by
        simpa using ih (Tρ_coord ρ i f) x
      have hstep : ∀ y, |Tρ_coord ρ i f y| ≤ Tρ_coord ρ i (fun z => |f z|) y :=
        abs_Tρ_coord_le_Tρ_coord_abs (ι := ι) ρ hρ i f
      have hmono :=
        Tρ_list_mono (ι := ι) ρ hρ L (u := fun y => |Tρ_coord ρ i f y|)
          (v := Tρ_coord ρ i (fun z => |f z|)) hstep x
      have hIH2 :
          L.foldl (fun g j => Tρ_coord ρ j g) (fun y => |Tρ_coord ρ i f y|) x
            ≤ L.foldl (fun g j => Tρ_coord ρ j g) (Tρ_coord ρ i (fun z => |f z|)) x := hmono
      simpa [List.foldl] using le_trans hIH1 hIH2

lemma abs_Tρ_le_Tρ_abs (ρ : ℝ) (hρ : |ρ| ≤ 1) (f : Ω ι → ℝ) :
    ∀ x, |Tρ (ι := ι) ρ f x| ≤ Tρ (ι := ι) ρ (fun y => |f y|) x := by
  classical
  unfold Tρ
  simpa using (Tρ_list_abs_le (ι := ι) ρ hρ (Finset.univ : Finset ι).toList f)

/-! ### The exponent curve `q(t)` -/

/-- Gross exponent curve: `q(t) = 1 + exp(2t)`. -/
noncomputable def grossQ (t : ℝ) : ℝ := 1 + Real.exp (2 * t)

lemma grossQ_one_lt (t : ℝ) : 1 < grossQ t := by
  have : 0 < Real.exp (2 * t) := Real.exp_pos _
  simpa [grossQ] using (lt_add_of_pos_right 1 this)

lemma grossQ_ne_zero (t : ℝ) : grossQ t ≠ 0 := by
  exact ne_of_gt (lt_trans zero_lt_one (grossQ_one_lt t))

lemma abs_exp_neg_le_one (t : ℝ) (ht : 0 ≤ t) : |Real.exp (-t)| ≤ 1 := by
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have hle : Real.exp (-t) ≤ 1 := by
    have : (-t : ℝ) ≤ 0 := by linarith
    simpa using (Real.exp_le_one_iff.2 this)
  simpa [abs_of_pos hpos] using hle

lemma hasDerivAt_grossQ (t : ℝ) :
    HasDerivAt grossQ (2 * (grossQ t - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) (2 : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul 2)
  have hexp :
      HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
    -- `d/dt exp(2t) = exp(2t) * 2`
    change HasDerivAt (Real.exp ∘ fun s : ℝ => 2 * s) (Real.exp (2 * t) * 2) t
    exact (Real.hasDerivAt_exp (2 * t)).comp t hlin
  have hadd : HasDerivAt grossQ (Real.exp (2 * t) * 2) t := by
    change HasDerivAt (fun s : ℝ => 1 + Real.exp (2 * s)) (Real.exp (2 * t) * 2) t
    exact hexp.const_add 1
  have hconst : Real.exp (2 * t) * 2 = 2 * (grossQ t - 1) := by
    simp only [mul_comm, grossQ, sub_eq_add_neg, add_comm, add_left_comm, add_neg_cancel_left]
  simpa [hconst] using hadd

/-! ### The semigroup ODE: `∂ₜ Pₜ f = L(Pₜ f)` -/

lemma cubeGen_const (c : ℝ) :
    cubeGen (ι := ι) (fun _x : Ω ι => c) = 0 := by
  classical
  funext x
  unfold cubeGen
  simp only [C₁, add_self_div_two, sub_self, Finset.sum_const_zero, Pi.zero_apply]

omit [Fintype ι] in
lemma C₁_add_apply (i : ι) (f g : Ω ι → ℝ) (x : Ω ι) :
    C₁ i (fun y => f y + g y) x = C₁ i f x + C₁ i g x := by
  simp [C₁, div_eq_mul_inv, add_mul, add_assoc, add_left_comm]

omit [Fintype ι] in
lemma C₁_mul_const_apply (i : ι) (c : ℝ) (f : Ω ι → ℝ) (x : Ω ι) :
    C₁ i (fun y => c * f y) x = c * C₁ i f x := by
  simp [C₁, div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm]

lemma cubeGen_add_apply (f g : Ω ι → ℝ) (x : Ω ι) :
    cubeGen (ι := ι) (fun y => f y + g y) x
      = cubeGen (ι := ι) f x + cubeGen (ι := ι) g x := by
  classical
  unfold cubeGen
  have hterm (i : ι) :
      (C₁ i (fun y => f y + g y) x - (f x + g x))
        = (C₁ i f x - f x) + (C₁ i g x - g x) := by
    rw [C₁_add_apply (ι := ι) (i := i) (f := f) (g := g) (x := x)]
    ring
  calc
    (∑ i : ι, (C₁ i (fun y => f y + g y) x - (f x + g x)))
        = ∑ i : ι, ((C₁ i f x - f x) + (C₁ i g x - g x)) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            simpa using hterm i
    _ = (∑ i : ι, (C₁ i f x - f x)) + ∑ i : ι, (C₁ i g x - g x) := by
          simp [Finset.sum_add_distrib]

lemma cubeGen_add (f g : Ω ι → ℝ) :
    cubeGen (ι := ι) (fun x => f x + g x) = fun x => cubeGen (ι := ι) f x + cubeGen (ι := ι) g x := by
  funext x
  exact cubeGen_add_apply (ι := ι) f g x

lemma cubeGen_mul_const_apply (c : ℝ) (f : Ω ι → ℝ) (x : Ω ι) :
    cubeGen (ι := ι) (fun y => c * f y) x = c * cubeGen (ι := ι) f x := by
  classical
  unfold cubeGen
  have hterm (i : ι) :
      (C₁ i (fun y => c * f y) x - c * f x) = c * (C₁ i f x - f x) := by
    rw [C₁_mul_const_apply (ι := ι) (i := i) (c := c) (f := f) (x := x)]
    ring
  calc
    (∑ i : ι, (C₁ i (fun y => c * f y) x - c * f x))
        = ∑ i : ι, c * (C₁ i f x - f x) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            simpa using hterm i
    _ = c * ∑ i : ι, (C₁ i f x - f x) := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset ι))
              (f := fun i : ι => (C₁ i f x - f x)) (a := c)).symm

lemma cubeGen_mul_const (c : ℝ) (f : Ω ι → ℝ) :
    cubeGen (ι := ι) (fun x => c * f x) = fun x => c * cubeGen (ι := ι) f x := by
  funext x
  exact cubeGen_mul_const_apply (ι := ι) c f x

lemma cubeGen_sum_apply (s : Finset (Finset ι)) (h : Finset ι → Ω ι → ℝ) (x : Ω ι) :
    cubeGen (ι := ι) (fun y => ∑ S ∈ s, h S y) x
      = ∑ S ∈ s, cubeGen (ι := ι) (h S) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [cubeGen_const]
  | insert S s hS ih =>
      simp [hS, cubeGen_add_apply, ih]

lemma cubeGen_sum (s : Finset (Finset ι)) (h : Finset ι → Ω ι → ℝ) :
    cubeGen (ι := ι) (fun x => ∑ S ∈ s, h S x)
      = fun x => ∑ S ∈ s, cubeGen (ι := ι) (h S) x := by
  funext x
  exact cubeGen_sum_apply (ι := ι) s h x

lemma cubeSemigroup_apply_eq_Tρ (t : ℝ) (f : Ω ι → ℝ) (x : Ω ι) :
    cubeSemigroup (ι := ι) t f x = Tρ (ι := ι) (Real.exp (-t)) f x := by
  simpa using congrFun (cubeSemigroup_eq_Tρ (ι := ι) t f) x

lemma cubeGen_cubeSemigroup (t : ℝ) (f : Ω ι → ℝ) :
    cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f)
      = fun x =>
          ∑ S : Finset ι,
            (-(S.card : ℝ)) * Real.exp (-(t * (S.card : ℝ))) * fhat f S * χ S x := by
  classical
  funext x
  have hcube :
      cubeSemigroup (ι := ι) t f
        =
      fun y =>
        ∑ S : Finset ι, Real.exp (-(t * (S.card : ℝ))) * fhat f S * χ S y := by
    classical
    funext y
    unfold cubeSemigroup
    refine Finset.sum_congr rfl ?_
    intro S _hS
    simp only [neg_mul]
  -- push `cubeGen` through the finite sum in `cubeSemigroup`
  have hsum :=
    congrFun
      (cubeGen_sum (ι := ι) (s := (Finset.univ : Finset (Finset ι)))
        (h := fun S : Finset ι => fun y =>
          Real.exp (-(t * (S.card : ℝ))) * fhat f S * χ S y)) x
  have hsum' :
      cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) x
        =
      ∑ S : Finset ι,
        cubeGen (ι := ι) (fun y => Real.exp (-(t * (S.card : ℝ))) * fhat f S * χ S y) x := by
    simpa [hcube] using hsum
  rw [hsum']
  -- evaluate `cubeGen` on each basis vector using `cubeGen_chi`
  refine Finset.sum_congr rfl ?_
  intro S _hS
  have hrepl :
      (fun y => Real.exp (-(t * (S.card : ℝ))) * fhat f S * χ S y)
        = fun y => (Real.exp (-(t * (S.card : ℝ))) * fhat f S) * χ S y := by
    funext y; ring
  have hscale :
      cubeGen (ι := ι) (fun y => (Real.exp (-(t * (S.card : ℝ))) * fhat f S) * χ S y) x
        = (Real.exp (-(t * (S.card : ℝ))) * fhat f S) * cubeGen (ι := ι) (χ S) x := by
    simpa using congrFun
      (cubeGen_mul_const (ι := ι) (Real.exp (-(t * (S.card : ℝ))) * fhat f S) (χ S)) x
  -- `cubeGen (χ S) x = -|S| * χ S x`
  simpa [hrepl, cubeGen_chi, mul_assoc, mul_left_comm, mul_comm] using hscale

lemma hasDerivAt_cubeSemigroup (t : ℝ) (f : Ω ι → ℝ) (x : Ω ι) :
    HasDerivAt (fun s => cubeSemigroup (ι := ι) s f x)
      (cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) x) t := by
  classical
  have hterm :
      ∀ S : Finset ι,
        HasDerivAt (fun s => Real.exp (-s * (S.card : ℝ)) * fhat f S * χ S x)
          (-(S.card : ℝ) * Real.exp (-t * (S.card : ℝ)) * fhat f S * χ S x) t := by
    intro S
    have hlin : HasDerivAt (fun s : ℝ => -s * (S.card : ℝ)) (-(S.card : ℝ)) t := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_id t).neg).mul_const (S.card : ℝ))
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s * (S.card : ℝ)))
        (Real.exp (-t * (S.card : ℝ)) * (-(S.card : ℝ))) t :=
      by
        change HasDerivAt (Real.exp ∘ fun s : ℝ => -s * (S.card : ℝ))
          (Real.exp (-t * (S.card : ℝ)) * (-(S.card : ℝ))) t
        exact (Real.hasDerivAt_exp (-t * (S.card : ℝ))).comp t hlin
    have := (hexp.mul_const (fhat f S)).mul_const (χ S x)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hsum :
      HasDerivAt (fun s => ∑ S : Finset ι, Real.exp (-s * (S.card : ℝ)) * fhat f S * χ S x)
        (∑ S : Finset ι, (-(S.card : ℝ)) * Real.exp (-t * (S.card : ℝ)) * fhat f S * χ S x) t := by
    classical
    simpa using
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset ι)))
        (A := fun S : Finset ι => fun s => Real.exp (-s * (S.card : ℝ)) * fhat f S * χ S x)
        (A' := fun S : Finset ι => (-(S.card : ℝ)) * Real.exp (-t * (S.card : ℝ)) * fhat f S * χ S x)
        (x := t) (by intro S _hS; simpa using hterm S))
  -- identify the derivative with `cubeGen (cubeSemigroup t f) x`
  have hgen :
      cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) x
        = ∑ S : Finset ι, (-(S.card : ℝ)) * Real.exp (-t * (S.card : ℝ)) * fhat f S * χ S x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using congrFun (cubeGen_cubeSemigroup (ι := ι) t f) x
  simpa [cubeSemigroup, hgen, mul_assoc, mul_left_comm, mul_comm] using hsum

/-! ### Gross hypercontractivity (2 -> q(t)) -/

section Gross

variable {f : Ω ι → ℝ} {ε : ℝ}

/-- The regularized evolution `uε t = Pₜ f + ε`, positive when `f ≥ 0` and `ε > 0`. -/
private noncomputable def uε (t : ℝ) : Ω ι → ℝ := fun x => cubeSemigroup (ι := ι) t f x + ε

/-- `Aε t = avg ((Pₜ f + ε)^(q(t)))`, the `q(t)`-th power of the `q(t)`-norm of `uε t`. -/
private noncomputable def Aε (t : ℝ) : ℝ :=
  avg (fun x => (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t))

/-- Gross's monotone quantity `Φε t = log (Aε t) / q(t)`. -/
private noncomputable def Φε (t : ℝ) : ℝ :=
  Real.log (Aε (ι := ι) (f := f) (ε := ε) t) / grossQ t

lemma uε_pos (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    ∀ x, 0 < uε (ι := ι) (f := f) (ε := ε) t x := by
  intro x
  have hρ : |Real.exp (-t)| ≤ 1 := abs_exp_neg_le_one t ht
  have hnonneg : 0 ≤ cubeSemigroup (ι := ι) t f x := by
    -- `cubeSemigroup t = Tρ (exp(-t))`
    have hT : cubeSemigroup (ι := ι) t f x = Tρ (ι := ι) (Real.exp (-t)) f x := by
      simpa using cubeSemigroup_apply_eq_Tρ (ι := ι) t f x
    -- positivity of `Tρ` on nonnegative functions
    have : 0 ≤ Tρ (ι := ι) (Real.exp (-t)) f x := (Tρ_nonneg (ι := ι) (Real.exp (-t)) hρ hf) x
    simpa [hT] using this
  have : 0 < cubeSemigroup (ι := ι) t f x + ε := add_pos_of_nonneg_of_pos hnonneg hε
  simpa [uε, add_comm, add_left_comm, add_assoc] using this

lemma Aε_pos (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    0 < Aε (ι := ι) (f := f) (ε := ε) t := by
  classical
  have hu : ∀ x, 0 < uε (ι := ι) (f := f) (ε := ε) t x := uε_pos (ι := ι) (f := f) (ε := ε) hf hε ht
  -- avg of a strictly positive function is strictly positive
  unfold Aε avg
  -- show the sum is positive by lower bounding it by one positive term
  let x0 : Ω ι := fun _ => false
  have hx0 : x0 ∈ (Finset.univ : Finset (Ω ι)) := by simp only [Finset.mem_univ, x0]
  have hterm_pos : 0 < (uε (ι := ι) (f := f) (ε := ε) t x0) ^ grossQ t :=
    Real.rpow_pos_of_pos (hu x0) _
  have hterm_nonneg :
      ∀ x : Ω ι, 0 ≤ (uε (ι := ι) (f := f) (ε := ε) t x) ^ grossQ t := by
    intro x
    exact le_of_lt (Real.rpow_pos_of_pos (hu x) _)
  have hle :
      (uε (ι := ι) (f := f) (ε := ε) t x0) ^ grossQ t
        ≤ (Finset.univ : Finset (Ω ι)).sum (fun x =>
            (uε (ι := ι) (f := f) (ε := ε) t x) ^ grossQ t) := by
    simpa using (Finset.single_le_sum (s := (Finset.univ : Finset (Ω ι)))
      (f := fun x : Ω ι => (uε (ι := ι) (f := f) (ε := ε) t x) ^ grossQ t)
      (by intro x _hx; exact hterm_nonneg x) hx0)
  have hsum_pos :
      0 < (Finset.univ : Finset (Ω ι)).sum (fun x =>
        (uε (ι := ι) (f := f) (ε := ε) t x) ^ grossQ t) :=
    lt_of_lt_of_le hterm_pos hle
  have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hconst_pos : 0 < (1 : ℝ) / (Fintype.card (Ω ι)) := one_div_pos.mpr hcard_pos
  simpa using mul_pos hconst_pos (by simpa using hsum_pos)

lemma exp_Φε_eq_Aε_rpow (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (Φε (ι := ι) (f := f) (ε := ε) t)
      = (Aε (ι := ι) (f := f) (ε := ε) t) ^ (1 / grossQ t) := by
  have hApos : 0 < Aε (ι := ι) (f := f) (ε := ε) t :=
    Aε_pos (ι := ι) (f := f) (ε := ε) hf hε ht
  -- `a ^ r = exp (r * log a)` for `a > 0`
  simp [Φε, div_eq_mul_inv, Real.rpow_def_of_pos hApos, mul_comm]

lemma hasDerivAt_Aε (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (Aε (ι := ι) (f := f) (ε := ε))
      (avg (fun x =>
        (cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x) * (grossQ t) *
            (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t - 1)
          + (2 * (grossQ t - 1)) *
            (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t) * Real.log (uε (ι := ι) (f := f) (ε := ε) t x)
        )) t := by
  classical
  -- differentiate under the finite average
  have hu : ∀ x, 0 < uε (ι := ι) (f := f) (ε := ε) t x := uε_pos (ι := ι) (f := f) (ε := ε) hf hε ht
  have hq : HasDerivAt grossQ (2 * (grossQ t - 1)) t := hasDerivAt_grossQ t
  have hgenfun :
      cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t)
        = cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) := by
    change cubeGen (ι := ι) (fun x : Ω ι => cubeSemigroup (ι := ι) t f x + ε)
        = cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f)
    funext y
    -- `uε t = cubeSemigroup t f + const`
    have := congrFun (cubeGen_add (ι := ι) (cubeSemigroup (ι := ι) t f) (fun _ : Ω ι => ε)) y
    -- `cubeGen` kills constants
    simpa [cubeGen_const] using this
  have hpoint :
      ∀ x : Ω ι,
        HasDerivAt
            (fun s => (uε (ι := ι) (f := f) (ε := ε) s x) ^ (grossQ s))
            ((cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x) * (grossQ t) *
                (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t - 1)
              + (2 * (grossQ t - 1)) *
                (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t) * Real.log (uε (ι := ι) (f := f) (ε := ε) t x)) t := by
    intro x
    have hsem :
        HasDerivAt (fun s => cubeSemigroup (ι := ι) s f x)
          (cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) x) t :=
      hasDerivAt_cubeSemigroup (ι := ι) t f x
    have hadd :
        HasDerivAt (fun s => cubeSemigroup (ι := ι) s f x + ε)
          (cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) x) t := hsem.add_const ε
    have hgenx :
        cubeGen (ι := ι) (cubeSemigroup (ι := ι) t f) x
          = cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x := by
      simp only [hgenfun]
    have hu' :
        HasDerivAt (fun s => uε (ι := ι) (f := f) (ε := ε) s x)
          (cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x) t := by
      simpa [uε, hgenx, add_comm, add_left_comm, add_assoc] using hadd
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
      (hu'.rpow hq (hu x))
  unfold Aε
  unfold avg
  have hsum :
      HasDerivAt
          (fun s =>
            (Finset.univ : Finset (Ω ι)).sum (fun x =>
              (uε (ι := ι) (f := f) (ε := ε) s x) ^ (grossQ s)))
          ((Finset.univ : Finset (Ω ι)).sum (fun x =>
            (cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x) * (grossQ t) *
                (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t - 1)
              + (2 * (grossQ t - 1)) *
                (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t) *
                  Real.log (uε (ι := ι) (f := f) (ε := ε) t x)
            )) t := by
    classical
    simpa using
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Ω ι)))
        (A := fun x₀ : Ω ι => fun s => (uε (ι := ι) (f := f) (ε := ε) s x₀) ^ (grossQ s))
        (A' := fun x₀ : Ω ι =>
          (cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x₀) * (grossQ t) *
              (uε (ι := ι) (f := f) (ε := ε) t x₀) ^ (grossQ t - 1)
            + (2 * (grossQ t - 1)) *
              (uε (ι := ι) (f := f) (ε := ε) t x₀) ^ (grossQ t) *
                Real.log (uε (ι := ι) (f := f) (ε := ε) t x₀))
        (x := t) (by intro x₀ _hx; simpa using hpoint x₀))
  simpa [mul_assoc] using hsum.const_mul ((1 : ℝ) / (Fintype.card (Ω ι)))

/-- The derivative of `Aε` at `t`, as computed in `hasDerivAt_Aε`. -/
private noncomputable def AεDeriv (t : ℝ) : ℝ :=
  avg (fun x =>
    (cubeGen (ι := ι) (uε (ι := ι) (f := f) (ε := ε) t) x) * (grossQ t) *
        (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t - 1)
      + (2 * (grossQ t - 1)) *
        (uε (ι := ι) (f := f) (ε := ε) t x) ^ (grossQ t) *
          Real.log (uε (ι := ι) (f := f) (ε := ε) t x))

lemma hasDerivAt_Aε_deriv (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (Aε (ι := ι) (f := f) (ε := ε)) (AεDeriv (ι := ι) (f := f) (ε := ε) t) t := by
  simpa [AεDeriv] using hasDerivAt_Aε (ι := ι) (f := f) (ε := ε) hf hε t ht

/-- The derivative of `Φε` at `t`, by the quotient rule from `AεDeriv`. -/
private noncomputable def ΦεDeriv (t : ℝ) : ℝ :=
  (((AεDeriv (ι := ι) (f := f) (ε := ε) t) / (Aε (ι := ι) (f := f) (ε := ε) t)) * grossQ t
      - (Real.log (Aε (ι := ι) (f := f) (ε := ε) t)) * (2 * (grossQ t - 1)))
    / (grossQ t) ^ 2

lemma hasDerivAt_Φε (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (Φε (ι := ι) (f := f) (ε := ε)) (ΦεDeriv (ι := ι) (f := f) (ε := ε) t) t := by
  have hApos : 0 < Aε (ι := ι) (f := f) (ε := ε) t := Aε_pos (ι := ι) (f := f) (ε := ε) hf hε ht
  have hA :
      HasDerivAt (Aε (ι := ι) (f := f) (ε := ε)) (AεDeriv (ι := ι) (f := f) (ε := ε) t) t :=
    hasDerivAt_Aε_deriv (ι := ι) (f := f) (ε := ε) hf hε t ht
  have hlogA :
      HasDerivAt (fun s => Real.log (Aε (ι := ι) (f := f) (ε := ε) s))
        ((AεDeriv (ι := ι) (f := f) (ε := ε) t) / (Aε (ι := ι) (f := f) (ε := ε) t)) t := by
    simpa using hA.log (ne_of_gt hApos)
  have hq : HasDerivAt grossQ (2 * (grossQ t - 1)) t := hasDerivAt_grossQ t
  have hΦ :=
    (hlogA.div hq (grossQ_ne_zero t))
  change HasDerivAt
    ((fun s : ℝ => Real.log (Aε (ι := ι) (f := f) (ε := ε) s)) / grossQ)
    (ΦεDeriv (ι := ι) (f := f) (ε := ε) t) t
  simpa [Φε, ΦεDeriv, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm] using hΦ

lemma Ent_rpow_eq (q : ℝ) {u : Ω ι → ℝ} (hu : ∀ x, 0 < u x) :
    Ent (ι := ι) (fun x => (u x) ^ q)
      =
    q * avg (fun x => (u x) ^ q * Real.log (u x))
      - (avg (fun x => (u x) ^ q)) * Real.log (avg (fun x => (u x) ^ q)) := by
  classical
  unfold Ent
  have hfirst :
      avg (fun x => (u x) ^ q * Real.log ((u x) ^ q))
        = q * avg (fun x => (u x) ^ q * Real.log (u x)) := by
    have hpoint :
        (fun x => (u x) ^ q * Real.log ((u x) ^ q))
          = fun x => q * ((u x) ^ q * Real.log (u x)) := by
      funext x
      have hx : 0 < u x := hu x
      -- `log (u^q) = q * log u` for `u > 0`
      have hlog : Real.log ((u x) ^ q) = q * Real.log (u x) := Real.log_rpow hx q
      simp only [hlog, mul_left_comm]
    calc
      avg (fun x => (u x) ^ q * Real.log ((u x) ^ q))
          = avg (fun x => q * ((u x) ^ q * Real.log (u x))) := by
              simp only [hpoint]
      _ = q * avg (fun x => (u x) ^ q * Real.log (u x)) := by
            simpa [mul_assoc] using (avg_mul_const (ι := ι) q (fun x => (u x) ^ q * Real.log (u x)))
  simp only [hfirst, sub_eq_add_neg, add_comm]

lemma ΦεDeriv_num_le_zero (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    (AεDeriv (ι := ι) (f := f) (ε := ε) t) * grossQ t
        - (Aε (ι := ι) (f := f) (ε := ε) t) * Real.log (Aε (ι := ι) (f := f) (ε := ε) t) *
            (2 * (grossQ t - 1))
      ≤ 0 := by
  classical
  have hq1 : 1 < grossQ t := grossQ_one_lt t
  have hu : ∀ x, 0 < uε (ι := ι) (f := f) (ε := ε) t x :=
    uε_pos (ι := ι) (f := f) (ε := ε) hf hε ht

  set q : ℝ := grossQ t
  set u : Ω ι → ℝ := uε (ι := ι) (f := f) (ε := ε) t
  set A : ℝ := Aε (ι := ι) (f := f) (ε := ε) t
  let q' : ℝ := 2 * (q - 1)
  let D : ℝ := avg (fun x => (u x) ^ (q - 1) * cubeGen (ι := ι) u x)

  have hApos : 0 < A := by
    simpa [A] using (Aε_pos (ι := ι) (f := f) (ε := ε) hf hε ht)
  have hq2pos : 0 < q ^ 2 := by positivity
  have hq'nonneg : 0 ≤ q' := by
    have : 0 ≤ q - 1 := by nlinarith [le_of_lt hq1]
    dsimp only [q']; nlinarith

  have hEnt :
      Ent (ι := ι) (fun x => (u x) ^ q)
        ≤ (q ^ 2 / (2 * (q - 1))) * (-D) := by
    simpa [q, u, D] using
      (Ent_rpow_le_neg_avg_mul_cubeGen (ι := ι) (q := q) (by simpa [q] using hq1) (u := u)
        (by simpa [u] using hu))

  have hEntEq :
      Ent (ι := ι) (fun x => (u x) ^ q) = q * avg (fun x => (u x) ^ q * Real.log (u x)) - A * Real.log A := by
    simpa [A, u, Aε] using (Ent_rpow_eq (ι := ι) (q := q) (u := u) (by simpa [u] using hu))

  have hEntMul : q' * Ent (ι := ι) (fun x => (u x) ^ q) ≤ (q ^ 2) * (-D) := by
    have hmul := mul_le_mul_of_nonneg_left hEnt hq'nonneg
    have hconst : q' * (q ^ 2 / (2 * (q - 1))) = q ^ 2 := by
      dsimp only [q']
      have hne : (2 * (q - 1) : ℝ) ≠ 0 := by nlinarith [hq1]
      calc
        (2 * (q - 1)) * (q ^ 2 / (2 * (q - 1)))
            = ((2 * (q - 1)) * (q ^ 2)) / (2 * (q - 1)) := by
                simpa using (mul_div_assoc (2 * (q - 1)) (q ^ 2) (2 * (q - 1))).symm
        _ = q ^ 2 := by
              simpa using (mul_div_cancel_left₀ (b := q ^ 2) (a := (2 * (q - 1))) hne)
    have hrhs :
        q' * ((q ^ 2 / (2 * (q - 1))) * (-D)) = (q ^ 2) * (-D) := by
      calc
        q' * ((q ^ 2 / (2 * (q - 1))) * (-D))
            = (q' * (q ^ 2 / (2 * (q - 1)))) * (-D) := by ring
        _ = (q ^ 2) * (-D) := by simp only [hconst, mul_neg]
    exact le_trans hmul (le_of_eq hrhs)

  have hNum_le :
      (AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q' ≤ 0 := by
    have hNumEq :
        (AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q'
          =
        (q ^ 2) * D + q' * Ent (ι := ι) (fun x => (u x) ^ q) := by
      let g : Ω ι → ℝ :=
        fun x => cubeGen (ι := ι) u x * q * (u x) ^ (q - 1) + q' * (u x) ^ q * Real.log (u x)
      have hAεDeriv : AεDeriv (ι := ι) (f := f) (ε := ε) t = avg g := by
        simp only [AεDeriv, g, q, u, q']
      have hpush : (avg g) * q = avg (fun x => q * g x) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (avg_mul_const (ι := ι) q g).symm
      have hpoint :
          (fun x => q * g x)
            =
          fun x =>
            (q ^ 2) * ((u x) ^ (q - 1) * cubeGen (ι := ι) u x) + (q * q') * ((u x) ^ q * Real.log (u x)) := by
        funext x
        dsimp only [g]
        ring_nf
      have hEntMulEq :
          q' * Ent (ι := ι) (fun x => (u x) ^ q)
            =
          (q * q') * avg (fun x => (u x) ^ q * Real.log (u x)) - A * Real.log A * q' := by
        calc
          q' * Ent (ι := ι) (fun x => (u x) ^ q)
              = q' * (q * avg (fun x => (u x) ^ q * Real.log (u x)) - A * Real.log A) := by
                    simp only [hEntEq]
          _ = (q * q') * avg (fun x => (u x) ^ q * Real.log (u x)) - A * Real.log A * q' := by
                ring
      calc
        (AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q'
            = (avg g) * q - A * Real.log A * q' := by simp only [hAεDeriv]
        _ = avg (fun x => q * g x) - A * Real.log A * q' := by simp only [hpush]
        _ = ((q ^ 2) * D + (q * q') * avg (fun x => (u x) ^ q * Real.log (u x))) - A * Real.log A * q' := by
              simp only [hpoint, sub_eq_add_neg, mul_comm, mul_assoc, avg_add, avg_mul_const,
                add_comm, D]
        _ = (q ^ 2) * D + q' * Ent (ι := ι) (fun x => (u x) ^ q) := by
              simp only [sub_eq_add_neg, add_comm, hEntMulEq, add_left_comm]
    rw [hNumEq]
    have hstep :
        (q ^ 2) * D + q' * Ent (ι := ι) (fun x => (u x) ^ q)
          ≤ (q ^ 2) * D + (q ^ 2) * (-D) := by
      have h := add_le_add_left hEntMul ((q ^ 2) * D)
      simpa [add_assoc, add_comm, add_left_comm] using h
    have hcancel : (q ^ 2) * D + (q ^ 2) * (-D) = 0 := by ring
    linarith

  have : (AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q' ≤ 0 := hNum_le
  simpa [q, A, q'] using this

lemma ΦεDeriv_le_zero (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    ΦεDeriv (ι := ι) (f := f) (ε := ε) t ≤ 0 := by
  classical
  have hApos : 0 < Aε (ι := ι) (f := f) (ε := ε) t :=
    Aε_pos (ι := ι) (f := f) (ε := ε) hf hε ht
  have hqpos : 0 < grossQ t := lt_trans zero_lt_one (grossQ_one_lt t)
  have hq2pos : 0 < (grossQ t) ^ 2 := by positivity

  have hNum_le :
      (AεDeriv (ι := ι) (f := f) (ε := ε) t) * grossQ t
          - (Aε (ι := ι) (f := f) (ε := ε) t) *
              Real.log (Aε (ι := ι) (f := f) (ε := ε) t) * (2 * (grossQ t - 1))
        ≤ 0 :=
    ΦεDeriv_num_le_zero (ι := ι) (f := f) (ε := ε) hf hε t ht

  set A : ℝ := Aε (ι := ι) (f := f) (ε := ε) t
  set q : ℝ := grossQ t
  let q' : ℝ := 2 * (q - 1)
  have hrewriteA :
      ((AεDeriv (ι := ι) (f := f) (ε := ε) t) / A) * q - Real.log A * q'
        = ((AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q') / A := by
    have hA_ne : A ≠ 0 := ne_of_gt (by simpa [A] using hApos)
    field_simp [hA_ne]
  have hfracA : (((AεDeriv (ι := ι) (f := f) (ε := ε) t) / A) * q - Real.log A * q') ≤ 0 := by
    have : ((AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q') / A ≤ 0 := by
      have : (AεDeriv (ι := ι) (f := f) (ε := ε) t) * q - A * Real.log A * q' ≤ 0 * A := by
        simpa [A, q, q'] using hNum_le
      exact (div_le_iff₀ (by simpa [A] using hApos)).2 this
    simpa [hrewriteA] using this

  have : ΦεDeriv (ι := ι) (f := f) (ε := ε) t ≤ 0 := by
    have :
        (((AεDeriv (ι := ι) (f := f) (ε := ε) t) / A) * q - Real.log A * q') / (q ^ 2) ≤ 0 := by
      have : ((AεDeriv (ι := ι) (f := f) (ε := ε) t) / A) * q - Real.log A * q' ≤ 0 * (q ^ 2) := by
        simpa using hfracA
      exact (div_le_iff₀ (by simpa [q] using hq2pos)).2 this
    simpa [ΦεDeriv, q', q, A] using this
  simpa using this

lemma deriv_Φε_le_zero (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    deriv (Φε (ι := ι) (f := f) (ε := ε)) t ≤ 0 := by
  have hder :
      HasDerivAt (Φε (ι := ι) (f := f) (ε := ε)) (ΦεDeriv (ι := ι) (f := f) (ε := ε) t) t :=
    hasDerivAt_Φε (ι := ι) (f := f) (ε := ε) hf hε t ht
  have : deriv (Φε (ι := ι) (f := f) (ε := ε)) t = ΦεDeriv (ι := ι) (f := f) (ε := ε) t :=
    hder.deriv
  simpa [this] using ΦεDeriv_le_zero (ι := ι) (f := f) (ε := ε) hf hε t ht

lemma Φε_antitoneOn_Icc (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) {T : ℝ} :
    AntitoneOn (Φε (ι := ι) (f := f) (ε := ε)) (Set.Icc (0 : ℝ) T) := by
  -- use the mean-value theorem criterion
  refine antitoneOn_of_deriv_nonpos (D := Set.Icc (0 : ℝ) T) (hD := convex_Icc _ _) ?_ ?_ ?_
  · -- continuity on the closed interval
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hder :=
      hasDerivAt_Φε (ι := ι) (f := f) (ε := ε) hf hε x hx0
    exact hder.continuousAt.continuousWithinAt
  · -- differentiable on the interior
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) T := by
      simpa [interior_Icc] using hx
    have hx0 : 0 ≤ x := le_of_lt hx'.1
    have hder :=
      hasDerivAt_Φε (ι := ι) (f := f) (ε := ε) hf hε x hx0
    exact hder.differentiableAt.differentiableWithinAt
  · -- derivative is nonpositive on the interior
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) T := by
      simpa [interior_Icc] using hx
    have hx0 : 0 ≤ x := le_of_lt hx'.1
    have hder :=
      hasDerivAt_Φε (ι := ι) (f := f) (ε := ε) hf hε x hx0
    have : deriv (Φε (ι := ι) (f := f) (ε := ε)) x = ΦεDeriv (ι := ι) (f := f) (ε := ε) x :=
      hder.deriv
    simpa [this] using ΦεDeriv_le_zero (ι := ι) (f := f) (ε := ε) hf hε x hx0

lemma Φε_le_Φε_zero (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    Φε (ι := ι) (f := f) (ε := ε) t ≤ Φε (ι := ι) (f := f) (ε := ε) 0 := by
  have hanti :=
    Φε_antitoneOn_Icc (ι := ι) (f := f) (ε := ε) hf hε (T := t)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := by simp only [Set.mem_Icc, le_refl, ht, and_self]
  have ht' : t ∈ Set.Icc (0 : ℝ) t := by simp only [Set.mem_Icc, ht, le_refl, and_self]
  exact hanti h0 ht' ht

lemma Aε_rpow_le_Aε_zero (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    (Aε (ι := ι) (f := f) (ε := ε) t) ^ (1 / grossQ t)
      ≤ (Aε (ι := ι) (f := f) (ε := ε) 0) ^ (1 / grossQ 0) := by
  have hΦ := Φε_le_Φε_zero (ι := ι) (f := f) (ε := ε) hf hε t ht
  have hexp : Real.exp (Φε (ι := ι) (f := f) (ε := ε) t) ≤ Real.exp (Φε (ι := ι) (f := f) (ε := ε) 0) := by
    exact (Real.exp_le_exp).2 hΦ
  have hAt' :
      Real.exp (Φε (ι := ι) (f := f) (ε := ε) t)
        = (Aε (ι := ι) (f := f) (ε := ε) t) ^ (1 / grossQ t) :=
    exp_Φε_eq_Aε_rpow (ι := ι) (f := f) (ε := ε) hf hε t ht
  have hA0' :
      Real.exp (Φε (ι := ι) (f := f) (ε := ε) 0)
        = (Aε (ι := ι) (f := f) (ε := ε) 0) ^ (1 / grossQ 0) :=
    exp_Φε_eq_Aε_rpow (ι := ι) (f := f) (ε := ε) hf hε 0 (by simp)
  simpa [hAt', hA0'] using hexp

/-- Gross hypercontractivity with regularization: for `f ≥ 0`, `ε > 0` and `t ≥ 0`,
`‖Pₜ f + ε‖_{q(t)} ≤ ‖f + ε‖₂`. -/
theorem cubeSemigroup_hypercontractive_eps
    (hf : ∀ x, 0 ≤ f x) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    (avg (fun x => (cubeSemigroup (ι := ι) t f x + ε) ^ grossQ t)) ^ (1 / grossQ t)
      ≤ (avg (fun x => (f x + ε) ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
  have h :=
    Aε_rpow_le_Aε_zero (ι := ι) (f := f) (ε := ε) hf hε t ht
  have h' :
      (avg (fun x => (cubeSemigroup (ι := ι) t f x + ε) ^ grossQ t)) ^ (1 / grossQ t)
        ≤ (avg (fun x => (f x + ε) ^ grossQ 0)) ^ (1 / grossQ 0) := by
    simpa [Aε, uε, cubeSemigroup_zero (ι := ι) f] using h
  have hg0 : grossQ (0 : ℝ) = (2 : ℝ) := by
    simp only [grossQ, mul_zero, Real.exp_zero]
    norm_num
  have h'' := h'
  rw [hg0] at h''
  exact h''

end Gross

/-! ### Hypercontractivity without epsilon -/

section GrossNoEps

open Filter

variable {f : Ω ι → ℝ}

/-- The sequence `εₙ = 1/(n+1)`, used to remove the regularization. -/
private noncomputable def epsSeq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  dsimp only [epsSeq]
  have : 0 < (n : ℝ) + 1 := by positivity
  simpa [one_div] using inv_pos.mpr this

private lemma tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ))
  simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma continuousAt_avg_add_rpow_rpow (g : Ω ι → ℝ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ContinuousAt (fun ε : ℝ => (avg (fun x => (g x + ε) ^ p)) ^ r) 0 := by
  classical
  let H : ℝ → ℝ := fun ε => avg (fun x => (g x + ε) ^ p)
  have hsum :
      Continuous (fun ε : ℝ => ∑ x : Ω ι, (g x + ε) ^ p) := by
    classical
    refine continuous_finsetSum (Finset.univ : Finset (Ω ι)) (fun x _hx => ?_)
    have hadd : Continuous (fun ε : ℝ => g x + ε) := continuous_const.add continuous_id
    have hrpow : Continuous (fun u : ℝ => u ^ p) := Real.continuous_rpow_const hp
    change Continuous ((fun u : ℝ => u ^ p) ∘ fun ε : ℝ => g x + ε)
    exact hrpow.comp hadd
  have hH : ContinuousAt H 0 := by
    dsimp only [H]
    change ContinuousAt
      ((fun _ : ℝ => (1 : ℝ) / (Fintype.card (Ω ι) : ℝ)) *
        fun ε : ℝ => ∑ x : Ω ι, (g x + ε) ^ p) 0
    exact (continuous_const.mul hsum).continuousAt
  have houter :
      ContinuousAt (fun x : ℝ => x ^ r) (H 0) :=
    Real.continuousAt_rpow_const _ _ (Or.inr hr)
  have hcomp : ContinuousAt ((fun x : ℝ => x ^ r) ∘ H) 0 :=
    ContinuousAt.comp houter hH
  change ContinuousAt ((fun x : ℝ => x ^ r) ∘ H) 0
  exact hcomp

/-- Gross hypercontractivity for nonnegative `f`: `‖Pₜ f‖_{q(t)} ≤ ‖f‖₂` for `t ≥ 0`, obtained from
`cubeSemigroup_hypercontractive_eps` by letting `ε → 0`. -/
lemma cubeSemigroup_hypercontractive_nonneg (hf : ∀ x, 0 ≤ f x) (t : ℝ) (ht : 0 ≤ t) :
    (avg (fun x => (cubeSemigroup (ι := ι) t f x) ^ grossQ t)) ^ (1 / grossQ t)
      ≤ (avg (fun x => (f x) ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
  classical
  -- apply the epsilon-regularized inequality along a sequence `εₙ → 0`
  let F : ℝ → ℝ :=
    fun ε => (avg (fun x => (cubeSemigroup (ι := ι) t f x + ε) ^ grossQ t)) ^ (1 / grossQ t)
  let G : ℝ → ℝ :=
    fun ε => (avg (fun x => (f x + ε) ^ (2 : ℝ))) ^ ((1 : ℝ) / 2)
  have hineq : ∀ n, F (epsSeq n) ≤ G (epsSeq n) := by
    intro n
    simpa [F, G, epsSeq] using
      cubeSemigroup_hypercontractive_eps (ι := ι) (f := f) (ε := epsSeq n) hf (epsSeq_pos n) t ht
  have hq_nonneg : 0 ≤ grossQ t := by
    simp only [grossQ]
    positivity
  have hqinv_nonneg : 0 ≤ (1 / grossQ t) := by
    have hqpos : 0 < grossQ t := lt_trans zero_lt_one (grossQ_one_lt t)
    exact one_div_nonneg.mpr (le_of_lt hqpos)
  have hFcont : ContinuousAt F 0 := by
    simpa [F] using
      (continuousAt_avg_add_rpow_rpow (ι := ι) (g := fun x => cubeSemigroup (ι := ι) t f x)
        (p := grossQ t) (r := (1 / grossQ t)) hq_nonneg hqinv_nonneg)
  have hGcont : ContinuousAt G 0 := by
    simpa [G] using
      (continuousAt_avg_add_rpow_rpow (ι := ι) (g := f) (p := (2 : ℝ)) (r := ((1 : ℝ) / 2))
        (by norm_num) (by norm_num))
  have hF_tendsto : Tendsto (fun n => F (epsSeq n)) atTop (𝓝 (F 0)) :=
    hFcont.tendsto.comp tendsto_epsSeq
  have hG_tendsto : Tendsto (fun n => G (epsSeq n)) atTop (𝓝 (G 0)) :=
    hGcont.tendsto.comp tendsto_epsSeq
  have hlim : F 0 ≤ G 0 :=
    tendsto_le_of_eventuallyLE hF_tendsto hG_tendsto (Filter.Eventually.of_forall hineq)
  simpa [F, G] using hlim

lemma abs_cubeSemigroup_le_cubeSemigroup_abs (t : ℝ) (ht : 0 ≤ t) (f : Ω ι → ℝ) :
    ∀ x, |cubeSemigroup (ι := ι) t f x| ≤ cubeSemigroup (ι := ι) t (fun y => |f y|) x := by
  intro x
  have hρ : |Real.exp (-t)| ≤ 1 := abs_exp_neg_le_one t ht
  have hT :
      cubeSemigroup (ι := ι) t f x = Tρ (ι := ι) (Real.exp (-t)) f x := by
    simpa using cubeSemigroup_apply_eq_Tρ (ι := ι) t f x
  have hTabs :
      cubeSemigroup (ι := ι) t (fun y => |f y|) x =
        Tρ (ι := ι) (Real.exp (-t)) (fun y => |f y|) x := by
    simpa using cubeSemigroup_apply_eq_Tρ (ι := ι) t (fun y => |f y|) x
  have h := abs_Tρ_le_Tρ_abs (ι := ι) (Real.exp (-t)) hρ f x
  simpa [hT, hTabs] using h

/-- Gross hypercontractivity on the uniform cube: for `t ≥ 0` and every `f`,
`‖Pₜ f‖_{q(t)} ≤ ‖f‖₂` with `q(t) = 1 + exp(2t)`. -/
lemma cubeSemigroup_hypercontractive (t : ℝ) (ht : 0 ≤ t) (f : Ω ι → ℝ) :
    (avg (fun x => |cubeSemigroup (ι := ι) t f x| ^ grossQ t)) ^ (1 / grossQ t)
      ≤ (avg (fun x => |f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
  classical
  -- compare `|Pₜ f|` to `Pₜ |f|`, then apply the nonnegative hypercontractive bound to `|f|`
  have habs : ∀ x,
      |cubeSemigroup (ι := ι) t f x|
        ≤ cubeSemigroup (ι := ι) t (fun y => |f y|) x :=
    abs_cubeSemigroup_le_cubeSemigroup_abs (ι := ι) t ht f
  have hρ : |Real.exp (-t)| ≤ 1 := by
    exact abs_exp_neg_le_one t ht
  have hnonneg : ∀ x, 0 ≤ cubeSemigroup (ι := ι) t (fun y => |f y|) x := by
    intro x
    have hT :
        cubeSemigroup (ι := ι) t (fun y => |f y|) x =
          Tρ (ι := ι) (Real.exp (-t)) (fun y => |f y|) x := by
      simpa using cubeSemigroup_apply_eq_Tρ (ι := ι) t (fun y => |f y|) x
    have : 0 ≤ Tρ (ι := ι) (Real.exp (-t)) (fun y => |f y|) x :=
      (Tρ_nonneg (ι := ι) (Real.exp (-t)) hρ (fun y => abs_nonneg (f y))) x
    simpa [hT] using this
  have hq_nonneg : 0 ≤ grossQ t := by
    simp only [grossQ]
    positivity
  have hpow : ∀ x,
      |cubeSemigroup (ι := ι) t f x| ^ grossQ t
        ≤ (cubeSemigroup (ι := ι) t (fun y => |f y|) x) ^ grossQ t := by
    intro x
    have hx0 : 0 ≤ |cubeSemigroup (ι := ι) t f x| := abs_nonneg _
    exact Real.rpow_le_rpow hx0 (habs x) hq_nonneg
  have havg_le :
      avg (fun x => |cubeSemigroup (ι := ι) t f x| ^ grossQ t)
        ≤ avg (fun x => (cubeSemigroup (ι := ι) t (fun y => |f y|) x) ^ grossQ t) :=
    avg_le_avg hpow
  have havg_nonneg :
      0 ≤ avg (fun x => |cubeSemigroup (ι := ι) t f x| ^ grossQ t) := by
    -- average of nonnegative terms
    have hterm : ∀ x, 0 ≤ |cubeSemigroup (ι := ι) t f x| ^ grossQ t := by
      intro x
      have : 0 ≤ |cubeSemigroup (ι := ι) t f x| := abs_nonneg _
      simpa using Real.rpow_nonneg this (grossQ t)
    simp only [avg, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Nat.cast_pow, Nat.cast_ofNat, one_div, ge_iff_le]
    positivity
  have hqinv_nonneg : 0 ≤ (1 / grossQ t) := by
    have hqpos : 0 < grossQ t := lt_trans zero_lt_one (grossQ_one_lt t)
    exact one_div_nonneg.mpr (le_of_lt hqpos)
  have hLHS :
      (avg (fun x => |cubeSemigroup (ι := ι) t f x| ^ grossQ t)) ^ (1 / grossQ t)
        ≤ (avg (fun x => (cubeSemigroup (ι := ι) t (fun y => |f y|) x) ^ grossQ t)) ^ (1 / grossQ t) := by
    exact Real.rpow_le_rpow havg_nonneg havg_le hqinv_nonneg
  have hHC :
      (avg (fun x => (cubeSemigroup (ι := ι) t (fun y => |f y|) x) ^ grossQ t)) ^ (1 / grossQ t)
        ≤ (avg (fun x => |f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) :=
    cubeSemigroup_hypercontractive_nonneg (ι := ι) (f := fun y => |f y|) (fun y => abs_nonneg _) t ht
  exact le_trans hLHS hHC

end GrossNoEps


end

end Boolean.Cube
