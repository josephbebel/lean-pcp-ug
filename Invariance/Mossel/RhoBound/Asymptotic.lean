import Invariance.Mossel.RhoBound.GaussianTail
import Invariance.Mossel.RhoBound.RecurrenceFacts
import Gaussian.Isoperimetry.StdNormalQuantile

/-!
# Asymptotic Gaussian estimates for Mossel's Lemma 5.4

This file proves the real-variable tail comparisons that complete the proof of Mossel's
Lemma 5.4, after the non-asymptotic calculus of `Invariance.Mossel.RhoBound.GaussianTail`. The
central estimate is that, for every exponent `κ` strictly larger than the quadratic Gaussian
rate `ρ² / (1 - ρ²)`, the affine upper tail `Φ̄((Φ⁻¹(μ) + ρ t) / √(1 - ρ²))`, which is the
value of the derivative profile `rhoBoundDerivativeTail ρ μ` at mass `Φ̄(t)`, eventually
dominates `exp (-κ t² / 2)`.
Consequently the sequence `rhoBoundSequence ρ μ` (`B₀ = μ`, `B_{n+1} = StabThrmax_ρ(μ, B_n)`)
tends to zero and eventually satisfies the recurrence `B_{j+1} ≤ B_j (1 - B_j^{1/α} / 2)` for
every `0 < α < (1 - ρ²) / ρ²`.
-/

namespace Invariance.Mossel
open Gaussian

open Real Filter

noncomputable section

/-- A positive quadratic exponential eventually dominates any fixed multiple of `t`. -/
theorem eventually_const_mul_linear_le_exp_quad
    {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ t : ℝ in Filter.atTop, A * t ≤ Real.exp (η * t ^ (2 : ℕ)) := by
  refine Filter.eventually_atTop.2 ?_
  refine ⟨max 1 (A / η + 1), ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 (A / η + 1)) ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hAtpos : 0 < A * t := mul_pos hA htpos
  have hlin : A * t ≤ η * t ^ (2 : ℕ) := by
    have hT : A / η + 1 ≤ t := le_trans (le_max_right 1 (A / η + 1)) ht
    have hAη : A / η < t := by linarith
    rw [div_lt_iff₀ hη] at hAη
    nlinarith [hAη, htpos]
  calc
    A * t = Real.exp (Real.log (A * t)) := by
      rw [Real.exp_log hAtpos]
    _ ≤ Real.exp (A * t) := by
      apply Real.exp_le_exp_of_le
      have hlog := Real.log_le_sub_one_of_pos hAtpos
      linarith
    _ ≤ Real.exp (η * t ^ (2 : ℕ)) := Real.exp_le_exp_of_le hlin

/-- Equivalently, a negative quadratic exponential is eventually below `c / t`. -/
theorem eventually_exp_neg_quad_le_const_div
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ t : ℝ in Filter.atTop, Real.exp (-η * t ^ (2 : ℕ)) ≤ c / t := by
  have hlin :=
    eventually_const_mul_linear_le_exp_quad (A := 1 / c) (η := η)
      (by positivity) hη
  filter_upwards [hlin, Filter.eventually_gt_atTop (0 : ℝ)] with t ht htpos
  have hmul :=
    mul_le_mul_of_nonneg_right ht (Real.exp_pos (-η * t ^ (2 : ℕ))).le
  have hexp :
      Real.exp (η * t ^ (2 : ℕ)) * Real.exp (-η * t ^ (2 : ℕ)) = 1 := by
    rw [← Real.exp_add]
    have hz : η * t ^ (2 : ℕ) + -η * t ^ (2 : ℕ) = 0 := by ring
    rw [hz]
    exact Real.exp_zero
  have hleft : (1 / c) * t * Real.exp (-η * t ^ (2 : ℕ)) ≤ 1 := by
    calc
      (1 / c) * t * Real.exp (-η * t ^ (2 : ℕ))
          ≤ Real.exp (η * t ^ (2 : ℕ)) * Real.exp (-η * t ^ (2 : ℕ)) := hmul
      _ = 1 := hexp
  have hposden : 0 < (1 / c) * t := mul_pos (by positivity) htpos
  have htarget : Real.exp (-η * t ^ (2 : ℕ)) ≤ 1 / ((1 / c) * t) := by
    rw [le_div_iff₀ hposden]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hleft
  have hone : 1 / ((1 / c) * t) = c / t := by
    field_simp [hc.ne', htpos.ne']
  rwa [hone] at htarget

/-- A positive quadratic eventually dominates any fixed constant. -/
theorem eventually_const_le_pos_mul_sq {K c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in Filter.atTop, K ≤ c * t ^ (2 : ℕ) := by
  refine Filter.eventually_atTop.2 ?_
  refine ⟨max 1 (K / c + 1), ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 (K / c + 1)) ht
  have hT : K / c + 1 ≤ t := le_trans (le_max_right 1 (K / c + 1)) ht
  have hKc : K / c < t := by linarith
  rw [div_lt_iff₀ hc] at hKc
  have ht_sq : t ≤ t ^ (2 : ℕ) := by nlinarith [ht1]
  have hct : c * t ≤ c * t ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_left ht_sq hc.le
  have hKc' : K ≤ c * t := by linarith
  exact le_trans hKc' hct

/--
After raising a fixed Gaussian exponential bound to a power, any strictly
weaker quadratic exponent eventually dominates the fixed prefactor.
-/
theorem eventually_const_exp_decay_rpow_le_exp_decay
    {C γ β : ℝ} (hC : 0 < C) (hβγ : β < γ) :
    ∀ᶠ t : ℝ in Filter.atTop,
      (C * Real.exp (-(t ^ (2 : ℕ)) / 2)) ^ γ ≤
        Real.exp (-β * t ^ (2 : ℕ) / 2) := by
  have hc : 0 < (γ - β) / 2 := by linarith
  have hconst :=
    eventually_const_le_pos_mul_sq (K := γ * Real.log C) (c := (γ - β) / 2) hc
  filter_upwards [hconst] with t ht
  have hargpos : 0 < C * Real.exp (-(t ^ (2 : ℕ)) / 2) :=
    mul_pos hC (Real.exp_pos _)
  rw [Real.rpow_def_of_pos hargpos]
  apply Real.exp_le_exp_of_le
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne']
  rw [Real.log_exp]
  have hmain :
      (Real.log C + (-(t ^ (2 : ℕ)) / 2)) * γ ≤
        -β * t ^ (2 : ℕ) / 2 := by
    nlinarith [ht]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmain

/--
The square of an affine function is eventually bounded by any strictly larger
quadratic coefficient.
-/
theorem eventually_sq_affine_le_mul_sq
    {a b K : ℝ} (hb : 0 ≤ b) (hK : b ^ (2 : ℕ) < K) :
    ∀ᶠ t : ℝ in Filter.atTop, (a + b * t) ^ (2 : ℕ) ≤ K * t ^ (2 : ℕ) := by
  let c := K - b ^ (2 : ℕ)
  have hc : 0 < c := by
    dsimp [c]
    linarith
  refine Filter.eventually_atTop.2 ?_
  refine ⟨max 1 (max (4 * |a| * b / c + 1) (2 * a ^ (2 : ℕ) / c + 1)), ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 _) ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hT : max (4 * |a| * b / c + 1) (2 * a ^ (2 : ℕ) / c + 1) ≤ t :=
    le_trans (le_max_right 1 _) ht
  have hTlin : 4 * |a| * b / c + 1 ≤ t := le_trans (le_max_left _ _) hT
  have hTsq : 2 * a ^ (2 : ℕ) / c + 1 ≤ t := le_trans (le_max_right _ _) hT
  have hlin : 2 * |a| * b * t ≤ (c / 2) * t ^ (2 : ℕ) := by
    have hlarge : 4 * |a| * b / c < t := by linarith
    rw [div_lt_iff₀ hc] at hlarge
    have hmul : 4 * |a| * b ≤ c * t := by linarith
    nlinarith [hmul, htpos]
  have hconst : a ^ (2 : ℕ) ≤ (c / 2) * t ^ (2 : ℕ) := by
    have hlarge : 2 * a ^ (2 : ℕ) / c < t := by linarith
    rw [div_lt_iff₀ hc] at hlarge
    have hsqt : t ≤ t ^ (2 : ℕ) := by nlinarith [ht1]
    have hct : c * t ≤ c * t ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hsqt hc.le
    nlinarith
  have hcross : 2 * a * (b * t) ≤ 2 * |a| * b * t := by
    have ha : a ≤ |a| := le_abs_self a
    have hnon : 0 ≤ 2 * (b * t) := by positivity
    have h := mul_le_mul_of_nonneg_left ha hnon
    nlinarith
  calc
    (a + b * t) ^ (2 : ℕ)
        = a ^ (2 : ℕ) + 2 * a * (b * t) + (b * t) ^ (2 : ℕ) := by ring
    _ ≤ a ^ (2 : ℕ) + 2 * |a| * b * t + b ^ (2 : ℕ) * t ^ (2 : ℕ) := by
      have hbtsq : (b * t) ^ (2 : ℕ) = b ^ (2 : ℕ) * t ^ (2 : ℕ) := by ring
      nlinarith
    _ ≤ (c / 2) * t ^ (2 : ℕ) + (c / 2) * t ^ (2 : ℕ) +
          b ^ (2 : ℕ) * t ^ (2 : ℕ) := by
      nlinarith
    _ = K * t ^ (2 : ℕ) := by
      dsimp [c]
      ring

/--
Affine Gaussian upper tails have the quadratic exponent predicted by Laplace asymptotics: if
`0 < ρ < 1` and `κ` is larger than the limiting square coefficient `ρ² / (1 - ρ²)`, then

`exp (-κ t² / 2) ≤ Φ̄ ((Φ⁻¹ μ + ρ t) / √(1 - ρ²))`

for all sufficiently large `t`.
-/
theorem gaussianUpperTail_affine_lower_exp_quad_eventually
    {ρ μ κ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hκ : ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ)) < κ) :
    ∀ᶠ t : ℝ in Filter.atTop,
      Real.exp (-κ * t ^ (2 : ℕ) / 2) ≤
        Gaussian.gaussianUpperTail
          ((stdNormalQuantile μ + ρ * t) / Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  let σ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let a := stdNormalQuantile μ
  let p := ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ))
  let κ₀ := (p + κ) / 2
  have hden : 0 < 1 - ρ ^ (2 : ℕ) := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hρ.1), hρ.2]
  have hσ : 0 < σ := by
    dsimp [σ]
    exact Real.sqrt_pos.2 hden
  have hpκ₀ : p < κ₀ := by
    dsimp [κ₀]
    linarith
  have hκ₀κ : κ₀ < κ := by
    dsimp [κ₀, p]
    linarith
  have hκgap : 0 < (κ - κ₀) / 2 := by linarith
  have hquadCoeff : ρ ^ (2 : ℕ) < κ₀ * (1 - ρ ^ (2 : ℕ)) := by
    have hpκ₀' : ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ)) < κ₀ := by
      simpa [p] using hpκ₀
    rw [div_lt_iff₀ hden] at hpκ₀'
    nlinarith
  have hs_sq_ev :
      ∀ᶠ t : ℝ in Filter.atTop,
        ((a + ρ * t) / σ) ^ (2 : ℕ) ≤ κ₀ * t ^ (2 : ℕ) := by
    have hraw :=
      eventually_sq_affine_le_mul_sq (a := a) (b := ρ)
        (K := κ₀ * (1 - ρ ^ (2 : ℕ))) hρ.1.le hquadCoeff
    filter_upwards [hraw] with t ht
    have hσsq : σ ^ (2 : ℕ) = 1 - ρ ^ (2 : ℕ) := by
      dsimp [σ]
      exact Real.sq_sqrt hden.le
    have hσne : σ ≠ 0 := ne_of_gt hσ
    have hdiv :
        ((a + ρ * t) / σ) ^ (2 : ℕ) =
          (a + ρ * t) ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ)) := by
      rw [div_pow, hσsq]
    rw [hdiv]
    rw [div_le_iff₀ hden]
    nlinarith
  have hs_ge_one_ev :
      ∀ᶠ t : ℝ in Filter.atTop, 1 ≤ (a + ρ * t) / σ := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨max 1 ((σ - a) / ρ + 1), ?_⟩
    intro t ht
    have hT : (σ - a) / ρ + 1 ≤ t := le_trans (le_max_right 1 _) ht
    have hlarge : (σ - a) / ρ < t := by linarith
    rw [div_lt_iff₀ hρ.1] at hlarge
    rw [le_div_iff₀ hσ]
    linarith
  let L := (|a| + ρ) / σ
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (by linarith [abs_nonneg a, hρ.1]) hσ
  have hs_le_ev :
      ∀ᶠ t : ℝ in Filter.atTop, (a + ρ * t) / σ ≤ L * t := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
    have ha_le : a ≤ |a| := le_abs_self a
    have habs_le : |a| ≤ |a| * t :=
      le_mul_of_one_le_right (abs_nonneg a) ht1
    have hnum : a + ρ * t ≤ (|a| + ρ) * t := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hσ.le
    dsimp [L]
    calc
      (a + ρ * t) / σ ≤ (|a| + ρ) * t / σ := hdiv
      _ = (|a| + ρ) / σ * t := by ring
  let cpdf := (Real.sqrt (2 * Real.pi))⁻¹
  have hcpdf : 0 < cpdf := by
    dsimp [cpdf]
    positivity
  let ctail := cpdf / (2 * L)
  have hctail : 0 < ctail := by
    dsimp [ctail]
    positivity
  have hpoly_ev :
      ∀ᶠ t : ℝ in Filter.atTop,
        Real.exp (-((κ - κ₀) / 2) * t ^ (2 : ℕ)) ≤ ctail / t :=
    eventually_exp_neg_quad_le_const_div (c := ctail) (η := (κ - κ₀) / 2)
      hctail hκgap
  filter_upwards
    [hs_sq_ev, hs_ge_one_ev, hs_le_ev, hpoly_ev, Filter.eventually_gt_atTop (0 : ℝ)]
    with t hs_sq hs_ge_one hs_le hpoly htpos
  let s := (a + ρ * t) / σ
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
  have hLt_pos : 0 < L * t := mul_pos hL htpos
  have hfactor_one_over_s :
      1 / (2 * s) ≤ s / (1 + s ^ (2 : ℕ)) := by
    have hden_pos : 0 < 1 + s ^ (2 : ℕ) := by positivity
    rw [div_le_div_iff₀ (mul_pos two_pos hs_pos) hden_pos]
    nlinarith [hs_ge_one]
  have hrec_L : 1 / (2 * L * t) ≤ 1 / (2 * s) := by
    have hs_le' : s ≤ L * t := by simpa [s] using hs_le
    have hden_le : 2 * s ≤ 2 * L * t := by nlinarith
    exact one_div_le_one_div_of_le (mul_pos two_pos hs_pos) hden_le
  have hctail_factor :
      ctail / t ≤ cpdf * (s / (1 + s ^ (2 : ℕ))) := by
    have hrec : 1 / (2 * L * t) ≤ s / (1 + s ^ (2 : ℕ)) :=
      hrec_L.trans hfactor_one_over_s
    have hmul := mul_le_mul_of_nonneg_left hrec hcpdf.le
    have hrewrite :
        ctail / t = cpdf * (1 / (2 * L * t)) := by
      dsimp [ctail]
      field_simp [hL.ne', htpos.ne']
    rw [hrewrite]
    exact hmul
  have hsq_exp :
      Real.exp (-κ₀ * t ^ (2 : ℕ) / 2) ≤ Real.exp (-(s ^ (2 : ℕ)) / 2) := by
    apply Real.exp_le_exp_of_le
    nlinarith [hs_sq]
  have hexp_split :
      Real.exp (-κ * t ^ (2 : ℕ) / 2) =
        Real.exp (-((κ - κ₀) / 2) * t ^ (2 : ℕ)) *
          Real.exp (-κ₀ * t ^ (2 : ℕ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htail_lower :
      Real.exp (-κ * t ^ (2 : ℕ) / 2) ≤
        (s / (1 + s ^ (2 : ℕ))) * stdNormalPDF s := by
    rw [hexp_split]
    calc
      Real.exp (-((κ - κ₀) / 2) * t ^ (2 : ℕ)) *
          Real.exp (-κ₀ * t ^ (2 : ℕ) / 2)
          ≤ (ctail / t) * Real.exp (-κ₀ * t ^ (2 : ℕ) / 2) := by
        exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ (cpdf * (s / (1 + s ^ (2 : ℕ)))) * Real.exp (-(s ^ (2 : ℕ)) / 2) := by
        exact mul_le_mul hctail_factor hsq_exp (Real.exp_pos _).le
          (by positivity)
      _ = (s / (1 + s ^ (2 : ℕ))) * stdNormalPDF s := by
        dsimp [stdNormalPDF, cpdf]
        ring
  exact htail_lower.trans (gaussianUpperTail_mills_lower_paper hs_pos)

/--
The elementary upper half of the Mills ratio comparison: if `0 < γ` and `β < γ`, then
`(2 Φ̄(t))^γ ≤ exp (-β t² / 2)` for all sufficiently large `t`.
-/
theorem gaussianUpperTail_twice_rpow_le_exp_quad_eventually
    {γ β : ℝ} (hγ : 0 < γ) (hβγ : β < γ) :
    ∀ᶠ t : ℝ in Filter.atTop,
      (2 * Gaussian.gaussianUpperTail t) ^ γ ≤ Real.exp (-β * t ^ (2 : ℕ) / 2) := by
  let C := 2 * (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hdecay :=
    eventually_const_exp_decay_rpow_le_exp_decay (C := C) (γ := γ) (β := β)
      hC hβγ
  filter_upwards [hdecay, Filter.eventually_ge_atTop (1 : ℝ)] with t hdecay ht1
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htail_upper := gaussianUpperTail_mills_upper_paper htpos
  have hpdf_nonneg : 0 ≤ stdNormalPDF t := stdNormalPDF_nonneg t
  have hpdf_div_le : stdNormalPDF t / t ≤ stdNormalPDF t := by
    have ht_inv : t⁻¹ ≤ 1 := by
      rw [inv_le_one₀ htpos]
      exact ht1
    have hmul := mul_le_mul_of_nonneg_left ht_inv hpdf_nonneg
    simpa [div_eq_mul_inv] using hmul
  have htailC :
      2 * Gaussian.gaussianUpperTail t ≤ C * Real.exp (-(t ^ (2 : ℕ)) / 2) := by
    calc
      2 * Gaussian.gaussianUpperTail t ≤ 2 * (stdNormalPDF t / t) := by
        exact mul_le_mul_of_nonneg_left htail_upper (by norm_num)
      _ ≤ 2 * stdNormalPDF t := by
        exact mul_le_mul_of_nonneg_left hpdf_div_le (by norm_num)
      _ = C * Real.exp (-(t ^ (2 : ℕ)) / 2) := by
        dsimp [stdNormalPDF, C]
        ring
  have hbase_nonneg : 0 ≤ 2 * Gaussian.gaussianUpperTail t := by
    exact mul_nonneg (by norm_num) (Gaussian.gaussianUpperTail_nonneg _)
  have hpow :
      (2 * Gaussian.gaussianUpperTail t) ^ γ ≤
        (C * Real.exp (-(t ^ (2 : ℕ)) / 2)) ^ γ :=
    Real.rpow_le_rpow hbase_nonneg htailC hγ.le
  exact hpow.trans hdecay

/-- The normal quantile of an upper-tail mass is the corresponding negative threshold. -/
theorem stdNormalQuantile_gaussianUpperTail (t : ℝ) :
    stdNormalQuantile (Gaussian.gaussianUpperTail t) = -t := by
  apply stdNormalCDF_strictMono.injective
  rw [stdNormalCDF_quantile_eq
    (Gaussian.gaussianUpperTail t) ⟨Gaussian.gaussianUpperTail_pos t, Gaussian.gaussianUpperTail_lt_one t⟩]
  rfl

/-- Evaluating the upper tail at the negative quantile recovers the mass. -/
theorem gaussianUpperTail_neg_stdNormalQuantile
    {p : ℝ} (hp : 0 < p ∧ p < 1) :
    Gaussian.gaussianUpperTail (-stdNormalQuantile p) = p := by
  unfold Gaussian.gaussianUpperTail
  rw [neg_neg, stdNormalCDF_quantile_eq p hp]

/--
Tail-parameter form of the asymptotic derivative lower bound in Mossel's Lemma 5.4: if
`0 < ρ < 1` and `γ > ρ² / (1 - ρ²)`, then `(2 Φ̄(t))^γ ≤ rhoBoundDerivativeTail ρ μ (Φ̄(t))` for
all sufficiently large `t`.
-/
theorem rhoBoundDerivativeTail_at_tail_ge_twice_tail_rpow_eventually
    {ρ μ γ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hγ : ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ)) < γ) :
    ∀ᶠ t : ℝ in Filter.atTop,
      (2 * Gaussian.gaussianUpperTail t) ^ γ ≤
        rhoBoundDerivativeTail ρ μ (Gaussian.gaussianUpperTail t) := by
  let p := ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ))
  let β := (p + γ) / 2
  have hpβ : p < β := by
    dsimp [β]
    linarith
  have hβγ : β < γ := by
    dsimp [β, p]
    linarith
  have hγpos : 0 < γ := by
    have hp_nonneg : 0 ≤ p := by
      dsimp [p]
      have hden : 0 < 1 - ρ ^ (2 : ℕ) := by
        nlinarith [sq_pos_of_ne_zero (ne_of_gt hρ.1), hρ.2]
      positivity
    linarith
  have hupper :=
    gaussianUpperTail_twice_rpow_le_exp_quad_eventually
      (γ := γ) (β := β) hγpos hβγ
  have hlower :=
    gaussianUpperTail_affine_lower_exp_quad_eventually
      (ρ := ρ) (μ := μ) (κ := β) hρ (by simpa [p] using hpβ)
  filter_upwards [hupper, hlower] with t hupper hlower
  exact hupper.trans (by
    simpa [rhoBoundDerivativeTail, stdNormalQuantile_gaussianUpperTail,
      sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hlower)

/-- For `0 < ρ < 1` and `0 < μ < 1`, the sequence `rhoBoundSequence ρ μ` of Lemma 5.4 tends
to zero. -/
theorem rhoBoundSequence_tendsto_zero
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) :
    Filter.Tendsto (rhoBoundSequence ρ μ) Filter.atTop (nhds (0 : ℝ)) := by
  let B := rhoBoundSequence ρ μ
  have hanti : Antitone B :=
    antitone_nat_of_succ_le (fun n => (rhoBoundSequence_succ_le_self
      (ρ := ρ) (μ := μ) hρ
      ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ n))
  have hantiOn : AntitoneOn B (Set.Ici 0) := fun m _ n _ hmn => hanti hmn
  have hbdd : BddBelow (B '' Set.Ici 0) := by
    refine ⟨0, ?_⟩
    intro x hx
    rcases hx with ⟨n, -, rfl⟩
    exact (rhoBoundSequence_mem_Icc
      hρ
      ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ n).1
  let L := sInf (B '' Set.Ici 0)
  have hlim : Filter.Tendsto B Filter.atTop (nhds L) := by
    simpa [L] using
      (Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
        (f := B) (k := 0) hantiOn hbdd)
  have hnonempty : (B '' Set.Ici 0).Nonempty := by
    exact ⟨B 0, ⟨0, by simp, rfl⟩⟩
  have hL_nonneg : 0 ≤ L := by
    apply le_csInf hnonempty
    intro x hx
    rcases hx with ⟨n, -, rfl⟩
    exact (rhoBoundSequence_mem_Icc
      hρ
      ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ n).1
  have hL_le_mu : L ≤ μ := by
    have hB0 : B 0 ∈ B '' Set.Ici 0 := ⟨0, by simp, rfl⟩
    have hL_le_B0 : L ≤ B 0 := csInf_le hbdd hB0
    simpa [B] using hL_le_B0
  have hL_lt_one : L < 1 := lt_of_le_of_lt hL_le_mu hμ.2
  have hJ_cont :
      ContinuousAt (fun v : ℝ => stabThrMax₂ ρ μ v) L := by
    exact stabThrMax₂_continuousAt_right_Icc hρ
      ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩
      ⟨hL_nonneg, le_of_lt hL_lt_one⟩
  have hlim_succ :
      Filter.Tendsto (fun n : ℕ => B (n + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hlim
  have hlim_stab :
      Filter.Tendsto (fun n : ℕ => stabThrMax₂ ρ μ (B n))
        Filter.atTop (nhds (stabThrMax₂ ρ μ L)) :=
    hJ_cont.tendsto.comp hlim
  have hlim_succ_stab :
      Filter.Tendsto (fun n : ℕ => B (n + 1))
        Filter.atTop (nhds (stabThrMax₂ ρ μ L)) := by
    simpa [B] using hlim_stab
  have hfixed : L = stabThrMax₂ ρ μ L :=
    tendsto_nhds_unique hlim_succ hlim_succ_stab
  have hL_not_pos : ¬ 0 < L := by
    intro hLpos
    have hlt := stabThrMax₂_lt_right hρ hμ ⟨hLpos, hL_lt_one⟩
    linarith
  have hL : L = 0 := le_antisymm (le_of_not_gt hL_not_pos) hL_nonneg
  simpa [hL] using hlim

/--
Mass-parameter form of the asymptotic derivative lower bound: if `0 < ρ < 1` and
`γ > ρ² / (1 - ρ²)`, then for all `B > 0` close enough to `0`, `B < 1` implies
`B^γ ≤ rhoBoundDerivativeTail ρ μ (B / 2)`.
-/
theorem rhoBoundDerivativeTail_half_ge_rpow_eventually
    {ρ μ γ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hγ : ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ)) < γ) :
    ∀ᶠ B : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      B < 1 → B ^ γ ≤ rhoBoundDerivativeTail ρ μ (B / 2) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hhalf :
      Filter.Tendsto (fun B : ℝ => B / 2) l l := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hnhds :
          Filter.Tendsto (fun B : ℝ => B / 2) (nhds (0 : ℝ)) (nhds (0 / 2 : ℝ)) :=
        (continuousAt_id.tendsto.div_const 2)
      simpa [l] using hnhds.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with B hB
      have hBpos : 0 < B := by simpa using hB
      change 0 < B / 2
      exact div_pos hBpos (by norm_num)
  have hquant :
      Filter.Tendsto (fun B : ℝ => stdNormalQuantile (B / 2)) l Filter.atBot :=
    _root_.Gaussian.stdNormalQuantile_tendsto_atBot_nhdsWithin_zero.comp hhalf
  have htend :
      Filter.Tendsto (fun B : ℝ => -stdNormalQuantile (B / 2)) l Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro T
    have hq := hquant.eventually_le_atBot (-T)
    filter_upwards [hq] with B hB
    linarith
  have htail :=
    rhoBoundDerivativeTail_at_tail_ge_twice_tail_rpow_eventually
      (ρ := ρ) (μ := μ) (γ := γ) hρ hγ
  have hpull := htend.eventually htail
  filter_upwards [hpull, self_mem_nhdsWithin] with B hpull hBpos_raw hBlt
  have hBpos : 0 < B := by simpa using hBpos_raw
  have hp : 0 < B / 2 ∧ B / 2 < 1 := by
    constructor <;> linarith
  have htail_eq :
      Gaussian.gaussianUpperTail (-stdNormalQuantile (B / 2)) = B / 2 :=
    gaussianUpperTail_neg_stdNormalQuantile hp
  rw [htail_eq] at hpull
  have htwo : 2 * (B / 2) = B := by ring
  simpa [htwo] using hpull

/--
For `0 < ρ < 1`, `0 < μ < 1` and `0 < α < (1 - ρ²) / ρ²`, the sequence of Lemma 5.4 eventually
satisfies Mossel's nonlinear recurrence `B_{j+1} ≤ rhoBoundRecurrenceDrop α B_j
= B_j (1 - B_j^{1/α} / 2)`.
-/
theorem rhoBoundSequence_recurrenceDrop_eventually
    {ρ μ α : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hα : 0 < α)
    (hαlt : α < (1 - ρ ^ (2 : ℕ)) / ρ ^ (2 : ℕ)) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      rhoBoundSequence ρ μ (j + 1) ≤
        rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j) := by
  have hden : 0 < 1 - ρ ^ (2 : ℕ) := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hρ.1), hρ.2]
  have hsq : 0 < ρ ^ (2 : ℕ) := sq_pos_of_ne_zero (ne_of_gt hρ.1)
  have hγ : ρ ^ (2 : ℕ) / (1 - ρ ^ (2 : ℕ)) < 1 / α := by
    have hmain : α * ρ ^ (2 : ℕ) < 1 - ρ ^ (2 : ℕ) := by
      rw [lt_div_iff₀ hsq] at hαlt
      simpa [mul_comm, mul_left_comm, mul_assoc] using hαlt
    rw [div_lt_iff₀ hden]
    rw [one_div_mul_eq_div]
    rw [lt_div_iff₀ hα]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hseqWithin :
      Filter.Tendsto (rhoBoundSequence ρ μ) Filter.atTop
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact rhoBoundSequence_tendsto_zero hρ hμ
    · exact Filter.Eventually.of_forall (fun j => by
        simpa using rhoBoundSequence_pos hρ hμ j)
  have hderiv_ev :=
    hseqWithin.eventually
      (rhoBoundDerivativeTail_half_ge_rpow_eventually
        (ρ := ρ) (μ := μ) (γ := 1 / α) hρ hγ)
  have hdrop_ev :
      ∀ᶠ j : ℕ in Filter.atTop,
        rhoBoundSequence ρ μ (j + 1) ≤
          rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j) := by
    filter_upwards [hderiv_ev] with j hderiv
    let B := rhoBoundSequence ρ μ j
    have hBpos : 0 < B := by
      dsimp [B]
      exact rhoBoundSequence_pos hρ hμ j
    have hBle_mu :
        B ≤ μ := by
      dsimp [B]
      exact rhoBoundSequence_le_mu hρ ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ j
    have hBlt : B < 1 := lt_of_le_of_lt hBle_mu hμ.2
    have hDpow : B ^ (1 / α) ≤ rhoBoundDerivativeTail ρ μ (B / 2) :=
      hderiv hBlt
    have hbridge :
        (B / 2) * rhoBoundDerivativeTail ρ μ (B / 2) ≤
          rhoBoundDefect ρ μ B :=
      rhoBoundDefect_lower_half_derivativeTail hρ hμ ⟨hBpos, hBlt⟩
    have hmul :
        (B / 2) * B ^ (1 / α) ≤ rhoBoundDefect ρ μ B := by
      exact (mul_le_mul_of_nonneg_left hDpow (by positivity)).trans hbridge
    have hpow :
        (B / 2) * B ^ (1 / α) =
          (1 / 2 : ℝ) * B ^ (1 + 1 / α) := by
      rw [Real.rpow_add hBpos]
      rw [Real.rpow_one]
      ring_nf
    rw [hpow] at hmul
    have hdefeq :
        rhoBoundDefect ρ μ B = B - rhoBoundSequence ρ μ (j + 1) := by
      dsimp [B, rhoBoundDefect]
      rw [rhoBoundSequence_succ]
    rw [rhoBoundRecurrenceDrop_eq_sub_power (α := α) (x := B) hBpos]
    rw [hdefeq] at hmul
    dsimp [B] at hmul ⊢
    linarith
  exact Filter.eventually_atTop.1 hdrop_ev

end

end Invariance.Mossel
