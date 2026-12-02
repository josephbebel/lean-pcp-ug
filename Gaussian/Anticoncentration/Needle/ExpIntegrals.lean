import Mathlib

/-!
# Exponential-weight integral estimates for Carbery–Wright Proposition 2

Estimates for integrals against the weight `e^{-t}` used in the proof of the `γ = -1` case of
Proposition 2 of Carbery–Wright (`Gaussian.Anticoncentration.Needle.ExpWeight`): the Gamma
integral `∫_0^∞ t^k e^{-t} = k!`, a layer-cake bound `∫_{[0,N]} 1_E e^{-t} ≤ 2c` for a set `E` with
`|E ∩ [0, s]| ≤ c (1 + s)`, and the moment bound `∫_{[0,N]} (1 + t)^{2d} e^{-t} ≤ 2 · 4^d (2d)!`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory

noncomputable section

/-- `∫_0^∞ t^k e^{-t} = k!`, with integrability. -/
theorem cw_integral_pow_exp (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (k.factorial : ℝ) := by
  have hs : (0 : ℝ) < (k : ℕ) + 1 := by positivity
  have hconv := Real.GammaIntegral_convergent hs
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
      Real.exp (-x) * x ^ (((k : ℕ) : ℝ) + 1 - 1) = x ^ k * Real.exp (-x) := by
    intro x _
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  refine ⟨(hconv.congr_fun heq measurableSet_Ioi), ?_⟩
  have := Real.Gamma_eq_integral hs
  rw [Real.Gamma_nat_eq_factorial] at this
  rw [this]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => (heq x hx).symm)

theorem cw_integral_one_add_exp (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (c * (1 + s)) =
      ENNReal.ofReal (2 * c) := by
  obtain ⟨hint, hval⟩ := cw_integral_pow_exp 1
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hI : IntegrableOn (fun s : ℝ => Real.exp (-s) * (c * (1 + s))) (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun s : ℝ => c * (Real.exp (-s) + s ^ 1 * Real.exp (-s)))
        (Set.Ioi 0) := (h1.add hint).const_mul c
    exact IntegrableOn.congr_fun h2 (fun x _ => by ring) measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s : ℝ => Real.exp (-s) * (c * (1 + s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have : 0 < s := hs
    positivity
  have hval2 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * (c * (1 + s)) = 2 * c := by
    have : ∀ s : ℝ, Real.exp (-s) * (c * (1 + s)) =
        c * (Real.exp (-s) + s ^ 1 * Real.exp (-s)) := fun s => by ring
    simp_rw [this]
    rw [integral_const_mul, integral_add h1 hint, integral_exp_neg_Ioi_zero, hval]
    simp; ring
  rw [← hval2, ofReal_integral_eq_lintegral_ofReal hI hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have : 0 < s := hs
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Layer-cake bound in `lintegral` form: if `A ⊆ [0, ∞)` and `|A ∩ (-∞, s)| ≤ c (1 + s)` for all
`s > 0`, then `∫⁻_A e^{-t} ≤ 2c`. -/
theorem cw_lintegral_swap (A : Set ℝ) (hA0 : A ⊆ Set.Ici 0) (c : ℝ)
    (hc : 0 ≤ c)
    (hF : ∀ s : ℝ, 0 < s → volume (A ∩ Set.Iio s) ≤ ENNReal.ofReal (c * (1 + s))) :
    ∫⁻ t in A, ENNReal.ofReal (Real.exp (-t)) ≤ ENNReal.ofReal (2 * c) := by
  set g : ℝ → ENNReal := fun s => ENNReal.ofReal (Real.exp (-s)) with hg
  have hgm : Measurable g := by
    simp only [hg]; fun_prop
  have h1 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-t)) = ∫⁻ s, (Set.Ioi t).indicator g s := by
    intro t
    rw [lintegral_indicator measurableSet_Ioi, hg]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi t)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)), integral_exp_neg_Ioi]
  have h2 : ∫⁻ t in A, ENNReal.ofReal (Real.exp (-t)) =
      ∫⁻ s, g s * volume (A ∩ Set.Iio s) := by
    simp_rw [h1]
    rw [lintegral_lintegral_swap]
    · congr 1
      ext s
      have : ∀ t : ℝ, (Set.Ioi t).indicator g s = (Set.Iio s).indicator (fun _ => g s) t := by
        intro t
        by_cases h : t < s
        · simp [Set.indicator, h, show s ∈ Set.Ioi t from h]
        · simp [Set.indicator, h, show s ∉ Set.Ioi t from h]
      simp_rw [this]
      rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        Set.inter_comm]
    · have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have : Measurable (fun p : ℝ × ℝ => (Set.Ioi p.1).indicator g p.2) := by
        have e : (fun p : ℝ × ℝ => (Set.Ioi p.1).indicator g p.2) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => g p.2) := by
          ext p
          simp [Set.indicator]
        rw [e]
        exact (hgm.comp measurable_snd).indicator hs
      exact this.aemeasurable
  rw [h2]
  calc ∫⁻ s, g s * volume (A ∩ Set.Iio s)
      ≤ ∫⁻ s, (Set.Ioi (0 : ℝ)).indicator
          (fun s => ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (c * (1 + s))) s := by
        refine lintegral_mono (fun s => ?_)
        by_cases hs : 0 < s
        · simp only [Set.indicator, Set.mem_Ioi, hs, ite_true]
          exact mul_le_mul' le_rfl (hF s hs)
        · have : A ∩ Set.Iio s = ∅ := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
              not_and]
            intro htA hts
            have := hA0 htA
            simp only [Set.mem_Ici] at this
            linarith [not_lt.mp hs]
          simp [this]
    _ = ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (c * (1 + s)) := by
        rw [lintegral_indicator measurableSet_Ioi]
    _ = ENNReal.ofReal (2 * c) := cw_integral_one_add_exp c hc

/-- Layer-cake/Tonelli bound: if `E ∩ [0,s]` has measure at most `c (1+s)` for every
`s ∈ [0,N]`, then `∫_[0,N] 1_E e^{-t} ≤ 2c`. -/
theorem cw_expWeight_indicator_le (E : Set ℝ) (hE : MeasurableSet E) (N c : ℝ) (hN : 0 < N)
    (hc : 0 ≤ c)
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) N, (volume : Measure ℝ).real (E ∩ Set.Icc 0 s) ≤ c * (1 + s)) :
    ∫ t in Set.Icc (0 : ℝ) N, E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t) ≤ 2 * c := by
  set A : Set ℝ := E ∩ Set.Icc 0 N with hAdef
  have hA : MeasurableSet A := hE.inter measurableSet_Icc
  have hA0 : A ⊆ Set.Ici 0 := fun t ht => ht.2.1
  have hF' : ∀ s : ℝ, 0 < s → volume (A ∩ Set.Iio s) ≤ ENNReal.ofReal (c * (1 + s)) := by
    intro s hs
    have hmem : min s N ∈ Set.Icc (0 : ℝ) N := ⟨le_min hs.le hN.le, min_le_right _ _⟩
    have hsub : A ∩ Set.Iio s ⊆ E ∩ Set.Icc 0 (min s N) := by
      intro t ht
      obtain ⟨⟨htE, ht0, htN⟩, hts⟩ := ht
      exact ⟨htE, ht0, le_min hts.le htN⟩
    have hfin : volume (E ∩ Set.Icc 0 (min s N)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) (min s N)) ≠ ⊤)
        (measure_mono Set.inter_subset_right)
    calc volume (A ∩ Set.Iio s) ≤ volume (E ∩ Set.Icc 0 (min s N)) := measure_mono hsub
      _ = ENNReal.ofReal ((volume : Measure ℝ).real (E ∩ Set.Icc 0 (min s N))) := by
          rw [measureReal_def, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (c * (1 + min s N)) := ENNReal.ofReal_le_ofReal (hF _ hmem)
      _ ≤ ENNReal.ofReal (c * (1 + s)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [min_le_left s N]) hc)
  have hmain := cw_lintegral_swap A hA0 c hc hF'
  have hrewrite : ∫ t in Set.Icc (0 : ℝ) N, E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t) =
      ∫ t in A, Real.exp (-t) := by
    have : ∀ t : ℝ, E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t) =
        E.indicator (fun t => Real.exp (-t)) t := by
      intro t
      by_cases h : t ∈ E <;> simp [Set.indicator, h]
    simp_rw [this]
    rw [setIntegral_indicator hE, hAdef, Set.inter_comm]
  rw [hrewrite, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t))).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmain

theorem cw_one_add_pow_le (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ (2 * d) ≤ 4 ^ d * (1 + t ^ (2 * d)) := by
  have h4 : (4 : ℝ) ^ d = 2 ^ (2 * d) := by
    rw [pow_mul]; norm_num
  rw [h4]
  have hp : (0 : ℝ) ≤ t ^ (2 * d) := pow_nonneg ht _
  rcases le_total t 1 with h | h
  · have : (1 + t) ^ (2 * d) ≤ 2 ^ (2 * d) := pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (2 * d)]
  · have h1 : (1 + t) ^ (2 * d) ≤ (2 * t) ^ (2 * d) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [mul_pow] at h1
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (2 * d)]

/-- Gamma-type moment: `∫_[0,N] (1+t)^(2d) e^{-t} ≤ 2 · 4^d · (2d)!`. -/
theorem cw_expWeight_pow_le (d : ℕ) (N : ℝ) (_hN : 0 < N) :
    ∫ t in Set.Icc (0 : ℝ) N, (1 + t) ^ (2 * d) * Real.exp (-t) ≤
      2 * 4 ^ d * ((2 * d).factorial : ℝ) := by
  obtain ⟨hint, hval⟩ := cw_integral_pow_exp (2 * d)
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hint2 : IntegrableOn (fun t : ℝ => 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t))
      (Set.Ioi 0) := by
    have h2 : IntegrableOn
        (fun t : ℝ => 4 ^ d * (Real.exp (-t) + t ^ (2 * d) * Real.exp (-t))) (Set.Ioi 0) :=
      (h1.add hint).const_mul ((4 : ℝ) ^ d)
    exact IntegrableOn.congr_fun h2 (fun x _ => by ring) measurableSet_Ioi
  have hcont : Continuous (fun t : ℝ => (1 + t) ^ (2 * d) * Real.exp (-t)) := by fun_prop
  have step1 : ∫ t in Set.Icc (0 : ℝ) N, (1 + t) ^ (2 * d) * Real.exp (-t) ≤
      ∫ t in Set.Icc (0 : ℝ) N, 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t) := by
    refine setIntegral_mono_on (hcont.integrableOn_Icc) ?_ measurableSet_Icc (fun t ht => ?_)
    · exact (by fun_prop : Continuous
        (fun t : ℝ => 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t))).integrableOn_Icc
    · exact mul_le_mul_of_nonneg_right (cw_one_add_pow_le d t ht.1) (Real.exp_pos _).le
  have step2 : ∫ t in Set.Icc (0 : ℝ) N, 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t) ≤
      ∫ t in Set.Ioi (0 : ℝ), 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t) := by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_mono_set hint2 ?_ (Filter.Eventually.of_forall fun _ hx =>
      Set.Ioc_subset_Ioi_self hx)
    refine Filter.Eventually.of_forall (fun t => ?_)
    have : (0 : ℝ) ≤ t ^ (2 * d) := Even.pow_nonneg ⟨d, by ring⟩ t
    simp only [Pi.zero_apply]
    positivity
  have step3 : ∫ t in Set.Ioi (0 : ℝ), 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t) =
      4 ^ d * (1 + ((2 * d).factorial : ℝ)) := by
    have : ∀ t : ℝ, 4 ^ d * (1 + t ^ (2 * d)) * Real.exp (-t) =
        4 ^ d * (Real.exp (-t) + t ^ (2 * d) * Real.exp (-t)) := fun t => by ring
    simp_rw [this]
    rw [integral_const_mul, integral_add h1 hint, integral_exp_neg_Ioi_zero, hval]
  have hf : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc _ ≤ _ := step1.trans step2
    _ = 4 ^ d * (1 + ((2 * d).factorial : ℝ)) := step3
    _ ≤ 2 * 4 ^ d * ((2 * d).factorial : ℝ) := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) d]

end

end CarberyWright
end
end Gaussian
