import UniqueGames.KhotMoshkovitz.BoundaryBound

/-!
# Uniform boundary estimate for the Section 6 consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

After conditioning on the unprotected coordinates, the two arguments of the interval function are
`G + a` and `G + b`, where `G` is an independent Gaussian sum over the protected coordinates. This
file proves that, for `G ∼ N(0, v)` with `v ≥ 1`, the two interval values differ with probability
at most `36 |b − a|`, uniformly in `a` and `b` (`gaussianReal_interval_add_ne_measure_le`), and
averages this bound over random `a` and `b` (`gaussianReal_interval_add_ne_prod_le`). The
decomposition of the test's sums into protected and unprotected parts is not treated here.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

/-- For `v ≥ 1` and `0 ≤ a ≤ 1`, the density of `N(a, v)` is at most four times the density of
`N(0, 2v)`, by completing the square. -/
theorem gaussianPDFReal_smallMean_le {v : NNReal} (hv : 1 ≤ (v : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (x : ℝ) :
    gaussianPDFReal a v x ≤ 4 * gaussianPDFReal 0 (2 * v) x := by
  have hv0 : (0 : ℝ) < v := by linarith
  have hden : 0 < 2 * (v : ℝ) := by positivity
  have hexponent : -(x - a) ^ 2 / (2 * (v : ℝ)) ≤ -x ^ 2 / (2 * (2 * (v : ℝ))) + 1 / 2 := by
    rw [div_le_iff₀ hden]
    field_simp
    nlinarith [sq_nonneg (x - 2 * a), mul_nonneg ha (sub_nonneg.mpr ha1)]
  have hehalf : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-((1 : ℝ) / 2))
    rw [Real.exp_neg] at h
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos ((1 : ℝ) / 2)))
    rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos ((1 : ℝ) / 2)))] at hmul
    linarith
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * (v : ℝ))) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hnorm : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤
      2 * (Real.sqrt (2 * Real.pi * (2 * (v : ℝ))))⁻¹ := by
    have hs0 : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by positivity
    rw [inv_le_iff_one_le_mul₀ hs0, hsqrt, mul_inv_rev]
    have htwo : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    field_simp
    nlinarith
  have he : Real.exp (-(x - a) ^ 2 / (2 * (v : ℝ))) ≤
      2 * Real.exp (-x ^ 2 / (2 * (2 * (v : ℝ)))) := by
    calc _ ≤ Real.exp (-x ^ 2 / (2 * (2 * (v : ℝ))) + 1 / 2) := Real.exp_le_exp.mpr hexponent
      _ = Real.exp ((1 : ℝ) / 2) * Real.exp (-x ^ 2 / (2 * (2 * (v : ℝ)))) := by
        rw [Real.exp_add, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hehalf (le_of_lt (Real.exp_pos _))
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
  have h := mul_le_mul hnorm he (le_of_lt (Real.exp_pos _)) (by positivity)
  nlinarith

/-- For `v ≥ 1`, every translate `x + a` of `x ∼ N(0, v)` lies within `r` of the integers with
probability at most `36 r`; the proof reduces `a` modulo an integer. -/
theorem gaussianReal_distInt_add_le_measure_le (v : NNReal) (hv : 1 ≤ (v : ℝ))
    (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 v).real {x : ℝ | distInt (x + a) ≤ r} ≤ 36 * r := by
  have hperiod (x : ℝ) : distInt (x + a) = distInt (x + Int.fract a) := by
    have hfract : Int.fract (x + a) = Int.fract (x + Int.fract a) := by
      apply Int.fract_eq_fract.mpr
      refine ⟨⌊a⌋, ?_⟩
      linear_combination Int.self_sub_fract a
    rw [distInt_eq_min, distInt_eq_min, hfract]
  have hset : {x : ℝ | distInt (x + a) ≤ r} =
      {x : ℝ | distInt (x + Int.fract a) ≤ r} := by
    ext x
    simp [hperiod]
  rw [hset]
  have hmap : (gaussianReal 0 v).real {x : ℝ | distInt (x + Int.fract a) ≤ r} =
      (gaussianReal (Int.fract a) v).real {x : ℝ | distInt x ≤ r} := by
    have h := map_measureReal_apply (μ := gaussianReal 0 v)
      (measurable_id.add_const (Int.fract a)) (measurableSet_distInt_le r)
    simp only [id_eq] at h
    rw [gaussianReal_map_add_const, zero_add] at h
    exact h.symm
  rw [hmap]
  have hvne := nnreal_ne_zero_of_one_le hv
  have hv2 : 1 ≤ ((2 * v : NNReal) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith
  have hreal : (gaussianReal (Int.fract a) v).real {x : ℝ | distInt x ≤ r} =
      ∫ x in {x : ℝ | distInt x ≤ r}, gaussianPDFReal (Int.fract a) v x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hvne,
      ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))]
  calc
    _ = ∫ x in {x : ℝ | distInt x ≤ r}, gaussianPDFReal (Int.fract a) v x := hreal
    _ ≤ ∫ x in {x : ℝ | distInt x ≤ r}, 4 * gaussianPDFReal 0 (2 * v) x :=
      integral_mono (integrable_gaussianPDFReal _ _).integrableOn
        ((integrable_gaussianPDFReal _ _).const_mul 4).integrableOn
        (fun x => gaussianPDFReal_smallMean_le hv (Int.fract_nonneg a)
          (le_of_lt (Int.fract_lt_one a)) x)
    _ = 4 * (gaussianReal 0 (2 * v)).real {x : ℝ | distInt x ≤ r} := by
      rw [integral_const_mul, gaussianReal_real_eq_setIntegral
        (nnreal_ne_zero_of_one_le hv2)]
    _ ≤ 36 * r := by
      have h := gaussianReal_distInt_le_measure_le (2 * v) hv2 hr
      linarith

/-- For `x ∼ N(0, v)` with `v ≥ 1`, `interval (x + a) ≠ interval (x + b)` has probability at most
`36 |b − a|`, for all `a` and `b`. -/
theorem gaussianReal_interval_add_ne_measure_le (v : NNReal) (hv : 1 ≤ (v : ℝ))
    (a b : ℝ) :
    (gaussianReal 0 v).real {x : ℝ | interval (x + a) ≠ interval (x + b)} ≤
      36 * |b - a| := by
  calc
    _ ≤ (gaussianReal 0 v).real {x : ℝ | distInt (x + a) ≤ |b - a|} := by
      refine measureReal_mono ?_
      intro x hx
      have h := interval_ne_imp_distInt_le hx
      have heq : (x + b) - (x + a) = b - a := by ring
      rw [heq] at h
      exact h
    _ ≤ _ := gaussianReal_distInt_add_le_measure_le v hv a (abs_nonneg _)

/-- Averaged form of `gaussianReal_interval_add_ne_measure_le`: for measurable `A`, `B` on a
probability space with `|B − A|` integrable, and an independent `x ∼ N(0, v)` with `v ≥ 1`, the
two interval values differ with probability at most `36 E|B − A|`. -/
theorem gaussianReal_interval_add_ne_prod_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : NNReal) (hv : 1 ≤ (v : ℝ))
    (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hD : Integrable (fun ω => |B ω - A ω|) μ) :
    (μ.prod (gaussianReal 0 v)).real
      {p : Ω × ℝ | interval (p.2 + A p.1) ≠ interval (p.2 + B p.1)} ≤
      36 * ∫ ω, |B ω - A ω| ∂μ := by
  classical
  let E : Set (Ω × ℝ) :=
    {p | interval (p.2 + A p.1) ≠ interval (p.2 + B p.1)}
  have hE : MeasurableSet E := (measurableSet_eq_fun
    (measurable_interval.comp (measurable_snd.add (hA.comp measurable_fst)))
    (measurable_interval.comp (measurable_snd.add (hB.comp measurable_fst)))).compl
  have hI : Integrable (E.indicator (fun _ => (1 : ℝ))) (μ.prod (gaussianReal 0 v)) :=
    (integrable_const _).indicator hE
  have hi (ω : Ω) :
      (∫ g, E.indicator (fun _ => (1 : ℝ)) (ω, g) ∂gaussianReal 0 v) =
      (gaussianReal 0 v).real {g : ℝ | interval (g + A ω) ≠ interval (g + B ω)} := by
    have hfun : (fun g => E.indicator (fun _ => (1 : ℝ)) (ω, g)) =
        (fun g => if interval (g + A ω) ≠ interval (g + B ω) then (1 : ℝ) else 0) := by
      funext g
      simp [E, Set.indicator_apply]
    rw [hfun]
    exact integral_ite_one v (measurableSet_eq_fun
      (measurable_interval.comp (measurable_id.add_const (A ω)))
      (measurable_interval.comp (measurable_id.add_const (B ω)))).compl
  change (μ.prod (gaussianReal 0 v)).real E ≤ _
  have hmeasure : (μ.prod (gaussianReal 0 v)).real E =
      ∫ p, E.indicator (fun _ => (1 : ℝ)) p ∂(μ.prod (gaussianReal 0 v)) := by
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_one]
  rw [hmeasure, integral_prod _ hI]
  calc
    _ ≤ ∫ ω, 36 * |B ω - A ω| ∂μ := by
      refine integral_mono hI.integral_prod_left (hD.const_mul 36) ?_
      intro ω
      change (∫ g, E.indicator (fun _ => (1 : ℝ)) (ω, g) ∂gaussianReal 0 v) ≤
        36 * |B ω - A ω|
      rw [hi]
      exact gaussianReal_interval_add_ne_measure_le v hv (A ω) (B ω)
    _ = _ := integral_const_mul _ _

end UniqueGames.KhotMoshkovitz
