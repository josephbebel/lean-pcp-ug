import UniqueGames.KhotMoshkovitz.Consistency.Sampling
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The displacement moments of the Section 6 consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

In the two-block consistency test a coordinate `x` with `|x| ≤ s` is resampled from the
conditional Gaussian law on `[-s, s]`. This file shows that the difference between the resampled
and the original value has mean zero and second moment at most `2 δ s²`, where `δ` is the
Gaussian measure of `[-s, s]`. Summing over the `n - |H|` unprotected coordinates with signs
`σ i = ±1` gives `twoBlockDisplacement`, whose variance is at most `2 δ s² (n - |H|)`; by
Cauchy–Schwarz its expected absolute value is at most `s √(2 δ (n - |H|))`, the bound used in the
last paragraph of the proof of Lemma 6.1.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace UniqueGames.KhotMoshkovitz

/-- For `f` with `f 0 = 0`, the expectation of `f (resampleInside s p - p.1)` equals `μ s` times
the expectation of `f (y - x)` for `x, y` independent with the conditional law `μ(· | s)`: off `s`
the difference is zero. -/
theorem integral_resampleInside_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : Set ℝ) (hs : MeasurableSet s) (hpos : μ s ≠ 0)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∫ p, f (resampleInside s p - p.1) ∂(μ.prod (cond μ s))) =
      μ.real s * ∫ p : ℝ × ℝ, f (p.2 - p.1) ∂((cond μ s).prod (cond μ s)) := by
  classical
  let := cond_isProbabilityMeasure (μ := μ) hpos
  have hrestrict : μ.restrict s = μ s • cond μ s := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top μ s), one_smul]
  have hfun : (fun p : ℝ × ℝ => f (resampleInside s p - p.1)) =
      (s ×ˢ Set.univ).indicator (fun p : ℝ × ℝ => f (p.2 - p.1)) := by
    funext p
    by_cases hp : p.1 ∈ s <;> simp [resampleInside, hp, hf]
  rw [hfun, integral_indicator (hs.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, hrestrict, Measure.prod_smul_left,
    integral_smul_measure, smul_eq_mul, measureReal_def]

/-- The difference `resampleInside s p - p.1` is centered, and its second moment is
`2 μ(s) Var(μ(· | s))`. -/
theorem resampleInside_sub_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : Set ℝ) (hs : MeasurableSet s) (hpos : μ s ≠ 0)
    (hX : MemLp (fun x : ℝ => x) 2 (cond μ s)) :
    (∫ p, (resampleInside s p - p.1) ∂(μ.prod (cond μ s))) = 0 ∧
    (∫ p, (resampleInside s p - p.1) ^ 2 ∂(μ.prod (cond μ s))) =
      2 * μ.real s * variance (fun x : ℝ => x) (cond μ s) := by
  let := cond_isProbabilityMeasure (μ := μ) hpos
  have hL1 := hX.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hL2 := hX.integrable_sq
  constructor
  · rw [integral_resampleInside_sub μ s hs hpos (fun x => x) rfl,
      integral_sub (hL1.comp_snd _) (hL1.comp_fst _),
      integral_fun_snd (fun x : ℝ => x), integral_fun_fst (fun x : ℝ => x),
      sub_self, mul_zero]
  · rw [integral_resampleInside_sub μ s hs hpos (fun x => x ^ 2) (by norm_num)]
    have hfun : (fun p : ℝ × ℝ => (p.2 - p.1) ^ 2) =
        (fun p : ℝ × ℝ => p.2 ^ 2 + p.1 ^ 2 - 2 * (p.1 * p.2)) := by
      funext p
      ring
    rw [hfun, integral_sub (f := fun p : ℝ × ℝ => p.2 ^ 2 + p.1 ^ 2)
      ((hL2.comp_snd _).add (hL2.comp_fst _))
      ((hL1.mul_prod hL1).const_mul 2),
      integral_add (hL2.comp_snd _) (hL2.comp_fst _), integral_const_mul,
      integral_fun_snd (fun x : ℝ => x ^ 2), integral_fun_fst (fun x : ℝ => x ^ 2),
      integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), variance_eq_sub hX]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, Pi.pow_apply]
    ring

/-- For the interval `[-s, s]` the resampled difference is in `L²`, centered, and has second moment
at most `2 μ([-s, s]) s²`, the paper's `2 δ s²` bound. -/
theorem resampleInside_Icc_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) (hpos : μ (Set.Icc (-s) s) ≠ 0) :
    MemLp (fun p : ℝ × ℝ => resampleInside (Set.Icc (-s) s) p - p.1) 2
      (μ.prod (cond μ (Set.Icc (-s) s))) ∧
    (∫ p, (resampleInside (Set.Icc (-s) s) p - p.1)
      ∂(μ.prod (cond μ (Set.Icc (-s) s)))) = 0 ∧
    (∫ p, (resampleInside (Set.Icc (-s) s) p - p.1) ^ 2
      ∂(μ.prod (cond μ (Set.Icc (-s) s)))) ≤ 2 * μ.real (Set.Icc (-s) s) * s ^ 2 := by
  classical
  let ν := cond μ (Set.Icc (-s) s)
  let := cond_isProbabilityMeasure (μ := μ) hpos
  have hsupport : ∀ᵐ x ∂ν, x ∈ Set.Icc (-s) s :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hX : MemLp (fun x : ℝ => x) 2 ν :=
    memLp_of_bounded hsupport measurable_id.aestronglyMeasurable 2
  have hY : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, p.2 ∈ Set.Icc (-s) s :=
    Measure.quasiMeasurePreserving_snd.ae hsupport
  have hm : Measurable (fun p : ℝ × ℝ => resampleInside (Set.Icc (-s) s) p - p.1) :=
    (Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      measurable_snd measurable_fst).sub measurable_fst
  have hD : MemLp (fun p : ℝ × ℝ => resampleInside (Set.Icc (-s) s) p - p.1) 2
      (μ.prod ν) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (2 * s) ?_
    filter_upwards [hY] with p hp
    rw [Real.norm_eq_abs]
    by_cases hx : p.1 ∈ Set.Icc (-s) s
    · simp only [resampleInside, ite_eq_left hx]
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hp.1, hp.2]
    · simp [resampleInside, hx, hs]
  obtain ⟨hmean, hsecond⟩ := resampleInside_sub_moments μ (Set.Icc (-s) s)
    measurableSet_Icc hpos hX
  refine ⟨hD, hmean, ?_⟩
  rw [hsecond]
  have hv := variance_le_sq_of_bounded hsupport measurable_id.aemeasurable
  have hv' : variance (fun x : ℝ => x) ν ≤ s ^ 2 := by
    convert hv using 1
    ring
  exact mul_le_mul_of_nonneg_left hv' (by positivity)

/-- The signed displacement `∑ i, σ i (y i - x i)` between the second query `y` and the first
query `x` of the two-block coupling. -/
noncomputable def twoBlockDisplacement {n : ℕ} (σ : Fin n → ℝ)
    (H : Finset (Fin n)) (s : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, σ i * (twoBlockRightQuery H s z i - twoBlockLeftQuery z i)

/-- For signs `σ i = ±1`, the displacement is in `L²`, centered, and has variance at most
`2 δ s² (n - |H|)` with `δ = γ([-s, s])`: the coordinates are independent, and protected
coordinates `i ∈ H` contribute zero. -/
theorem twoBlockDisplacement_moments {n : ℕ} (σ : Fin n → ℝ)
    (hσ : ∀ i, (σ i) ^ 2 = 1) (H : Finset (Fin n)) {s : ℝ} (hs : 0 < s) :
    MemLp (twoBlockDisplacement σ H s) 2 (twoBlockSampleLaw n s) ∧
    (∫ z, twoBlockDisplacement σ H s z ∂twoBlockSampleLaw n s) = 0 ∧
    variance (twoBlockDisplacement σ H s) (twoBlockSampleLaw n s) ≤
      2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * s ^ 2 * ((n : ℝ) - H.card) := by
  classical
  have hpos : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hvol := gaussianReal_absolutelyContinuous' 0
      (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  let := cond_isProbabilityMeasure (μ := gaussianReal 0 1) hpos
  let ν := (gaussianReal 0 1).prod (cond (gaussianReal 0 1) (Set.Icc (-s) s))
  let D : ℝ × ℝ → ℝ := fun p => resampleInside (Set.Icc (-s) s) p - p.1
  let X : Fin n → ℝ × ℝ → ℝ := fun i p => if i ∈ H then 0 else σ i * D p
  obtain ⟨hD, hmean, hsecond⟩ := resampleInside_Icc_moments (gaussianReal 0 1) hs.le hpos
  have hX (i : Fin n) : MemLp (X i) 2 ν := by
    by_cases hi : i ∈ H
    · simp only [X, ite_eq_left hi]
      exact memLp_const (0 : ℝ)
    · simp only [X, ite_eq_right hi]
      exact hD.const_mul (σ i)
  have hXmean (i : Fin n) : (∫ p, X i p ∂ν) = 0 := by
    by_cases hi : i ∈ H
    · simp [X, hi]
    · simp only [X, ite_eq_right hi, integral_const_mul]
      change σ i * (∫ p, (resampleInside (Set.Icc (-s) s) p - p.1) ∂ν) = 0
      rw [hmean, mul_zero]
  have hvarD : variance D ν ≤
      2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * s ^ 2 := by
    rw [variance_eq_sub hD]
    change (∫ p, (resampleInside (Set.Icc (-s) s) p - p.1) ^ 2 ∂ν) -
      (∫ p, (resampleInside (Set.Icc (-s) s) p - p.1) ∂ν) ^ 2 ≤ _
    rw [hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    exact hsecond
  have hvarX (i : Fin n) : variance (X i) ν ≤
      if i ∈ H then 0 else 2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * s ^ 2 := by
    by_cases hi : i ∈ H
    · simp only [X, ite_eq_left hi]
      change variance (0 : ℝ × ℝ → ℝ) ν ≤ 0
      rw [variance_zero]
    · simp only [X, ite_eq_right hi, variance_const_mul, hσ i, one_mul]
      exact hvarD
  have heq : twoBlockDisplacement σ H s = fun z => ∑ i, X i (z i) := by
    funext z
    unfold twoBlockDisplacement
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ H <;>
      simp [twoBlockRightQuery, twoBlockLeftQuery, X, D, hi]
  rw [heq]
  have hXpi (i : Fin n) : MemLp (fun z : Fin n → ℝ × ℝ => X i (z i)) 2
      (Measure.pi (fun _ : Fin n => ν)) :=
    (hX i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)
  refine ⟨memLp_finsetSum _ (fun i _ => hXpi i), ?_, ?_⟩
  · change (∫ z : Fin n → ℝ × ℝ, ∑ i, X i (z i)
      ∂Measure.pi (fun _ : Fin n => ν)) = 0
    rw [integral_finsetSum Finset.univ (fun i _ => (hXpi i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_comp_eval (hX i).aestronglyMeasurable, hXmean]
  · have hsumvar := variance_sum_pi (μ := fun _ : Fin n => ν) (X := X) hX
    have heval : (∑ i : Fin n, fun z : Fin n → ℝ × ℝ => X i (z i)) =
        (fun z : Fin n → ℝ × ℝ => ∑ i, X i (z i)) := by
      funext z
      exact Finset.sum_apply z Finset.univ (fun i z => X i (z i))
    rw [heval] at hsumvar
    change variance (fun z : Fin n → ℝ × ℝ => ∑ i, X i (z i))
      (Measure.pi (fun _ : Fin n => ν)) ≤ _
    rw [hsumvar]
    calc
      _ ≤ ∑ i : Fin n, if i ∈ H then 0 else
          2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * s ^ 2 :=
        Finset.sum_le_sum (fun i _ => hvarX i)
      _ = _ := by
        have hfilter : (Finset.univ.filter (fun i : Fin n => i ∉ H)) = Hᶜ := by
          ext i
          simp
        have hcard : H.card ≤ n := by
          have h := H.card_le_univ
          simp only [Fintype.card_fin] at h
          exact h
        simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_const, hfilter, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub hcard]
        ring

/-- The expected absolute displacement is at most `s √(2 δ (n - |H|))` with `δ = γ([-s, s])`, the
bound used in the last paragraph of the proof of Lemma 6.1. -/
theorem twoBlockDisplacement_abs_le {n : ℕ} (σ : Fin n → ℝ)
    (hσ : ∀ i, (σ i) ^ 2 = 1) (H : Finset (Fin n)) {s : ℝ} (hs : 0 < s) :
    (∫ z, |twoBlockDisplacement σ H s z| ∂twoBlockSampleLaw n s) ≤
      s * Real.sqrt (2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * ((n : ℝ) - H.card)) := by
  have hpos : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hvol := gaussianReal_absolutelyContinuous' 0
      (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  let := cond_isProbabilityMeasure (μ := gaussianReal 0 1) hpos
  let : IsProbabilityMeasure (twoBlockSampleLaw n s) := by
    unfold twoBlockSampleLaw
    infer_instance
  obtain ⟨hLp, hmean, hvar⟩ := twoBlockDisplacement_moments σ hσ H hs
  have habs := variance_nonneg (fun z => ‖twoBlockDisplacement σ H s z‖)
    (twoBlockSampleLaw n s)
  rw [variance_eq_sub hLp.norm] at habs
  simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at habs
  rw [variance_eq_sub hLp] at hvar
  simp only [Pi.pow_apply, hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hvar
  have hcard : H.card ≤ n := by
    have h := H.card_le_univ
    simp only [Fintype.card_fin] at h
    exact h
  have hdiff : 0 ≤ (n : ℝ) - H.card := sub_nonneg.mpr (by exact_mod_cast hcard)
  have hnonneg : 0 ≤ 2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * ((n : ℝ) - H.card) :=
    mul_nonneg (by positivity) hdiff
  have hroot := Real.sq_sqrt hnonneg
  have htgt : 0 ≤ s * Real.sqrt
      (2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * ((n : ℝ) - H.card)) := by positivity
  have hsquare : (s * Real.sqrt
      (2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * ((n : ℝ) - H.card))) ^ 2 =
      2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * s ^ 2 * ((n : ℝ) - H.card) := by
    rw [mul_pow, hroot]
    ring
  nlinarith

end UniqueGames.KhotMoshkovitz
