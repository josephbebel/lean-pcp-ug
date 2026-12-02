import Gaussian.Linear.Moment

/-!
# Integrability of Gaussian linear forms

For a linear form `z ↦ ∑ aᵢ zᵢ` under the standard Gaussian measure `gaussianPi n`, the absolute
cube is integrable (`integrable_abs_linearFunctional_pow_three`), and hence so are the form
itself and its square.
-/

namespace Gaussian

open _root_.MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma abs_add_pow_three_le_four (a b : ℝ) :
    |a + b| ^ (3 : ℕ) ≤ 4 * (|a| ^ (3 : ℕ) + |b| ^ (3 : ℕ)) := by
  have hab : |a + b| ≤ |a| + |b| := by
    refine abs_le.2 ?_
    constructor
    · nlinarith [neg_abs_le a, neg_abs_le b]
    · nlinarith [le_abs_self a, le_abs_self b]
  have hmix :
      |a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ) ≤ |a| ^ (3 : ℕ) + |b| ^ (3 : ℕ) := by
    nlinarith [sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b]
  calc
    |a + b| ^ (3 : ℕ) ≤ (|a| + |b|) ^ (3 : ℕ) := by
      gcongr
    _ = |a| ^ (3 : ℕ) + 3 * (|a| ^ (2 : ℕ) * |b|) + 3 * (|a| * |b| ^ (2 : ℕ)) + |b| ^ (3 : ℕ) := by
      ring
    _ ≤ 4 * (|a| ^ (3 : ℕ) + |b| ^ (3 : ℕ)) := by
      nlinarith

lemma abs_le_abs_pow_three_add_one (x : ℝ) :
    |x| ≤ |x| ^ (3 : ℕ) + 1 := by
  by_cases hx : |x| ≤ 1
  · have hnonneg : 0 ≤ |x| ^ (3 : ℕ) := by positivity
    nlinarith
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hsq : |x| ^ (2 : ℕ) ≤ |x| ^ (3 : ℕ) := by
      calc
        |x| ^ (2 : ℕ) ≤ |x| ^ (2 : ℕ) * |x| := by
          have hnonneg : 0 ≤ |x| ^ (2 : ℕ) := by positivity
          exact le_mul_of_one_le_right hnonneg (le_of_lt hx')
        _ = |x| ^ (3 : ℕ) := by
          ring
    calc
      |x| ≤ |x| ^ (2 : ℕ) := by
        nlinarith [hx']
      _ ≤ |x| ^ (3 : ℕ) := hsq
      _ ≤ |x| ^ (3 : ℕ) + 1 := by linarith

lemma sq_le_abs_pow_three_add_one (x : ℝ) :
    x ^ (2 : ℕ) ≤ |x| ^ (3 : ℕ) + 1 := by
  calc
    x ^ (2 : ℕ) = |x| ^ (2 : ℕ) := by rw [sq_abs]
    _ ≤ |x| ^ (3 : ℕ) + 1 := by
      by_cases hx : |x| ≤ 1
      · have hnonneg : 0 ≤ |x| ^ (3 : ℕ) := by positivity
        nlinarith
      · have hx' : 1 < |x| := lt_of_not_ge hx
        have hsq : |x| ^ (2 : ℕ) ≤ |x| ^ (3 : ℕ) := by
          calc
            |x| ^ (2 : ℕ) ≤ |x| ^ (2 : ℕ) * |x| := by
              have hnonneg : 0 ≤ |x| ^ (2 : ℕ) := by positivity
              exact le_mul_of_one_le_right hnonneg (le_of_lt hx')
            _ = |x| ^ (3 : ℕ) := by ring
        linarith

/-- The absolute cube `|∑ aᵢ zᵢ|³` of a linear form is integrable under `gaussianPi n`. -/
lemma integrable_abs_linearFunctional_pow_three
    {n : ℕ}
    (a : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => |Gaussian.linearFunctional a z| ^ (3 : ℕ))
      (Gaussian.gaussianPi n) := by
  let s : ℝ := ∑ i : Fin n, (a i) ^ (2 : ℕ)
  by_cases hs : s = 0
  · have hzero : Gaussian.linearFunctional a = 0 :=
      linearFunctional_eq_zero_of_sq_sum_eq_zero a hs
    simp [hzero]
  · have hs0 : 0 ≤ s := by
      exact Finset.sum_nonneg fun i _ => by positivity
    let σ : ℝ := Real.sqrt s
    let v : Fin n → ℝ := fun i => a i / σ
    have hσpos : 0 < σ := by
      unfold σ
      exact Real.sqrt_pos.2 (lt_of_le_of_ne hs0 (Ne.symm hs))
    have hv : ∑ i : Fin n, (v i) ^ (2 : ℕ) = 1 := by
      unfold v σ s
      have hσ2 :
          (Real.sqrt (∑ i : Fin n, (a i) ^ (2 : ℕ))) ^ (2 : ℕ)
            =
          ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
        simpa [pow_two] using
          (Real.sq_sqrt hs0 :
            (Real.sqrt (∑ i : Fin n, (a i) ^ (2 : ℕ))) ^ (2 : ℕ)
              =
            ∑ i : Fin n, (a i) ^ (2 : ℕ))
      calc
        ∑ i : Fin n, (a i / Real.sqrt (∑ j : Fin n, (a j) ^ (2 : ℕ))) ^ (2 : ℕ)
            =
          (∑ i : Fin n, (a i) ^ (2 : ℕ)) /
            (Real.sqrt (∑ j : Fin n, (a j) ^ (2 : ℕ))) ^ (2 : ℕ) := by
              rw [Finset.sum_div]
              congr 1
              ext i
              field_simp
        _ = 1 := by
              rw [hσ2]
              have hs' : (∑ i : Fin n, a i ^ (2 : ℕ)) ≠ 0 := by
                simpa using hs
              field_simp [hs']
    have h_push :
        Measure.map (Gaussian.linearFunctional v) (Gaussian.gaussianPi n)
          =
        gaussianReal (0 : ℝ) (1 : NNReal) := by
      change
        Measure.map (Gaussian.linearFunctional v)
            (Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))) =
          gaussianReal (0 : ℝ) (1 : NNReal)
      exact Gaussian.gaussianPi_map_linearFunctional (n := n) v hv
    have h1d :
        Integrable (fun u : ℝ => |u| ^ (3 : ℕ))
          (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      convert integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by positivity) using 1
      funext u
      simp
    have hv_int :
        Integrable (fun z : Fin n → ℝ => |Gaussian.linearFunctional v z| ^ (3 : ℕ))
          (Gaussian.gaussianPi n) := by
      have hmap :
          Integrable (fun u : ℝ => |u| ^ (3 : ℕ))
            (Measure.map (Gaussian.linearFunctional v) (Gaussian.gaussianPi n)) := by
        simpa [h_push] using h1d
      change Integrable ((fun u : ℝ => |u| ^ (3 : ℕ)) ∘ Gaussian.linearFunctional v)
        (Gaussian.gaussianPi n)
      exact hmap.comp_measurable (Gaussian.linearFunctional_measurable v)
    have hscale : ∀ z : Fin n → ℝ, Gaussian.linearFunctional a z = σ * Gaussian.linearFunctional v z := by
      intro z
      unfold Gaussian.linearFunctional v σ s
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hσne : Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)) ≠ 0 := by
        exact hσpos.ne'
      have hdiv : Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)) * (a i / Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ))) = a i := by
        field_simp [hσne]
      calc
        a i * z i = (Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)) * (a i / Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)))) * z i := by
          rw [hdiv]
        _ = Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ)) * ((a i / Real.sqrt (∑ i : Fin n, a i ^ (2 : ℕ))) * z i) := by
          ring
    have hscaled :
        Integrable (fun z : Fin n → ℝ => |σ * Gaussian.linearFunctional v z| ^ (3 : ℕ))
          (Gaussian.gaussianPi n) := by
      have hconst :
          Integrable (fun z : Fin n → ℝ => |σ| ^ (3 : ℕ) * (|Gaussian.linearFunctional v z| ^ (3 : ℕ)))
            (Gaussian.gaussianPi n) :=
        hv_int.const_mul (|σ| ^ (3 : ℕ))
      refine hconst.congr ?_
      filter_upwards with z
      rw [abs_mul]
      ring
    refine hscaled.congr ?_
    filter_upwards with z
    rw [hscale z]

lemma integrable_linearFunctional
    {n : ℕ}
    (a : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => Gaussian.linearFunctional a z) (Gaussian.gaussianPi n) := by
  have hdom :
      Integrable (fun z : Fin n → ℝ => |Gaussian.linearFunctional a z| ^ (3 : ℕ) + 1)
        (Gaussian.gaussianPi n) := by
    exact (integrable_abs_linearFunctional_pow_three a).add
      (integrable_const (c := (1 : ℝ)) (μ := Gaussian.gaussianPi n))
  have hmeas :
      AEStronglyMeasurable (fun z : Fin n → ℝ => Gaussian.linearFunctional a z) (Gaussian.gaussianPi n) := by
    exact (Gaussian.linearFunctional_measurable a).aestronglyMeasurable
  rw [← MeasureTheory.integrable_norm_iff hmeas]
  refine hdom.mono' ?_ ?_
  · exact (Gaussian.linearFunctional_measurable a).norm.aestronglyMeasurable
  · filter_upwards with z
    simpa [Real.norm_eq_abs] using abs_le_abs_pow_three_add_one (Gaussian.linearFunctional a z)

lemma integrable_sq_linearFunctional
    {n : ℕ}
    (a : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => (Gaussian.linearFunctional a z) ^ (2 : ℕ)) (Gaussian.gaussianPi n) := by
  have hdom :
      Integrable (fun z : Fin n → ℝ => |Gaussian.linearFunctional a z| ^ (3 : ℕ) + 1)
        (Gaussian.gaussianPi n) := by
    exact (integrable_abs_linearFunctional_pow_three a).add
      (integrable_const (c := (1 : ℝ)) (μ := Gaussian.gaussianPi n))
  have hmeas :
      AEStronglyMeasurable (fun z : Fin n → ℝ => (Gaussian.linearFunctional a z) ^ (2 : ℕ))
        (Gaussian.gaussianPi n) := by
    exact (Gaussian.linearFunctional_measurable a).pow_const 2 |>.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards with z
  have hsquare := sq_le_abs_pow_three_add_one (Gaussian.linearFunctional a z)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Gaussian.linearFunctional a z))] using hsquare

end

end Gaussian
