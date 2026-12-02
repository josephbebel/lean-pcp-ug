import Gaussian.Linear.Moment
import Gaussian.NoiseOp.Multilinear

/-!
# The `2 → 3` estimate for linear functionals

For a linear functional `ℓ(x) = ∑ aᵢ xᵢ` on Gaussian space, `U_ρ ℓ = ρ ℓ` and `E[ℓ²] = ∑ aᵢ²`,
and the Gaussian `2 → 3` hypercontractive estimate at `ρ = 1/√2` holds for `ℓ`:
`E[|U_{1/√2} ℓ|³] ≤ E[ℓ²]^{3/2}` (`gaussianOUHypercontractiveSqrtTwo_linearFunctional`).
-/

namespace Gaussian

open scoped BigOperators
open _root_.MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The Gaussian noise operator scales a linear functional: `U_ρ ℓ = ρ ℓ`. -/
lemma gaussianNoiseOp_linearFunctional
    {n : ℕ} (ρ : ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n ρ (Gaussian.linearFunctional a) x =
      ρ * Gaussian.linearFunctional a x := by
  unfold gaussianNoiseOp Gaussian.linearFunctional
  change
    (∫ z : Fin n → ℝ,
      ∑ i : Fin n, a i * (ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂Gaussian.gaussianPi n) =
      ρ * ∑ i : Fin n, a i * x i
  calc
    ∫ z : Fin n → ℝ, ∑ i : Fin n, a i * (ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂Gaussian.gaussianPi n
        =
      ∑ i : Fin n, ∫ z : Fin n → ℝ, a i * (ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂Gaussian.gaussianPi n := by
          simpa using
            (MeasureTheory.integral_finsetSum (μ := Gaussian.gaussianPi n) (s := Finset.univ)
              (f := fun i z => a i * (ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
              (by
                intro i hi
                have hint_i : Integrable (fun z : Fin n → ℝ => z i) (Gaussian.gaussianPi n) := by
                  simpa [Gaussian.gaussianPi] using
                    (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
                      (f := id) integrable_id_gaussianReal01)
                have hint_lin :
                    Integrable (fun z : Fin n → ℝ => Real.sqrt (1 - ρ ^ 2) * z i) (Gaussian.gaussianPi n) :=
                  hint_i.const_mul (Real.sqrt (1 - ρ ^ 2))
                have hint_const : Integrable (fun _z : Fin n → ℝ => ρ * x i) (Gaussian.gaussianPi n) :=
                  integrable_const (ρ * x i)
                exact (hint_const.add hint_lin).const_mul (a i)))
    _ = ∑ i : Fin n, ρ * (a i * x i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hint_i : Integrable (fun z : Fin n → ℝ => z i) (Gaussian.gaussianPi n) := by
            simpa [Gaussian.gaussianPi] using
              (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
                (f := id) integrable_id_gaussianReal01)
          have hint_lin :
              Integrable (fun z : Fin n → ℝ => Real.sqrt (1 - ρ ^ 2) * z i) (Gaussian.gaussianPi n) :=
            hint_i.const_mul (Real.sqrt (1 - ρ ^ 2))
          have hint_const : Integrable (fun _z : Fin n → ℝ => ρ * x i) (Gaussian.gaussianPi n) :=
            integrable_const (ρ * x i)
          calc
            ∫ z : Fin n → ℝ, a i * (ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂Gaussian.gaussianPi n
                =
              a i * ∫ z : Fin n → ℝ, (ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂Gaussian.gaussianPi n := by
                  rw [MeasureTheory.integral_const_mul]
            _ = a i *
                ((∫ _z : Fin n → ℝ, (ρ * x i) ∂Gaussian.gaussianPi n) +
                  (∫ z : Fin n → ℝ, Real.sqrt (1 - ρ ^ 2) * z i ∂Gaussian.gaussianPi n)) := by
                    rw [MeasureTheory.integral_add hint_const hint_lin]
            _ = a i * ((ρ * x i) + Real.sqrt (1 - ρ ^ 2) * (∫ z : Fin n → ℝ, z i ∂Gaussian.gaussianPi n)) := by
                    rw [MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
                    simp [Gaussian.gaussianPi]
            _ = a i * (ρ * x i) := by
                    rw [Gaussian.Multilinear.integral_pi_apply_gaussianPi (n := n) (i := i)]
                    ring
            _ = ρ * (a i * x i) := by ring
    _ = ρ * ∑ i : Fin n, a i * x i := by
          rw [Finset.mul_sum]

/-- The second moment of a linear functional: `E[(∑ aᵢ xᵢ)²] = ∑ aᵢ²`. -/
lemma gaussianMean_sq_linearFunctional
    {n : ℕ} (a : Fin n → ℝ) :
    Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional a z) ^ (2 : ℕ)) =
      ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
  let s : ℝ := ∑ i : Fin n, (a i) ^ (2 : ℕ)
  have hs0 : 0 ≤ s := by
    exact Finset.sum_nonneg fun i _ => by positivity
  by_cases hs : s = 0
  · have hzero : Gaussian.linearFunctional a = 0 :=
      Gaussian.linearFunctional_eq_zero_of_sq_sum_eq_zero a hs
    rw [hzero]
    have hs' : 0 = ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
      simpa [s] using hs.symm
    simpa [Gaussian.gaussianMean, _root_.gaussianMean] using hs'
  · let σ : ℝ := Real.sqrt s
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hσpos : 0 < σ := Real.sqrt_pos.2 (lt_of_le_of_ne hs0 (Ne.symm hs))
    let v : Fin n → ℝ := fun i => a i / σ
    have hv : ∑ i : Fin n, (v i) ^ (2 : ℕ) = 1 := by
      have hσ2 : σ ^ (2 : ℕ) = s := by
        dsimp [σ]
        simpa [pow_two] using Real.sq_sqrt hs0
      calc
        ∑ i : Fin n, (v i) ^ (2 : ℕ) = s / σ ^ (2 : ℕ) := by
                  rw [Finset.sum_div]
                  congr 1
                  ext i
                  dsimp [v]
                  field_simp
        _ = 1 := by
              rw [hσ2]
              field_simp [hs]
    have hscale :
        ∀ z : Fin n → ℝ,
          Gaussian.linearFunctional a z = σ * Gaussian.linearFunctional v z := by
      intro z
      unfold Gaussian.linearFunctional v
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hσne : σ ≠ 0 := hσpos.ne'
      calc
        a i * z i = (σ * (a i / σ)) * z i := by
          field_simp [hσne]
        _ = σ * ((a i / σ) * z i) := by ring
    have hmap :
        Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional v z) ^ (2 : ℕ))
          =
        ∫ u : ℝ, u ^ (2 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal)) := by
      have h_push :
          Measure.map (Gaussian.linearFunctional v) (Gaussian.gaussianPi n) =
            gaussianReal (0 : ℝ) (1 : NNReal) := by
        simpa [Gaussian.gaussianPi] using (Gaussian.gaussianPi_map_linearFunctional (n := n) v hv)
      have h_meas : Measurable (Gaussian.linearFunctional v) := Gaussian.linearFunctional_measurable v
      unfold Gaussian.gaussianMean
      calc
        ∫ z : Fin n → ℝ, (Gaussian.linearFunctional v z) ^ (2 : ℕ)
            ∂Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))
            =
          ∫ u : ℝ, u ^ (2 : ℕ) ∂Measure.map (Gaussian.linearFunctional v)
            (Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))) := by
              simpa using
                (MeasureTheory.integral_map h_meas.aemeasurable
                  ((by fun_prop : Measurable fun u : ℝ => u ^ (2 : ℕ)).aestronglyMeasurable)
                  (μ := Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal)))
                  (f := fun u : ℝ => u ^ (2 : ℕ))).symm
        _ = ∫ u : ℝ, u ^ (2 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal)) := by
              simpa [Gaussian.gaussianPi] using
                congrArg (fun μ => ∫ u : ℝ, u ^ (2 : ℕ) ∂μ) h_push
    calc
      Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional a z) ^ (2 : ℕ))
          = σ ^ (2 : ℕ) * Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional v z) ^ (2 : ℕ)) := by
              unfold Gaussian.gaussianMean
              calc
                ∫ z : Fin n → ℝ, (Gaussian.linearFunctional a z) ^ (2 : ℕ)
                    ∂Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))
                    =
                  ∫ z : Fin n → ℝ, σ ^ (2 : ℕ) * (Gaussian.linearFunctional v z) ^ (2 : ℕ)
                    ∂Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal)) := by
                        refine integral_congr_ae ?_
                        filter_upwards with z
                        rw [hscale z]
                        ring
                _ = σ ^ (2 : ℕ) * Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional v z) ^ (2 : ℕ)) := by
                      rw [show Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional v z) ^ (2 : ℕ)) =
                        ∫ z : Fin n → ℝ, (Gaussian.linearFunctional v z) ^ (2 : ℕ)
                          ∂Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal)) by rfl]
                      rw [MeasureTheory.integral_const_mul]
      _ = σ ^ (2 : ℕ) := by
            rw [hmap, gaussian_moments.2]
            ring
      _ = s := by
            simpa [σ, s, pow_two] using Real.sq_sqrt hs0

/-- The Gaussian `2 → 3` hypercontractive estimate at `ρ = 1/√2` for a linear functional `ℓ`:
`E[|U_{1/√2} ℓ|³] ≤ E[ℓ²]^{3/2}`. -/
theorem gaussianOUHypercontractiveSqrtTwo_linearFunctional
    {n : ℕ} (a : Fin n → ℝ) :
    Gaussian.gaussianMean n (fun z =>
      |gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional a z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have hpoint :
      ∀ z : Fin n → ℝ,
        gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z =
          (1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a z := by
    intro z
    simpa using gaussianNoiseOp_linearFunctional (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) a z
  have hthird :=
    Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul (n := n) ((1 / Real.sqrt 2 : ℝ) • a)
  have hpoint' :
      ∀ z : Fin n → ℝ,
      gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z =
          Gaussian.linearFunctional ((1 / Real.sqrt 2 : ℝ) • a) z := by
    intro z
    calc
      gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z
          = (1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a z := hpoint z
      _ = Gaussian.linearFunctional ((1 / Real.sqrt 2 : ℝ) • a) z := by
            unfold Gaussian.linearFunctional
            calc
              (1 / Real.sqrt 2 : ℝ) * ∑ i : Fin n, a i * z i
                  = ∑ i : Fin n, ((1 / Real.sqrt 2 : ℝ) * a i) * z i := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      ring
              _ = Gaussian.linearFunctional ((1 / Real.sqrt 2 : ℝ) • a) z := by
                    simp [Gaussian.linearFunctional, Pi.smul_apply]
  have hscale_third :
      Gaussian.gaussianMean n (fun z =>
        |gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z| ^ (3 : ℕ))
        ≤
      2 * (∑ i : Fin n, (((1 / Real.sqrt 2 : ℝ) • a) i) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
    have h_eq :
        (fun z : Fin n → ℝ => |gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z| ^ (3 : ℕ)) =
          (fun z : Fin n → ℝ => |Gaussian.linearFunctional ((1 / Real.sqrt 2 : ℝ) • a) z| ^ (3 : ℕ)) := by
      funext z
      rw [hpoint']
    rw [h_eq]
    exact hthird
  have hsumsq :
      ∑ i : Fin n, (((1 / Real.sqrt 2 : ℝ) • a) i) ^ (2 : ℕ)
        = (1 / 2 : ℝ) * ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
    calc
      ∑ i : Fin n, (((1 / Real.sqrt 2 : ℝ) • a) i) ^ (2 : ℕ)
          = ∑ i : Fin n, ((1 / Real.sqrt 2 : ℝ) ^ (2 : ℕ)) * (a i) ^ (2 : ℕ) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [Pi.smul_apply, pow_two]
              ring
      _ = (1 / Real.sqrt 2 : ℝ) ^ (2 : ℕ) * ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
              rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
              congr 1
              have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by
                exact ne_of_gt (Real.sqrt_pos.2 (by norm_num))
              have hsqrt2_sq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := by
                nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
              field_simp [hsqrt2_ne]
              simp [pow_two, hsqrt2_sq]
  have hsumnonneg : 0 ≤ ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
    exact Finset.sum_nonneg fun i _ => by positivity
  calc
    Gaussian.gaussianMean n (fun z =>
      |gaussianNoiseOp n (1 / Real.sqrt 2) (Gaussian.linearFunctional a) z| ^ (3 : ℕ))
        ≤ 2 * ((1 / 2 : ℝ) * ∑ i : Fin n, (a i) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
            rw [hsumsq] at hscale_third
            exact hscale_third
    _ ≤ (∑ i : Fin n, (a i) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
          have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by positivity
          rw [Real.mul_rpow hhalf_nonneg hsumnonneg]
          have hhalf_pow :
              ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num]
            rw [Real.rpow_add (by positivity : 0 < (1 / 2 : ℝ)) 1 (1 / 2 : ℝ)]
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
          have hsqrt_half_le : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
            rw [Real.sqrt_le_iff]
            · norm_num
          have hconst : (2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ≤ 1 := by
            rw [hhalf_pow]
            nlinarith
          have hrpow_nonneg : 0 ≤ (∑ i : Fin n, a i ^ 2) ^ (3 / 2 : ℝ) := by
            exact Real.rpow_nonneg hsumnonneg _
          nlinarith
    _ = (Gaussian.gaussianMean n (fun z => (Gaussian.linearFunctional a z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
          rw [gaussianMean_sq_linearFunctional (n := n) a]

end

end Gaussian
