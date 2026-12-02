import UniqueGames.EldanMoshkovitz.Radial.GaussianFourth

/-!
# The inverse sixth moment of a standard Gaussian vector

For a standard Gaussian vector `X` in `ℝⁿ` with `n ≥ 7`, this file shows that `|X|^(-6)` is
integrable (`integrable_inv_sixth_gaussianPi`) and that `𝔼 |X|^(-6) · (n - 2)(n - 4)(n - 6) = 1`
(`integral_inv_sixth_gaussianPi_mul_eq`). The proof passes to polar coordinates through the
Euclidean Gaussian density and applies the radial recurrence
`integral_inv_sixth_gaussian_volumeIoiPow_mul_eq`, keeping the common surface-area factor until the
`q = 6` and `q = 0` radial integrals are compared. These moments are used for the cubic
inverse-radial term produced by squaring the §6.3 radial argument bound in Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games*.
-/

open scoped BigOperators InnerProductSpace ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Function WithLp
open Gaussian

noncomputable section

namespace UniqueGames.EldanMoshkovitz

/-- The radial profile of `|x|^(-6)` against the Gaussian density on `ℝⁿ`,
`r ↦ r^(n-1) · r^(-6) · (2π)^(-n/2) e^(-r²/2)`, is integrable on `(0, ∞)` when `n ≥ 7`. -/
theorem integrable_inv_sixth_gaussian_radial_density {n : ℕ} (hn : 7 ≤ n) :
    IntegrableOn (fun r : ℝ =>
      r ^ ((n - 1 : ℕ) : ℝ) *
        (r ^ (-(6 : ℝ)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r ^ 2 / 2)))))
      (Set.Ioi 0) := by
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hbase : Integrable
      (fun r : Set.Ioi (0 : ℝ) =>
        r.1 ^ (-(6 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2)))
      (Measure.volumeIoiPow (n - 1)) :=
    integrable_inv_rpow_gaussian_volumeIoiPow (d := n - 1) (q := 6) (by omega)
  have hbaseC : Integrable
      (fun r : Set.Ioi (0 : ℝ) =>
        r.1 ^ (-(6 : ℝ)) * (C * Real.exp (-(r.1 ^ 2 / 2))))
      (Measure.volumeIoiPow (n - 1)) := by
    convert hbase.const_mul C using 1
    funext r
    ring
  rw [Measure.volumeIoiPow] at hbaseC
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (r.1 ^ (n - 1))) := by
    fun_prop
  have htop : ∀ᵐ r : Set.Ioi (0 : ℝ)
      ∂(Measure.comap (↑) (volume : Measure ℝ)),
      ENNReal.ofReal (r.1 ^ (n - 1)) < (⊤ : ENNReal) := by
    filter_upwards [] with r
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop] at hbaseC
  dsimp [C] at hbaseC
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).2
  apply hbaseC.congr
  filter_upwards [] with r
  change (ENNReal.ofReal (r.1 ^ (n - 1))).toReal •
      (r.1 ^ (-(6 : ℝ)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r.1 ^ 2 / 2)))) =
    r.1 ^ ((n - 1 : ℕ) : ℝ) *
      (r.1 ^ (-(6 : ℝ)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r.1 ^ 2 / 2))))
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _)]
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast r.1 (n - 1)]

/-- For `n ≥ 7`, the function `x ↦ |x|^(-6)` is integrable under the standard Gaussian on
`ℝⁿ`. -/
theorem integrable_inv_sixth_gaussianPi {n : ℕ} (hn : 7 ≤ n) :
    Integrable (fun x : Fin n → ℝ =>
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(6 : ℝ)))
      (_root_.gaussianPi n) := by
  let hNonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let g : (Fin n → ℝ) → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(6 : ℝ))
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hrad : IntegrableOn (fun r : ℝ =>
      r ^ ((n - 1 : ℕ) : ℝ) •
        (r ^ (-(6 : ℝ)) * (C * Real.exp (-(r ^ 2 / 2)))))
      (Set.Ioi 0) := by
    simpa only [C, smul_eq_mul] using
      (integrable_inv_sixth_gaussian_radial_density (n := n) hn)
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hrad' : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        (‖y‖ ^ (-(6 : ℝ))) * (C * Real.exp (-(‖y‖ ^ 2 / 2))))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      apply (integrable_fun_norm_addHaar
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (f := fun r : ℝ =>
          r ^ (-(6 : ℝ)) * (C * Real.exp (-(r ^ 2 / 2))))).2
      simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hrad
    convert hrad' using 1
  have hden : Integrable
      (fun x : Fin n → ℝ => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ)) := by
    have hiff :
        Integrable (G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
            (volume : Measure (Fin n → ℝ)) ↔
          Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    have hcomp : G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
        (fun x : Fin n → ℝ => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i)) := by
      funext x
      simp only [Function.comp_apply, G, g]
      dsimp [C]
      rw [← gaussian_density_radial n x]
    have hs := hiff.mpr hG
    rw [hcomp] at hs
    exact hs
  have hg : Integrable g (_root_.gaussianPi n) :=
    Gaussian.Regularization.integrable_pi_gaussianReal_of_integrable_mul_density
      (fun _ : Fin n => 0) 1 (by norm_num) g hden
  simpa [g] using hg

/-- For `n ≥ 7` and `X` a standard Gaussian vector in `ℝⁿ`,
`𝔼 |X|^(-6) · (n - 2)(n - 4)(n - 6) = 1`. -/
theorem integral_inv_sixth_gaussianPi_mul_eq {n : ℕ} (hn : 7 ≤ n) :
    (∫ x : Fin n → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(6 : ℝ))
      ∂(_root_.gaussianPi n)) *
        (((n : ℝ) - 2) * ((n : ℝ) - 4) * ((n : ℝ) - 6)) = 1 := by
  let hNonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let g6 : (Fin n → ℝ) → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(6 : ℝ))
  let g0 : (Fin n → ℝ) → ℝ := fun _ => (1 : ℝ)
  let G6 : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g6 y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  let G0 : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g0 y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  let I6 : ℝ := ∫ r : Set.Ioi (0 : ℝ),
      r.1 ^ (-(6 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow (n - 1)
  let I0 : ℝ := ∫ r : Set.Ioi (0 : ℝ),
      Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1)
  have hg6 : Integrable g6 (_root_.gaussianPi n) := by
    simpa [g6] using (integrable_inv_sixth_gaussianPi (n := n) hn)
  have hden6 : Integrable
      (fun x : Fin n → ℝ => g6 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ)) :=
    integrable_gaussian_density_of_integrable hg6
  have hg0 : Integrable g0 (_root_.gaussianPi n) := by
    exact integrable_const 1
  have hden0 : Integrable
      (fun x : Fin n → ℝ => g0 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ)) :=
    integrable_gaussian_density_of_integrable hg0
  have hpolar6 :
      (∫ y : EuclideanSpace ℝ (Fin n), G6 y) =
        (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ (-(6 : ℝ)) * (C * Real.exp (-(x ^ 2 / 2)))) := by
    calc
      _ = (n : ℝ) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ (-(6 : ℝ)) * (C * Real.exp (-(x ^ 2 / 2))))) := by
        simpa [G6, g6, C, finrank_euclideanSpace_fin, smul_eq_mul] using
          (integral_fun_norm_addHaar
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (fun r : ℝ => r ^ (-(6 : ℝ)) * (C * Real.exp (-(r ^ 2 / 2)))))
      _ = _ := by ring
  have hpolar0 :
      (∫ y : EuclideanSpace ℝ (Fin n), G0 y) =
        (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2))) := by
    calc
      _ = (n : ℝ) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2)))) := by
        simpa [G0, g0, C, finrank_euclideanSpace_fin, smul_eq_mul] using
          (integral_fun_norm_addHaar
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (fun r : ℝ => C * Real.exp (-(r ^ 2 / 2))))
      _ = _ := by ring
  have hrad6 :
      (∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) * (x ^ (-(6 : ℝ)) * (C * Real.exp (-(x ^ 2 / 2))))) =
        C * I6 := by
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ),
          C * (x ^ (n - 1) * (x ^ (-(6 : ℝ)) *
            Real.exp (-(x ^ 2 / 2)))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        ring
      _ = C * ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * (x ^ (-(6 : ℝ)) * Real.exp (-(x ^ 2 / 2))) := by
        rw [integral_const_mul]
      _ = C * I6 := by
        congr 1
        exact (integral_volumeIoiPow (n - 1)
          (fun x : ℝ => x ^ (-(6 : ℝ)) * Real.exp (-(x ^ 2 / 2)))).symm
  have hrad0 :
      (∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2)))) = C * I0 := by
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ),
          C * (x ^ (n - 1) * Real.exp (-(x ^ 2 / 2))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        ring
      _ = C * ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * Real.exp (-(x ^ 2 / 2)) := by
        rw [integral_const_mul]
      _ = C * I0 := by
        congr 1
        exact (integral_volumeIoiPow (n - 1)
          (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))).symm
  have hJ6 :
      (∫ x : Fin n → ℝ, g6 x ∂(_root_.gaussianPi n)) =
        ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) * I6 := by
    calc
      (∫ x : Fin n → ℝ, g6 x ∂(_root_.gaussianPi n)) =
          ∫ x : Fin n → ℝ,
            g6 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
        integral_gaussian_density g6
      _ = ∫ y : EuclideanSpace ℝ (Fin n), G6 y := by
        symm
        exact integral_density_to_euclidean g6 hden6
      _ = (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ (-(6 : ℝ)) * (C * Real.exp (-(x ^ 2 / 2)))) := hpolar6
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) * I6 := by
        rw [hrad6]
        ring
  have hJ0 :
      (∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n)) =
        ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) * I0 := by
    calc
      (∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n)) =
          ∫ x : Fin n → ℝ,
            g0 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
        integral_gaussian_density g0
      _ = ∫ y : EuclideanSpace ℝ (Fin n), G0 y := by
        symm
        exact integral_density_to_euclidean g0 hden0
      _ = (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2))) := hpolar0
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) * I0 := by
        rw [hrad0]
        ring
  have hrec : I6 * (((n : ℝ) - 2) * ((n : ℝ) - 4) * ((n : ℝ) - 6)) = I0 := by
    have hrec' := integral_inv_sixth_gaussian_volumeIoiPow_mul_eq
      (d := n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    dsimp [I6, I0] at hrec' ⊢
    rw [hcast] at hrec'
    calc
      _ = (∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ (-(6 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1)) *
            (((n : ℝ) - 1) - 1) * (((n : ℝ) - 1) - 3) * (((n : ℝ) - 1) - 5) := by ring
      _ = _ := by simpa [mul_assoc] using hrec'
  have hJrel :
      (∫ x : Fin n → ℝ, g6 x ∂(_root_.gaussianPi n)) *
          (((n : ℝ) - 2) * ((n : ℝ) - 4) * ((n : ℝ) - 6)) =
        ∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n) := by
    calc
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) *
          (I6 * (((n : ℝ) - 2) * ((n : ℝ) - 4) * ((n : ℝ) - 6))) := by
        rw [hJ6]
        ring
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) * I0 := by
        rw [hrec]
      _ = ∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n) := hJ0.symm
  calc
    (∫ x : Fin n → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(6 : ℝ))
      ∂(_root_.gaussianPi n)) *
          (((n : ℝ) - 2) * ((n : ℝ) - 4) * ((n : ℝ) - 6)) =
        ∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n) := by
          simpa [g6] using hJrel
    _ = 1 := by simp [g0]

end UniqueGames.EldanMoshkovitz
