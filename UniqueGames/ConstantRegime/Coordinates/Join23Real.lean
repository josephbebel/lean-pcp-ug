import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# UniqueGames.ConstantRegime.Coordinates.Join23Real

Real-valued consequences of the Gaussian mixed-norm swap used by the coordinate join route.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Real-valued corollary of the outer Gaussian/Gaussian mixed-norm swap. -/
lemma gaussianMean_outer_swap_real
    (m n : ℕ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_nonneg : ∀ x y, 0 ≤ g x y)
    (hsec_int : ∀ y, Integrable (fun x : Fin m → ℝ => g x y) (Gaussian.gaussianPi m))
    (hsec32_int : ∀ x, Integrable (fun y : Fin n → ℝ => (g x y) ^ (3 / 2 : ℝ)) (Gaussian.gaussianPi n))
    (hleft_int :
      Integrable
        (fun y : Fin n → ℝ => (Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi n))
    (hright_int :
      Integrable
        (fun x : Fin m → ℝ =>
          (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))
        (Gaussian.gaussianPi m)) :
    (Gaussian.gaussianMean n (fun y => (Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)
      ≤
    Gaussian.gaussianMean m (fun x => (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)) := by
  let gE : (Fin m → ℝ) → (Fin n → ℝ) → ENNReal := fun x y => ENNReal.ofReal (g x y)
  have hgE_meas : Measurable (Function.uncurry gE) := by
    change Measurable (ENNReal.ofReal ∘ Function.uncurry g)
    exact ENNReal.measurable_ofReal.comp hg_meas
  have hmean_nonneg : ∀ y, 0 ≤ Gaussian.gaussianMean m (fun x => g x y) := by
    intro y
    unfold Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg (fun x => hg_nonneg x y)
  have hleft_nonneg :
      0 ≤ Gaussian.gaussianMean n (fun y => (Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ)) := by
    unfold Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg (fun y => Real.rpow_nonneg (hmean_nonneg y) _)
  have hsec_eq :
      ∀ y : Fin n → ℝ,
        ∫⁻ x : Fin m → ℝ, gE x y ∂(Gaussian.gaussianPi m)
          = ENNReal.ofReal (Gaussian.gaussianMean m (fun x => g x y)) := by
    intro y
    change
      (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (g x y) ∂Gaussian.gaussianPi m)
        = ENNReal.ofReal
          (∫ x : Fin m → ℝ, g x y
            ∂MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))
    simpa [gE, Gaussian.gaussianMean, gaussianMean, Gaussian.gaussianPi, _root_.gaussianPi] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hsec_int y)
        (Filter.Eventually.of_forall (fun x => hg_nonneg x y))).symm
  have hsec32_eq :
      ∀ x : Fin m → ℝ,
        ∫⁻ y : Fin n → ℝ, (gE x y) ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n)
          = ENNReal.ofReal (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) := by
    intro x
    have hpow_nonneg :
        0 ≤ᵐ[Gaussian.gaussianPi n] fun y : Fin n → ℝ => (g x y) ^ (3 / 2 : ℝ) := by
      exact Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (hg_nonneg x y) _)
    calc
      ∫⁻ y : Fin n → ℝ, (gE x y) ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n)
          = ∫⁻ y : Fin n → ℝ, ENNReal.ofReal ((g x y) ^ (3 / 2 : ℝ)) ∂(Gaussian.gaussianPi n) := by
              refine lintegral_congr_ae (Filter.Eventually.of_forall ?_)
              intro y
              change ENNReal.ofReal (g x y) ^ (3 / 2 : ℝ) = ENNReal.ofReal ((g x y) ^ (3 / 2 : ℝ))
              rw [ENNReal.ofReal_rpow_of_nonneg (hg_nonneg x y) (by positivity)]
      _ = ENNReal.ofReal (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) := by
            change
              (∫⁻ y : Fin n → ℝ, ENNReal.ofReal ((g x y) ^ (3 / 2 : ℝ)) ∂Gaussian.gaussianPi n)
                = ENNReal.ofReal
                  (∫ y : Fin n → ℝ, (g x y) ^ (3 / 2 : ℝ)
                    ∂MeasureTheory.Measure.pi
                      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
            simpa [Gaussian.gaussianMean, gaussianMean, Gaussian.gaussianPi, _root_.gaussianPi] using
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hsec32_int x) hpow_nonneg).symm
  have hmean32_nonneg :
      ∀ x, 0 ≤ Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ)) := by
    intro x
    unfold Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg (fun y => Real.rpow_nonneg (hg_nonneg x y) _)
  have hS_top :
      (∫⁻ y : Fin n → ℝ,
        (∫⁻ x : Fin m → ℝ,
          gE x y
            ∂(MeasureTheory.Measure.pi
              (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))) ^ (3 / 2 : ℝ)
        ∂(MeasureTheory.Measure.pi
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ≠ ⊤ := by
    rw [show MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
      = Gaussian.gaussianPi m by rfl]
    rw [show MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      = Gaussian.gaussianPi n by rfl]
    rw [show (∫⁻ y : Fin n → ℝ,
        (∫⁻ x : Fin m → ℝ, gE x y ∂(Gaussian.gaussianPi m)) ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n))
      =
      ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal ((Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ))
          ∂(Gaussian.gaussianPi n) by
      refine lintegral_congr_ae ?_
      filter_upwards with y
      rw [hsec_eq y]
      rw [ENNReal.ofReal_rpow_of_nonneg (hmean_nonneg y) (by positivity)]]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hleft_int]
    · exact ENNReal.ofReal_ne_top
    · exact Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (hmean_nonneg y) _)
  have hright_eq :
      ∫⁻ x : Fin m → ℝ,
        (∫⁻ y : Fin n → ℝ,
          (gE x y) ^ (3 / 2 : ℝ)
            ∂(MeasureTheory.Measure.pi
              (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ^ (2 / 3 : ℝ)
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))
        =
      ENNReal.ofReal
        (Gaussian.gaussianMean m
          (fun x => (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))) := by
    rw [show MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      = Gaussian.gaussianPi n by rfl]
    rw [show MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
      = Gaussian.gaussianPi m by rfl]
    rw [show (∫⁻ x : Fin m → ℝ,
        (∫⁻ y : Fin n → ℝ, (gE x y) ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n)) ^ (2 / 3 : ℝ)
          ∂(Gaussian.gaussianPi m))
      =
      ∫⁻ x : Fin m → ℝ,
        ENNReal.ofReal ((Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))
          ∂(Gaussian.gaussianPi m) by
      refine lintegral_congr_ae ?_
      filter_upwards with x
      rw [hsec32_eq x]
      rw [ENNReal.ofReal_rpow_of_nonneg (hmean32_nonneg x) (by positivity)]]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hright_int]
    exact Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hmean32_nonneg x) _)
  have hswap :=
    gaussianMean_rpow_threeHalves_gaussianMean_sq_le_gaussianMean_rpow_twoThird_gaussianMean_cube
      (m := m) (n := n) (g := gE) hgE_meas hS_top
  have hright_nonneg :
      0 ≤
        Gaussian.gaussianMean m
          (fun x => (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)) := by
    unfold Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hmean32_nonneg x) _)
  apply (ENNReal.ofReal_le_ofReal_iff hright_nonneg).mp
  rw [show ENNReal.ofReal
      ((Gaussian.gaussianMean n (fun y =>
        (Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))
      =
    (∫⁻ y : Fin n → ℝ,
      (∫⁻ x : Fin m → ℝ,
        gE x y
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))) ^ (3 / 2 : ℝ)
        ∂(MeasureTheory.Measure.pi
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ^ (2 / 3 : ℝ) by
    rw [show MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
      = Gaussian.gaussianPi m by rfl]
    rw [show MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      = Gaussian.gaussianPi n by rfl]
    rw [show (∫⁻ y : Fin n → ℝ,
        (∫⁻ x : Fin m → ℝ, gE x y ∂(Gaussian.gaussianPi m)) ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n))
      =
      ENNReal.ofReal
        (Gaussian.gaussianMean n (fun y =>
          (Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ))) by
      rw [show (∫⁻ y : Fin n → ℝ,
          (∫⁻ x : Fin m → ℝ, gE x y ∂(Gaussian.gaussianPi m)) ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n))
        =
        ∫⁻ y : Fin n → ℝ,
          ENNReal.ofReal ((Gaussian.gaussianMean m (fun x => g x y)) ^ (3 / 2 : ℝ))
            ∂(Gaussian.gaussianPi n) by
        refine lintegral_congr_ae ?_
        filter_upwards with y
        rw [hsec_eq y]
        rw [ENNReal.ofReal_rpow_of_nonneg (hmean_nonneg y) (by positivity)]]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hleft_int]
      exact Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (hmean_nonneg y) _)]
    rw [ENNReal.ofReal_rpow_of_nonneg hleft_nonneg (by positivity)]]
  calc
    (∫⁻ y : Fin n → ℝ,
      (∫⁻ x : Fin m → ℝ,
        gE x y
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))) ^ (3 / 2 : ℝ)
        ∂(MeasureTheory.Measure.pi
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ^ (2 / 3 : ℝ)
        ≤
    ∫⁻ x : Fin m → ℝ,
      (∫⁻ y : Fin n → ℝ,
        (gE x y) ^ (3 / 2 : ℝ)
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ^ (2 / 3 : ℝ)
        ∂(MeasureTheory.Measure.pi
          (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)) := hswap
    _ = ENNReal.ofReal
          (Gaussian.gaussianMean m
            (fun x => (Gaussian.gaussianMean n (fun y => (g x y) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ))) := hright_eq

end

end UniqueGames.ConstantRegime
