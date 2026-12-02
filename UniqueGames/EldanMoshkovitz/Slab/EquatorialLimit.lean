import UniqueGames.EldanMoshkovitz.Slab.CoordinateLimit

/-!
# The equatorial form of the coordinate one-slab limit

The coordinate one-slab limit `tendsto_coordinate_slab_integral` has a Gaussian radial weight
`‖y‖`.  This file factors that weight out, `E[G(y/‖y‖) ‖y‖] = E‖y‖ · ∫ G dσ`
(`integral_normalizePi_mul_radialNorm_eq`), and so writes the limit as
`(2/√(2π)) · E‖y‖ · ∫ G d(equatorialLaw N (Fin.last N))`
(`tendsto_coordinate_slab_integral_equatorialLaw`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

lemma integrable_sphereLaw_continuous {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → ℝ} (hG : Continuous G) :
    Integrable G (sphereLaw N) := by
  let K : Set (Fin N → ℝ) :=
    Set.univ.pi (fun _ : Fin N => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hG.norm.continuousOn
  refine integrable_of_ae_bound hG.measurable (C := C) ?_
  filter_upwards [ae_abs_le_one_sphereLaw hN] with θ hθ
  have hmem : θ ∈ K := by
    rw [Set.mem_pi]
    intro i hi
    exact abs_le.mp (hθ i)
  exact hC ⟨θ, hmem, rfl⟩

lemma integrable_normalizePi_mul_radialNorm {N : ℕ}
    {G : (Fin N → ℝ) → ℝ} (hG : Continuous G) :
    Integrable (fun y : Fin N → ℝ => G (normalizePi y) * radialNorm y)
      (gaussianPi N) := by
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hmeas : Measurable (fun y : Fin N → ℝ =>
      G (normalizePi y) * radialNorm y) :=
    (hG.measurable.comp measurable_normalizePi).mul measurable_radialNorm
  have hrad := integrable_radialNorm_gaussianPi (N := N)
  have hmajor : Integrable (fun y : Fin N → ℝ => C * radialNorm y)
      (gaussianPi N) := hrad.const_mul C
  refine hmajor.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  calc
    ‖G (normalizePi y) * radialNorm y‖ =
        ‖G (normalizePi y)‖ * radialNorm y := by
          rw [norm_mul]
          congr 1
          simp [radialNorm, Real.norm_eq_abs, abs_of_nonneg]
    _ ≤ C * radialNorm y :=
      mul_le_mul_of_nonneg_right (hGb y) (Real.sqrt_nonneg _)

theorem integral_normalizePi_mul_radialNorm_of_nonneg
    {N : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) (hG_nonneg : ∀ x, 0 ≤ G x) :
    ∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N) =
      (∫ y, radialNorm y ∂(gaussianPi N)) *
        ∫ θ, G θ ∂(sphereLaw N) := by
  have hWmeas : Measurable (fun y : Fin N → ℝ =>
      G (normalizePi y) * radialNorm y) :=
    (hG.measurable.comp measurable_normalizePi).mul measurable_radialNorm
  have hWnonneg : ∀ᵐ y ∂(gaussianPi N),
      0 ≤ G (normalizePi y) * radialNorm y :=
    ae_of_all _ (fun y => mul_nonneg (hG_nonneg _) (Real.sqrt_nonneg _))
  have hWint := integrable_normalizePi_mul_radialNorm hG
  have hGsmeas : Measurable G := hG.measurable
  have hGsint := integrable_sphereLaw_continuous hN hG
  have hlin := lintegral_normalizePi_mul_radialNorm_eq hN
    (G := fun θ => ENNReal.ofReal (G θ)) (ENNReal.measurable_ofReal.comp hGsmeas)
  have hprod : ∀ y : Fin N → ℝ,
      ENNReal.ofReal (G (normalizePi y) * radialNorm y) =
        ENNReal.ofReal (G (normalizePi y)) *
          ENNReal.ofReal (radialNorm y) := by
    intro y
    rw [ENNReal.ofReal_mul (hG_nonneg _)]
  have hleft :
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N)) =
        ∫⁻ y, ENNReal.ofReal (G (normalizePi y) * radialNorm y)
          ∂(gaussianPi N) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hWint hWnonneg
  have hrad := integrable_radialNorm_gaussianPi (N := N)
  have hrad_nonneg : 0 ≤ ∫ y, radialNorm y ∂(gaussianPi N) :=
    integral_nonneg_of_ae (ae_of_all _ (fun y => Real.sqrt_nonneg _))
  have hrad_of :
      ENNReal.ofReal (∫ y, radialNorm y ∂(gaussianPi N)) =
        ∫⁻ y, ENNReal.ofReal (radialNorm y) ∂(gaussianPi N) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrad
      (ae_of_all _ (fun y => Real.sqrt_nonneg _))
  have hGs_nonneg : ∀ᵐ θ ∂(sphereLaw N), 0 ≤ G θ :=
    ae_of_all _ hG_nonneg
  have hGs_of :
      ENNReal.ofReal (∫ θ, G θ ∂(sphereLaw N)) =
        ∫⁻ θ, ENNReal.ofReal (G θ) ∂(sphereLaw N) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hGsint hGs_nonneg
  have hGsint_nonneg : 0 ≤ ∫ θ, G θ ∂(sphereLaw N) :=
    integral_nonneg_of_ae hGs_nonneg
  have hmain_nonneg :
      0 ≤ ∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N) :=
    integral_nonneg_of_ae hWnonneg
  have hEq :
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N)) =
        ENNReal.ofReal
          ((∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(sphereLaw N)) := by
    calc
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N)) =
          ∫⁻ y, ENNReal.ofReal (G (normalizePi y) * radialNorm y)
            ∂(gaussianPi N) := hleft
      _ = (∫⁻ y, ENNReal.ofReal (radialNorm y) ∂(gaussianPi N)) *
          ∫⁻ θ, ENNReal.ofReal (G θ) ∂(sphereLaw N) := by
            simp_rw [hprod]
            exact hlin
      _ = ENNReal.ofReal (∫ y, radialNorm y ∂(gaussianPi N)) *
          ENNReal.ofReal (∫ θ, G θ ∂(sphereLaw N)) := by
            rw [hrad_of, hGs_of]
      _ = ENNReal.ofReal
          ((∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(sphereLaw N)) := by
            rw [ENNReal.ofReal_mul hrad_nonneg]
  exact (ENNReal.ofReal_eq_ofReal_iff hmain_nonneg
    (mul_nonneg hrad_nonneg hGsint_nonneg)).mp hEq

/-- For continuous `G` on `ℝᴺ` with `0 < N`,
`E[G(y/‖y‖) ‖y‖] = E‖y‖ · ∫ G dσ` for a standard Gaussian vector `y`. -/
theorem integral_normalizePi_mul_radialNorm_eq
    {N : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) :
    ∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N) =
      (∫ y, radialNorm y ∂(gaussianPi N)) *
        ∫ θ, G θ ∂(sphereLaw N) := by
  let Gp : (Fin N → ℝ) → ℝ := fun θ => max (G θ) 0
  let Gm : (Fin N → ℝ) → ℝ := fun θ => max (-G θ) 0
  have hGp : Continuous Gp := by
    dsimp [Gp]
    fun_prop
  have hGm : Continuous Gm := by
    dsimp [Gm]
    fun_prop
  have hGp_nonneg : ∀ x, 0 ≤ Gp x := by
    intro x
    exact le_max_right _ _
  have hGm_nonneg : ∀ x, 0 ≤ Gm x := by
    intro x
    exact le_max_right _ _
  have hp := integral_normalizePi_mul_radialNorm_of_nonneg hN hGp hGp_nonneg
  have hm := integral_normalizePi_mul_radialNorm_of_nonneg hN hGm hGm_nonneg
  have hGpW := integrable_normalizePi_mul_radialNorm hGp
  have hGmW := integrable_normalizePi_mul_radialNorm hGm
  have hGs := integrable_sphereLaw_continuous hN hG
  have hGps : Integrable Gp (sphereLaw N) := by
    dsimp [Gp]
    exact hGs.pos_part
  have hGms : Integrable Gm (sphereLaw N) := by
    dsimp [Gm]
    exact hGs.neg_part
  have hsplit : ∀ x, G x = Gp x - Gm x := by
    intro x
    dsimp [Gp, Gm]
    by_cases hx : 0 ≤ G x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : G x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hgauss :
      ∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N) =
        ∫ y, Gp (normalizePi y) * radialNorm y ∂(gaussianPi N) -
          ∫ y, Gm (normalizePi y) * radialNorm y ∂(gaussianPi N) := by
    calc
      ∫ y, G (normalizePi y) * radialNorm y ∂(gaussianPi N) =
          ∫ y, (Gp (normalizePi y) * radialNorm y -
            Gm (normalizePi y) * radialNorm y) ∂(gaussianPi N) := by
              congr 1
              funext y
              rw [hsplit]
              ring
      _ = _ := integral_sub hGpW hGmW
  have hsphere :
      ∫ θ, G θ ∂(sphereLaw N) =
        ∫ θ, Gp θ ∂(sphereLaw N) - ∫ θ, Gm θ ∂(sphereLaw N) := by
    calc
      ∫ θ, G θ ∂(sphereLaw N) =
          ∫ θ, (Gp θ - Gm θ) ∂(sphereLaw N) := by
            congr 1
            funext θ
            exact hsplit θ
      _ = _ := integral_sub hGps hGms
  rw [hgauss, hp, hm, hsphere]
  ring

/-- The coordinate one-slab limit in equatorial form: for continuous `G` and `0 < N`, as
`ε → 0⁺`, `ε⁻¹ ∫ 1{|θ_last| ≤ ε} G(θ) dσ(θ)` tends to
`(2/√(2π)) · E‖y‖ · ∫ G d(equatorialLaw N (Fin.last N))`. -/
theorem tendsto_coordinate_slab_integral_equatorialLaw
    {N : ℕ} (hN : 0 < N) {G : (Fin (N + 1) → ℝ) → ℝ}
    (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        (1 / ε) * ∫ θ,
          (if |θ (Fin.last N)| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
        (∫ y, radialNorm y ∂(gaussianPi N)) *
          ∫ θ, G θ ∂(equatorialLaw N (Fin.last N)))) := by
  let H : (Fin N → ℝ) → ℝ :=
    fun θ => G (equatorialEmbedding N (Fin.last N) θ)
  have houter := tendsto_coordinate_slab_integral hN hG
  have hangular := integral_normalizePi_mul_radialNorm_eq hN
    (G := H) (hG.comp (continuous_const.finInsertNth (Fin.last N) continuous_id))
  have hpdf : gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Gaussian.gaussianPDFReal_standard_eq]
    norm_num
  have hangular' :
      ∫ y, H (normalizePi y) * radialNorm y ∂(gaussianPi N) =
        (∫ y, radialNorm y ∂(gaussianPi N)) *
          ∫ θ, H θ ∂(sphereLaw N) := hangular
  have heq :
      ∫ y, 2 * radialNorm y *
          (G (equatorialEmbedding N (Fin.last N) (normalizePi y)) *
            gaussianPDFReal 0 1 0)
          ∂(gaussianPi N) =
        (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(equatorialLaw N (Fin.last N)) := by
    calc
      ∫ y, 2 * radialNorm y *
          (G (equatorialEmbedding N (Fin.last N) (normalizePi y)) *
            gaussianPDFReal 0 1 0)
          ∂(gaussianPi N) =
          ∫ y, (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (H (normalizePi y) * radialNorm y) ∂(gaussianPi N) := by
              congr 1
              funext y
              simp [H, hpdf]
              ring
      _ = (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          ∫ y, H (normalizePi y) * radialNorm y ∂(gaussianPi N) := by
            rw [integral_const_mul]
      _ = (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          ((∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, H θ ∂(sphereLaw N)) := by
            rw [hangular']
      _ = (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(equatorialLaw N (Fin.last N)) := by
            have heq' := integral_equatorialLaw (N := N) (l := Fin.last N)
              G (hG.measurable.aestronglyMeasurable)
            rw [heq']
            simp [H]
            ring
  simpa only [heq] using houter

end
end UniqueGames.EldanMoshkovitz
