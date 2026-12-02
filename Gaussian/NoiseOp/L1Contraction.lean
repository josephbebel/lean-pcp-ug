import Gaussian.Measure.Mean
import Gaussian.NoiseOp.Basic
import Gaussian.Linear.Combination

/-!
# `L¹` contraction of the Gaussian noise operator

`E|U_ρ f - U_ρ g| ≤ E|f - g|` under the standard Gaussian, for `ρ² ≤ 1`: Jensen's inequality
inside the noise integral, followed by the fact that `(x, z) ↦ ρx + √(1-ρ²)z` pushes
`γⁿ ⊗ γⁿ` forward to `γⁿ`.
-/

namespace Gaussian
/-- **`L¹` contraction of the noise operator.** For `ρ² ≤ 1` and bounded measurable `f, g`,
  `E_X[|U_ρ f(X) - U_ρ g(X)|] ≤ E_Y[|f(Y) - g(Y)|]`.

The proof applies `|∫ h| ≤ ∫ |h|` to each inner noise integral, integrates over `x`, and uses that
`ρX + √(1-ρ²)Z ~ γⁿ` for independent `X, Z ~ γⁿ`. -/
lemma gaussianNoiseOp_contraction_L1 (n : ℕ) (ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hρ_sq : ρ^2 ≤ 1)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hg_bdd : ∃ M, ∀ x, |g x| ≤ M) :
    _root_.gaussianMean n (fun x => |gaussianNoiseOp n ρ f x - gaussianNoiseOp n ρ g x|) ≤
    _root_.gaussianMean n (fun x => |f x - g x|) := by
  set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn

  let T : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) := fun x z i => ρ * x i + Real.sqrt (1 - ρ^2) * z i

  have hT_meas : ∀ x, Measurable (T x) := fun x =>
    Measurable.of_eval (fun i =>
      (measurable_const.mul measurable_const).add
      (measurable_const.mul (measurable_pi_apply i)))

  unfold _root_.gaussianMean gaussianNoiseOp

  -- Pointwise in `x`: `|∫ f(T x z) dz - ∫ g(T x z) dz| ≤ ∫ |f(T x z) - g(T x z)| dz`.
  have h_pointwise : ∀ x : Fin n → ℝ, |∫ (z : Fin n → ℝ), f (T x z) ∂γn -
      ∫ (z : Fin n → ℝ), g (T x z) ∂γn| ≤
      ∫ (z : Fin n → ℝ), |f (T x z) - g (T x z)| ∂γn := by
    intro x
    obtain ⟨Mf, hMf⟩ := hf_bdd
    obtain ⟨Mg, hMg⟩ := hg_bdd
    have hfT_int : MeasureTheory.Integrable (fun z => f (T x z)) γn := by
      apply MeasureTheory.Integrable.of_bound (hf_meas.comp (hT_meas x)).aestronglyMeasurable Mf
      apply Filter.Eventually.of_forall
      intro z
      simp only [Real.norm_eq_abs]
      exact hMf _
    have hgT_int : MeasureTheory.Integrable (fun z => g (T x z)) γn := by
      apply MeasureTheory.Integrable.of_bound (hg_meas.comp (hT_meas x)).aestronglyMeasurable Mg
      apply Filter.Eventually.of_forall
      intro z
      simp only [Real.norm_eq_abs]
      exact hMg _
    rw [← MeasureTheory.integral_sub hfT_int hgT_int]
    have h := MeasureTheory.norm_integral_le_integral_norm (f := fun z : Fin n → ℝ => f (T x z) - g (T x z)) (μ := γn)
    simp only [Real.norm_eq_abs] at h ⊢
    exact h

  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have hMfg : ∀ y, |f y - g y| ≤ Mf + Mg := fun y =>
    calc |f y - g y| ≤ |f y - 0| + |0 - g y| := abs_sub_le _ _ _
      _ = |f y| + |g y| := by simp only [sub_zero, zero_sub, abs_neg]
      _ ≤ Mf + Mg := add_le_add (hMf y) (hMg y)

  let h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xz => |f (T xz.1 xz.2) - g (T xz.1 xz.2)|

  have hh_meas : Measurable h := by
    have hsub : Measurable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
        f (T xz.1 xz.2) - g (T xz.1 xz.2)) := by
      apply Measurable.sub
      · exact hf_meas.comp (Measurable.of_eval (fun i =>
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))))
      · exact hg_meas.comp (Measurable.of_eval (fun i =>
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))))
    simpa [h, Real.norm_eq_abs] using hsub.norm

  have hh_int : MeasureTheory.Integrable h (γn.prod γn) :=
    MeasureTheory.Integrable.of_bound hh_meas.aestronglyMeasurable (Mf + Mg)
      (Filter.Eventually.of_forall fun ⟨x, z⟩ => by
        simp only [Real.norm_eq_abs, h, abs_abs]
        exact hMfg _)

  -- Integrate the pointwise bound over `x`.
  have h_outer_le : ∫ (x : Fin n → ℝ), |∫ (z : Fin n → ℝ), f (T x z) ∂γn -
      ∫ (z : Fin n → ℝ), g (T x z) ∂γn| ∂γn ≤
      ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ), |f (T x z) - g (T x z)| ∂γn ∂γn := by
    apply MeasureTheory.integral_mono_of_nonneg
    · apply Filter.Eventually.of_forall; intro x; exact abs_nonneg _
    · -- The right side is integrable in `x`, by Fubini.
      have h2 := (MeasureTheory.integrable_prod_iff hh_meas.aestronglyMeasurable).mp hh_int
      have h2' : MeasureTheory.Integrable (fun x => ∫ (z : Fin n → ℝ), |f (T x z) - g (T x z)| ∂γn) γn := by
        convert h2.2 using 1
        ext x
        apply MeasureTheory.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        simp only [h, Real.norm_eq_abs, abs_abs]
      exact h2'
    · exact Filter.Eventually.of_forall h_pointwise

  -- Fubini: the iterated integral is the integral over `γⁿ × γⁿ`.
  have h_fubini : ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ), |f (T x z) - g (T x z)| ∂γn ∂γn =
      ∫ (xz : (Fin n → ℝ) × (Fin n → ℝ)), h xz ∂(γn.prod γn) := by
    symm
    exact MeasureTheory.integral_prod h hh_int

  -- Change of variables: `(x, z) ↦ ρx + √(1-ρ²)z` pushes `γⁿ × γⁿ` forward to `γⁿ`.
  have h_change : ∫ (xz : (Fin n → ℝ) × (Fin n → ℝ)), h xz ∂(γn.prod γn) =
      ∫ (y : Fin n → ℝ), |f y - g y| ∂γn := by
    let Tmap : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun xz i => ρ * xz.1 i + Real.sqrt (1 - ρ^2) * xz.2 i
    have h_eq : ∀ xz, h xz = |f (Tmap xz) - g (Tmap xz)| := fun xz => rfl
    have hTmap_meas : Measurable Tmap := Measurable.of_eval (fun i =>
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
    -- Coordinatewise, `(x, z) ↦ ρx + √(1-ρ²)z` takes `γ × γ` to `γ`
    -- (`gaussianReal_linear_combination`), and `γⁿ × γⁿ` corresponds to `∏ᵢ (γ × γ)` under
    -- `MeasurableEquiv.arrowProdEquivProdArrow`.
    have hmeas_fg : Measurable (fun y => |f y - g y|) := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hf_meas.sub hg_meas).norm
    have h_measure_eq : (γn.prod γn).map Tmap = γn := by
      let γ := ProbabilityTheory.gaussianReal 0 1
      let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
      let L : ℝ × ℝ → ℝ := fun ab => ρ * ab.1 + Real.sqrt (1 - ρ^2) * ab.2
      have hL_meas : Measurable L := (measurable_const.mul measurable_fst).add
          (measurable_const.mul measurable_snd)
      have hE_mp : MeasureTheory.MeasurePreserving E
          (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)) (γn.prod γn) :=
        MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
          (fun _ => γ) (fun _ => γ)
      have hL_preserve : ∀ i : Fin n, (γ.prod γ).map L = γ := fun _ =>
        gaussianReal_linear_combination ρ hρ_sq
      have hTmap_factor : Tmap = (fun xz : Fin n → ℝ × ℝ => fun i => L (xz i)) ∘ E.symm := by
        ext ⟨x, z⟩ i
        -- `E.symm (x, z) i = (x i, z i)` by definition of `arrowProdEquivProdArrow`.
        simp only [E, L, Tmap, Function.comp_apply]
        rfl
      rw [hTmap_factor]
      let Lpi : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xz i => L (xz i)
      have hLpi_eq : (fun xz : Fin n → ℝ × ℝ => fun i => L (xz i)) = Lpi := rfl
      rw [hLpi_eq]
      have hE_symm_mp : MeasureTheory.MeasurePreserving E.symm (γn.prod γn)
          (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)) := hE_mp.symm E
      have hLpi_meas : Measurable Lpi := Measurable.of_eval (fun i => hL_meas.comp (measurable_pi_apply i))
      calc (γn.prod γn).map (Lpi ∘ E.symm)
          = ((γn.prod γn).map E.symm).map Lpi := by
              rw [MeasureTheory.Measure.map_map hLpi_meas E.symm.measurable]
        _ = (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)).map Lpi := by
              rw [hE_symm_mp.map_eq]
        _ = MeasureTheory.Measure.pi (fun i : Fin n => (γ.prod γ).map L) := by
              rw [MeasureTheory.Measure.pi_map_pi (fun i => hL_meas.aemeasurable)]
        _ = MeasureTheory.Measure.pi (fun _ : Fin n => γ) := by
              congr 1; funext i; exact hL_preserve i
        _ = γn := rfl
    calc ∫ (xz : (Fin n → ℝ) × (Fin n → ℝ)), h xz ∂(γn.prod γn)
        = ∫ (xz : (Fin n → ℝ) × (Fin n → ℝ)), |f (Tmap xz) - g (Tmap xz)| ∂(γn.prod γn) := rfl
      _ = ∫ (y : Fin n → ℝ), |f y - g y| ∂((γn.prod γn).map Tmap) :=
          (MeasureTheory.integral_map hTmap_meas.aemeasurable hmeas_fg.aestronglyMeasurable).symm
      _ = ∫ (y : Fin n → ℝ), |f y - g y| ∂γn := by rw [h_measure_eq]

  calc ∫ (x : Fin n → ℝ), |∫ (z : Fin n → ℝ), f (T x z) ∂γn -
        ∫ (z : Fin n → ℝ), g (T x z) ∂γn| ∂γn
      ≤ ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ), |f (T x z) - g (T x z)| ∂γn ∂γn := h_outer_le
    _ = ∫ (xz : (Fin n → ℝ) × (Fin n → ℝ)), h xz ∂(γn.prod γn) := h_fubini
    _ = ∫ (y : Fin n → ℝ), |f y - g y| ∂γn := h_change
end Gaussian
