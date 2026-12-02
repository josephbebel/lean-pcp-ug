import Gaussian.Isoperimetry.Profile
import Gaussian.Isoperimetry.DistanceCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Minkowski-content bound for distance cutoffs

`integral_bobkovIntegrand_distanceCutoff_le_thickening_quotient`: the Bobkov integral of the
distance cutoff `x ↦ max 0 (1 - infDist x A / ε)` is at most
`√(1 + ε²) · (μ(A_ε) - μ(A)) / ε`, where `A_ε` is the `ε`-thickening of `A`. This links Bobkov's
functional inequality to the Gaussian isoperimetric inequality for sets.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open Classical

variable {n : ℕ}

private lemma gaussianIsoProfile_abs_le_one {t : ℝ} :
    |gaussianIsoProfile t| ≤ 1 := by
  have h_nonneg : 0 ≤ gaussianIsoProfile t := gaussianIsoProfile_nonneg t
  rw [abs_of_nonneg h_nonneg]
  by_cases ht_interior : 0 < t ∧ t < 1
  · rw [gaussianIsoProfile_of_mem_Ioo ⟨ht_interior.1, ht_interior.2⟩]
    exact stdNormalPDF_le_one _
  · push Not at ht_interior
    have ht_bdry : t ≤ 0 ∨ 1 ≤ t := by
      rcases le_or_gt t 0 with h | h
      · left; exact h
      · right; exact ht_interior h
    rw [gaussianIsoProfile_eq_zero_of_le ht_bdry]
    norm_num

private lemma eGradNorm_eq_zero_of_eq_one {ε : ℝ} (hε : 0 < ε) {A : Set (GaussianSpaceEuc n)}
    {x : GaussianSpaceEuc n} (hx : distanceCutoff (n := n) ε A x = 1) :
    eGradNorm (distanceCutoff (n := n) ε A) x = 0 := by
  classical
  unfold eGradNorm eGrad
  let g : (Fin n → ℝ) → ℝ := fun y => distanceCutoff (n := n) ε A (WithLp.toLp 2 y)
  have hg_le : ∀ y, g y ≤ 1 := by
    intro y
    simpa [g] using (distanceCutoff_range (n := n) (ε := ε) hε A (WithLp.toLp 2 y)).2
  have hg0 : g x.ofLp = 1 := by
    simpa [g] using hx
  have hgrad0 : ∀ i : Fin n, gradient' g x.ofLp i = 0 := by
    intro i
    let hi : ℝ → ℝ := fun t => g (Function.update x.ofLp i t)
    have hlocal : IsLocalMax hi (x.ofLp i) := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      have ht : hi t ≤ 1 := by simpa [hi] using hg_le (Function.update x.ofLp i t)
      have hx' : hi (x.ofLp i) = 1 := by simpa [hi] using hg0
      simpa [hx'] using ht
    have hderiv : deriv hi (x.ofLp i) = 0 := hlocal.deriv_eq_zero
    -- `gradient` uses the `fderiv` along a coordinate update; on `ℝ → ℝ`, this is `deriv`.
    have hderiv' : deriv (g ∘ fun t => Function.update x.ofLp i t) (x.ofLp i) = 0 := by
      simpa [hi, Function.comp_def] using hderiv
    simp [gradient', hderiv']
  simp [g, hgrad0]

private lemma eGradNorm_eq_zero_of_eq_zero {ε : ℝ} (hε : 0 < ε) {A : Set (GaussianSpaceEuc n)}
    {x : GaussianSpaceEuc n} (hx : distanceCutoff (n := n) ε A x = 0) :
    eGradNorm (distanceCutoff (n := n) ε A) x = 0 := by
  classical
  unfold eGradNorm eGrad
  let g : (Fin n → ℝ) → ℝ := fun y => distanceCutoff (n := n) ε A (WithLp.toLp 2 y)
  have hg_ge : ∀ y, 0 ≤ g y := by
    intro y
    simpa [g] using (distanceCutoff_range (n := n) (ε := ε) hε A (WithLp.toLp 2 y)).1
  have hg0 : g x.ofLp = 0 := by
    simpa [g] using hx
  have hgrad0 : ∀ i : Fin n, gradient' g x.ofLp i = 0 := by
    intro i
    let hi : ℝ → ℝ := fun t => g (Function.update x.ofLp i t)
    have hlocal : IsLocalMin hi (x.ofLp i) := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      have ht : 0 ≤ hi t := by simpa [hi] using hg_ge (Function.update x.ofLp i t)
      have hx' : hi (x.ofLp i) = 0 := by simpa [hi] using hg0
      simpa [hx'] using ht
    have hderiv : deriv hi (x.ofLp i) = 0 := hlocal.deriv_eq_zero
    have hderiv' : deriv (g ∘ fun t => Function.update x.ofLp i t) (x.ofLp i) = 0 := by
      simpa [hi, Function.comp_def] using hderiv
    simp [gradient', hderiv']
  simp [g, hgrad0]

/-- Minkowski-content bound: for measurable `A` and `ε > 0`, the Bobkov integral
`∫ √(I(f)² + ‖∇f‖²) dγₙ` of the distance cutoff `f = distanceCutoff ε A` is at most
`√(1 + ε²) · (γₙ(A_ε) - γₙ(A)) / ε`, where `A_ε = Metric.thickening ε A`. -/
lemma integral_bobkovIntegrand_distanceCutoff_le_thickening_quotient {n : ℕ}
    (A : Set (GaussianSpaceEuc n)) (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    let μ := gaussianMeasureEuc n
    ∫ x, Real.sqrt ((gaussianIsoProfile (distanceCutoff (n := n) ε A x)) ^ 2 +
        (eGradNorm (distanceCutoff (n := n) ε A) x) ^ 2) ∂μ
      ≤ Real.sqrt (1 + ε ^ 2) * (((μ.real (Metric.thickening ε A)) - (μ.real A)) / ε) := by
  classical
  intro μ
  have : MeasureTheory.IsProbabilityMeasure μ := by
    simpa [μ, gaussianMeasureEuc_eq_map] using
      (inferInstance :
        MeasureTheory.IsProbabilityMeasure ((coordinateGaussian n).map (euclideanToCoord n)))
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance

  by_cases hAempty : A = ∅
  · subst hAempty
    have hf1 : ∀ x : GaussianSpaceEuc n, distanceCutoff (n := n) ε (∅ : Set (GaussianSpaceEuc n)) x = 1 := by
      intro x
      simp [distanceCutoff]
    have hgrad0 :
        ∀ x : GaussianSpaceEuc n,
          eGradNorm (distanceCutoff (n := n) ε (∅ : Set (GaussianSpaceEuc n))) x = 0 := by
      intro x
      exact eGradNorm_eq_zero_of_eq_one (n := n) (ε := ε) hε (A := (∅ : Set (GaussianSpaceEuc n)))
        (x := x) (by simp [hf1 x])
    have h0 :
        (fun x : GaussianSpaceEuc n =>
            Real.sqrt ((gaussianIsoProfile (distanceCutoff (n := n) ε (∅ : Set (GaussianSpaceEuc n)) x)) ^ 2 +
              (eGradNorm (distanceCutoff (n := n) ε (∅ : Set (GaussianSpaceEuc n))) x) ^ 2)) =
          fun _ => 0 := by
      funext x
      simp [hf1 x, hgrad0 x, gaussianIsoProfile]
    simp [h0, Metric.thickening_empty]

  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.2 hAempty

  let f : GaussianSpaceEuc n → ℝ := distanceCutoff (n := n) ε A
  let s : Set (GaussianSpaceEuc n) := Metric.thickening ε A \ A
  let C : ℝ := Real.sqrt (1 + (1 / ε) ^ 2)

  have hs : MeasurableSet s := (Metric.isOpen_thickening (δ := ε) (E := A)).measurableSet.diff hA

  have hgrad_ae : ∀ᵐ x ∂μ, eGradNorm f x ≤ 1 / ε := by
    simpa [μ, f] using eGradNorm_ae_le_distanceCutoff (n := n) (ε := ε) hε A

  have hbound_ae :
      (fun x =>
          Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2)) ≤ᶠ[MeasureTheory.ae μ]
        s.indicator (fun _ => C) := by
    filter_upwards [hgrad_ae] with x hxgrad
    by_cases hx : x ∈ s
    · have hI_sq : (gaussianIsoProfile (f x)) ^ 2 ≤ 1 := by
        have hI : |gaussianIsoProfile (f x)| ≤ 1 := gaussianIsoProfile_abs_le_one
        have hI' : (gaussianIsoProfile (f x)) ^ 2 = |gaussianIsoProfile (f x)| ^ 2 := by
          simp [pow_two]
        -- `|I| ≤ 1` implies `|I|^2 ≤ 1^2 = 1`.
        calc (gaussianIsoProfile (f x)) ^ 2
            = |gaussianIsoProfile (f x)| ^ 2 := hI'
          _ ≤ (1 : ℝ) ^ 2 := by
                have : 0 ≤ |gaussianIsoProfile (f x)| := abs_nonneg _
                have : |gaussianIsoProfile (f x)| * |gaussianIsoProfile (f x)| ≤ 1 * 1 :=
                  mul_le_mul hI hI (abs_nonneg _) (by norm_num)
                simpa [pow_two] using this
          _ = 1 := by norm_num
      have hG_sq : (eGradNorm f x) ^ 2 ≤ (1 / ε) ^ 2 := by
        have h0 : 0 ≤ eGradNorm f x := by
          simp [eGradNorm]
        have h1 : 0 ≤ (1 / ε : ℝ) := le_of_lt (one_div_pos.2 hε)
        have : eGradNorm f x * eGradNorm f x ≤ (1 / ε) * (1 / ε) :=
          mul_le_mul hxgrad hxgrad h0 h1
        simpa [pow_two] using this
      have hsum : (gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2 ≤ 1 + (1 / ε) ^ 2 := by
        linarith [hI_sq, hG_sq]
      have hsqrt := Real.sqrt_le_sqrt hsum
      simpa [s, C, hx, Set.indicator_of_mem, f] using hsqrt
    · have hxA_or : x ∈ A ∨ x ∉ Metric.thickening ε A := by
        by_cases hxTh : x ∈ Metric.thickening ε A
        · left
          -- If `x ∈ thickening` and `x ∉ A`, then `x ∈ s`, contradiction.
          by_contra hxA
          exact hx ⟨hxTh, hxA⟩
        · exact Or.inr hxTh
      rcases hxA_or with hxA | hxThick
      · have hf1 : f x = 1 := by simpa [f] using distanceCutoff_eq_one_of_mem (n := n) (A := A) hxA
        have hgrad0 : eGradNorm f x = 0 := by
          simpa [f] using eGradNorm_eq_zero_of_eq_one (n := n) (ε := ε) hε (A := A) (x := x) hf1
        simp [s, C, hx, Set.indicator_of_notMem, f, hf1, hgrad0, gaussianIsoProfile]
      · have hxle : ε ≤ Metric.infDist x A := by
          have : ¬Metric.infDist x A < ε := by
            simpa [Metric.mem_thickening_iff_infDist_lt hAne] using hxThick
          exact le_of_not_gt this
        have hf0 : f x = 0 := by simpa [f] using distanceCutoff_eq_zero_of_le_infDist (n := n) hε hxle
        have hgrad0 : eGradNorm f x = 0 := by
          simpa [f] using eGradNorm_eq_zero_of_eq_zero (n := n) (ε := ε) hε (A := A) (x := x) hf0
        simp [s, C, hx, Set.indicator_of_notMem, f, hf0, hgrad0, gaussianIsoProfile]

  have hnonneg :
      (fun _ : GaussianSpaceEuc n => (0 : ℝ)) ≤ᶠ[MeasureTheory.ae μ]
        (fun x =>
          Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2)) :=
    Filter.Eventually.of_forall (fun _ => by simp)

  have hint_ind : Integrable (fun x => s.indicator (fun _ => C) x) μ :=
    (MeasureTheory.integrable_const C).indicator hs

  have hint_le :=
    MeasureTheory.integral_mono_of_nonneg (μ := μ) hnonneg hint_ind hbound_ae

  have hRHS :
      ∫ x, s.indicator (fun _ => C) x ∂μ = C * μ.real s := by
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      (MeasureTheory.integral_indicator_const (μ := μ) (e := C) hs)

  have hs_subset : A ⊆ Metric.thickening ε A := Metric.self_subset_thickening hε A
  have hμs : μ.real s = μ.real (Metric.thickening ε A) - μ.real A := by
    simpa [s] using
      (MeasureTheory.measureReal_sdiff (μ := μ) hs_subset hA (MeasureTheory.measure_ne_top μ _))

  have hC : C = Real.sqrt (1 + ε ^ 2) / ε := by
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hmul :
        Real.sqrt (1 + (1 / ε) ^ 2) * ε = Real.sqrt (1 + ε ^ 2) := by
      have hpos : 0 ≤ (1 + (1 / ε) ^ 2 : ℝ) := by nlinarith
      have hrad : (1 + (1 / ε) ^ 2) * (ε ^ 2) = 1 + ε ^ 2 := by
        field_simp [hεne]
        ring
      have hεsqrt : Real.sqrt (ε ^ 2) = ε := by
        simp [Real.sqrt_sq_eq_abs, abs_of_pos hε]
      calc
        Real.sqrt (1 + (1 / ε) ^ 2) * ε
            = Real.sqrt (1 + (1 / ε) ^ 2) * Real.sqrt (ε ^ 2) := by
                simp [hεsqrt]
        _ = Real.sqrt ((1 + (1 / ε) ^ 2) * (ε ^ 2)) := by
              simpa using (Real.sqrt_mul hpos (ε ^ 2)).symm
        _ = Real.sqrt (1 + ε ^ 2) := by
              have hrad' : (1 + (ε ^ 2)⁻¹) * (ε ^ 2) = 1 + ε ^ 2 := by
                simpa [one_div, pow_two, div_eq_mul_inv] using hrad
              simp [hrad']
    -- Divide both sides by `ε`.
    simpa [C] using (eq_div_iff hεne).2 hmul

  calc
    ∫ x, Real.sqrt ((gaussianIsoProfile (distanceCutoff (n := n) ε A x)) ^ 2 +
          (eGradNorm (distanceCutoff (n := n) ε A) x) ^ 2) ∂μ
        = ∫ x, Real.sqrt ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2) ∂μ := by
            rfl
    _ ≤ ∫ x, s.indicator (fun _ => C) x ∂μ := hint_le
    _ = (Real.sqrt (1 + ε ^ 2) / ε) * (μ.real (Metric.thickening ε A) - μ.real A) := by
          calc
            ∫ x, s.indicator (fun _ => C) x ∂μ = C * μ.real s := hRHS
            _ = C * (μ.real (Metric.thickening ε A) - μ.real A) := by simp [hμs]
            _ = (Real.sqrt (1 + ε ^ 2) / ε) * (μ.real (Metric.thickening ε A) - μ.real A) := by
                  simp [hC]
    _ = Real.sqrt (1 + ε ^ 2) * ((μ.real (Metric.thickening ε A) - μ.real A) / ε) := by
          field_simp [ne_of_gt hε]

end Gaussian
