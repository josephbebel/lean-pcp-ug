import UniqueGames.EldanMoshkovitz.AnalyticSpecs
import Gaussian.OU.KernelDensity.Basic
import Gaussian.Measure.DensitySimp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weighted radial integration for the degree-three trace

In the analysis of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*,
the degree-three slice trace reduces to `∫ f x * x j * (‖x‖² - n - 2) dγ`. The paper's
zero-homogeneity argument is a weighted polar change of variables: for a `0`-homogeneous `f`,
the radial third moment is `n + 1` times the radial first moment, so the trace is the negative
of the degree-one term `∫ f x * x j dγ`. This file proves that identity,
`integral_coord_dot_gaussian_eq`, for every `0`-homogeneous `f ∈ L²(γ)`, and its degree-two
analogue `integral_zeroHomogeneous_normSq_sub_gaussian_eq_zero`:
`∫ f x * (‖x‖² - n) dγ = 0`.
-/

open UniqueGames.EldanMoshkovitz
open scoped BigOperators InnerProductSpace ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Function WithLp
open Gaussian

noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] [NullSingletonClass μ]

/-- Polar integration for an additive Haar measure, with the radial measure used by Mathlib's
Euclidean polar decomposition. -/
lemma polar_integral_addHaar {h : E → ℝ} (hh : Integrable h μ) :
    ∫ x : E, h x ∂μ =
      ∫ u : Metric.sphere (0 : E) 1,
        ∫ r : Set.Ioi (0 : ℝ), h (r.1 • (u : E))
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
          ∂(Measure.toSphere μ) := by
  let H := homeomorphUnitSphereProd E
  let g : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ :=
    fun z => h (H.symm z : E)
  have hcomp : Integrable (g ∘ H) (Measure.comap (↑) μ) := by
    have hcomp' : g ∘ H = fun x : ({0}ᶜ : Set E) => h (x : E) := by
      funext x
      have hx : (x : E) ≠ 0 := x.property
      have hnorm : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp [g, H, smul_smul, hnorm]
    rw [hcomp']
    exact (integrableOn_iff_comap_subtypeVal
      (μ := μ) (s := ({0}ᶜ : Set E)) (f := h)
      (measurableSet_singleton _).compl).mp hh.integrableOn
  have hg : Integrable g
      ((Measure.toSphere μ).prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (E := E) μ
    exact hmp.integrable_comp_emb H.measurableEmbedding |>.mp hcomp
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (E := E) μ
  have hpolar := hmp.integral_comp H.measurableEmbedding g
  have hleft : (∫ x : E, h x ∂μ) =
      ∫ x : ({0}ᶜ : Set E), h (x : E) ∂(Measure.comap (↑) μ) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl h,
      restrict_compl_singleton]
  have hpolar' :
      (∫ x : ({0}ᶜ : Set E), h (x : E) ∂(Measure.comap (↑) μ)) =
        ∫ z : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), g z ∂
          ((Measure.toSphere μ).prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hpoint : ∀ x : ({0}ᶜ : Set E),
        g (H x) = h (x : E) := by
      intro x
      have hx : (x : E) ≠ 0 := x.property
      have hnorm : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp [g, H, smul_smul, hnorm]
    calc
      (∫ x : ({0}ᶜ : Set E), h (x : E) ∂(Measure.comap (↑) μ)) =
          ∫ x : ({0}ᶜ : Set E), g (H x) ∂(Measure.comap (↑) μ) := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact (hpoint x).symm
      _ = ∫ z : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), g z ∂
          ((Measure.toSphere μ).prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := hpolar
  rw [hleft, hpolar', integral_prod g hg]
  rfl

end MeasureTheory

lemma _root_.UniqueGames.EldanMoshkovitz.gaussian_density_radial (n : ℕ) (x : Fin n → ℝ) :
    ∏ i : Fin n, gaussianPDFReal 0 1 (x i) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-((‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2) / 2)) := by
  simp_rw [gaussianPDFReal_standard_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.exp_sum]
  rw [EuclideanSpace.real_norm_sq_eq]
  congr 2
  simp only []
  rw [Finset.sum_neg_distrib, Finset.sum_div]

lemma _root_.UniqueGames.EldanMoshkovitz.integral_gaussianRadial (q : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-(x ^ 2 / 2)) =
      (1 / 2 : ℝ) ^ (-((q : ℝ) + 1) / 2) * (1 / 2 : ℝ) *
        Real.Gamma (((q : ℝ) + 1) / 2) := by
  convert (integral_rpow_mul_exp_neg_mul_rpow
    (p := (2 : ℝ)) (q := (q : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by
      have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith) (by norm_num)) using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [htwo, Real.rpow_natCast]
    have harg : -(x ^ (2 : ℕ) / ((2 : ℕ) : ℝ)) =
        -(1 / ((2 : ℕ) : ℝ)) * x ^ (2 : ℕ) := by ring
    rw [harg]

lemma _root_.UniqueGames.EldanMoshkovitz.gaussianRadial_gamma_step (a : ℝ) (ha : 0 < a) :
    (1 / 2 : ℝ) ^ (-(a + 1)) * (1 / 2 : ℝ) * Real.Gamma (a + 1) =
      (2 * a) * ((1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) * Real.Gamma a) := by
  rw [Real.Gamma_add_one (ne_of_gt ha)]
  rw [show -(a + 1) = -a + (-1) by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.rpow_neg_one]
  ring

lemma _root_.UniqueGames.EldanMoshkovitz.integral_volumeIoiPow (k : ℕ) (g : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), g r.1 ∂Measure.volumeIoiPow k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k * g x := by
  rw [Measure.volumeIoiPow]
  have hmeas : Measurable
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ k)) := by
    fun_prop
  have htop : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂(Measure.comap (↑) (volume : Measure ℝ)),
      ENNReal.ofReal (r.1 ^ k) < ∞ := by
    filter_upwards [] with r
    exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas htop]
  calc
    (∫ r : Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (r.1 ^ k)).toReal • g r.1
          ∂(Measure.comap (↑) (volume : Measure ℝ))) =
        ∫ x in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (x ^ k)).toReal • g x := by
      change (∫ r : Set.Ioi (0 : ℝ),
          (fun x : ℝ => (ENNReal.ofReal (x ^ k)).toReal • g x) r.1
            ∂(Measure.comap (↑) (volume : Measure ℝ))) = _
      exact integral_subtype_comap (μ := (volume : Measure ℝ))
        (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        (fun x : ℝ => (ENNReal.ofReal (x ^ k)).toReal • g x)
    _ = ∫ x in Set.Ioi (0 : ℝ), x ^ k * g x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change (ENNReal.ofReal (x ^ k)).toReal • g x = x ^ k * g x
      have hx0 : 0 ≤ x := le_of_lt hx
      rw [ENNReal.toReal_ofReal (pow_nonneg hx0 k)]
      simp [smul_eq_mul]

lemma _root_.UniqueGames.EldanMoshkovitz.integral_volumeIoiPow_gaussian_moment {n : ℕ} (hn : 0 < n) :
    ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow (n - 1) =
      (n + 1 : ℝ) *
        ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (1 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1) := by
  calc
    _ = ∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) * (x ^ (3 : ℕ) * Real.exp (-(x ^ 2 / 2))) := by
      exact integral_volumeIoiPow (n - 1)
        (fun x : ℝ => x ^ (3 : ℕ) * Real.exp (-(x ^ 2 / 2)))
    _ = (n + 1 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * (x ^ (1 : ℕ) * Real.exp (-(x ^ 2 / 2))) := by
      calc
        _ = ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n + 2) * Real.exp (-(x ^ 2 / 2)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          change x ^ (n - 1) * (x ^ (3 : ℕ) * Real.exp (-(x ^ 2 / 2))) =
            x ^ (n + 2) * Real.exp (-(x ^ 2 / 2))
          have hpow : n - 1 + 3 = n + 2 := by omega
          calc
            x ^ (n - 1) * (x ^ (3 : ℕ) * Real.exp (-(x ^ 2 / 2))) =
                (x ^ (n - 1) * x ^ (3 : ℕ)) * Real.exp (-(x ^ 2 / 2)) := by ring
            _ = x ^ (n - 1 + 3) * Real.exp (-(x ^ 2 / 2)) := by
              rw [← pow_add]
            _ = x ^ (n + 2) * Real.exp (-(x ^ 2 / 2)) := by rw [hpow]
        _ = (n + 1 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(x ^ 2 / 2)) := by
          rw [integral_gaussianRadial (n + 2), integral_gaussianRadial n]
          have hrec := gaussianRadial_gamma_step (((n : ℝ) + 1) / 2) (by positivity)
          convert hrec using 1 <;> norm_num <;> ring_nf
        _ = (n + 1 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ),
              x ^ (n - 1) * (x ^ (1 : ℕ) * Real.exp (-(x ^ 2 / 2))) := by
          congr 1
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          change x ^ n * Real.exp (-(x ^ 2 / 2)) =
            x ^ (n - 1) * (x ^ (1 : ℕ) * Real.exp (-(x ^ 2 / 2)))
          have hpow : n - 1 + 1 = n := by omega
          calc
            x ^ n * Real.exp (-(x ^ 2 / 2)) =
                (x ^ (n - 1) * x ^ (1 : ℕ)) * Real.exp (-(x ^ 2 / 2)) := by
                  rw [← pow_add, hpow]
            _ = x ^ (n - 1) * (x ^ (1 : ℕ) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ = (n + 1 : ℝ) *
        ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (1 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1) := by
      congr 1
      exact (integral_volumeIoiPow (n - 1)
        (fun x : ℝ => x ^ (1 : ℕ) * Real.exp (-(x ^ 2 / 2)))).symm

lemma _root_.UniqueGames.EldanMoshkovitz.integrable_gaussian_density_of_integrable {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g (_root_.gaussianPi n)) :
    Integrable (fun x => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i)) := by
  have hg' := hg
  change Integrable g (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) at hg'
  rw [Gaussian.Regularization.pi_gaussianReal_eq_withDensity
    (μ := fun _ : Fin n => 0) (v := 1) (by norm_num)] at hg'
  let dens : (Fin n → ℝ) → ℝ≥0∞ :=
    fun x => ∏ i : Fin n, gaussianPDF 0 1 (x i)
  have hmeas : Measurable dens := by
    apply Finset.measurable_prod
    intro i hi
    exact (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  have htop : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), dens x < ∞ := by
    filter_upwards [] with x
    apply ENNReal.prod_lt_top
    intro i hi
    exact gaussianPDF_lt_top
  have hs : Integrable (fun x => (dens x).toReal • g x)
      (volume : Measure (Fin n → ℝ)) := by
    exact (integrable_withDensity_iff_integrable_smul' hmeas htop).1 hg'
  convert hs using 1
  funext x
  simp only [dens, ENNReal.toReal_prod, toReal_gaussianPDF, smul_eq_mul]
  ring

lemma _root_.UniqueGames.EldanMoshkovitz.integral_gaussian_density {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    ∫ x, g x ∂(_root_.gaussianPi n) =
      ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
  change (∫ x, g x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) = _
  exact Gaussian.Regularization.integral_pi_gaussianReal_eq_integral_prod_density
    (μ := fun _ : Fin n => 0) (v := 1) (by norm_num) g

lemma _root_.UniqueGames.EldanMoshkovitz.integral_density_to_euclidean {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : Integrable
      (fun x => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ))) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
          Real.exp (-(‖y‖ ^ 2 / 2))) =
      ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
      Real.exp (-(‖y‖ ^ 2 / 2)))
  have hcomp : G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      (fun x => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i)) := by
    funext x
    dsimp [G]
    rw [← gaussian_density_radial n x]
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hiff :
        Integrable (G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
            (volume : Measure (Fin n → ℝ)) ↔
          Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    apply hiff.mp
    rw [hcomp]
    exact hg
  have hpres := (PiLp.volume_preserving_toLp (Fin n))
  calc
    (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ x : Fin n → ℝ, G ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x) := by
          symm
          exact hpres.integral_comp
            (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding G
    _ = ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
      change ∫ x, (G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ))) x = _
      rw [hcomp]
    _ = _ := by rfl

lemma _root_.UniqueGames.EldanMoshkovitz.integrable_density_to_euclidean {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : Integrable
      (fun x => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ))) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
      Real.exp (-(‖y‖ ^ 2 / 2)))
  have hcomp : G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      (fun x => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i)) := by
    funext x
    dsimp [G]
    rw [← gaussian_density_radial n x]
  have hiff :
      Integrable (G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
          (volume : Measure (Fin n → ℝ)) ↔
        Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
  apply hiff.mp
  rw [hcomp]
  exact hg

namespace UniqueGames.EldanMoshkovitz

/-- For `n > 0`, a `0`-homogeneous `f ∈ L²(γⁿ)` and a coordinate `j`,
`∫ f x * x_j * ‖x‖² dγ = (n + 1) ∫ f x * x_j dγ`. -/
theorem integral_coord_dot_gaussian_eq (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (j : Fin n) :
    ∫ x, f x * x j * (x ⬝ᵥ x) ∂(_root_.gaussianPi n) =
      (n + 1 : ℝ) * ∫ x, f x * x j ∂(_root_.gaussianPi n) := by
  let g1 : (Fin n → ℝ) → ℝ := fun x => f x * x j
  let g3 : (Fin n → ℝ) → ℝ := fun x => f x * x j * (x ⬝ᵥ x)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change (∫ x, g3 x ∂(_root_.gaussianPi n)) =
    (n + 1 : ℝ) * ∫ x, g1 x ∂(_root_.gaussianPi n)
  have hcoord : MemLp (fun x : Fin n → ℝ => x j) 2 (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ := MvPolynomial.X j
    have hp := EldanMoshkovitz.memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, EldanMoshkovitz.mvEval]
  have hcoordDot : MemLp (fun x : Fin n → ℝ => x j * (x ⬝ᵥ x)) 2
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.X j * ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.X i
    have hp := EldanMoshkovitz.memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, EldanMoshkovitz.mvEval, dotProduct]
  have h1int : Integrable g1 (_root_.gaussianPi n) := by
    dsimp [g1]
    exact hf.integrable_mul hcoord
  have h3int : Integrable g3 (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hcoordDot).congr
    filter_upwards [] with x
    dsimp [g3]
    ring
  have hgd1 := integrable_gaussian_density_of_integrable h1int
  have hgd3 := integrable_gaussian_density_of_integrable h3int
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let G1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g1 y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  let G3 : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g3 y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hG1 : Integrable G1 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g1 y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    exact integrable_density_to_euclidean (g := g1) hgd1
  have hG3 : Integrable G3 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g3 y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    exact integrable_density_to_euclidean (g := g3) hgd3
  have h1e :
      (∫ y : EuclideanSpace ℝ (Fin n), G1 y) =
        ∫ x, g1 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g1 y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g1) hgd1
  have h3e :
      (∫ y : EuclideanSpace ℝ (Fin n), G3 y) =
        ∫ x, g3 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g3 y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g3) hgd3
  have hpol1 :
      (∫ y : EuclideanSpace ℝ (Fin n), G1 y) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using
      (polar_integral_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG1)
  have hpol3 :
      (∫ y : EuclideanSpace ℝ (Fin n), G3 y) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G3 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using
      (polar_integral_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG3)
  have hinner (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (∫ r : Set.Ioi (0 : ℝ), G3 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
          ∂Measure.volumeIoiPow (n - 1)) =
        (n + 1 : ℝ) *
          ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1) := by
    let a : ℝ := f u.1.ofLp * u.1.ofLp j
    have hrad1 (r : Set.Ioi (0 : ℝ)) :
        G1 (r.1 • (u : EuclideanSpace ℝ (Fin n))) =
          a * (C * (r.1 * Real.exp (-(r.1 ^ 2 / 2)))) := by
      dsimp [G1, g1, a]
      rw [hhom r.1 r.2 u.1.ofLp]
      have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu]
      ring_nf
    have hrad3 (r : Set.Ioi (0 : ℝ)) :
        G3 (r.1 • (u : EuclideanSpace ℝ (Fin n))) =
          a * (C * (r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2)))) := by
      dsimp [G3, g3, a]
      rw [hhom r.1 r.2 u.1.ofLp]
      have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      have hdu : u.1.ofLp ⬝ᵥ u.1.ofLp = 1 := by
        calc
          u.1.ofLp ⬝ᵥ u.1.ofLp = ∑ i : Fin n, u.1.ofLp i ^ 2 := by
                simp only [dotProduct]
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
          _ = 1 := by rw [hu]; norm_num
      have hdot :
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) = r.1 ^ 2 := by
        calc
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) =
              r.1 • (u.1.ofLp ⬝ᵥ (r.1 • u.1.ofLp)) := by
                rw [smul_dotProduct]
          _ = r.1 • (r.1 • (u.1.ofLp ⬝ᵥ u.1.ofLp)) := by
                rw [dotProduct_smul]
          _ = r.1 ^ 2 := by
                rw [hdu]
                simp [smul_eq_mul, pow_two]
      rw [hdot, norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu]
      ring_nf
    have hfac1 :
        (∫ r : Set.Ioi (0 : ℝ),
            a * (C * (r.1 * Real.exp (-(r.1 ^ 2 / 2))))
              ∂Measure.volumeIoiPow (n - 1)) =
          (a * C) *
            ∫ r : Set.Ioi (0 : ℝ), r.1 * Real.exp (-(r.1 ^ 2 / 2))
                ∂Measure.volumeIoiPow (n - 1) := by
      calc
        _ = ∫ r : Set.Ioi (0 : ℝ),
            (a * C) * (r.1 * Real.exp (-(r.1 ^ 2 / 2)))
              ∂Measure.volumeIoiPow (n - 1) := by
          apply integral_congr_ae
          filter_upwards [] with r
          ring
        _ = _ := integral_const_mul (a * C)
          (fun r : Set.Ioi (0 : ℝ) => r.1 * Real.exp (-(r.1 ^ 2 / 2)))
    have hfac3 :
        (∫ r : Set.Ioi (0 : ℝ),
            a * (C * (r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))))
              ∂Measure.volumeIoiPow (n - 1)) =
          (a * C) *
            ∫ r : Set.Ioi (0 : ℝ),
              r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
                ∂Measure.volumeIoiPow (n - 1) := by
      calc
        _ = ∫ r : Set.Ioi (0 : ℝ),
            (a * C) * (r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2)))
              ∂Measure.volumeIoiPow (n - 1) := by
          apply integral_congr_ae
          filter_upwards [] with r
          ring
        _ = _ := integral_const_mul (a * C)
          (fun r : Set.Ioi (0 : ℝ) =>
            r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2)))
    calc
      (∫ r : Set.Ioi (0 : ℝ), G3 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
          ∂Measure.volumeIoiPow (n - 1)) =
          ∫ r : Set.Ioi (0 : ℝ),
            a * (C * (r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))))
              ∂Measure.volumeIoiPow (n - 1) := by
                apply integral_congr_ae
                filter_upwards [] with r
                exact hrad3 r
      _ = (a * C) *
          ∫ r : Set.Ioi (0 : ℝ),
            r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
              ∂Measure.volumeIoiPow (n - 1) := hfac3
      _ = (a * C) * ((n + 1 : ℝ) *
          ∫ r : Set.Ioi (0 : ℝ), r.1 * Real.exp (-(r.1 ^ 2 / 2))
              ∂Measure.volumeIoiPow (n - 1)) := by
                rw [integral_volumeIoiPow_gaussian_moment hn]
                simp only [pow_one]
      _ = (n + 1 : ℝ) * ((a * C) *
          ∫ r : Set.Ioi (0 : ℝ), r.1 * Real.exp (-(r.1 ^ 2 / 2))
              ∂Measure.volumeIoiPow (n - 1)) := by ring
      _ = (n + 1 : ℝ) *
          ∫ r : Set.Ioi (0 : ℝ),
            a * (C * (r.1 * Real.exp (-(r.1 ^ 2 / 2))))
              ∂Measure.volumeIoiPow (n - 1) := by rw [hfac1]
      _ = (n + 1 : ℝ) *
          ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1) := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with r
              exact (hrad1 r).symm
  have houter :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G3 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        (n + 1 : ℝ) *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
              ∂Measure.volumeIoiPow (n - 1)
              ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    calc
      _ = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (n + 1 : ℝ) *
            ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
              ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
              apply integral_congr_ae
              filter_upwards [] with u
              exact hinner u
      _ = _ := integral_const_mul (n + 1 : ℝ)
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1))
  calc
    (∫ x, g3 x ∂(_root_.gaussianPi n)) =
        ∫ x, g3 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
      integral_gaussian_density g3
    _ = ∫ y : EuclideanSpace ℝ (Fin n), G3 y := h3e.symm
    _ = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ r : Set.Ioi (0 : ℝ), G3 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
          ∂Measure.volumeIoiPow (n - 1)
          ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := hpol3
    _ = (n + 1 : ℝ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G1 (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := houter
    _ = (n + 1 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin n), G1 y := by rw [hpol1]
    _ = (n + 1 : ℝ) *
        ∫ x, g1 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by rw [h1e]
    _ = (n + 1 : ℝ) * ∫ x, g1 x ∂(_root_.gaussianPi n) := by
      rw [integral_gaussian_density g1]

lemma integrable_gaussian_radial_pow {n q : ℕ} :
    Integrable (fun r : Set.Ioi (0 : ℝ) =>
      r.1 ^ q * Real.exp (-(r.1 ^ 2 / 2)))
      (Measure.volumeIoiPow (n - 1)) := by
  rw [Measure.volumeIoiPow]
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (r.1 ^ (n - 1))) := by fun_prop
  have htop : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂(Measure.comap (↑) (volume : Measure ℝ)),
      ENNReal.ofReal (r.1 ^ (n - 1)) < (⊤ : ENNReal) := by
    filter_upwards [] with r
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop]
  have hbase : IntegrableOn (fun x : ℝ =>
      x ^ ((q + (n - 1) : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by
      have hq : 0 ≤ ((q + (n - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have hbase' := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hbase
  apply hbase'.congr
  filter_upwards [] with r
  change r.1 ^ ((q + (n - 1) : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * r.1 ^ 2) =
    (ENNReal.ofReal (r.1 ^ (n - 1))).toReal •
      (r.1 ^ q * Real.exp (-(r.1 ^ 2 / 2)))
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _)]
  simp only [smul_eq_mul]
  rw [Real.rpow_natCast]
  have hpow : q + (n - 1) = (n - 1) + q := by omega
  rw [hpow, pow_add]
  ring_nf

/-- For `n > 0` and a `0`-homogeneous `f ∈ L²(γⁿ)`, `∫ f x * (‖x‖² - n) dγ = 0`. This is the
degree-two analogue of `integral_coord_dot_gaussian_eq`, and gives the cancellation in the
diagonal part of the restricted quadratic Hermite coefficient. -/
theorem integral_zeroHomogeneous_normSq_sub_gaussian_eq_zero (n : ℕ) (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫ x, f x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n) = 0 := by
  let p : MvPolynomial (Fin n) ℝ :=
    (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.X i) - MvPolynomial.C (n : ℝ)
  have hp : MemLp (mvEval p) 2 (_root_.gaussianPi n) := memLp_mvEval p
  have hpoly : MemLp (fun x : Fin n → ℝ => (x ⬝ᵥ x) - (n : ℝ)) 2
      (_root_.gaussianPi n) := by
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
  let g : (Fin n → ℝ) → ℝ := fun x => f x * ((x ⬝ᵥ x) - (n : ℝ))
  have hg : Integrable g (_root_.gaussianPi n) := by
    dsimp [g]
    exact hf.integrable_mul hpoly
  have hgd := integrable_gaussian_density_of_integrable hg
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    exact integrable_density_to_euclidean (g := g) hgd
  have hgauss :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g) hgd
  have hpolar :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using
      (polar_integral_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG)
  have hradial :
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)) = 0 := by
    intro u
    let a : ℝ := f u.1.ofLp
    have hrad (r : Set.Ioi (0 : ℝ)) :
        G (r.1 • (u : EuclideanSpace ℝ (Fin n))) =
          a * (C * ((r.1 ^ (2 : ℕ) - (n : ℝ)) *
            Real.exp (-(r.1 ^ 2 / 2)))) := by
      dsimp [G, g, a]
      rw [hhom r.1 r.2 u.1.ofLp]
      have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      have hdu : u.1.ofLp ⬝ᵥ u.1.ofLp = 1 := by
        calc
          u.1.ofLp ⬝ᵥ u.1.ofLp = ∑ i : Fin n, u.1.ofLp i ^ 2 := by
            simp only [dotProduct]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
          _ = 1 := by rw [hu]; norm_num
      have hdot :
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) = r.1 ^ 2 := by
        calc
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) =
              r.1 • (u.1.ofLp ⬝ᵥ (r.1 • u.1.ofLp)) := by
                rw [smul_dotProduct]
          _ = r.1 • (r.1 • (u.1.ofLp ⬝ᵥ u.1.ofLp)) := by
                rw [dotProduct_smul]
          _ = r.1 ^ 2 := by
                rw [hdu]
                simp [smul_eq_mul, pow_two]
      rw [hdot, norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu]
      ring_nf
    rw [show (fun r : Set.Ioi (0 : ℝ) => G (r.1 • (u : EuclideanSpace ℝ (Fin n)))) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * (C * ((r.1 ^ (2 : ℕ) - (n : ℝ)) *
            Real.exp (-(r.1 ^ 2 / 2))))) by
      funext r
      exact hrad r]
    rw [show (fun r : Set.Ioi (0 : ℝ) =>
        a * (C * ((r.1 ^ (2 : ℕ) - (n : ℝ)) *
          Real.exp (-(r.1 ^ 2 / 2)))) ) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * C * (r.1 ^ (2 : ℕ) * Real.exp (-(r.1 ^ 2 / 2)) -
            (n : ℝ) * Real.exp (-(r.1 ^ 2 / 2)))) by
      funext r
      ring]
    rw [integral_const_mul]
    have h2 := integrable_gaussian_radial_pow (n := n) (q := 2)
    have h0 := integrable_gaussian_radial_pow (n := n) (q := 0)
    have h0n : Integrable (fun r : Set.Ioi (0 : ℝ) =>
        (n : ℝ) * Real.exp (-(r.1 ^ 2 / 2)))
        (Measure.volumeIoiPow (n - 1)) := by
      convert h0.const_mul (n : ℝ) using 1; simp
    rw [integral_sub h2 h0n]
    · rw [integral_const_mul]
      have hmoment :
          ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (2 : ℕ) *
              Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) =
            (n : ℝ) * ∫ r : Set.Ioi (0 : ℝ),
              Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) := by
        calc
          _ = ∫ x in Set.Ioi (0 : ℝ),
              x ^ (n - 1) * (x ^ (2 : ℕ) * Real.exp (-(x ^ 2 / 2))) :=
            integral_volumeIoiPow (n - 1)
              (fun x : ℝ => x ^ (2 : ℕ) * Real.exp (-(x ^ 2 / 2)))
          _ = ∫ x in Set.Ioi (0 : ℝ),
              x ^ (n + 1) * Real.exp (-(x ^ 2 / 2)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            have hpow : n - 1 + 2 = n + 1 := by omega
            calc
              x ^ (n - 1) * (x ^ (2 : ℕ) * Real.exp (-(x ^ 2 / 2))) =
                x ^ (n - 1 + 2) * Real.exp (-(x ^ 2 / 2)) := by
                  rw [← mul_assoc, ← pow_add]
              _ = x ^ (n + 1) * Real.exp (-(x ^ 2 / 2)) := by rw [hpow]
          _ = (n : ℝ) * ∫ x in Set.Ioi (0 : ℝ),
              x ^ (n - 1) * Real.exp (-(x ^ 2 / 2)) := by
            rw [integral_gaussianRadial (n + 1), integral_gaussianRadial (n - 1)]
            have hrec := gaussianRadial_gamma_step ((n : ℝ) / 2) (by positivity)
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (R := ℝ) (m := 1) (n := n) (by omega)]
              norm_num
            have hleft : -(((n + 1 : ℕ) : ℝ) + 1) / 2 =
                -((n : ℝ) / 2 + 1) := by
              norm_num
              ring
            have hleftGamma : (((n + 1 : ℕ) : ℝ) + 1) / 2 =
                (n : ℝ) / 2 + 1 := by
              norm_num
              ring
            have hright : -(((n - 1 : ℕ) : ℝ) + 1) / 2 =
                -(n : ℝ) / 2 := by
              rw [hcast]
              ring
            have hrightGamma : (((n - 1 : ℕ) : ℝ) + 1) / 2 =
                (n : ℝ) / 2 := by
              rw [hcast]
              ring
            rw [hleft, hleftGamma, hright, hrightGamma]
            convert hrec using 1; ring_nf
          _ = (n : ℝ) * ∫ r : Set.Ioi (0 : ℝ),
              Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) := by
            congr 1
            exact (integral_volumeIoiPow (n - 1)
              (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))).symm
      rw [hmoment]
      ring
  have hzeroE : (∫ y : EuclideanSpace ℝ (Fin n), G y) = 0 := by
    rw [hpolar]
    rw [integral_congr_ae (Filter.Eventually.of_forall hradial)]
    simp
  calc
    ∫ x, f x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n) =
        ∫ x, g x ∂(_root_.gaussianPi n) := by rfl
    _ = ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
      integral_gaussian_density g
    _ = ∫ y : EuclideanSpace ℝ (Fin n), G y := hgauss.symm
    _ = 0 := hzeroE

end UniqueGames.EldanMoshkovitz
