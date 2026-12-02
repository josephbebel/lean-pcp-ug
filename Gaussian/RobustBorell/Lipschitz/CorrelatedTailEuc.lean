import Gaussian.RobustBorell.Lipschitz.ConcentrationEuc
import Gaussian.Bivariate.Decomposition
import Gaussian.Isoperimetry.Euclidean.Space

/-!
# Euclidean tail bound for correlated differences

This file proves `DerivativeLowerBound.lipschitz_tail_bound_euc`, the Euclidean (`L²`-metric)
analogue of `Gaussian.RobustBorell.lipschitz_tail_bound` needed in Section 6 of Mossel–Neeman:
if `v` is `L`-Lipschitz for the Euclidean metric and `(X, Y)` are `ρ`-correlated standard
Gaussian vectors, then `P(v X - v Y ≥ L s √(2(1-ρ))) ≤ 1 - Φ(s)` for `s > 0`.

The coordinate model `Fin n → ℝ` carries the `ℓ∞` metric, so the sharp constant `k_t t`
cannot be used directly as a `LipschitzWith` hypothesis there. Instead we work on
`GaussianSpaceEuc n` with the `L²` metric and transport measures using `euclideanToCoord`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

namespace DerivativeLowerBound

/-- The standard Gaussian measure on the coordinate model `Fin n → ℝ`. -/
private abbrev γn (n : ℕ) : Measure (Fin n → ℝ) :=
  coordinateGaussian n

/-- The standard Gaussian measure on the Euclidean model `GaussianSpaceEuc n`. -/
private abbrev γe (n : ℕ) : Measure (GaussianSpaceEuc n) :=
  gaussianMeasureEuc n

/-!
## Median-zero from oddness on `gaussianMeasureEuc`
-/

lemma gaussianMeasureEuc_median_zero_of_odd
    (g : GaussianSpaceEuc n → ℝ) (hg_meas : Measurable g) (hg_odd : ∀ x, g (-x) = -g x) :
    (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | g x ≥ 0} ∧
      (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | g x ≤ 0} := by
  classical
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  let μn : Measure (Fin n → ℝ) := γn n
  let μe : Measure (GaussianSpaceEuc n) := γe n
  have hμe : μe = μn.map e := by
    rfl

  -- Pull back to the coordinate model and use `gaussian_pi_median_zero`.
  let g0 : (Fin n → ℝ) → ℝ := fun x => g (e x)
  have hg0_meas : Measurable g0 := hg_meas.comp e.measurable
  have hg0_odd : ∀ x, g0 (-x) = -g0 x := by
    intro x
    have he_neg : e (-x) = -e x := by
      simp [e, euclideanToCoord]
    calc
      g0 (-x) = g (e (-x)) := rfl
      _ = g (-e x) := by simp [he_neg]
      _ = -g (e x) := hg_odd (e x)
      _ = -g0 x := rfl
  have hmed0 := Gaussian.gaussian_pi_median_zero (n := n) g0 hg0_meas hg0_odd

  have hA_meas_ge : MeasurableSet {x : GaussianSpaceEuc n | g x ≥ 0} := by
    have : MeasurableSet (g ⁻¹' Set.Ici (0 : ℝ)) := hg_meas measurableSet_Ici
    simpa [Set.preimage, Set.mem_Ici] using this
  have hA_meas_le : MeasurableSet {x : GaussianSpaceEuc n | g x ≤ 0} := by
    have : MeasurableSet (g ⁻¹' Set.Iic (0 : ℝ)) := hg_meas measurableSet_Iic
    simpa [Set.preimage, Set.mem_Iic] using this

  have hpre_ge : e ⁻¹' {x : GaussianSpaceEuc n | g x ≥ 0} = {y : Fin n → ℝ | g0 y ≥ 0} := by
    ext y; simp [g0]
  have hpre_le : e ⁻¹' {x : GaussianSpaceEuc n | g x ≤ 0} = {y : Fin n → ℝ | g0 y ≤ 0} := by
    ext y; simp [g0]

  have hμe_ge :
      μe {x : GaussianSpaceEuc n | g x ≥ 0} = μn {y : Fin n → ℝ | g0 y ≥ 0} := by
    simp [hμe, Measure.map_apply e.measurable hA_meas_ge, hpre_ge]
  have hμe_le :
      μe {x : GaussianSpaceEuc n | g x ≤ 0} = μn {y : Fin n → ℝ | g0 y ≤ 0} := by
    simp [hμe, Measure.map_apply e.measurable hA_meas_le, hpre_le]

  refine ⟨?_, ?_⟩
  · simpa [μe, hμe_ge, μn, γn] using hmed0.1
  · simpa [μe, hμe_le, μn, γn] using hmed0.2

/-!
## Euclidean Lipschitz for the shift-difference
-/

lemma lipschitz_shift_diff_euc
    (v : GaussianSpaceEuc n → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v) (z1 : GaussianSpaceEuc n) :
    LipschitzWith ⟨2 * L, by nlinarith [hL]⟩ (fun z2 : GaussianSpaceEuc n => v (z1 + z2) - v (z1 - z2)) := by
  classical
  -- Direct estimate using triangle inequality and Lipschitz of `v`.
  refine LipschitzWith.of_dist_le_mul ?_
  intro z2 z2'
  have h1 :
      dist (v (z1 + z2)) (v (z1 + z2')) ≤ L * dist (z1 + z2) (z1 + z2') :=
    hv_lip.dist_le_mul (z1 + z2) (z1 + z2')
  have h2 :
      dist (v (z1 - z2)) (v (z1 - z2')) ≤ L * dist (z1 - z2) (z1 - z2') :=
    hv_lip.dist_le_mul (z1 - z2) (z1 - z2')
  have hadd : dist (z1 + z2) (z1 + z2') = dist z2 z2' :=
    dist_add_left z1 z2 z2'
  have hsub : dist (z1 - z2) (z1 - z2') = dist z2 z2' :=
    dist_sub_left z1 z2 z2'

  have hdist_sub :
      dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2')) ≤
        dist (v (z1 + z2)) (v (z1 + z2')) + dist (v (z1 - z2)) (v (z1 - z2')) := by
    simpa [sub_eq_add_neg] using
      (dist_sub_sub_le (v (z1 + z2)) (v (z1 - z2)) (v (z1 + z2')) (v (z1 - z2')))

  have hfinal :
      dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2')) ≤
        (2 * L) * dist z2 z2' := by
    calc
      dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2'))
          ≤ dist (v (z1 + z2)) (v (z1 + z2')) + dist (v (z1 - z2)) (v (z1 - z2')) := hdist_sub
      _ ≤ L * dist z2 z2' + L * dist z2 z2' := by
          gcongr <;> (first | simpa [hadd] using h1 | simpa [hsub] using h2)
      _ = (2 * L) * dist z2 z2' := by ring
  convert hfinal using 1
  congr 1

/-- Euclidean Gaussian concentration for the odd shift-difference `z ↦ v(z1+a z) - v(z1-a z)`:
if `v` is `L`-Lipschitz and `a > 0`, the event `v(z1+a z) - v(z1-a z) ≥ 2 L a s` has
probability at most `1 - Φ(s)`. -/
lemma gaussianMeasureEuc_tail_shiftDiff_of_lipschitz
    (v : GaussianSpaceEuc n → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (z1 : GaussianSpaceEuc n) (a : ℝ) (ha : 0 < a)
    (s : ℝ) (hs : 0 < s) :
    (gaussianMeasureEuc n)
        {z : GaussianSpaceEuc n | v (z1 + a • z) - v (z1 - a • z) ≥ (2 * L * a) * s} ≤
      ENNReal.ofReal (1 - stdNormalCDF s) := by
  classical
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  have : IsProbabilityMeasure μ := by
    -- `gaussianMeasureEuc n` is a pushforward of the product Gaussian on `Fin n → ℝ`.
    have : IsProbabilityMeasure (coordinateGaussian n) := by
      simpa [coordinateGaussian] using
        (MeasureTheory.Measure.pi.instIsProbabilityMeasure
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
    have hmap : IsProbabilityMeasure ((coordinateGaussian n).map (euclideanToCoord n)) := by
      infer_instance
    simpa [μ, gaussianMeasureEuc_eq_map] using hmap

  let g : GaussianSpaceEuc n → ℝ := fun z => v (z1 + a • z) - v (z1 - a • z)
  have hg_meas : Measurable g := by
    have hsmul : Continuous (fun z : GaussianSpaceEuc n => a • z) :=
      ContinuousConstSMul.continuous_const_smul a
    have hadd : Measurable fun z : GaussianSpaceEuc n => z1 + a • z :=
      (continuous_const.add hsmul).measurable
    have hsub : Measurable fun z : GaussianSpaceEuc n => z1 - a • z :=
      (continuous_const.sub hsmul).measurable
    have h1 : Measurable fun z : GaussianSpaceEuc n => v (z1 + a • z) := hv_meas.comp hadd
    have h2 : Measurable fun z : GaussianSpaceEuc n => v (z1 - a • z) := hv_meas.comp hsub
    change Measurable
      ((fun z : GaussianSpaceEuc n => v (z1 + a • z)) -
        fun z => v (z1 - a • z))
    exact h1.sub h2
  have hg_odd : ∀ z, g (-z) = -g z := by
    intro z
    simp [g, smul_neg, sub_eq_add_neg, add_comm]
  have hg_med : (1 / 2 : ENNReal) ≤ μ {z | g z ≤ 0} := by
    have hpair := gaussianMeasureEuc_median_zero_of_odd (n := n) g hg_meas hg_odd
    simpa [μ, ge_iff_le] using hpair.2

  have hL2 : 0 < 2 * L := by nlinarith [hL]
  have hg_lip0 : LipschitzWith ⟨2 * L, (by nlinarith [hL] : 0 ≤ 2 * L)⟩
      (fun z : GaussianSpaceEuc n => v (z1 + z) - v (z1 - z)) :=
    lipschitz_shift_diff_euc (n := n) v L hL hv_lip z1
  have hscale : LipschitzWith ‖a‖₊ (fun z : GaussianSpaceEuc n => a • z) :=
    lipschitzWith_smul a
  have hg_lip : LipschitzWith ⟨(2 * L) * a, (by nlinarith [hL.le, ha.le] : 0 ≤ (2 * L) * a)⟩ g := by
    -- Compose shift-diff with the scaling map; then normalize the Lipschitz constant.
    have hcomp : LipschitzWith (⟨2 * L, by nlinarith [hL]⟩ * ‖a‖₊)
        ((fun z : GaussianSpaceEuc n => v (z1 + z) - v (z1 - z)) ∘ fun z => a • z) :=
      LipschitzWith.comp hg_lip0 hscale
    let k0 : NNReal := ⟨2 * L, by nlinarith [hL]⟩
    let ka : NNReal := ⟨a, ha.le⟩
    have ha_norm : ‖a‖₊ = ka := by
      apply NNReal.eq
      change |a| = a
      exact abs_of_pos ha
    have hk : k0 * ka = ⟨(2 * L) * a, by nlinarith [hL.le, ha.le]⟩ := by
      apply NNReal.eq
      change (2 * L) * a = (2 * L) * a
      rfl
    rw [ha_norm, hk] at hcomp
    simpa [g, Function.comp_def] using hcomp

  have hL' : 0 < (2 * L) * a := by nlinarith [hL, ha]
  have hconc :=
    gaussian_concentration_lipschitz_median_zero_euc (n := n) (g := g) ((2 * L) * a) hL'
      hg_meas hg_lip hg_med s hs
  simpa [μ, mul_assoc, mul_left_comm, mul_comm] using hconc

/-!
## Correlated tail bound (`X,Y` with correlation `ρ`)

This is the Euclidean analogue of `Gaussian.RobustBorell.lipschitz_tail_bound`.
-/

private lemma gaussianMeasureEuc_map_smul_ofLp_eq_pi
    (a : ℝ) :
    (gaussianMeasureEuc n).map (fun z : GaussianSpaceEuc n => (a • z).ofLp) =
      (coordinateGaussian n).map (fun x : Fin n → ℝ => a • x) := by
  classical
  -- `gaussianMeasureEuc` is `coordinateGaussian.map toLp`; mapping by `(a•·).ofLp` composes
  -- to `a•·`.
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  let f : GaussianSpaceEuc n → (Fin n → ℝ) := fun z => (a • z).ofLp
  have hμ : gaussianMeasureEuc n = (coordinateGaussian n).map e := by rfl
  have hmeas_f : Measurable f :=
    (WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp (measurable_const_smul a)
  have hmeas_e : Measurable (fun x : Fin n → ℝ => (e x)) := e.measurable
  have hmapmap :
      ((coordinateGaussian n).map e).map f = (coordinateGaussian n).map (f ∘ e) := by
    simp [Measure.map_map hmeas_f hmeas_e]
  have hcomp :
      (fun x : Fin n → ℝ => f (e x)) = fun x : Fin n → ℝ => a • x := by
    funext x
    simp [f, e, euclideanToCoord]
  simpa [hμ, hmapmap, Function.comp, hcomp, f]

private lemma gaussianMeasureZ2_eq_map_gaussianMeasureEuc
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let a : ℝ := Real.sqrt (2 * (1 - ρ)) / 2
    let μ2 : Measure ℝ :=
      ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩
    (gaussianMeasureEuc n).map (fun z : GaussianSpaceEuc n => (a • z).ofLp) =
      (Measure.pi fun _ : Fin n => μ2) := by
  classical
  intro a μ2
  -- First map `gaussianMeasureEuc` back to coordinates, then use the 1D scaling lemma.
  have hmap :
      (gaussianMeasureEuc n).map (fun z : GaussianSpaceEuc n => (a • z).ofLp) =
        (coordinateGaussian n).map (fun x : Fin n → ℝ => a • x) :=
    gaussianMeasureEuc_map_smul_ofLp_eq_pi (n := n) a

  -- Now compute the pushforward of the coordinate product Gaussian under pointwise scaling.
  have ha_sq : a ^ 2 = (1 - ρ) / 2 := by
    have hnonneg : 0 ≤ 2 * (1 - ρ) := by nlinarith [hρ.2.le]
    have :
        (Real.sqrt (2 * (1 - ρ)) / 2) ^ 2 =
          (Real.sqrt (2 * (1 - ρ)) ^ 2) / (2 ^ 2) := by
      simpa using (div_pow (Real.sqrt (2 * (1 - ρ))) 2 2)
    calc
      a ^ 2 = (Real.sqrt (2 * (1 - ρ)) ^ 2) / (2 ^ 2) := by simpa [a] using this
      _ = (Real.sqrt (2 * (1 - ρ)) ^ 2) / 4 := by norm_num
      _ = (2 * (1 - ρ)) / 4 := by rw [Real.sq_sqrt hnonneg]
      _ = (1 - ρ) / 2 := by ring

  have : ∀ i : Fin n, SigmaFinite (((ProbabilityTheory.gaussianReal 0 1).map (a * ·))) := fun _ =>
    by infer_instance
  have h_map :
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
          (fun x : Fin n → ℝ => fun i => a * x i) =
        Measure.pi (fun _ : Fin n => (ProbabilityTheory.gaussianReal 0 1).map (a * ·)) := by
    have h_ae : ∀ _ : Fin n, AEMeasurable (a * ·) (ProbabilityTheory.gaussianReal 0 1) := by
      intro _; exact (measurable_const_mul a).aemeasurable
    simpa using
      (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        (f := fun _ : Fin n => (a * ·)) h_ae)

  have h_oneD :
      (ProbabilityTheory.gaussianReal 0 1).map (a * ·) = μ2 := by
    have hmap1 :
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (a * ·) =
          ProbabilityTheory.gaussianReal (a * 0)
            (NNReal.mk (a ^ 2) (sq_nonneg a) * (1 : NNReal)) := by
      exact ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) a
    have hvar :
        NNReal.mk (a ^ 2) (sq_nonneg a) * (1 : NNReal) =
          (⟨(1 - ρ) / 2, by linarith⟩ : NNReal) := by
      ext
      simp only [NNReal.coe_mk, mul_one]
      exact ha_sq
    simp [μ2, hmap1, hvar]

  have hcoord :
      (coordinateGaussian n).map (fun x : Fin n → ℝ => a • x) = Measure.pi (fun _ : Fin n => μ2) := by
    have hscale : (fun x : Fin n → ℝ => a • x) = fun x : Fin n → ℝ => fun i => a * x i := by
      funext x; ext i; simp [Pi.smul_apply, smul_eq_mul]
    simp [coordinateGaussian, hscale, h_map, h_oneD]

  simpa [hcoord] using hmap

/-- Correlated tail bound in the Euclidean metric: if `x ↦ v x` is `L`-Lipschitz on
`GaussianSpaceEuc n` and `0 < ρ < 1`, then for `ρ`-correlated standard Gaussian vectors `X, Y`
and `s > 0`, `P(v X - v Y ≥ L s √(2(1-ρ))) ≤ 1 - Φ(s)`. -/
theorem lipschitz_tail_bound_euc
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (s : ℝ) (hs : 0 < s) :
    gaussianProbability2 ρ (fun x y => v x - v y ≥ L * s * Real.sqrt (2 * (1 - ρ))) ≤
      1 - stdNormalCDF s := by
  classical
  -- Joint measure on correlated Gaussians.
  let μn : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))

  -- Coordinate projections and Z1/Z2 decomposition.
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  let Z1 : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => ((xy i).1 + (xy i).2) / 2
  let Z2 : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => ((xy i).1 - (xy i).2) / 2

  have h_event_eq :
      {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
        {xy | v (Z1 xy + Z2 xy) - v (Z1 xy - Z2 xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} := by
    ext xy
    have hx : x_coords xy = Z1 xy + Z2 xy := by
      ext i; simp only [x_coords, Z1, Z2, Pi.add_apply]; ring
    have hy : y_coords xy = Z1 xy - Z2 xy := by
      ext i; simp only [y_coords, Z1, Z2, Pi.sub_apply]; ring
    simp [hx, hy]

  -- Linear change of variables per coordinate: (x,y) ↦ ((x+y)/2, (x-y)/2).
  let T : (ℝ × ℝ) → (ℝ × ℝ) := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  let Tpi : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xy i => T (xy i)
  have hTpi_meas : Measurable Tpi := by
    fun_prop

  let F : Set (Fin n → ℝ × ℝ) :=
    {z | v (x_coords z + y_coords z) - v (x_coords z - y_coords z) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
  have hF_meas : MeasurableSet F := by
    have hv_meas : Measurable (fun x : GaussianSpaceEuc n => v x.ofLp) :=
      hv_lip_euc.continuous.measurable
    have hv_meas_coord : Measurable v := by
      let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
      have : Measurable (fun y : Fin n → ℝ => v ((e y).ofLp)) := hv_meas.comp e.measurable
      simpa [e, euclideanToCoord] using this
    have hf_meas : Measurable (fun z : Fin n → ℝ × ℝ =>
        v (x_coords z + y_coords z) - v (x_coords z - y_coords z)) := by
      have hplus : Measurable (fun z : Fin n → ℝ × ℝ => x_coords z + y_coords z) := by
        fun_prop
      have hminus : Measurable (fun z : Fin n → ℝ × ℝ => x_coords z - y_coords z) := by
        fun_prop
      exact (hv_meas_coord.comp hplus).sub (hv_meas_coord.comp hminus)
    simpa [F] using (measurableSet_le measurable_const hf_meas)

  have h_event2_preim :
      {xy | v (Z1 xy + Z2 xy) - v (Z1 xy - Z2 xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
        Tpi ⁻¹' F := by
    ext xy
    have hx : x_coords (Tpi xy) = Z1 xy := by
      ext i; simp [x_coords, Z1, Tpi, T]
    have hy : y_coords (Tpi xy) = Z2 xy := by
      ext i; simp [y_coords, Z2, Tpi, T]
    simp [F, hx, hy]

  -- Pushforward of `μn` under `Tpi`.
  have : ∀ i : Fin n, SigmaFinite ((bivariateGaussian ρ).map T) := fun _ => by infer_instance
  have hμn_map_Tpi :
      μn.map Tpi =
        Measure.pi (fun _ : Fin n => (bivariateGaussian ρ).map T) := by
    have hT_ae : ∀ _ : Fin n, AEMeasurable T (bivariateGaussian ρ) := fun _ =>
      (by fun_prop : Measurable T).aemeasurable
    simpa [μn, Tpi] using
      (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ)
        (f := fun _ : Fin n => T) hT_ae)

  let μ1 : Measure ℝ :=
    ProbabilityTheory.gaussianReal 0 ⟨(1 + ρ) / 2, by linarith⟩
  let μ2 : Measure ℝ :=
    ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩
  let : IsProbabilityMeasure μ1 := by
    dsimp [μ1]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let : IsProbabilityMeasure μ2 := by
    dsimp [μ2]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let : ∀ _ : Fin n, SigmaFinite μ1 := fun _ => inferInstance
  let : ∀ _ : Fin n, SigmaFinite μ2 := fun _ => inferInstance
  have hT_coord : (bivariateGaussian ρ).map T = μ1.prod μ2 := by
    simpa [T, μ1, μ2] using (bivariateGaussian_map_z1z2 (ρ := ρ) hρ)

  let μZ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => μ1.prod μ2)
  have hμZ : μn.map Tpi = μZ := by
    simpa [μZ, hT_coord] using hμn_map_Tpi

  -- Split `μZ` into a product measure on Z₁ and Z₂.
  let μZ1 : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ1)
  let μZ2 : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ2)
  let : IsProbabilityMeasure μZ1 := by
    dsimp [μZ1]
    infer_instance
  let : IsProbabilityMeasure μZ2 := by
    dsimp [μZ2]
    infer_instance
  let eprod := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have h_e : MeasurePreserving eprod μZ (μZ1.prod μZ2) := by
    simpa [μZ, μZ1, μZ2] using
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (μ := fun _ : Fin n => μ1) (ν := fun _ : Fin n => μ2))
  have h_map_e : μZ.map eprod = μZ1.prod μZ2 := h_e.map_eq

  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | v (p.1 + p.2) - v (p.1 - p.2) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
  have hS_meas : MeasurableSet S := by
    have hv_meas : Measurable (fun x : GaussianSpaceEuc n => v x.ofLp) :=
      hv_lip_euc.continuous.measurable
    have hv_meas_coord : Measurable v := by
      let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
      have : Measurable (fun y : Fin n → ℝ => v ((e y).ofLp)) := hv_meas.comp e.measurable
      simpa [e, euclideanToCoord] using this
    have hf_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        v (p.1 + p.2) - v (p.1 - p.2)) := by
      have hplus :
          Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) := by
        fun_prop
      have hminus :
          Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 - p.2) := by
        fun_prop
      exact (hv_meas_coord.comp hplus).sub (hv_meas_coord.comp hminus)
    simpa [S] using (measurableSet_le measurable_const hf_meas)

  have hF_eq : F = eprod ⁻¹' S := by
    ext z
    simp [F, S, eprod, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
      x_coords, y_coords]

  -- Convert the event measure under `μn` to a product measure under `μZ1.prod μZ2`.
  have h_event_measure :
      μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} ≤
        ENNReal.ofReal (1 - stdNormalCDF s) := by
    have h1 :
        μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
          μn (Tpi ⁻¹' F) := by
      have hset :
          {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} = Tpi ⁻¹' F := by
        calc
          {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
              = {xy | v (Z1 xy + Z2 xy) - v (Z1 xy - Z2 xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} :=
                h_event_eq
          _ = Tpi ⁻¹' F := h_event2_preim
      exact congrArg (fun A => μn A) hset
    have h2 : μn (Tpi ⁻¹' F) = (μZ1.prod μZ2) S := by
      have h_map_apply : μn (Tpi ⁻¹' F) = (μn.map Tpi) F := by
        symm
        simpa using (MeasureTheory.Measure.map_apply hTpi_meas hF_meas)
      have h3 : (μn.map Tpi) F = μZ F := by simp [hμZ]
      have h4 : μZ F = (μZ1.prod μZ2) S := by
        have h_map_apply_e : (μZ.map eprod) S = μZ (eprod ⁻¹' S) :=
          MeasureTheory.Measure.map_apply eprod.measurable hS_meas
        have : μZ (eprod ⁻¹' S) = (μZ1.prod μZ2) S := by
          simpa [h_map_e] using h_map_apply_e.symm
        simpa [hF_eq] using this
      simpa [h_map_apply] using (h3.trans h4)

    have h_prod :
        (μZ1.prod μZ2) S = ∫⁻ z1, μZ2 (Prod.mk z1 ⁻¹' S) ∂μZ1 := by
      simpa using (MeasureTheory.Measure.prod_apply (μ := μZ1) (ν := μZ2) hS_meas)

    -- Uniform section bound from Euclidean concentration.
    have h_section : ∀ z1 : Fin n → ℝ, μZ2 (Prod.mk z1 ⁻¹' S) ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
      intro z1
      let a : ℝ := Real.sqrt (2 * (1 - ρ)) / 2
      have ha : 0 < a := by
        have hpos : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
        have hsqrt : 0 < Real.sqrt (2 * (1 - ρ)) := Real.sqrt_pos.2 hpos
        have : (0 : ℝ) < (2 : ℝ) := by norm_num
        exact div_pos hsqrt this
      have hμZ2 :
          (gaussianMeasureEuc n).map (fun z : GaussianSpaceEuc n => (a • z).ofLp) = μZ2 := by
        have := gaussianMeasureZ2_eq_map_gaussianMeasureEuc (n := n) (ρ := ρ) hρ
        simpa [a, μ2, μZ2] using this

      have hsection_set :
          Prod.mk z1 ⁻¹' S =
            {z2 : Fin n → ℝ | v (z1 + z2) - v (z1 - z2) ≥ L * s * Real.sqrt (2 * (1 - ρ))} := by
        ext z2; simp [S]
      have hsection_meas : MeasurableSet (Prod.mk z1 ⁻¹' S) :=
        hS_meas.preimage (measurable_prodMk_left : Measurable (Prod.mk z1))

      let scale : GaussianSpaceEuc n → (Fin n → ℝ) := fun z => (a • z).ofLp
      have hmeas_scale : Measurable scale :=
        (WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp (measurable_const_smul a)
      have hμZ2' : (gaussianMeasureEuc n).map scale = μZ2 := by
        simpa [scale] using hμZ2
      have hmap_apply :
          μZ2 (Prod.mk z1 ⁻¹' S) = (gaussianMeasureEuc n) (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) := by
        have hmap0 : ((gaussianMeasureEuc n).map scale) (Prod.mk z1 ⁻¹' S) =
            (gaussianMeasureEuc n) (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) := by
          simpa using (MeasureTheory.Measure.map_apply (μ := gaussianMeasureEuc n) (f := scale)
            hmeas_scale hsection_meas)
        simpa [hμZ2'] using hmap0

      let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
      have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable
      have htail_euc :
          (gaussianMeasureEuc n)
              {z : GaussianSpaceEuc n |
                vE (WithLp.toLp 2 z1 + a • z) - vE (WithLp.toLp 2 z1 - a • z) ≥ (2 * L * a) * s} ≤
            ENNReal.ofReal (1 - stdNormalCDF s) := by
        -- Euclidean concentration for the shift difference
        simpa [vE, mul_assoc, mul_left_comm, mul_comm] using
          gaussianMeasureEuc_tail_shiftDiff_of_lipschitz (n := n) (v := vE) (L := L) hL hvE_meas
            hv_lip_euc (z1 := WithLp.toLp 2 z1) (a := a) ha s hs

      have h2a : 2 * a = Real.sqrt (2 * (1 - ρ)) := by
        dsimp [a]
        calc
          (2 : ℝ) * (Real.sqrt (2 * (1 - ρ)) / 2) = (2 * Real.sqrt (2 * (1 - ρ))) / 2 := by
            exact (mul_div_assoc (2 : ℝ) (Real.sqrt (2 * (1 - ρ))) (2 : ℝ)).symm
          _ = Real.sqrt (2 * (1 - ρ)) := by
            have h : (2 : ℝ) ≠ 0 := two_ne_zero
            simp [h]
      have hthresh : (2 * L * a) * s = L * s * Real.sqrt (2 * (1 - ρ)) := by
        calc
          (2 * L * a) * s = (L * (2 * a)) * s := by ring
          _ = L * s * Real.sqrt (2 * (1 - ρ)) := by simp [h2a, mul_assoc, mul_left_comm, mul_comm]

      let tailSet1 : Set (GaussianSpaceEuc n) :=
        {z | vE (WithLp.toLp 2 z1 + a • z) - vE (WithLp.toLp 2 z1 - a • z) ≥
          L * s * Real.sqrt (2 * (1 - ρ))}
      let tailSet2 : Set (GaussianSpaceEuc n) :=
        {z | vE (WithLp.toLp 2 z1 + a • z) - vE (WithLp.toLp 2 z1 - a • z) ≥ (2 * L * a) * s}

      have hpre1 : (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) = tailSet1 := by
        ext z
        simp [scale, tailSet1, vE, S, a, sub_eq_add_neg]
      have hpre2 : tailSet2 = tailSet1 := by
        ext z
        simp [tailSet1, tailSet2, hthresh]
      have hpre : (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) = tailSet2 := by
        simpa [hpre2] using hpre1
      simpa [hmap_apply, hpre, tailSet2] using htail_euc

    have hbound :
        (μZ1.prod μZ2) S ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
      -- integrate the uniform section bound
      have hle : (∫⁻ z1, μZ2 (Prod.mk z1 ⁻¹' S) ∂μZ1) ≤
          ∫⁻ _z1, ENNReal.ofReal (1 - stdNormalCDF s) ∂μZ1 := by
        refine MeasureTheory.lintegral_mono (fun z1 => h_section z1)
      have hconst : (∫⁻ _z1, ENNReal.ofReal (1 - stdNormalCDF s) ∂μZ1) =
          ENNReal.ofReal (1 - stdNormalCDF s) := by
        simp
      simpa [h_prod, hconst] using hle

    calc
      μn {xy | L * s * Real.sqrt (2 * (1 - ρ)) ≤ v (x_coords xy) - v (y_coords xy)}
          = (μZ1.prod μZ2) S := by
            have hset :
                {xy | L * s * Real.sqrt (2 * (1 - ρ)) ≤ v (x_coords xy) - v (y_coords xy)} =
                  {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} := by
              ext xy
              rfl
            calc
              μn {xy | L * s * Real.sqrt (2 * (1 - ρ)) ≤ v (x_coords xy) - v (y_coords xy)} =
                  μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} := by
                    exact congrArg (fun A => μn A) hset
              _ = μn (Tpi ⁻¹' F) := h1
              _ = (μZ1.prod μZ2) S := h2
      _ ≤ ENNReal.ofReal (1 - stdNormalCDF s) := hbound

  -- Convert to `gaussianProbability2` (real number).
  have hnonneg : 0 ≤ (1 - stdNormalCDF s : ℝ) := by
    have : stdNormalCDF s ≤ 1 := stdNormalCDF_le_one s
    linarith
  have hprob :
      gaussianProbability2 ρ (fun x y => v x - v y ≥ L * s * Real.sqrt (2 * (1 - ρ))) ≤
        (ENNReal.ofReal (1 - stdNormalCDF s)).toReal := by
    -- `gaussianProbability2` is `μn`-measure in `ℝ`.
    have hne : μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} ≠ ⊤ :=
      MeasureTheory.measure_ne_top _ _
    simpa [gaussianProbability2, μn] using
      (ENNReal.toReal_le_toReal hne (by simp)).2 h_event_measure
  simpa [ENNReal.toReal_ofReal hnonneg] using hprob

end DerivativeLowerBound

end

end Gaussian.RobustBorell
