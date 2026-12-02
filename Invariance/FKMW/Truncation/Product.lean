import Invariance.FKMW.Truncation.LipschitzError
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Lipschitz.ToSmooth
import Gaussian.Measure.Mean
import Gaussian.Measure.Basic
open Finset

/-!
# Truncation errors for the product cutoff expectations

These lemmas are the two-variable analogues of
`abs_avg_centeredAtZero_sub_avg_truncate_le` and its Gaussian twin
`abs_gaussianMeanP_centeredAtZero_sub_gaussianMeanP_truncate_le`,
with an extra cutoff factor `triBump σ (S)` (bounded by `1`).

In the last step of the proof of the invariance principle on the slice (Filmus–Kindler–Mossel–
Wimmer, CCC 2016) they remove an unbounded Lipschitz test `ψ` from the numerator term
`E[ψ(f) * triBump σ(S)]` by truncating `ψ` at height `M`: the error is at most
`(C^2 / M) E[f^2]`, on the `p`-biased cube and under the Gaussian measure.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice

open CutoffBump StandardizedWeight

variable {n r : ℕ}

/-- Truncation error on the `p`-biased cube with a `triBump` cutoff: for a `C`-Lipschitz `ψ`
and `M > 0`, replacing `centeredAtZero ψ` by its truncation at height `M` in
`E_p[centeredAtZero ψ(f̃) · triBump σ (SBool n r p)]` changes the mean by at most
`(C^2 / M) · E_p[f̃^2]`, where `f̃` is the harmonic extension of `f` to the cube. -/
lemma abs_cubeMeanP_centeredAtZero_prod_triBump_SBool_sub_truncate_le
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ)
    {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ)
    {M σ : ℝ} (hM : 0 < M) (hσ_pos : 0 < σ) :
    |cubeMeanP n p (fun x : Fin n → Bool =>
          centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            triBump σ (SBool n r p x)) -
        cubeMeanP n p (fun x : Fin n → Bool =>
          LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x) *
            triBump σ (SBool n r p x))|
      ≤ ((C : ℝ) ^ 2 / M) *
          cubeMeanP n p (fun x : Fin n → Bool => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
  classical
  let W : (Fin n → Bool) → ℝ := fun x => ∏ i : Fin n, if x i then p else (1 - p)
  let F : (Fin n → Bool) → ℝ := fun x =>
    centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p x)
  let G : (Fin n → Bool) → ℝ := fun x =>
    LipschitzTruncation.truncate M (centeredAtZero ψ)
        (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p x)
  have hFW : cubeMeanP n p F = ∑ x : Fin n → Bool, F x * W x := by
    simp [cubeMeanP, W]
  have hGW : cubeMeanP n p G = ∑ x : Fin n → Bool, G x * W x := by
    simp [cubeMeanP, W]
  -- Write the difference as a single cube mean.
  have hlin : cubeMeanP n p F - cubeMeanP n p G =
      cubeMeanP n p (fun x : Fin n → Bool =>
        (centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x)) *
          triBump σ (SBool n r p x)) := by
    -- Expand as finite sums, then factor pointwise.
    have hsum :
        (∑ x : Fin n → Bool, F x * W x) - (∑ x : Fin n → Bool, G x * W x) =
          ∑ x : Fin n → Bool, ((F x - G x) * W x) := by
      calc
        (∑ x : Fin n → Bool, F x * W x) - (∑ x : Fin n → Bool, G x * W x)
            = ∑ x : Fin n → Bool, (F x * W x - G x * W x) := by
                simp [Finset.sum_sub_distrib]
        _ = ∑ x : Fin n → Bool, ((F x - G x) * W x) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              ring
    have hFG :
        (fun x : Fin n → Bool => (F x - G x)) =
          fun x : Fin n → Bool =>
            (centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtensionBool (n := n) (r := r) f x)) *
              triBump σ (SBool n r p x) := by
      funext x
      dsimp [F, G]
      ring
    calc
      cubeMeanP n p F - cubeMeanP n p G
          = (∑ x : Fin n → Bool, F x * W x) - (∑ x : Fin n → Bool, G x * W x) := by
              simp [hFW, hGW]
      _ = ∑ x : Fin n → Bool, (F x - G x) * W x := by
            simpa using hsum
      _ = cubeMeanP n p (fun x : Fin n → Bool => F x - G x) := by
            simp [cubeMeanP, W]
      _ = cubeMeanP n p (fun x : Fin n → Bool =>
            (centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtensionBool (n := n) (r := r) f x)) *
              triBump σ (SBool n r p x)) := by
            simp [hFG]
  -- Start from `|E[Δ]| ≤ E[|Δ|]`.
  have habs :
      |cubeMeanP n p F - cubeMeanP n p G| =
        |cubeMeanP n p (fun x : Fin n → Bool =>
          (centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
              LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x)) *
            triBump σ (SBool n r p x))| := by
    simp [hlin]
  rw [habs]
  have h_abs :=
    Boolean.abs_cubeMeanP_le (n := n) (p := p) hp_pos hp_lt_one
      (fun x : Fin n → Bool =>
        (centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x)) *
          triBump σ (SBool n r p x))
  -- Pointwise: `|Δψ * triBump| ≤ (C^2/M) * z^2` since `|triBump| ≤ 1`.
  have hpoint :
      ∀ x : Fin n → Bool,
        |(centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
              LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x)) *
            triBump σ (SBool n r p x)|
          ≤ ((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 := by
    intro x
    have htri : |triBump σ (SBool n r p x)| ≤ 1 := by
      simpa using (CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos (SBool n r p x))
    have hψtr :
        |centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x)|
          ≤ ((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 := by
      simpa [abs_sub_comm] using
        (LipschitzTruncation.abs_centeredAtZero_sub_truncate_le_sq
          (C := C) (ψ := ψ) hψ (M := M) hM
          (harmonicExtensionBool (n := n) (r := r) f x))
    calc
      |(centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
              LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x)) *
            triBump σ (SBool n r p x)|
          = |centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtensionBool (n := n) (r := r) f x)| *
              |triBump σ (SBool n r p x)| := by
              simp [abs_mul]
      _ ≤ (((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) * 1 := by
            gcongr
      _ = ((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 := by ring
  -- Turn pointwise bound into a bound on cube means.
  have hle :
      cubeMeanP n p (fun x : Fin n → Bool =>
          |(centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtensionBool (n := n) (r := r) f x)) *
              triBump σ (SBool n r p x)|)
        ≤
        cubeMeanP n p (fun x : Fin n → Bool =>
          ((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    unfold cubeMeanP
    refine Finset.sum_le_sum ?_
    intro x hx
    have hw_nonneg : 0 ≤ ∏ i : Fin n, if x i then p else (1 - p) :=
      Boolean.cubeWeight_nonneg (n := n) (p := p) hp_pos hp_lt_one x
    have := mul_le_mul_of_nonneg_right (hpoint x) hw_nonneg
    simpa [mul_assoc] using this
  calc
    |cubeMeanP n p (fun x : Fin n → Bool =>
        (centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x)) *
          triBump σ (SBool n r p x))|
        ≤
        cubeMeanP n p (fun x : Fin n → Bool =>
          |(centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtensionBool (n := n) (r := r) f x)) *
              triBump σ (SBool n r p x)|) := h_abs
    _ ≤ cubeMeanP n p (fun x : Fin n → Bool =>
          ((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := hle
    _ = ((C : ℝ) ^ 2 / M) *
          cubeMeanP n p (fun x : Fin n → Bool => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
          unfold cubeMeanP
          simp [Finset.mul_sum, mul_assoc]

/-- Gaussian counterpart of
`abs_cubeMeanP_centeredAtZero_prod_triBump_SBool_sub_truncate_le`: with `HE z = f̃(c z)`,
`c = √(p(1-p))`, and the cutoff `triBump σ (∑ zᵢ / √n)`, truncating `centeredAtZero ψ` at height
`M` changes the Gaussian mean by at most `(C^2 / M) · E[HE^2]`. -/
lemma abs_gaussianMean_centeredAtZero_prod_triBump_sum_div_sqrt_sub_truncate_le
    (f : Slice n r → ℝ)
    (p : ℝ)
    {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ)
    {M σ : ℝ} (hM : 0 < M) (hσ_pos : 0 < σ) :
    let c : ℝ := Real.sqrt (p * (1 - p))
    let HE : (Fin n → ℝ) → ℝ := fun z => harmonicExtension (n := n) (r := r) f (fun i => c * z i)
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
      ≤ ((C : ℝ) ^ 2 / M) * Gaussian.gaussianMean n (fun z : Fin n → ℝ => (HE z) ^ (2 : ℕ)) := by
  intro c HE
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) := Gaussian.gaussianPi n
  have : MeasureTheory.IsProbabilityMeasure μ := by infer_instance

  -- Integrability for the scaled harmonic extension and its square.
  have h_int_HE_sq : MeasureTheory.Integrable (fun z : Fin n → ℝ => (HE z) ^ (2 : ℕ)) μ := by
    -- Use the affine integrability lemma and remove the shift by harmonicity.
    have h_aff :
        MeasureTheory.Integrable
            (fun z : Fin n → ℝ =>
              (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) μ := by
      simpa [Gaussian.gaussianPi] using
        (GaussianIntegrability.integrable_harmonicExtension_sq_affine_gaussianPi (n := n) (r := r) f p)
    have hshift :
        (fun z : Fin n → ℝ =>
            (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) =
          fun z : Fin n → ℝ =>
            (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ) := by
      funext z
      have h :=
        MultilinearPoly.harmonicExtension_shift_invariant (f := f)
          (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
      have h' :
          harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
            harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
        simpa [add_comm, add_left_comm, add_assoc] using h
      simpa using congrArg (fun t => t ^ (2 : ℕ)) h'
    have hc : (fun z : Fin n → ℝ =>
        (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) =
        fun z : Fin n → ℝ => (HE z) ^ (2 : ℕ) := by
      funext z
      simp [HE, c, mul_comm]
    simpa [hshift, hc] using h_aff

  have h_int_HE : MeasureTheory.Integrable (fun z : Fin n → ℝ => HE z) μ := by
    -- Use the affine integrability lemma and shift invariance.
    have h_aff :
        MeasureTheory.Integrable
            (fun z : Fin n → ℝ =>
              harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) μ := by
      simpa [Gaussian.gaussianPi] using
        (GaussianIntegrability.integrable_harmonicExtension_affine_gaussianPi (n := n) (r := r) f p)
    have hshift :
        (fun z : Fin n → ℝ =>
            harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) =
          fun z : Fin n → ℝ =>
            harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
      funext z
      have h :=
        MultilinearPoly.harmonicExtension_shift_invariant (f := f)
          (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
      simpa [add_comm, add_left_comm, add_assoc] using h
    have hc : (fun z : Fin n → ℝ =>
        harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) =
        fun z : Fin n → ℝ => HE z := by
      funext z
      simp [HE, c, mul_comm]
    simpa [hshift, hc] using h_aff

  -- Measurability of `HE` (harmonic extension composed with scaling).
  have hmeas_HE : Measurable HE := by
    have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
      MultilinearPoly.harmonicExtension_continuous f
    have hcontScale : Continuous (fun x : Fin n → ℝ => fun i => c * x i) := by
      refine continuous_pi ?_
      intro i
      exact continuous_const.mul (continuous_apply i)
    exact (hcontHE.comp hcontScale).measurable

  -- Measurability of the standardized sum.
  have hsum_meas : Measurable (fun z : Fin n → ℝ => (∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) := by
    have hcont_sum : Continuous (fun z : Fin n → ℝ => ∑ i : Fin n, z i) := by
      simpa using
        (continuous_finsetSum (s := (Finset.univ : Finset (Fin n))) (f := fun i (z : Fin n → ℝ) => z i)
          (by
            intro i hi
            simpa using (continuous_apply i)))
    exact (hcont_sum.div_const (Real.sqrt (n : ℝ))).measurable

  have hmeas_tri :
      Measurable (fun z : Fin n → ℝ => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) := by
    exact (CutoffBump.lipschitzWith_triBump σ).continuous.measurable.comp hsum_meas

  -- Uniform bound for `triBump`.
  have htri : ∀ z : Fin n → ℝ, |triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| ≤ 1 := by
    intro z
    simpa using
      (CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos
        ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))

  -- Integrability of the centered product, by domination with `C * |HE z|`.
  have h_int_center_prod :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ =>
          centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) μ := by
    have hψ0 : LipschitzWith C (centeredAtZero ψ) :=
      LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
    have hmeas_center : Measurable (fun z : Fin n → ℝ => centeredAtZero ψ (HE z)) :=
      (hψ0.continuous.measurable.comp hmeas_HE)
    have hmeas_prod :
        MeasureTheory.AEStronglyMeasurable
          (fun z : Fin n → ℝ =>
            centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) μ :=
      (hmeas_center.mul hmeas_tri).aestronglyMeasurable
    have hg : MeasureTheory.Integrable (fun z : Fin n → ℝ => (C : ℝ) * |HE z|) μ := by
      simpa [Real.norm_eq_abs] using (h_int_HE.abs.const_mul (C : ℝ))
    refine MeasureTheory.Integrable.mono' (μ := μ) (f := fun z =>
        centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
      (g := fun z => (C : ℝ) * |HE z|) hg hmeas_prod ?_
    filter_upwards with z
    have hψb :
        |centeredAtZero ψ (HE z)| ≤ (C : ℝ) * |HE z| :=
      abs_centeredAtZero_le_lipschitz_mul_abs (C := C) (ψ := ψ) hψ (HE z)
    have htri_z := htri z
    calc
      ‖centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))‖
          = |centeredAtZero ψ (HE z)| *
              |triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| := by
              simp [Real.norm_eq_abs]
      _ ≤ |centeredAtZero ψ (HE z)| * 1 := by
            simpa using (mul_le_mul_of_nonneg_left htri_z (abs_nonneg _))
      _ ≤ ((C : ℝ) * |HE z|) * 1 := by
            simpa using
              (mul_le_mul_of_nonneg_right hψb (show (0 : ℝ) ≤ (1 : ℝ) by positivity))
      _ = (C : ℝ) * |HE z| := by ring

  -- Integrability of the truncated product is immediate since it is bounded by `M`.
  have h_int_trunc_prod :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ =>
          LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) μ := by
    have hψ0 : LipschitzWith C (centeredAtZero ψ) :=
      LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
    have hψ0tr : LipschitzWith C (LipschitzTruncation.truncate M (centeredAtZero ψ)) :=
      LipschitzTruncation.LipschitzWith.truncate (C := C) (ψ := centeredAtZero ψ) hψ0 M
    have hmeas_trunc : Measurable (fun z : Fin n → ℝ =>
        LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)) :=
      (hψ0tr.continuous.measurable.comp hmeas_HE)
    have hmeas_prod :
        MeasureTheory.AEStronglyMeasurable
          (fun z : Fin n → ℝ =>
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) μ :=
      (hmeas_trunc.mul hmeas_tri).aestronglyMeasurable
    refine MeasureTheory.Integrable.of_bound (μ := μ) (f := fun z =>
        LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
          triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
      hmeas_prod M ?_
    filter_upwards with z
    have htr :
        |LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)| ≤ M := by
      simpa using
        (LipschitzTruncation.abs_truncate_le M (le_of_lt hM) (centeredAtZero ψ) (HE z))
    have htri_z := htri z
    calc
      ‖LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))‖
          = |LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)| *
              |triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| := by
              simp [Real.norm_eq_abs]
      _ ≤ |LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)| * 1 := by
            simpa using (mul_le_mul_of_nonneg_left htri_z (abs_nonneg _))
      _ ≤ M * 1 := by
            simpa using
              (mul_le_mul_of_nonneg_right htr (show (0 : ℝ) ≤ (1 : ℝ) by positivity))
      _ = M := by ring

  -- Now apply the integral bound to the difference, using the pointwise truncation estimate.

  have hdiff_point :
      ∀ z : Fin n → ℝ,
        |centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) -
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))|
          ≤ ((C : ℝ) ^ 2 / M) * (HE z) ^ (2 : ℕ) := by
    intro z
    have hψtr :
        |centeredAtZero ψ (HE z) -
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)|
          ≤ ((C : ℝ) ^ 2 / M) * (HE z) ^ 2 := by
      simpa [pow_two, abs_sub_comm] using
        (LipschitzTruncation.abs_centeredAtZero_sub_truncate_le_sq
          (C := C) (ψ := ψ) hψ (M := M) hM (HE z))
    have :
        centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) -
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))
          =
          (centeredAtZero ψ (HE z) -
              LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) := by
      ring
    calc
      |centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) -
          LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))|
          = |(centeredAtZero ψ (HE z) -
                LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| := by
              simp [this]
      _ = |centeredAtZero ψ (HE z) -
              LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)| *
            |triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| := by
              simp [abs_mul]
      _ ≤ (((C : ℝ) ^ 2 / M) * (HE z) ^ 2) * 1 := by
            have htri_z := htri z
            have hnonneg : 0 ≤ ((C : ℝ) ^ 2 / M) * (HE z) ^ 2 := by
              have : 0 ≤ ((C : ℝ) ^ 2 / M) := by
                exact div_nonneg (by positivity) (le_of_lt hM)
              exact mul_nonneg this (sq_nonneg _)
            calc
              |centeredAtZero ψ (HE z) - LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z)| *
                    |triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))|
                  ≤ (((C : ℝ) ^ 2 / M) * (HE z) ^ 2) *
                      |triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| := by
                        exact mul_le_mul_of_nonneg_right hψtr (abs_nonneg _)
              _ ≤ (((C : ℝ) ^ 2 / M) * (HE z) ^ 2) * 1 := by
                    simpa using (mul_le_mul_of_nonneg_left htri_z hnonneg)
      _ = ((C : ℝ) ^ 2 / M) * (HE z) ^ (2 : ℕ) := by ring

  have hsub :
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
        =
        ∫ z : Fin n → ℝ,
          (centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) -
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) ∂μ := by
    -- Convert `gaussianMean` to integrals and use `integral_sub` (in reverse).
    let γn0 : MeasureTheory.Measure (Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    have hμ : μ = γn0 := by
      simp [μ,  γn0]
    have h_int_center_prod' :
        MeasureTheory.Integrable
          (fun z : Fin n → ℝ =>
            centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) γn0 := by
      simpa [hμ] using h_int_center_prod
    have h_int_trunc_prod' :
        MeasureTheory.Integrable
          (fun z : Fin n → ℝ =>
            LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) γn0 := by
      simpa [hμ] using h_int_trunc_prod
    simpa [Gaussian.gaussianMean, γn0, hμ] using
      (MeasureTheory.integral_sub (μ := γn0) h_int_center_prod' h_int_trunc_prod').symm
  -- Bound the integral by the integral of the pointwise bound.
  have hnonneg : ∀ z : Fin n → ℝ, 0 ≤ ((C : ℝ) ^ 2 / M) * (HE z) ^ (2 : ℕ) := by
    intro z; exact mul_nonneg (div_nonneg (by positivity) (le_of_lt hM)) (sq_nonneg _)
  calc
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
        = |∫ z : Fin n → ℝ,
            (centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) -
              LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
                triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) ∂μ| := by
          simp [hsub]
    _ ≤ ∫ z : Fin n → ℝ,
          |centeredAtZero ψ (HE z) * triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) -
              LipschitzTruncation.truncate M (centeredAtZero ψ) (HE z) *
                triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))| ∂μ := by
          exact MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z : Fin n → ℝ, (((C : ℝ) ^ 2 / M) * (HE z) ^ (2 : ℕ)) ∂μ := by
          refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
          · exact Filter.Eventually.of_forall (fun z => abs_nonneg _)
          · -- integrability of the right-hand side
            simpa using (h_int_HE_sq.const_mul ((C : ℝ) ^ 2 / M))
          · exact Filter.Eventually.of_forall hdiff_point
    _ = ((C : ℝ) ^ 2 / M) * Gaussian.gaussianMean n (fun z : Fin n → ℝ => (HE z) ^ (2 : ℕ)) := by
          simp [Gaussian.gaussianMean, μ, Gaussian.gaussianPi]
          simpa using
            (MeasureTheory.integral_const_mul ((C : ℝ) ^ 2 / M)
              (fun z : Fin n → ℝ => (HE z) ^ (2 : ℕ)))

end

end

end

end Invariance.FKMW
