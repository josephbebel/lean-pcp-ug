import Invariance.FKMW.TwoVariable.HarmonicClosed
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
open Finset

/-!
# Mollifying the triangular cutoff in the two-variable invariance bound

In the proof of the invariance principle of Filmus–Kindler–Mossel–Wimmer, the second factor of the
product test is the triangular bump `χ = CutoffBump.triBump σ`, which is Lipschitz but not smooth.
This file replaces `χ` by its mollification `LipschitzSmoothApprox1D.mollify k χ`, applies the
smooth two-variable invariance bound for `(harmonicExtensionBool f, L)` with
`L = (∑ i, x i)/√n`, and pays the pointwise mollification error `δχ` once on each side
(`abs_gaussianMean_sub_cubeMeanP_prod_triBump_le_of_mollify`). This is the product-test analogue
of the Lipschitz-to-smooth approximation used for one-variable tests.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance
open Slice Boolean

open CutoffMassCube CutoffBump LipschitzSmoothApprox1D

variable {n r : ℕ}

namespace CutoffMollify

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [hμ : MeasureTheory.IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _x, M ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
        · exact MeasureTheory.integrable_const M
        · exact Filter.Eventually.of_forall hf
    _ = M := by
      rw [MeasureTheory.integral_const]
      simp [MeasureTheory.probReal_univ]

/-- If `|F x - G x| ≤ δ` for every `x`, then the `p0`-biased cube means of `F` and `G` differ by
at most `δ`. -/
lemma abs_cubeMeanP_sub_le_of_pointwise_sub_le
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (F G : (Fin n → Bool) → ℝ) (δ : ℝ)
    (hδ : ∀ x, |F x - G x| ≤ δ) :
    |cubeMeanP n p0 F - cubeMeanP n p0 G| ≤ δ := by
  -- Rewrite as a single `cubeMeanP` of a difference and use the usual absolute-value bound.
  have hlin : cubeMeanP n p0 F - cubeMeanP n p0 G = cubeMeanP n p0 (fun x => F x - G x) := by
    classical
    unfold cubeMeanP
    simp [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_mul, add_comm]
  have habs :
      |cubeMeanP n p0 F - cubeMeanP n p0 G| = |cubeMeanP n p0 (fun x => F x - G x)| := by
    simp [hlin]
  rw [habs]
  have h_abs :=
    Boolean.abs_cubeMeanP_le (n := n) (p := p0) hp0 hp1 (fun x => F x - G x)
  have hpoint : ∀ x, |F x - G x| ≤ δ := hδ
  -- Bound `cubeMeanP` of the absolute difference by `δ * cubeMeanP 1 = δ`.
  have hle :
      cubeMeanP n p0 (fun x => |F x - G x|) ≤ cubeMeanP n p0 (fun _ => δ) := by
    classical
    unfold cubeMeanP
    refine Finset.sum_le_sum ?_
    intro x hx
    have hw_nonneg : 0 ≤ (∏ i : Fin n, if x i then p0 else (1 - p0)) :=
      Boolean.cubeWeight_nonneg (n := n) (p := p0) hp0 hp1 x
    have : |F x - G x| * (∏ i : Fin n, if x i then p0 else (1 - p0))
        ≤ δ * (∏ i : Fin n, if x i then p0 else (1 - p0)) :=
      mul_le_mul_of_nonneg_right (hpoint x) hw_nonneg
    simpa [mul_assoc] using this
  have hconst :
      cubeMeanP n p0 (fun _ : (Fin n → Bool) => (1 : ℝ)) = 1 :=
    Boolean.cubeMeanP_const_one n p0
  have hδ' :
      cubeMeanP n p0 (fun _ : (Fin n → Bool) => δ) = δ := by
    classical
    unfold cubeMeanP
    have hwsum : (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p0 else (1 - p0)) = 1 :=
      Boolean.cubeWeight_sum_eq_one (n := n) (p := p0)
    calc
      (∑ x : Fin n → Bool, δ * ∏ i : Fin n, if x i then p0 else (1 - p0))
          = δ * (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p0 else (1 - p0)) := by
              simp [Finset.mul_sum]
      _ = δ := by simp [hwsum]
  calc
    |cubeMeanP n p0 (fun x => F x - G x)|
        ≤ cubeMeanP n p0 (fun x => |F x - G x|) := h_abs
    _ ≤ cubeMeanP n p0 (fun _ => δ) := hle
    _ = δ := hδ'

/-- If `F`, `G` are integrable under the standard Gaussian product measure and
`|F x - G x| ≤ δ` for every `x`, then their Gaussian means differ by at most `δ`. -/
lemma abs_gaussianMean_sub_le_of_pointwise_sub_le
    (F G : (Fin n → ℝ) → ℝ) (δ : ℝ)
    (hF : MeasureTheory.Integrable F (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hG : MeasureTheory.Integrable G (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hFG : ∀ x, |F x - G x| ≤ δ) :
    |Gaussian.gaussianMean n F - Gaussian.gaussianMean n G| ≤ δ := by
  classical
  -- Reduce to an integral of the difference under the standard Gaussian product measure.
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure μ := by
    infer_instance
  have hsub :
      Gaussian.gaussianMean n F - Gaussian.gaussianMean n G = ∫ x, (F x - G x) ∂μ := by
    have hF' : MeasureTheory.Integrable F μ := by simpa [μ] using hF
    have hG' : MeasureTheory.Integrable G μ := by simpa [μ] using hG
    simp [Gaussian.gaussianMean, _root_.gaussianMean, μ, MeasureTheory.integral_sub hF' hG']
  rw [hsub]
  have hbound : ∀ x : Fin n → ℝ, |F x - G x| ≤ δ := hFG
  simpa using (abs_integral_le_of_bound (μ := μ) hbound)

end CutoffMollify

open CutoffMollify

/-- Two-variable invariance for the product test `ψ(f) · triBump σ (L)`, `L = (∑ i, x i)/√n`, for a
slice function `f` of degree `d` whose harmonic extension has cube influences at most `τ` and
total influence at most `T`, and `σ > 0`. With `δχ = σ⁻¹ · rOut` the mollification error of
`triBump σ` and `Aχ1, Aχ2, Mχ` the `L¹` norms of the first three derivatives of the mollifier
kernel, the Gaussian and `p0`-biased cube means differ by at most the smooth invariance bound for
the mollified cutoff plus `2 Aψ0 δχ`. The smooth bound is written out explicitly in terms of `τ`,
`T`, `n` and the degree-`d` third-moment factor `√((replaceOnK p0)^(2d))`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_triBump_le_of_mollify
    (f : Slice n r → ℝ) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p0
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (T : ℝ)
    (hSumInfl :
      (∑ k : Fin n,
          MultilinearPoly.cubeInfluenceBool n p0
            (harmonicExtensionBool (n := n) (r := r) f) k) ≤ T)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (k : ℕ)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ) :
    let χ : ℝ → ℝ := triBump σ
    let δχ : ℝ := (‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
    let Aχ1 : ℝ :=
      ∫ u, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) u|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
    let Aχ2 : ℝ :=
      ∫ u, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) u|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
    let Mχ : ℝ :=
      ∫ u, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) u|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            χ ((linearSumPoly n).eval z)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))|
      ≤
      (1 / 6 : ℝ) *
        ((((Mψ * (1 : ℝ)) *
                ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)) *
                      Real.sqrt τ * T) +
              (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) ^ ((2 : ℝ) / 3)) * T) +
              (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) ^ ((1 : ℝ) / 3)) *
                      Real.sqrt (n : ℝ) * Real.sqrt T) +
              (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
        2 * Aψ0 * δχ := by
  intro χ δχ Aχ1 Aχ2 Mχ
  classical
  let χs : ℝ → ℝ := LipschitzSmoothApprox1D.mollify k χ

  -- Basic facts about `χ` and its mollification `χs`.
  have hχ_cont : Continuous χ := (CutoffBump.lipschitzWith_triBump σ).continuous
  have hχ_bdd : ∀ t : ℝ, |χ t| ≤ 1 := by
    intro t
    simpa [χ] using CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos t
  have hχs_bdd : ∀ t : ℝ, |χs t| ≤ 1 := by
    simpa [χs, χ] using
      (LipschitzSmoothApprox1D.abs_mollify_le_one_of_abs_le_one (k := k) (f := χ)
        hχ_cont hχ_bdd)
  have hχs_smooth : ContDiff ℝ 3 χs := by
    have hloc : MeasureTheory.LocallyIntegrable χ (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      hχ_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    -- `mollify` is smooth, hence `ContDiff 3`.
    have htop : ContDiff ℝ (⊤ : ℕ∞) χs := by
      simpa [χs] using LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := χ) hloc
    refine htop.of_le ?_
    change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact (WithTop.coe_le_coe (α := ℕ∞)).2 le_top
  have hχs1 : ∀ t : ℝ, |deriv χs t| ≤ Aχ1 := by
    intro t
    simpa [χs, Aχ1] using
      (LipschitzSmoothApprox1D.abs_deriv_mollify_le (k := k) (f := χ) hχ_cont hχ_bdd t)
  have hχs2 : ∀ t : ℝ, |iteratedDeriv 2 χs t| ≤ Aχ2 := by
    intro t
    simpa [χs, Aχ2] using
      (LipschitzSmoothApprox1D.abs_iteratedDeriv_two_mollify_le (k := k) (f := χ) hχ_cont hχ_bdd t)
  have hχs3 : ∀ t : ℝ, |iteratedDeriv 3 χs t| ≤ Mχ := by
    intro t
    simpa [χs, Mχ] using
      (LipschitzSmoothApprox1D.abs_iteratedDeriv_three_mollify_le (k := k) (f := χ) hχ_cont hχ_bdd t)

  -- Pointwise mollification error for `χ = triBump σ`.
  have hδχ_nonneg : 0 ≤ δχ := by
    have : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut :=
      le_of_lt (LipschitzSmoothApprox1D.mollifierRadius_pos k)
    exact mul_nonneg (show (0 : ℝ) ≤ (‖(1 / σ : ℝ)‖₊ : ℝ) from by positivity) this
  have hχs_sub : ∀ t : ℝ, |χ t - χs t| ≤ δχ := by
    intro t
    -- Use the Lipschitz bound of `triBump`.
    have hLip : LipschitzWith ‖(1 / σ : ℝ)‖₊ χ := by
      simpa [χ] using CutoffBump.lipschitzWith_triBump σ
    have habs :=
      LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith (f := χ)
        (C := ‖(1 / σ : ℝ)‖₊) hLip k t
    simpa [χs, δχ, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using habs

  -- Bound the cube-side cutoff replacement error.
  have hcube_cutoff :
      |cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))|
        ≤ Aψ0 * δχ := by
    -- Reduce to a pointwise bound.
    have hpoint :
        ∀ x : Fin n → Bool,
          |(ψ (harmonicExtensionBool (n := n) (r := r) f x) *
                χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))) -
              (ψ (harmonicExtensionBool (n := n) (r := r) f x) *
                χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))|
            ≤ Aψ0 * δχ := by
      intro x
      have hψx : |ψ (harmonicExtensionBool (n := n) (r := r) f x)| ≤ Aψ0 := hψ0 _
      have hχx :
          |χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
              χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))|
            ≤ δχ := hχs_sub _
      have hAψ0 : 0 ≤ Aψ0 := le_trans (abs_nonneg (ψ 0)) (hψ0 0)
      -- `|ψ*a - ψ*b| = |ψ|*|a-b|` and then apply the pointwise bounds.
      calc
        |ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))|
            = |ψ (harmonicExtensionBool (n := n) (r := r) f x) *
                  (χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
                    χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))| := by
                congr 1
                ring
        _ = |ψ (harmonicExtensionBool (n := n) (r := r) f x)| *
              |χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
                χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))| := by
              simp [abs_mul]
        _ ≤ Aψ0 * δχ := by
              have h1 :
                  |ψ (harmonicExtensionBool (n := n) (r := r) f x)| *
                      |χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
                        χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))|
                    ≤ Aψ0 *
                      |χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
                        χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))| :=
                mul_le_mul_of_nonneg_right hψx (abs_nonneg _)
              have h2 :
                  Aψ0 *
                      |χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))) -
                        χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))|
                    ≤ Aψ0 * δχ :=
                mul_le_mul_of_nonneg_left hχx hAψ0
              exact le_trans h1 h2
    have hδ := abs_cubeMeanP_sub_le_of_pointwise_sub_le (n := n) (p0 := p0) hp0 hp1
      (F := fun x : Fin n → Bool =>
        ψ (harmonicExtensionBool (n := n) (r := r) f x) *
          χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))
      (G := fun x : Fin n → Bool =>
        ψ (harmonicExtensionBool (n := n) (r := r) f x) *
          χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i))))
      (δ := Aψ0 * δχ) (hδ := hpoint)
    simpa [abs_sub_comm] using hδ

  -- Bound the Gaussian-side cutoff replacement error.
  have hgauss_cutoff :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χ ((linearSumPoly n).eval z)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χs ((linearSumPoly n).eval z))|
        ≤ Aψ0 * δχ := by
    -- Integrability for both integrands: they are measurable and uniformly bounded (by `Aψ0`).
    let μ : MeasureTheory.Measure (Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    have : MeasureTheory.IsProbabilityMeasure μ := by infer_instance
    have : MeasureTheory.IsFiniteMeasure μ := by infer_instance
    have hAψ0 : 0 ≤ Aψ0 := le_trans (abs_nonneg (ψ 0)) (hψ0 0)

    have hmeas_hex :
        Measurable (fun z : Fin n → ℝ =>
          harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) := by
      -- Use the polynomial representation from `degree_le`.
      rcases (harmonicExtension_spec (n := n) (r := r) f).degree_le with ⟨p, _hpdeg, hp_eval⟩
      have hscale :
          Measurable (fun z : Fin n → ℝ =>
            (fun i : Fin n => Real.sqrt (p0 * (1 - p0)) * z i)) := by
        refine Measurable.of_eval
          (f := fun z : Fin n → ℝ => fun i : Fin n => Real.sqrt (p0 * (1 - p0)) * z i) ?_
        intro i
        exact measurable_const.mul (measurable_pi_apply i)
      have hpmeas :
          Measurable (fun z : Fin n → ℝ =>
            p.eval (fun i : Fin n => Real.sqrt (p0 * (1 - p0)) * z i)) :=
        (MultilinearPoly.measurable_eval p).comp hscale
      have hfun :
          (fun z : Fin n → ℝ =>
              harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) =
            fun z : Fin n → ℝ =>
              p.eval (fun i : Fin n => Real.sqrt (p0 * (1 - p0)) * z i) := by
        funext z
        simpa using (hp_eval (fun i : Fin n => Real.sqrt (p0 * (1 - p0)) * z i)).symm
      simpa [hfun] using hpmeas

    have hmeas_lin : Measurable fun z : Fin n → ℝ => (linearSumPoly n).eval z := by
      simpa using (MultilinearPoly.measurable_eval (linearSumPoly n))
    have hψ_meas : Measurable ψ := hψ.continuous.measurable
    have hχ_meas : Measurable χ := hχ_cont.measurable
    have hχs_meas : Measurable χs := hχs_smooth.continuous.measurable

    have hF_int :
        MeasureTheory.Integrable
          (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χ ((linearSumPoly n).eval z))
          μ := by
      have hF_meas :
          Measurable (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χ ((linearSumPoly n).eval z)) := by
        exact (hψ_meas.comp hmeas_hex).mul (hχ_meas.comp hmeas_lin)
      refine MeasureTheory.Integrable.of_bound (μ := μ) (f := fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          χ ((linearSumPoly n).eval z)) (hf := hF_meas.aestronglyMeasurable) (C := Aψ0) ?_
      refine Filter.Eventually.of_forall ?_
      intro z
      have hψz :
          |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| ≤ Aψ0 := hψ0 _
      have hχz : |χ ((linearSumPoly n).eval z)| ≤ 1 := hχ_bdd _
      -- `‖ψ*χ‖ = |ψ|*|χ| ≤ Aψ0*1 = Aψ0`.
      have hmul :
          |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| *
              |χ ((linearSumPoly n).eval z)| ≤ Aψ0 * (1 : ℝ) :=
        mul_le_mul hψz hχz (abs_nonneg _) hAψ0
      simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using hmul

    have hG_int :
        MeasureTheory.Integrable
          (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χs ((linearSumPoly n).eval z))
          μ := by
      have hG_meas :
          Measurable (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χs ((linearSumPoly n).eval z)) := by
        exact (hψ_meas.comp hmeas_hex).mul (hχs_meas.comp hmeas_lin)
      refine MeasureTheory.Integrable.of_bound (μ := μ) (f := fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          χs ((linearSumPoly n).eval z)) (hf := hG_meas.aestronglyMeasurable) (C := Aψ0) ?_
      refine Filter.Eventually.of_forall ?_
      intro z
      have hψz :
          |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| ≤ Aψ0 := hψ0 _
      have hχz : |χs ((linearSumPoly n).eval z)| ≤ 1 := hχs_bdd _
      have hmul :
          |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| *
              |χs ((linearSumPoly n).eval z)| ≤ Aψ0 * (1 : ℝ) :=
        mul_le_mul hψz hχz (abs_nonneg _) hAψ0
      simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using hmul

    have hpoint :
        ∀ z : Fin n → ℝ,
          |(ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
                χ ((linearSumPoly n).eval z)) -
              (ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
                χs ((linearSumPoly n).eval z))|
            ≤ Aψ0 * δχ := by
      intro z
      have hψz : |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| ≤ Aψ0 :=
        hψ0 _
      have hχz : |χ ((linearSumPoly n).eval z) - χs ((linearSumPoly n).eval z)| ≤ δχ := hχs_sub _
      have hAψ0 : 0 ≤ Aψ0 := le_trans (abs_nonneg (ψ 0)) (hψ0 0)
      calc
        |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χ ((linearSumPoly n).eval z) -
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              χs ((linearSumPoly n).eval z)|
            = |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
                  (χ ((linearSumPoly n).eval z) - χs ((linearSumPoly n).eval z))| := by
                congr 1
                ring
        _ = |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| *
              |χ ((linearSumPoly n).eval z) - χs ((linearSumPoly n).eval z)| := by
              simp [abs_mul]
        _ ≤ Aψ0 * δχ := by
              have h1 :
                  |ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i))| *
                      |χ ((linearSumPoly n).eval z) - χs ((linearSumPoly n).eval z)|
                    ≤ Aψ0 * |χ ((linearSumPoly n).eval z) - χs ((linearSumPoly n).eval z)| :=
                mul_le_mul_of_nonneg_right hψz (abs_nonneg _)
              have h2 :
                  Aψ0 * |χ ((linearSumPoly n).eval z) - χs ((linearSumPoly n).eval z)| ≤ Aψ0 * δχ :=
                mul_le_mul_of_nonneg_left hχz hAψ0
              exact le_trans h1 h2
    have hδ :=
      abs_gaussianMean_sub_le_of_pointwise_sub_le (n := n)
        (F := fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            χ ((linearSumPoly n).eval z))
        (G := fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            χs ((linearSumPoly n).eval z))
        (δ := Aψ0 * δχ) (hF := by simpa [μ] using hF_int) (hG := by simpa [μ] using hG_int)
        hpoint
    simpa [abs_sub_comm] using hδ

  -- Smooth invariance bound for the mollified cutoff `χs`.
  have hinv :=
    abs_gaussianMean_sub_cubeMeanP_prod_linearSumPoly_le_explicit_lowDegree_uniformInfluence_of_sumInfluence_le
      (n := n) (r := r)
      (f := f) (p0 := p0) hp0 hp1
      (d := d) (hd := hd) (hdeg := hdeg)
      (τ := τ) (h_infl_le := h_infl_le)
      (T := T) (hSumInfl := hSumInfl)
      (ψ := ψ) (χ := χs)
      (hψ := hψ) (hχ := hχs_smooth)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := (1 : ℝ)) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := by simpa [χs] using hχs_bdd)
      (hχ1 := hχs1) (hχ2 := hχs2) (hχ3 := hχs3)

  -- Triangle inequality through the two mollified expectations.
  set Gχ : ℝ :=
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          χ ((linearSumPoly n).eval z)) with hGχ
  set Gχs : ℝ :=
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          χs ((linearSumPoly n).eval z)) with hGχs
  set Cχ : ℝ :=
      cubeMeanP n p0 (fun x : Fin n → Bool =>
        ψ (harmonicExtensionBool (n := n) (r := r) f x) *
          χ ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))) with hCχ
  set Cχs : ℝ :=
      cubeMeanP n p0 (fun x : Fin n → Bool =>
        ψ (harmonicExtensionBool (n := n) (r := r) f x) *
          χs ((linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)))) with hCχs

  have htri1 : |Gχ - Cχ| ≤ |Gχ - Gχs| + |Gχs - Cχ| := abs_sub_le Gχ Gχs Cχ
  have htri2 : |Gχs - Cχ| ≤ |Gχs - Cχs| + |Cχs - Cχ| := abs_sub_le Gχs Cχs Cχ
  have htri3 : |Gχ - Cχ| ≤ |Gχ - Gχs| + |Gχs - Cχs| + |Cχs - Cχ| := by
    have hsum_le :
        |Gχ - Gχs| + |Gχs - Cχ| ≤ |Gχ - Gχs| + (|Gχs - Cχs| + |Cχs - Cχ|) := by
      simpa [add_assoc, add_comm, add_left_comm] using
        (add_le_add_left htri2 |Gχ - Gχs|)
    have h' : |Gχ - Cχ| ≤ |Gχ - Gχs| + (|Gχs - Cχs| + |Cχs - Cχ|) :=
      le_trans htri1 hsum_le
    simpa [add_assoc] using h'

  have hgauss_cutoff' : |Gχ - Gχs| ≤ Aψ0 * δχ := by
    simpa [Gχ, Gχs] using hgauss_cutoff
  have hinv' :
      |Gχs - Cχs| ≤
        (1 / 6 : ℝ) *
          ((((Mψ * (1 : ℝ)) *
                  ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)) *
                        Real.sqrt τ * T) +
                (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
                  ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) ^ ((2 : ℝ) / 3)) * T) +
                (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                  ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) ^ ((1 : ℝ) / 3)) *
                        Real.sqrt (n : ℝ) * Real.sqrt T) +
                (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ))) *
            ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) := by
    simpa [Gχs, Cχs] using hinv
  have hcube_cutoff' : |Cχs - Cχ| ≤ Aψ0 * δχ := by
    simpa [Cχ, Cχs, abs_sub_comm] using hcube_cutoff

  -- The smooth invariance contribution.
  let smoothRhs : ℝ :=
    (1 / 6 : ℝ) *
      ((((Mψ * (1 : ℝ)) *
              ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)) *
                    Real.sqrt τ * T) +
            (3 * Aψ2 * Aχ1) * |(1 / Real.sqrt (n : ℝ))| *
              ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) ^ ((2 : ℝ) / 3)) * T) +
            (3 * Aψ1 * Aχ2) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
              ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d) ^ ((1 : ℝ) / 3)) *
                    Real.sqrt (n : ℝ) * Real.sqrt T) +
            (Aψ0 * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ))) *
        ((1 / Real.sqrt (p0 * (1 - p0))) + 3))

  have hsum_bounds :
      |Gχ - Gχs| + |Gχs - Cχs| + |Cχs - Cχ| ≤
        Aψ0 * δχ + smoothRhs + Aψ0 * δχ := by
    have hsum :=
      add_le_add (add_le_add hgauss_cutoff' hinv') hcube_cutoff'
    simpa [smoothRhs, add_assoc] using hsum

  have : |Gχ - Cχ| ≤ Aψ0 * δχ + smoothRhs + Aψ0 * δχ := le_trans htri3 hsum_bounds
  have h' : |Gχ - Cχ| ≤ Aψ0 * δχ + smoothRhs + Aψ0 * δχ := by
    simpa [add_assoc] using this
  have hrewrite : Aψ0 * δχ + smoothRhs + Aψ0 * δχ = smoothRhs + 2 * Aψ0 * δχ := by ring
  have hfinal : |Gχ - Cχ| ≤ smoothRhs + 2 * Aψ0 * δχ := by
    simpa [hrewrite] using h'
  simpa [Gχ, Cχ, smoothRhs] using hfinal

end TwoVarInvariance

end

end

end Invariance.FKMW
