import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import ForMathlib.Data.Nat.DescFactorialRatio
import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import ForMathlib.Algebra.Order.WeightedDeviation
import Slice.Harmonic.CharacterNorm.Weights
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Boolean.Cube.MonomialCoeff
import Boolean.Cube.Influence
import Invariance.FKMW.Influence.YoungCoeffBridge
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup
import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.Smooth.SliceRaw
import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Lipschitz.ToSmooth
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.Truncation.Lipschitz
import Invariance.FKMW.Truncation.LipschitzError
import Boolean.Cube.JuntaCoeff
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.PolySplit.CubeL2FromFourthCore
import Invariance.FKMW.PolySplit.Fourth.BoundHalf
import Invariance.FKMW.PolySplit.IntegrabilityHalf
import Invariance.FKMW.PolySplit.SquareBridgeHalf
import Invariance.FKMW.PolySplit.ThirdMomentHalf
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.Cutoff.SliceMixture
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.MixtureBound
import Invariance.FKMW.Cutoff.RatioBound
import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.Cutoff.Mass.Positivity

/-!
# Smooth slice invariance at `p = 1/2` from low-degree data

Specializations of the smooth slice/Gaussian invariance bound
`CubeGaussian.sliceMean_close_gaussianMeanP_of_polySplitB_bounds` to the balanced case
`r/n = 1/2`. That bound needs, for each coordinate `k` and each *stage* `s ∌ k` of the
Lindeberg replacement (the hybrid point `LindebergTelescope.replaceOn X Y s`, with Gaussian
coordinates `Y` on `s` and standardized bits `X` off `s`), a bound on the third moment
`polySplitBStageThirdMoment f (1/2) k s` of the coefficient `polySplitB q k` of `x_k` in the
scaled polynomial `q` of the harmonic extension.

* `stage_fourth_half_lowDegree`: for `f` of degree at most `d`, every stage satisfies the
  fourth-moment bound `E|polySplitB q k|⁴ ≤ 9^d · ‖∂ₖ P‖₂⁴`;
* `stage_cubeL2_bound_half_lowDegree`: from such fourth-moment bounds, every stage third moment
  is at most `√(9^d · ‖∂ₖ P‖₂⁶)`;
* `invariance_smooth_slice_raw_half_lowDegree_stageDomination` and
  `invariance_smooth_slice_raw_half_lowDegree_stageCubeInfluence`: the resulting invariance
  bounds when every cube influence is at most `τ`, assuming `CubeGaussian.StageDomination`, resp.
  the stage fourth-moment bound.

Here `∂ₖ P = CubeGaussian.harmonicBoolDeriv f k` and `‖·‖₂² = cubeL2Sq n (1/2)`. The file ends
with algebraic and integrability facts about the third-moment integrand of the Lindeberg step
at `p = 1/2`.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}
/-- Smooth invariance at `r/n = 1/2` assuming stage domination. Under the hypotheses of
`invariance_smooth_slice_raw_half_lowDegree_stageCubeInfluence`, with the stage fourth-moment
bound replaced by `CubeGaussian.StageDomination f (1/2)` (every stage third moment is at most the
cube third moment of the derivative `∂ₖ P`), and every cube influence of `P` at most `τ`,
  `|E_{ν_r} ψ(f) - gaussianMeanP n (1/2) (ψ ∘ P)|
    ≤ C (2 + (1-1/2)⁻¹) √d + n (M/6) √(τ³) (√2 / √(1-1/2) + 3) √(9^d)`. -/
theorem invariance_smooth_slice_raw_half_lowDegree_stageDomination
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hp : (1 / 2 : ℝ) = r / n)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ : ℝ)
    (h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f (1 / 2 : ℝ))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n (1 / 2 : ℝ) (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * ((2 + (1 - (1 / 2 : ℝ))⁻¹) * Real.sqrt d)) +
      (n * ((M / 6) * (Real.sqrt (τ ^ 3) *
        ((Real.sqrt 2 * (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹ + 3) * Real.sqrt ((9 : ℝ) ^ d))))) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card →
          Cube.fhat (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) S = 0 := by
    exact CubeGaussian.harmonicBoolDeriv_fhat_degree_cutoff_of_slice_degree
      (n := n) (r := r) (f := f) (d := d) hd hdeg
  let B : Fin n → ℝ := fun _ => Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)
  have hB :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ B k := by
    intro s k hk
    simpa [B] using
      (Invariance.FKMW.CubeGaussian.polySplitBStageThirdMoment_le_uniform_of_stage_domination_half_lowDegree
        (n := n) (r := r) (f := f) (d := d) (τ := τ)
        h_stage_dom hdeg_deriv h_infl_le k s hk)
  have hB_nonneg : ∀ k : Fin n, 0 ≤ B k := by
    intro k
    simp [B]
  have hmain :=
    CubeGaussian.sliceMean_close_gaussianMeanP_of_polySplitB_bounds
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := (1 / 2 : ℝ)) (hp := hp) (hp_pos := by norm_num) (hp_lt_one := by norm_num)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (B := B) (hB := hB) (hB_nonneg := hB_nonneg)
  simpa [B, Finset.sum_const, mul_assoc, mul_left_comm, mul_comm, Fintype.card_fin] using hmain

/-- Stage third moments from stage fourth moments at `p = 1/2`: if, for every `k` and stage
`s ∌ k`, `polySplitB q k` at the stage-`s` hybrid point is measurable with integrable second and
fourth powers and `E|polySplitB q k|⁴ ≤ 9^d · ‖∂ₖ P‖₂⁴`, then
`polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d · ‖∂ₖ P‖₂⁶)`. -/
lemma stage_cubeL2_bound_half_lowDegree
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (h_stage_fourth :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω : CubeGaussian.Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ)
          ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ))
    (h_stage_meas :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        Measurable (fun ω : CubeGaussian.Ω n =>
          Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)))
    (h_stage_abs2_int :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        MeasureTheory.Integrable (fun ω : CubeGaussian.Ω n =>
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (2 : ℕ))
          (CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
    (h_stage_abs4_int :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        MeasureTheory.Integrable (fun ω : CubeGaussian.Ω n =>
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ))
          (CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤
      Real.sqrt (((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
  intro k s hk
  have : MeasureTheory.IsProbabilityMeasure (CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)) :=
    CubeGaussian.μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let B : CubeGaussian.Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
      (fun i => LindebergTelescope.replaceOn
        (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)
  have h23_sq :
      ((∫ ω : CubeGaussian.Ω n, |B ω| ^ (3 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
        ≤
      (∫ ω : CubeGaussian.Ω n, |B ω| ^ (2 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) *
        (∫ ω : CubeGaussian.Ω n, |B ω| ^ (4 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) := by
    exact CubeGaussian.integral_abs_pow_three_sq_le_mul_integral_abs_pow_two_integral_abs_pow_four
      (μ := CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))
      (u := B) (h_stage_meas k s hk) (h_stage_abs2_int k s hk) (h_stage_abs4_int k s hk)
  have hI2 :
      (∫ ω : CubeGaussian.Ω n, |B ω| ^ (2 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
        =
      (1 / 4 : ℝ) *
        cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) := by
    simpa [B] using
      (CubeGaussian.integral_polySplitB_abs_pow_two_replaceOn_half_eq_quarter_cubeL2_harmonicBoolDeriv
        (n := n) (r := r) (f := f) (k := k) (s := s))
  have hI2_nonneg :
      0 ≤ (∫ ω : CubeGaussian.Ω n, |B ω| ^ (2 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hI4 :
      (∫ ω : CubeGaussian.Ω n, |B ω| ^ (4 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
    simpa [B] using h_stage_fourth k s hk
  have hL2_nonneg :
      0 ≤ cubeL2Sq n (1 / 2 : ℝ)
        (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) := by
    unfold cubeL2Sq
    refine Finset.sum_nonneg ?_
    intro x hx
    refine mul_nonneg ?_ ?_
    · positivity
    · exact cubeWeight_nonneg n (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
  have hI2_le :
      (∫ ω : CubeGaussian.Ω n, |B ω| ^ (2 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      cubeL2Sq n (1 / 2 : ℝ)
        (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) := by
    rw [hI2]
    have hquarter_le_one : (1 / 4 : ℝ) ≤ 1 := by norm_num
    calc
      (1 / 4 : ℝ) *
          cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)
          ≤
        1 *
          cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) :=
          mul_le_mul_of_nonneg_right hquarter_le_one hL2_nonneg
      _ = cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) := by ring
  have hsq :
      ((∫ ω : CubeGaussian.Ω n, |B ω| ^ (3 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
    calc
      ((∫ ω : CubeGaussian.Ω n, |B ω| ^ (3 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
          ≤
        (∫ ω : CubeGaussian.Ω n, |B ω| ^ (2 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) *
          (∫ ω : CubeGaussian.Ω n, |B ω| ^ (4 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) := h23_sq
      _ ≤
        (∫ ω : CubeGaussian.Ω n, |B ω| ^ (2 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ))) *
          (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hI4 hI2_nonneg
      _ ≤
        (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) *
          (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_right hI2_le (by positivity)
      _ =
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
              ring
  have hroot :
      (∫ ω : CubeGaussian.Ω n, |B ω| ^ (3 : ℕ) ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      Real.sqrt (((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
    exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using hsq)
  simpa [CubeGaussian.polySplitBStageThirdMoment, B] using hroot

/-- Smooth invariance at `r/n = 1/2` from the stage fourth-moment bound. Let `f` on the
`r`-slice have degree at most `d` (with `0 < d ≤ min(r, n-r)`), `Var f ≤ 1` and `(E f)² ≤ 1`, and
let `ψ` be `C³` with `|ψ| ≤ 1`, `|ψ'| ≤ A1`, `|ψ''| ≤ A2`, `|ψ'''| ≤ M`, and `C ≥ 1`. If every
stage satisfies the fourth-moment bound `h_stage_fourth` (which holds by
`stage_fourth_half_lowDegree`) and every cube influence of the harmonic extension `P` is at most
`τ`, then
  `|E_{ν_r} ψ(f) - gaussianMeanP n (1/2) (ψ ∘ P)|
    ≤ C (2 + (1-1/2)⁻¹) √d + n (M/6) √(τ³) (√2 / √(1-1/2) + 3) √(9^d)`. -/
theorem invariance_smooth_slice_raw_half_lowDegree_stageCubeInfluence
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hp : (1 / 2 : ℝ) = r / n)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (τ : ℝ)
    (h_stage_fourth :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω : CubeGaussian.Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ)
          ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n (1 / 2 : ℝ) (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * ((2 + (1 - (1 / 2 : ℝ))⁻¹) * Real.sqrt d)) +
      (n * ((M / 6) * (Real.sqrt (τ ^ 3) *
        ((Real.sqrt 2 * (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹ + 3) * Real.sqrt ((9 : ℝ) ^ d))))) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have h_stage_pack := CubeGaussian.polySplitB_stage_meas_abs2_abs4_half
    (n := n) (r := r) (f := f)
  have h_stage_meas := h_stage_pack.1
  have h_stage_abs2_int := h_stage_pack.2.1
  have h_stage_abs4_int := h_stage_pack.2.2
  have h_stage_cubeL2 :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (cubeL2Sq n (1 / 2 : ℝ)
                (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := by
    exact stage_cubeL2_bound_half_lowDegree
      (n := n) (r := r) (f := f) (d := d)
      h_stage_fourth h_stage_meas h_stage_abs2_int h_stage_abs4_int
  have h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
          ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    have h_stage_cube :
        ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
          CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
            ≤ Real.sqrt (((9 : ℝ) ^ d) *
                (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                  (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
      exact CubeGaussian.stage_cubeInfluence_bound_half_lowDegree_of_stage_cubeL2_bound
        (n := n) (r := r) (f := f) (d := d) h_stage_cubeL2
    exact CubeGaussian.polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ)
      h_stage_cube h_infl_le
  let B : Fin n → ℝ := fun _ => Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)
  have hB :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ B k := by
    intro s k hk
    have hstage :
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k := by
      exact CubeGaussian.polySplitBStageThirdMoment_le_sup
        (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ)) (k := k) (s := s) hk
    have hsupk :=
      h_polySplitB_sup k
    exact hstage.trans (by simpa [B] using hsupk)
  have hB_nonneg : ∀ k : Fin n, 0 ≤ B k := by
    intro k
    simp [B]
  have hmain :=
    CubeGaussian.sliceMean_close_gaussianMeanP_of_polySplitB_bounds
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := (1 / 2 : ℝ)) (hp := hp) (hp_pos := by norm_num) (hp_lt_one := by norm_num)
      (hψ := hψ) (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (C := C) (hψ_bdd := hψ_bdd) (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (B := B) (hB := hB) (hB_nonneg := hB_nonneg)
  simpa [B, Finset.sum_const, Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm] using hmain

/-- The stage fourth-moment bound at `p = 1/2`: for `f` of degree at most `d` (with
`d ≤ min(r, n-r)`), every coordinate `k` and stage `s ∌ k` satisfy
`E|polySplitB q k|⁴ ≤ 9^d · ‖∂ₖ P‖₂⁴` at the stage-`s` hybrid point, where `q` is the scaled
polynomial of the harmonic extension. -/
lemma stage_fourth_half_lowDegree
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      (∫ ω : CubeGaussian.Ω n,
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ)
        ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
  intro k s hk
  have hfour :
      (∫ ω : CubeGaussian.Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ)
          ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      ((9 : ℝ) ^ d) *
        ((cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
    have hfour_eval := CubeGaussian.stage_polySplitB_abs_pow_four_le_pow9_degree_mul_cubeL2Sq_sq
      (n := n) (r := r) (d := d) (f := f) (hd := hd) (hdeg := hdeg) (k := k) (s := s)
    have hq :=
      CubeGaussian.cubeL2Sq_evalOnStdBoolHalf_discreteDerivative_scaled_harmonicExtension_eq_quarter_harmonicBoolDeriv
        (n := n) (r := r) (f := f) (k := k)
    have hL2_nonneg :
        0 ≤ cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k) := by
      unfold cubeL2Sq
      refine Finset.sum_nonneg ?_
      intro x hx
      refine mul_nonneg ?_ ?_
      · positivity
      · exact cubeWeight_nonneg n (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
    have hquarter_sq :
        (((1 / 4 : ℝ) *
            cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ))
          ≤
        (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
      have hquarter_sq_le_one : ((1 / 4 : ℝ) ^ (2 : ℕ)) ≤ 1 := by norm_num
      have hsq_nonneg :
          0 ≤
            (cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
        positivity
      calc
        (((1 / 4 : ℝ) *
              cubeL2Sq n (1 / 2 : ℝ)
                (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ))
            = ((1 / 4 : ℝ) ^ (2 : ℕ)) *
                (cubeL2Sq n (1 / 2 : ℝ)
                  (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
              ring
        _ ≤ 1 *
              (cubeL2Sq n (1 / 2 : ℝ)
                (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right hquarter_sq_le_one hsq_nonneg
        _ = (cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
              ring
    have hsq_bridge :
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.evalOnStdBoolHalf (n := n)
            (discreteDerivativePoly
              (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k)) ^ (2 : ℕ))
          ≤
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
      calc
        (cubeL2Sq n (1 / 2 : ℝ)
          (CubeGaussian.evalOnStdBoolHalf (n := n)
            (discreteDerivativePoly
              (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k)) ^ (2 : ℕ))
            =
          (((1 / 4 : ℝ) *
            cubeL2Sq n (1 / 2 : ℝ)
              (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
              rw [hq]
        _ ≤
          (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) :=
          hquarter_sq
    calc
      (∫ ω : CubeGaussian.Ω n,
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (4 : ℕ)
        ∂(CubeGaussian.μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.evalOnStdBoolHalf (n := n)
              (discreteDerivativePoly
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k)) ^ (2 : ℕ)) := by
            simpa using hfour_eval
      _ ≤
        ((9 : ℝ) ^ d) *
          ((cubeL2Sq n (1 / 2 : ℝ)
            (CubeGaussian.harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hsq_bridge (by positivity)
  exact hfour

/-- The multilinear polynomial of the harmonic extension of `f` with the coefficient of each
monomial `S` multiplied by `√(1/2 · (1 - 1/2))^|S|`: the polynomial in standardized variables used
in the cube-to-Gaussian Lindeberg step at `p = 1/2`. -/
noncomputable def halfScaledPoly {n r : ℕ} (f : Slice n r → ℝ) : MultilinearPoly n :=
  MultilinearPoly.scaleByCard
    (Real.sqrt (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))))
    (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))

/-- Distributivity for the third-moment integrand of the Lindeberg step:
`|B|³ (|Z_{s,k}|³ + |Z_{s∪{k},k}|³) = |B|³ |Z_{s,k}|³ + |B|³ |Z_{s∪{k},k}|³`, where
`B = polySplitB (halfScaledPoly f) k` at the stage-`s` point and `Z_t = replaceOn X Y t`. -/
lemma rhs_integrand_half_split
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (s : Finset (Fin n)) (k : Fin n) :
    (fun ω : CubeGaussian.Ω n =>
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
      (|LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
       |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ)))
      =
    (fun ω : CubeGaussian.Ω n =>
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)
      +
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ)) := by
  funext ω
  ring_nf

/-- At `p = 1/2` and `k ∉ s`, coordinate `k` of the stage-`s` point is the standardized bit
`X_k = ±1`, so its absolute cube is `1`. -/
lemma replaceOn_abs_pow_three_eq_one_half_of_not_mem
    {n : ℕ} [DecidableEq (Fin n)]
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (fun ω : CubeGaussian.Ω n =>
      |LindebergTelescope.replaceOn
        (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ))
      = (fun _ : CubeGaussian.Ω n => (1 : ℝ)) := by
  funext ω
  cases hbit : (ω k).1
  · calc
      |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)
          = |CubeGaussian.stdBool (1 / 2 : ℝ) false| ^ (3 : ℕ) := by
              simp only [LindebergTelescope.replaceOn, hk, ↓reduceIte, CubeGaussian.X, one_div, hbit]
      _ = (1 : ℝ) := by
          have hfalse : CubeGaussian.stdBool (1 / 2 : ℝ) false = (-1 : ℝ) :=
            CubeGaussian.stdBool_half_false
          rw [hfalse]
          norm_num
  · calc
      |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)
          = |CubeGaussian.stdBool (1 / 2 : ℝ) true| ^ (3 : ℕ) := by
              simp only [LindebergTelescope.replaceOn, hk, ↓reduceIte, CubeGaussian.X, one_div, hbit]
      _ = (1 : ℝ) := by
          have htrue : CubeGaussian.stdBool (1 / 2 : ℝ) true = (1 : ℝ) :=
            CubeGaussian.stdBool_half_true
          rw [htrue]
          norm_num

/-- For `k ∉ s`, the third-moment integrand of the Lindeberg step at `p = 1/2` equals
`|B|³ + |B|³ |Y_k|³`, with `B = polySplitB (halfScaledPoly f) k` at the stage-`s` point. -/
lemma rhs_integrand_half_eq_sum_simple_of_not_mem
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (fun ω : CubeGaussian.Ω n =>
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
      (|LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
       |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ)))
      =
    (fun ω : CubeGaussian.Ω n =>
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)
      +
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ)) := by
  funext ω
  have hsplit := congrFun (rhs_integrand_half_split (n := n) (r := r) (f := f) (s := s) (k := k)) ω
  have hXone := congrFun (replaceOn_abs_pow_three_eq_one_half_of_not_mem (n := n) (s := s) (k := k) hk) ω
  have hXone' :
      |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (2⁻¹ : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) = 1 := by
    simpa [one_div] using hXone
  calc
    |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
      (|LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
       |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ))
      =
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ)
      +
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ) := hsplit
    _ =
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) * 1
      +
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ) := by
            simp only [one_div, hXone', mul_one]
    _ =
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)
      +
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ) := by
            ring

/-- For `k ∉ s`, the third-moment integrand of the Lindeberg step at `p = 1/2` is integrable if
`|B|³` and `|B|³ |Y_k|³` are, with `B = polySplitB (halfScaledPoly f) k` at the stage-`s` point. -/
lemma integrable_rhs_integrand_half_of_two_terms
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s)
    (hB3 :
      MeasureTheory.Integrable (fun ω : CubeGaussian.Ω n =>
        |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ))
        (CubeGaussian.μ (n := n) (1 / 2 : ℝ)))
    (hB3Y3 :
      MeasureTheory.Integrable (fun ω : CubeGaussian.Ω n =>
        |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ))
        (CubeGaussian.μ (n := n) (1 / 2 : ℝ))) :
    MeasureTheory.Integrable (fun ω : CubeGaussian.Ω n =>
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
      (|LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s k ω| ^ (3 : ℕ) +
       |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ)))
      (CubeGaussian.μ (n := n) (1 / 2 : ℝ)) := by
  have hsum : MeasureTheory.Integrable (fun ω : CubeGaussian.Ω n =>
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ)
      +
      |Lindeberg.polySplitB (halfScaledPoly (n := n) (r := r) f) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) s i ω)| ^ (3 : ℕ) *
        |LindebergTelescope.replaceOn
          (n := n) (CubeGaussian.X n (1 / 2 : ℝ)) (CubeGaussian.Y n) (insert k s) k ω| ^ (3 : ℕ))
      (CubeGaussian.μ (n := n) (1 / 2 : ℝ)) := hB3.add hB3Y3
  refine hsum.congr ?_
  filter_upwards with ω
  exact (congrFun (rhs_integrand_half_eq_sum_simple_of_not_mem (n := n) (r := r)
    (f := f) (s := s) (k := k) hk) ω).symm





end Invariance.FKMW
