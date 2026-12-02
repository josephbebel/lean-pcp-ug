import Invariance.FKMW.TwoVariable.TriBumpMollify
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.LinearSumPoly
open Finset

/-!
# The triangular cutoff in terms of the standardized Hamming weight

`Invariance.FKMW.TwoVariable.TriBumpMollify` writes the cube cutoff as
`triBump σ ((linearSumPoly n).eval (stdBool ∘ x))`. When `p = r/n` this equals
`triBump σ (SBool n r p x)`, where `StandardizedWeight.SBool n r p x = (|x| - r)/√(np(1-p))` is the
standardized Hamming weight (`linearSumPoly_eval_stdBool_eq_SBool`). The file then restates the
two-variable invariance bound for `E[ψ(f) · triBump σ (SBool)]` in the notation of
Filmus–Kindler–Mossel–Wimmer (`abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_mollify`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

namespace TwoVarInvariance
open Slice Boolean

open CutoffMassCube CutoffBump LipschitzSmoothApprox1D StandardizedWeight

variable {n r : ℕ}

/-- For `p0 = r/n`, the standardized linear sum of the standardized bits `stdBool p0 (x i)` is the
standardized Hamming weight `SBool n r p0 x`. -/
lemma linearSumPoly_eval_stdBool_eq_SBool
    (hn_pos : 0 < n) (p0 : ℝ) (hp : p0 = (r : ℝ) / n) (x : Fin n → Bool) :
    (linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)) =
      StandardizedWeight.SBool n r p0 x := by
  classical
  -- Rewrite the slice-size parameter `r` as `n*p0`.
  have hr : (r : ℝ) = (n : ℝ) * p0 :=
    StandardizedWeight.cast_r_eq_n_mul_p_of_hp (n := n) (r := r) hn_pos (p := p0) hp
  simp only [CubeGaussian.stdBool, div_eq_mul_inv, CutoffMassCube.linearSumPoly_eval, one_mul,
    StandardizedWeight.SBool_def, hr, mul_comm, mul_left_comm]

  -- Rewrite the cube sum as `hammingWeight`.
  have hsum_bool :
      (∑ i : Fin n, (if x i then (1 : ℝ) else 0)) = (hammingWeight x : ℝ) := by
    classical
    simp [hammingWeight]

  have hsum_sub :
      (∑ i : Fin n, ((if x i then (1 : ℝ) else 0) - p0)) =
        (hammingWeight x : ℝ) - p0 * (n : ℝ) := by
    classical
    simp [Finset.sum_sub_distrib, hsum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]

  have hinv_sqrt :
      (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (p0 * (1 - p0)))⁻¹ =
        (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ := by
    have harg : p0 * ((n : ℝ) * (1 - p0)) = (n : ℝ) * (p0 * (1 - p0)) := by
      ring_nf
    have hsqrt_mul :
        Real.sqrt ((n : ℝ) * (p0 * (1 - p0))) = Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0)) := by
      have hn : 0 ≤ (n : ℝ) := by positivity
      simp
    calc
      (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (p0 * (1 - p0)))⁻¹
          = (Real.sqrt (p0 * (1 - p0)))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
              simp [mul_comm]
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0)))⁻¹ := by
            simp only [mul_comm, mul_inv_rev]
      _ = (Real.sqrt ((n : ℝ) * (p0 * (1 - p0))))⁻¹ := by
            simp [hsqrt_mul]
      _ = (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ := by
            simp [harg]

  have : (∑ i : Fin n, ((if x i = true then 1 else 0) - p0)) =
      (hammingWeight x : ℝ) - p0 * (n : ℝ) := by
    simpa using hsum_sub
  have hsum_mul :
      (∑ i : Fin n, ((if x i = true then 1 else 0) - p0) * (Real.sqrt (p0 * (1 - p0)))⁻¹) =
        (∑ i : Fin n, ((if x i = true then 1 else 0) - p0)) * (Real.sqrt (p0 * (1 - p0)))⁻¹ := by
    simpa using
      (Finset.sum_mul (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => ((if x i = true then 1 else 0) - p0))
        (a := (Real.sqrt (p0 * (1 - p0)))⁻¹)).symm
  rw [hsum_mul, this]
  set T : ℝ := (hammingWeight x : ℝ) - p0 * (n : ℝ)
  calc
    (Real.sqrt (n : ℝ))⁻¹ * (T * (Real.sqrt (p0 * (1 - p0)))⁻¹) =
        T * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (p0 * (1 - p0)))⁻¹) := by
          simp only [mul_comm, mul_assoc, T]
    _ = T * (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ := by
          simp [hinv_sqrt, T]
    _ = (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ * T := by
          simp [mul_comm, T]

/-- The bound of `abs_gaussianMean_sub_cubeMeanP_prod_triBump_le_of_mollify` with `p0 = r/n`, the
cube cutoff written as `triBump σ (SBool n r p0 x)` and the Gaussian cutoff as
`triBump σ ((∑ i, z i)/√n)`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_mollify
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ) (p0 : ℝ) (hp : p0 = (r : ℝ) / n) (hp0 : 0 < p0) (hp1 : p0 < 1)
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
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            triBump σ (StandardizedWeight.SBool n r p0 x))|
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
  intro δχ Aχ1 Aχ2 Mχ
  classical
  have hmain :=
    abs_gaussianMean_sub_cubeMeanP_prod_triBump_le_of_mollify
      (n := n) (r := r) (f := f) (p0 := p0) hp0 hp1
      (d := d) (hd := hd) (hdeg := hdeg)
      (τ := τ) (h_infl_le := h_infl_le)
      (T := T) (hSumInfl := hSumInfl)
      (σ := σ) (hσ_pos := hσ_pos) (k := k)
      (ψ := ψ) (hψ := hψ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
  -- Rewrite `linearSumPoly.eval` as `SBool` on the cube and as `(∑ z)/√n` on the Gaussian side.
  simpa [δχ, Aχ1, Aχ2, Mχ, CutoffMassCube.linearSumPoly_eval, div_eq_mul_inv, mul_assoc, mul_comm,
    mul_left_comm,
    linearSumPoly_eval_stdBool_eq_SBool (n := n) (r := r) hn_pos (p0 := p0) hp] using hmain

end TwoVarInvariance

end

end

end Invariance.FKMW
