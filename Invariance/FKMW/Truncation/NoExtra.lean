import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Influence.LowSlice
import Invariance.FKMW.Truncation.Core
import Invariance.FKMW.Truncation.Errors

/-!
# Truncated Lipschitz slice invariance without auxiliary hypotheses

Removes the hypotheses `2*d ≤ n`, `(avg f)^2 ≤ 1` and `0 < d` from
`invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate`.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}
/-- Slice/Gaussian invariance for a `C`-Lipschitz test `ψ`, assuming only `Var f ≤ 1` (the
paper's normalization) instead of the separate hypotheses `2d ≤ n`, `(avg f)² ≤ 1` and `0 < d` of
`invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate`. The bound has the same
form, with the second moments replaced by those of `f - avg f` and `Hf - avg f`. In the proof,
`2d ≤ n` follows from `hn_large` when `d > 0`; the mean bound is removed by centering `f` and
translating `ψ`; and for `d = 0` the function `f` is constant and the left side vanishes. -/
theorem invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate_noExtra
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (k : ℕ) (Mtr : ℝ) (hMtr : 0 < Mtr)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      truncationPackagingRhs n d k p Mtr C (truncationTauCube n d p τslice)
        (truncationKernelThird k) +
      ((C : ℝ) ^ 2 / Mtr) * (avg (fun S : Slice n r => (f S - avg f) ^ 2)
        + gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ))) := by
  classical
  let τcube : ℝ := truncationTauCube n d p τslice
  let K3 : ℝ := truncationKernelThird k
  let δ : ℝ := (max 1 (C / Mtr)) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  -- Normalize `DecidableEq` so downstream `degreeProj` lemmas don't get stuck.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  by_cases hd0 : d = 0
  · -- `d = 0`: `hdeg` forces `f` to be constant, so the LHS is 0 and the RHS is nonnegative.
    have hr_pos : 0 < r := by
      have hr0 : r ≠ 0 := by
        intro hr0
        have hp0 : p = 0 := by
          rw [hp, hr0]
          simp
        have hfalse : (0 : ℝ) < 0 := by simp [hp0] at hp_pos
        exact (lt_irrefl (0 : ℝ)) hfalse
      exact Nat.pos_of_ne_zero hr0
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hr_lt_n : r < n := by
      have hdiv : (r : ℝ) / (n : ℝ) < 1 := by simpa [hp] using hp_lt_one
      have hrR : (r : ℝ) < (n : ℝ) := (div_lt_one hn_posR).1 hdiv
      exact_mod_cast hrR
    have hdeg_pos : ∀ s : ℕ, 0 < s → degreeProj s f = 0 := by
      intro s hs
      have hs' : d < s := by simpa [hd0] using hs
      exact hdeg s hs'
    have hf_const : f = fun _ => avg f :=
      slice_eq_const_avg_of_degreeProj_eq_zero_pos (n := n) (r := r) (hr := hr_pos) (hrn := hr_lt_n)
        (f := f) hdeg_pos
    set c : ℝ := avg f
    have hharm : harmonicExtension (n := n) (r := r) f = fun _ => c := by
      rw [hf_const]
      simpa [c] using (harmonicExtension_const (n := n) (r := r) (hrn := hrn) (avg f))
    have havgψ : avg (fun S : Slice n r => ψ (f S)) = ψ c := by
      have hfun : (fun S : Slice n r => ψ (f S)) = fun _ : Slice n r => ψ c := by
        funext S
        have hfS : f S = c := by simpa [c] using congrArg (fun g => g S) hf_const
        simp [hfS]
      rw [hfun]
      simpa using (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) (hrn := hr_lt_n) (ψ c))
    have hgaussψ : gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) = ψ c := by
      unfold gaussianMeanP
      have hfun :
          (fun z : Fin n → ℝ =>
              ψ
                (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i))) =
            fun _z : Fin n → ℝ => ψ c := by
        funext z
        simp [hharm, c]
      rw [hfun]
      simp [Gaussian.gaussianMean, _root_.gaussianMean]
    have hLHS0 :
        |avg (fun S : Slice n r => ψ (f S)) -
            gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| = 0 := by
      simp [havgψ, hgaussψ]
    have hRHS_nonneg :
        0 ≤
          ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
          (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) *
              Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
          (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
          ((C : ℝ) ^ 2 / Mtr) * (avg (fun S : Slice n r => (f S - avg f) ^ 2) +
            gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ))) := by
      have hMtr0 : 0 ≤ Mtr := le_of_lt hMtr
      have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
      have hp1_0 : 0 ≤ (1 - p) := le_of_lt hp1_pos
      have hp0 : 0 ≤ p := le_of_lt hp_pos
      have hmax0 : 0 ≤ max Mtr C := le_trans hMtr0 (le_max_left _ _)
      have hsum0 : 0 ≤ (1 / p + 1 / (1 - p) : ℝ) :=
        add_nonneg (one_div_nonneg.mpr hp0) (one_div_nonneg.mpr hp1_0)
      have hterm1 :
          0 ≤ (max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
        have h12 : 0 ≤ (max Mtr C) * Real.sqrt d := mul_nonneg hmax0 (Real.sqrt_nonneg _)
        exact mul_nonneg h12 hsum0
      have hK3_nonneg : 0 ≤ K3 := by
        have hfun : 0 ≤ fun t : ℝ => |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t| :=
          fun _t => abs_nonneg _
        simpa [K3, truncationKernelThird] using (MeasureTheory.integral_nonneg hfun)
      have hterm2 :
          0 ≤ ((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
              ((n : ℝ) *
                Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) := by
        have hn0 : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        have hA0 : 0 ≤ ((Mtr * K3) / 6 : ℝ) :=
          div_nonneg (mul_nonneg hMtr0 hK3_nonneg) (by norm_num : (0 : ℝ) ≤ (6 : ℝ))
        have hB0 : 0 ≤ ((1 / Real.sqrt (p * (1 - p))) + 3 : ℝ) :=
          add_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (by norm_num)
        have hC0 :
            0 ≤ ((n : ℝ) *
              Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)) : ℝ) :=
          mul_nonneg hn0 (Real.sqrt_nonneg _)
        have hAB0 : 0 ≤ ((Mtr * K3) / 6 : ℝ) * ((1 / Real.sqrt (p * (1 - p))) + 3 : ℝ) :=
          mul_nonneg hA0 hB0
        exact mul_nonneg hAB0 hC0
      have hterm3 :
          0 ≤ 2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
        have hrOut0 : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut :=
          le_of_lt (LipschitzSmoothApprox1D.mollifierRadius_pos k)
        have h2 : (0 : ℝ) ≤ 2 := by norm_num
        exact mul_nonneg (mul_nonneg h2 hmax0) hrOut0
      have hterm4 :
          0 ≤ ((C : ℝ) ^ 2 / Mtr) *
              (avg (fun S : Slice n r => (f S - avg f) ^ 2) +
                gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ))) := by
        have hcoef0 : 0 ≤ (C : ℝ) ^ 2 / Mtr := by
          have : 0 ≤ (C : ℝ) ^ 2 := sq_nonneg C
          exact div_nonneg this hMtr0
        have hsq0 : 0 ≤ avg (fun S : Slice n r => (f S - avg f) ^ 2) := by
          have : 0 ≤ fun S : Slice n r => (f S - avg f) ^ 2 := fun _ => sq_nonneg _
          simpa using (avg_nonneg this)
        have hgsq0 :
            0 ≤ gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ)) := by
          unfold gaussianMeanP Gaussian.gaussianMean
          have hfun :
              0 ≤ fun z : Fin n → ℝ =>
                (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i) - avg f) ^ (2 : ℕ) :=
            fun _z => by
              simpa [pow_two] using (sq_nonneg _)
          simpa using (MeasureTheory.integral_nonneg hfun)
        have hsum : 0 ≤
            avg (fun S : Slice n r => (f S - avg f) ^ 2) +
              gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ)) :=
          add_nonneg hsq0 hgsq0
        exact mul_nonneg hcoef0 hsum
      have h12 : 0 ≤
          ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
            (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
              ((n : ℝ) *
                Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) :=
        add_nonneg hterm1 hterm2
      have h123 : 0 ≤
          ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
              (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
                ((n : ℝ) *
                  Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
            (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) :=
        add_nonneg h12 hterm3
      exact add_nonneg h123 hterm4
    rw [hLHS0]
    have hpack_eq :
        ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
          (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
            ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
          (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
        ((C : ℝ) ^ 2 / Mtr) *
          (avg (fun S : Slice n r => (f S - avg f) ^ 2) +
            gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ))) =
      truncationPackagingRhs n d k p Mtr C (truncationTauCube n d p τslice)
          (truncationKernelThird k) +
        ((C : ℝ) ^ 2 / Mtr) *
          (avg (fun S : Slice n r => (f S - avg f) ^ 2) +
            gaussianMeanP n p (fun x => (harmonicExtension f x - avg f) ^ (2 : ℕ))) := by
      simp [τcube, K3, truncationPackagingRhs, truncationTauCube, truncationKernelThird]
    exact le_trans hRHS_nonneg (le_of_eq hpack_eq)
  · -- `d > 0`: center `f` and translate `ψ`, then appeal to the core truncation theorem.
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_small : 2 * d ≤ n :=
      two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
    let μ : ℝ := avg f
    let f0 : Slice n r → ℝ := CenteredSlice.centered f
    let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
    have hψμ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψμ := by
      simpa [ψμ] using (CenteredSlice.translate_lipschitzWith (f := f) hψ)
    have havg0 : avg f0 = 0 := by
      simpa [f0] using (CenteredSlice.avg_centered_eq_zero (f := f))
    have hVar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
      simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
    have hMean0 : (avg f0) ^ 2 ≤ 1 := by
      simp [havg0]
    have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
      have hr_pos : 0 < r := by
        exact Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
      have hr_lt_n : r < n := by
        exact Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
      simpa [f0] using
        (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
          (hr := hr_pos) (hrn := hr_lt_n) hdeg)
    have hLHS :
        avg (fun S : Slice n r => ψμ (f0 S)) = avg (fun S : Slice n r => ψ (f S)) := by
      simp [ψμ, f0, CenteredSlice.translateByAvg_def, CenteredSlice.centered_def,
        sub_eq_add_neg, add_left_comm, add_comm]
    have hRHS :
        gaussianMeanP n p (fun x => ψμ (harmonicExtension f0 x)) =
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) := by
      simpa [f0, ψμ, μ] using
        (CenteredSlice.gaussianMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))
    have h_low_influence0 :
        ∀ i : Fin n, sliceInfluence (n := n) (r := r) f0 i ≤ τslice := by
      simpa [f0] using (CenteredSlice.sliceInfluence_le_of_centered (f := f) (τ := τslice) h_low_influence)
    have hmain :=
      invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f0) (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
        (hdeg := hdeg0) (hd_small := hd_small)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half) (hp_lt_one := hp_lt_one)
        (hn_large := hn_large)
        (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ := hψμ)
        (k := k) (Mtr := Mtr) (hMtr := hMtr)
        (hVar := hVar0) (hMean := hMean0) (hd_pos := hd_pos)
        (τslice := τslice) (h_low_influence := h_low_influence0)
    have hRHS_avgSq :
        avg (fun S : Slice n r => (f0 S) ^ 2) = avg (fun S : Slice n r => (f S - avg f) ^ 2) := by
      simp [f0, CenteredSlice.centered_def]
    have hRHS_gaussSq :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)) =
          gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
      simpa [f0] using
        (CenteredSlice.gaussianCenteredSecondMoment_eq (hrn := hrn) (p := p) (f := f))
    -- Rewrite the whole inequality back to `f`-notation.
    simpa [hLHS, hRHS, hRHS_avgSq, hRHS_gaussSq, τcube, δ, K3, μ] using hmain

end Invariance.FKMW
