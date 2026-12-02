import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Truncation.NoExtra
import Invariance.FKMW.Smooth.ApproximationBridge

/-!
# Slice invariance for Lipschitz test functions

This file proves the invariance principle on the slice (Filmus–Kindler–Mossel–Wimmer, *Invariance
principle on the slice*) for a `C`-Lipschitz test function `ψ` under slice-influence hypotheses
(`invariance_Lipschitz_slice`). The smooth invariance theorem is applied to a truncated and
mollified version of `ψ`. The file also contains the general step: if `ψs` approximates `ψ`
(pointwise, or in expectation on both sides) and satisfies a smooth invariance bound, then `ψ`
satisfies the same bound up to the additive approximation errors.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! ### Main Invariance Theorem -/

/-- If `ψ` is `C`-Lipschitz, `ψs` is continuous and within `δs` of `ψ` on the values of `f` and
within `δg` of `ψ` on the values of its harmonic extension, and `ψs` satisfies the invariance bound
`C ε (1/p + 1/(1-p))`, then `ψ` satisfies it with the additive loss `δs + δg`. -/
theorem invariance_Lipschitz_slice_wiring {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (ε : ℝ)
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (hψs_cont : Continuous ψs)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))|
        ≤ C * ε * (1 / p + 1 / (1 - p))) :
    |avg (fun S : Slice n r => ψ (f S)) -
     gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      C * ε * (1 / p + 1 / (1 - p)) + δs + δg := by
  have h_int_ψ :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
        (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := ⟨C, le_of_lt hC_pos⟩) hψ)
  simpa [add_assoc, add_comm, add_left_comm] using
    (invariance_lipschitz_from_pointwise_smooth_approx
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (B := C * ε * (1 / p + 1 / (1 - p)))
      (δs := δs) (δg := δg) hδs hδg
      hslice_pointwise hgauss_pointwise h_int_ψ hψs_cont hsmooth)

/-- **Invariance principle for the slice (Lipschitz version).**

Let `f` on `Slice n r` have degree projections vanishing above `d`, where
`d ≤ harmonicExtensionDegree f = min r (n-r)`, let `p = r/n` with `0 < p ≤ 1/2`,
`n ≥ d²/(p(1-p))`, variance of `f` at most `1`, and every slice influence of `f` at most `τslice`.
Then for every `C`-Lipschitz `ψ`, `|E_ν[ψ ∘ f] - E_{G_p}[ψ ∘ f̃]|` is bounded by the sum of four
explicit terms, with
`C1 = max 1 C`: `max(Mtr, C1) √d (1/p + 1/(1-p))`; a third-derivative term in
`K3 = ∫ |(mollifierKernel k)'''|` and the cube-influence bound `τcube` obtained from `τslice`;
`2 max(Mtr, C1) rOut`, where `rOut` is the outer radius of the mollifier bump of index `k`; and
`(C1²/Mtr) (E_ν[(f - E f)²] + E_{G_p}[(f̃ - E f)²])`.

The smooth approximant of `ψ` is constructed inside the proof by truncation at height `Mtr` and
mollification with the kernel of index `k`; both parameters are free, and the bound is not
optimized over them. -/
theorem invariance_Lipschitz_slice {n r : ℕ} [DecidableEq (Fin n)]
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
    let τcube : ℝ :=
      ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
    let C1 : ℝ := max 1 C
    let K3 : ℝ := ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))| ≤
        ((max Mtr C1) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
        (2 * (max Mtr C1) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
        ((C1 : ℝ) ^ 2 / Mtr) * (avg (fun S : Slice n r => (f S - avg f) ^ 2)
          + gaussianMeanP n p (fun x =>
            (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) := by
  intro τcube C1 K3
  classical
  let δ : ℝ := (max 1 (C1 / Mtr)) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  cases hd0 : d with
  | zero =>
      -- `d = 0`: the hypothesis `hdeg` forces `f` to be constant, so the LHS is 0.
      have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
        exact Subsingleton.elim _ _
      subst hinst
      have hr_pos : 0 < r := by
        -- derive `0 < r` from `0 < p = r/n` (if `r = 0` then `p = 0`)
        have hr0 : r ≠ 0 := by
          intro hr0
          have hp0 : p = 0 := by
            rw [hp, hr0]
            simp
          have hfalse : (0 : ℝ) < 0 := by simp [hp0] at hp_pos
          exact (lt_irrefl (0 : ℝ)) hfalse
        exact Nat.pos_of_ne_zero hr0
      have hr_lt_n : r < n := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hdiv : (r : ℝ) / (n : ℝ) < 1 := by simpa [hp] using hp_lt_one
        have hrR : (r : ℝ) < (n : ℝ) := (div_lt_one hnR).1 hdiv
        exact_mod_cast hrR
      have hdeg_pos : ∀ s : ℕ, 0 < s → degreeProj s f = 0 := by
        intro s hs
        have hs' : d < s := by simpa [hd0] using hs
        exact hdeg s hs'
      have hf_const : f = fun _ => avg f := by
        classical
        have hcomplete :=
          _root_.Slice.degreeProj_sum_eq (n := n) (r := r) (hr := hr_pos) (hrn := hr_lt_n) f
        have hdeg0 :=
          _root_.Slice.SpectralUtils.degreeProj_zero_eq_avg (n := n) (r := r) hr_pos hr_lt_n f
        ext S
        have hsum :
            (∑ t ∈ Finset.range (maxDeg n r + 1), degreeProj t f S) = degreeProj 0 f S := by
          classical
          refine (Finset.sum_eq_single (s := Finset.range (maxDeg n r + 1))
            (f := fun t => degreeProj t f S) 0 ?_ ?_)
          · intro t ht ht0
            have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
            have htdeg : degreeProj t f = 0 := hdeg_pos t ht_pos
            simpa using congrArg (fun g => g S) htdeg
          · intro h0not
            have h0mem : 0 ∈ Finset.range (maxDeg n r + 1) := by simp
            exact (False.elim (h0not h0mem))
        have hfS :
            (∑ t ∈ Finset.range (maxDeg n r + 1), degreeProj t f S) = f S := by
          simpa using congrArg (fun g => g S) hcomplete
        calc
          f S = ∑ t ∈ Finset.range (maxDeg n r + 1), degreeProj t f S := hfS.symm
          _ = degreeProj 0 f S := hsum
          _ = avg f := by simpa using congrArg (fun g => g S) hdeg0
      set c : ℝ := avg f
      have hf_const' : f = fun _ => c := by simpa [c] using hf_const
      have hharm :
          harmonicExtension (n := n) (r := r) f = fun _ => c := by
        rw [hf_const']
        simpa using (harmonicExtension_const (n := n) (r := r) (hrn := hrn) c)
      have habs0 :
          |avg (fun S : Slice n r => ψ (f S)) -
              gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))| = 0 := by
        have havgψ : avg (fun S : Slice n r => ψ (f S)) = ψ c := by
          have hfun : (fun S : Slice n r => ψ (f S)) = fun _ : Slice n r => ψ c := by
            funext S
            simp [hf_const']
          -- average of a constant
          rw [hfun]
          simpa using (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) (hrn := hr_lt_n) (ψ c))
        have hgaussψ :
            gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) = ψ c := by
          -- gaussian mean of a constant
          have hfun :
              (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) = fun _x => ψ c := by
            funext x
            simp [hharm, c]
          rw [hfun]
          have :
              MeasureTheory.IsProbabilityMeasure
                (MeasureTheory.Measure.pi
                  (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
            infer_instance
          simp [gaussianMeanP, Gaussian.gaussianMean, _root_.gaussianMean, MeasureTheory.integral_const]
        simp [havgψ, hgaussψ]
      -- RHS is a sum of nonnegative terms.
      have hK3_nonneg : 0 ≤ K3 := by
        have : (0 : ℝ) ≤ ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t| := by
          simpa using (MeasureTheory.integral_nonneg (fun _t => abs_nonneg _))
        simpa [K3] using this
      have hrOut_nonneg : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
        have : 0 < (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
          simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
            (LipschitzSmoothApprox1D.mollifierRadius_pos k)
        exact le_of_lt this
      have hterm1_nonneg :
          0 ≤ (max Mtr C1) * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
        have hmax_nonneg : 0 ≤ max Mtr C1 := le_trans (le_of_lt hMtr) (le_max_left _ _)
        have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
        have hsum_nonneg : 0 ≤ (1 / p + 1 / (1 - p)) := by
          exact add_nonneg
            (one_div_nonneg.mpr (le_of_lt hp_pos))
            (one_div_nonneg.mpr (le_of_lt hp1_pos))
        have : 0 ≤ (max Mtr C1) * Real.sqrt d := mul_nonneg hmax_nonneg (Real.sqrt_nonneg _)
        exact mul_nonneg this hsum_nonneg
      have hterm2_nonneg :
          0 ≤
            (Mtr * K3 / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              ((n : ℝ) * Real.sqrt ((CubeGaussian.replaceOnK p ^ (2 : ℕ)) ^ d * τcube ^ (3 : ℕ))) := by
        have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
        have hcoef1 : 0 ≤ Mtr * K3 / 6 := by
          have : 0 ≤ Mtr * K3 := mul_nonneg hMtr_nonneg hK3_nonneg
          exact div_nonneg this (by norm_num : (0 : ℝ) ≤ (6 : ℝ))
        have hcoef2 : 0 ≤ (1 / Real.sqrt (p * (1 - p)) + 3) := by
          have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) :=
            one_div_nonneg.mpr (Real.sqrt_nonneg _)
          exact add_nonneg this (by positivity)
        have hcoef3 :
            0 ≤ (n : ℝ) * Real.sqrt ((CubeGaussian.replaceOnK p ^ (2 : ℕ)) ^ d * τcube ^ (3 : ℕ)) := by
          have : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
          exact mul_nonneg this (Real.sqrt_nonneg _)
        have hab : 0 ≤ (Mtr * K3 / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) :=
          mul_nonneg hcoef1 hcoef2
        exact mul_nonneg hab hcoef3
      have hterm3_nonneg :
          0 ≤ 2 * (max Mtr C1) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
        have hmax_nonneg : 0 ≤ max Mtr C1 := le_trans (le_of_lt hMtr) (le_max_left _ _)
        have : 0 ≤ (2 : ℝ) * (max Mtr C1) := mul_nonneg (by norm_num) hmax_nonneg
        exact mul_nonneg this hrOut_nonneg
      have hterm4_nonneg :
          0 ≤
            ((C1 : ℝ) ^ 2 / Mtr) *
              (avg (fun S : Slice n r => (f S - avg f) ^ 2) +
                gaussianMeanP n p (fun x =>
                  (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) := by
        have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
        have hcoef : 0 ≤ (C1 : ℝ) ^ 2 / Mtr := by
          exact div_nonneg (sq_nonneg _) hMtr_nonneg
        have havg_nonneg :
            0 ≤ avg (fun S : Slice n r => (f S - avg f) ^ 2) := by
          refine avg_nonneg (α := Slice n r) (f := fun S => (f S - avg f) ^ 2) ?_
          intro S
          simpa [pow_two] using sq_nonneg (f S - avg f)
        have hgauss_nonneg :
            0 ≤ gaussianMeanP n p (fun x =>
              (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
          unfold gaussianMeanP Gaussian.gaussianMean
          refine MeasureTheory.integral_nonneg ?_
          intro x
          simpa [pow_two] using sq_nonneg (harmonicExtension (n := n) (r := r) f
            (fun i => p + Real.sqrt (p * (1 - p)) * x i) - avg f)
        have hs : 0 ≤
            avg (fun S : Slice n r => (f S - avg f) ^ 2) +
              gaussianMeanP n p (fun x =>
                (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
          exact add_nonneg havg_nonneg hgauss_nonneg
        exact mul_nonneg hcoef hs
      have hRHS_nonneg :
          0 ≤
            (max Mtr C1) * Real.sqrt d * (1 / p + 1 / (1 - p)) +
            Mtr * K3 / 6 * (1 / Real.sqrt (p * (1 - p)) + 3) *
                ((n : ℝ) * Real.sqrt ((CubeGaussian.replaceOnK p ^ (2 : ℕ)) ^ d * τcube ^ (3 : ℕ))) +
            2 * (max Mtr C1) * (LipschitzSmoothApprox1D.mollifierBump k).rOut +
            (C1 ^ 2 / Mtr) * (avg (fun S : Slice n r => (f S - avg f) ^ 2) +
              gaussianMeanP n p (fun x =>
                (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) := by
        exact add_nonneg
          (add_nonneg
            (add_nonneg hterm1_nonneg hterm2_nonneg)
            hterm3_nonneg)
          hterm4_nonneg
      simpa [habs0, hd0] using hRHS_nonneg
    | succ d' =>
        have hd_pos : 0 < d := by simp [hd0]
        -- Center `f` and translate `ψ` so the LHS is unchanged.
        let μ : ℝ := avg f
        let f0 : Slice n r → ℝ := CenteredSlice.centered f
        let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
        have hψμ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψμ := by
          simpa [ψμ] using (CenteredSlice.translate_lipschitzWith (f := f) hψ)
        have h_low_influence0 : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f0 i ≤ τslice := by
          simpa [f0] using (CenteredSlice.sliceInfluence_le_of_centered (f := f) (τ := τslice) h_low_influence)
        have havg0 : avg f0 = 0 := by
          simpa [f0] using (CenteredSlice.avg_centered_eq_zero (f := f))
        have hVar0 : avg (fun S : Slice n r => (f0 S) ^ 2) - (avg f0) ^ 2 ≤ 1 := by
          simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
        have hMean0 : (avg f0) ^ 2 ≤ 1 := by
          simp [havg0]
        have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
          have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
            exact Subsingleton.elim _ _
          cases hinst
          have hr_pos : 0 < r := by
            exact Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
          have hr_lt_n : r < n := by
            exact Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
          simpa [f0] using
            (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
              (hr := hr_pos) (hrn := hr_lt_n) hdeg)

        have hhex :
            harmonicExtension (n := n) (r := r) f0 =
              fun x => harmonicExtension (n := n) (r := r) f x - μ := by
          simpa [f0, μ] using
            (CenteredSlice.harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f))

        have hC1_pos : 0 < C1 := by
          have : (0 : ℝ) < (1 : ℝ) := by norm_num
          exact lt_of_lt_of_le this (le_max_left 1 C)
        have hC1_ge_one : (1 : ℝ) ≤ C1 := le_max_left 1 C
        have hψμ1 : LipschitzWith ⟨C1, le_of_lt hC1_pos⟩ ψμ := by
          have hle : (⟨C, le_of_lt hC_pos⟩ : NNReal) ≤ ⟨C1, le_of_lt hC1_pos⟩ := by
            exact (show C ≤ C1 from le_max_right 1 C)
          exact hψμ.weaken hle

        -- Apply the mollify+truncate theorem to the centered function.
        have hmain :=
          (invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate_noExtra
            (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
            (f := f0) (d := d) (hd := hd) (hdeg := hdeg0)
            (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half) (hp_lt_one := hp_lt_one)
            (hn_large := hn_large)
            (ψ := ψμ) (C := C1) (hC_pos := hC1_pos) (hψ := hψμ1)
            (k := k) (Mtr := Mtr) (hMtr := hMtr)
            (hVar := hVar0)
            (τslice := τslice) (h_low_influence := h_low_influence0))
        -- Rewrite the centered/translated statement back to `ψ ∘ f` and `ψ ∘ harmonicExtension f`.
        have hLHS_avg :
            avg (fun S : Slice n r => ψμ (f0 S)) = avg (fun S : Slice n r => ψ (f S)) := by
          simp [ψμ, f0, CenteredSlice.translateByAvg_def, CenteredSlice.centered_def,
            sub_eq_add_neg, add_left_comm, add_comm]
        have hLHS_gauss :
            gaussianMeanP n p (fun x => ψμ (harmonicExtension (n := n) (r := r) f0 x)) =
              gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) := by
          simpa [f0, ψμ, μ] using
            (CenteredSlice.gaussianMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))
        have hRHS_avgSq :
            avg (fun S : Slice n r => (f0 S) ^ 2) = avg (fun S : Slice n r => (f S - avg f) ^ 2) := by
          simp [f0, CenteredSlice.centered_def]
        have hRHS_avgSq' :
            avg (fun S : Slice n r => (f0 S - avg f0) ^ 2) = avg (fun S : Slice n r => (f0 S) ^ 2) := by
          simp [havg0]
        have hRHS_gaussSq :
            gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)) =
              gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
          simpa [f0] using
            (CenteredSlice.gaussianCenteredSecondMoment_eq (hrn := hrn) (p := p) (f := f))
        have hRHS_gaussSq' :
            gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x - avg f0) ^ (2 : ℕ)) =
              gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ (2 : ℕ)) := by
          simp [havg0]
        have := hmain
        simpa [hd0, Nat.succ_eq_add_one, hLHS_avg, hLHS_gauss, hRHS_avgSq, hRHS_avgSq',
          hRHS_gaussSq, hRHS_gaussSq', τcube, C1, δ, K3,
          truncationPackagingRhs, truncationTauCube, truncationKernelThird] using this

/-- If `ψs` is within `δs` of `ψ` in slice expectation (of `ψ ∘ f`), within `δg` in Gaussian
expectation (of `ψ ∘ f̃`), and satisfies the invariance bound `C ε (1/p + 1/(1-p))`, then `ψ`
satisfies it with the additive loss `δs + δg`. -/
theorem invariance_Lipschitz_slice_from_smoothApprox {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ ψs : ℝ → ℝ)
    (C ε δs δg : ℝ)
    (hslice :
      |avg (fun S : Slice n r => ψ (f S)) -
          avg (fun S : Slice n r => ψs (f S))| ≤ δs)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))|
        ≤ C * ε * (1 / p + 1 / (1 - p)))
    (hgauss :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ δg) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension f x))|
      ≤ C * ε * (1 / p + 1 / (1 - p)) + δs + δg := by
  have h :=
    invariance_lipschitz_from_smooth_approx
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (B := C * ε * (1 / p + 1 / (1 - p)))
      (δs := δs) (δg := δg)
      hslice hsmooth hgauss
  simpa [add_assoc, add_comm, add_left_comm] using h

/-- The pointwise version of `invariance_Lipschitz_slice_from_smoothApprox`: if `|ψ - ψs| ≤ δs` on
the values of `f`, `|ψ - ψs| ≤ δg` on the values of the harmonic extension, `ψ ∘ f̃` is integrable
under the Gaussian measure, `ψs` is continuous and satisfies the invariance bound
`C ε (1/p + 1/(1-p))`, then `ψ` satisfies it with the additive loss `δs + δg`. -/
theorem invariance_Lipschitz_slice_from_pointwiseSmoothApprox {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ ψs : ℝ → ℝ)
    (C ε δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (h_int_ψ :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hψs_cont : Continuous ψs)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))|
        ≤ C * ε * (1 / p + 1 / (1 - p))) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension f x))|
      ≤ C * ε * (1 / p + 1 / (1 - p)) + δs + δg := by
  simpa [add_assoc, add_comm, add_left_comm] using
    (invariance_lipschitz_from_pointwise_smooth_approx
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs)
      (B := C * ε * (1 / p + 1 / (1 - p)))
      (δs := δs) (δg := δg) hδs hδg
      hslice_pointwise hgauss_pointwise h_int_ψ hψs_cont hsmooth)



end Invariance.FKMW
