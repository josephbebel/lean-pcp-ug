import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Influence.LowSlice
import Invariance.FKMW.Truncation.Support
import Invariance.FKMW.Truncation.Errors

/-!
# Slice invariance for Lipschitz tests by truncation

`invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate`: slice/Gaussian
invariance for an unbounded `C`-Lipschitz test `ψ`. The centered test `ψ - ψ 0` is truncated at
height `Mtr` and rescaled to `[-1, 1]`; the bounded (mollified) invariance theorem is applied
to the rescaled test, and the two truncation errors contribute
`(C²/Mtr) · (E_slice[f²] + E_G[(Hf)²])`.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}
/-- Slice/Gaussian invariance for a `C`-Lipschitz test `ψ`. Let `f` be a function on the slice
`Slice n r` of degree `d` (with `0 < d`, `2d ≤ n`, `n ≥ d²/(p(1-p))`), with `(avg f)² ≤ 1`,
variance at most `1`, and all slice influences at most `τslice`, where `p = r/n ∈ (0, 1/2]`. Then for every
truncation height `Mtr > 0` and mollifier index `k`, the slice average of `ψ ∘ f` differs from the
`p`-biased Gaussian mean of `ψ ∘ Hf` (`Hf` the harmonic extension) by at most
`truncationPackagingRhs n d k p Mtr C τcube K₃ + (C²/Mtr) (E_slice[f²] + E_G[(Hf)²])`, with
`τcube = truncationTauCube n d p τslice` and `K₃ = truncationKernelThird k`. -/
theorem invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_truncate
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (k : ℕ) (Mtr : ℝ) (hMtr : 0 < Mtr)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      truncationPackagingRhs n d k p Mtr C (truncationTauCube n d p τslice)
        (truncationKernelThird k) +
      ((C : ℝ) ^ 2 / Mtr) * (avg (fun S : Slice n r => f S ^ 2) +
        gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ))) := by
  classical
  let τcube : ℝ := truncationTauCube n d p τslice
  let K3 : ℝ := truncationKernelThird k
  let δ : ℝ := (max 1 (C / Mtr)) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  -- Work with the centered test; constants cancel.
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  -- Truncate at height `Mtr`, then scale to `[-1,1]`.
  let ψT : ℝ → ℝ := LipschitzTruncation.truncate Mtr ψ0
  let φ : ℝ → ℝ := fun t => (1 / Mtr) * ψT t
  have hMtr_ne : Mtr ≠ 0 := ne_of_gt hMtr
  have hψ0 : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ0 :=
    LipschitzWith.centeredAtZeroFn (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ
  have hψT : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψT := by
    simpa [ψT] using
      (LipschitzTruncation.LipschitzWith.truncate (ψ := ψ0) (C := ⟨C, le_of_lt hC_pos⟩)
        hψ0 Mtr)
  have hφ_bdd : ∀ t : ℝ, |φ t| ≤ 1 := by
    intro t
    have h0 : |ψT t| ≤ Mtr := by
      simpa [ψT] using
        (LipschitzTruncation.abs_truncate_le Mtr (le_of_lt hMtr) ψ0 t)
    have hMtr_pos : 0 < (1 / Mtr : ℝ) := one_div_pos.mpr hMtr
    have h0' : 0 ≤ (1 / Mtr : ℝ) := le_of_lt hMtr_pos
    have hmul : (1 / Mtr : ℝ) * |ψT t| ≤ (1 / Mtr : ℝ) * Mtr :=
      mul_le_mul_of_nonneg_left h0 h0'
    have habs : |φ t| = (1 / Mtr : ℝ) * |ψT t| := by
      calc
        |φ t| = |(1 / Mtr : ℝ) * ψT t| := by simp only [one_div, abs_mul, abs_inv, φ]
        _ = |(1 / Mtr : ℝ)| * |ψT t| := by simp only [one_div, abs_mul, abs_inv]
        _ = (1 / Mtr : ℝ) * |ψT t| := by
              rw [abs_of_nonneg h0']
    have hRHS : (1 / Mtr : ℝ) * Mtr = 1 := by
      field_simp [hMtr_ne]
    calc
      |φ t| = (1 / Mtr : ℝ) * |ψT t| := habs
      _ ≤ (1 / Mtr : ℝ) * Mtr := hmul
      _ = 1 := hRHS
  let C' : ℝ := max 1 (C / Mtr)
  have hC'_pos : 0 < C' := by
    have : (0 : ℝ) < (1 : ℝ) := by norm_num
    exact lt_of_lt_of_le this (le_max_left 1 (C / Mtr))
  have hC'_ge_one : (1 : ℝ) ≤ C' := le_max_left 1 (C / Mtr)
  have hφ_lip : LipschitzWith ⟨C', le_of_lt hC'_pos⟩ φ := by
    -- `φ` is `(1/Mtr)`-scaled of a `C`-Lipschitz function, hence `(C/Mtr)`-Lipschitz,
    -- and `C' = max 1 (C/Mtr)` dominates this.
    refine LipschitzWith.of_dist_le_mul (K := ⟨C', le_of_lt hC'_pos⟩) ?_
    intro x y
    have hψT_dist : dist (ψT x) (ψT y) ≤ (C : ℝ) * dist x y := by
      exact hψT.dist_le_mul x y
    have hscale :
        dist ((1 / Mtr : ℝ) * ψT x) ((1 / Mtr : ℝ) * ψT y) ≤
          |(1 / Mtr : ℝ)| * dist (ψT x) (ψT y) := by
      -- `dist (a • u) (a • v) ≤ ‖a‖ * dist u v`, specialized to `ℝ`.
      simpa [Real.norm_eq_abs, smul_eq_mul] using
        (dist_smul_le (α := ℝ) (β := ℝ) (s := (1 / Mtr : ℝ)) (x := ψT x) (y := ψT y))
    have hC_over : |(1 / Mtr : ℝ)| * (C : ℝ) ≤ C' := by
      have hMtr' : 0 < (1 / Mtr : ℝ) := one_div_pos.mpr hMtr
      have habs : |(1 / Mtr : ℝ)| = (1 / Mtr : ℝ) := abs_of_pos hMtr'
      have hident : (1 / Mtr : ℝ) * (C : ℝ) = C / Mtr := by
        simp only [div_eq_mul_inv, mul_comm, mul_one]
      calc
        |(1 / Mtr : ℝ)| * (C : ℝ) = (1 / Mtr : ℝ) * (C : ℝ) := by
            rw [habs]
        _ = C / Mtr := hident
        _ ≤ max 1 (C / Mtr) := le_max_right 1 (C / Mtr)
        _ = C' := by simp only [C']
    calc
      dist (φ x) (φ y)
          = dist ((1 / Mtr : ℝ) * ψT x) ((1 / Mtr : ℝ) * ψT y) := by simp only [one_div, φ]
      _ ≤ |(1 / Mtr : ℝ)| * dist (ψT x) (ψT y) := hscale
      _ ≤ |(1 / Mtr : ℝ)| * ((C : ℝ) * dist x y) := by
            gcongr
      _ = (|(1 / Mtr : ℝ)| * (C : ℝ)) * dist x y := by ring
      _ ≤ (C' : ℝ) * dist x y := by
            exact mul_le_mul_of_nonneg_right hC_over dist_nonneg
  -- Apply the bounded invariance theorem to `φ`, which takes values in `[-1, 1]`.
  have hmainφ :=
    invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large)
      (ψ := φ) (C := C') (hC_pos := hC'_pos)
      (hψ := hφ_lip)
      (hψ_bdd := hφ_bdd)
      (k := k)
      (hVar := hVar) (hMean := hMean)
      (hd_pos := hd_pos) (hC_ge_one := hC'_ge_one)
      (τslice := τslice) (h_low_influence := h_low_influence)
  -- Scale back by `Mtr` to get invariance for `ψT`.
  have hscale :
      |avg (fun S : Slice n r => ψT (f S)) -
        gaussianMeanP n p (fun x => ψT (harmonicExtension f x))| ≤
        ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
        (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) := by
    -- `ψT = Mtr * φ`
    have hψTφ : ∀ t, ψT t = Mtr * φ t := by
      intro t
      simp only [one_div, ne_eq, hMtr_ne, not_false_eq_true, mul_inv_cancel_left₀, ψT, φ]
    have havg_scale :
        avg (fun S : Slice n r => ψT (f S)) = Mtr * avg (fun S : Slice n r => φ (f S)) := by
      simp only [avg, Slice, hψTφ, Fintype.card_finset_len, Fintype.card_fin, div_eq_mul_inv, mul_comm, Finset.mul_sum,
        mul_left_comm]
    have hgauss_scale :
        gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) =
          Mtr * gaussianMeanP n p (fun x => φ (harmonicExtension f x)) := by
      -- Pull out the constant `Mtr` from the defining Gaussian integral.
      unfold gaussianMeanP Gaussian.gaussianMean
      simp [hψTφ]
      simpa using
        (MeasureTheory.integral_const_mul
          (μ := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          (r := Mtr)
          (f := fun x : Fin n → ℝ =>
            φ
              (harmonicExtension f fun i =>
                p + Real.sqrt (p * (1 - p)) * x i)))
    -- Multiply the bound from `hmainφ` by `Mtr` (positive).
    have hmainφ' := hmainφ
    have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
    have hmul := mul_le_mul_of_nonneg_left hmainφ' hMtr_nonneg
    have hδ_def : δ = (max 1 (C / Mtr)) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := rfl
    have hC'_def : C' = max 1 (C / Mtr) := rfl
    -- `Mtr * C' = max Mtr C`
    have hMC : Mtr * C' = max Mtr C := by
      calc
        Mtr * C' = Mtr * max 1 (C / Mtr) := by simp only [C']
        _ = max (Mtr * 1) (Mtr * (C / Mtr)) := by
              simpa using (mul_max_of_nonneg (a := Mtr) (b := (1 : ℝ)) (c := C / Mtr)
                (le_of_lt hMtr))
        _ = max Mtr C := by
              simp only [mul_one, div_eq_mul_inv, mul_left_comm, ne_eq, hMtr_ne, not_false_eq_true, mul_inv_cancel₀]
    have : |avg (fun S : Slice n r => ψT (f S)) -
        gaussianMeanP n p (fun x => ψT (harmonicExtension f x))| =
        |Mtr * (avg (fun S : Slice n r => φ (f S)) -
          gaussianMeanP n p (fun x => φ (harmonicExtension f x)))| := by
      simp only [Slice, havg_scale, hgauss_scale, mul_sub]
    have habs : |Mtr * (avg (fun S : Slice n r => φ (f S)) -
          gaussianMeanP n p (fun x => φ (harmonicExtension f x)))|
          = Mtr * |avg (fun S : Slice n r => φ (f S)) -
            gaussianMeanP n p (fun x => φ (harmonicExtension f x))| := by
      simp only [Slice, abs_mul, abs_of_pos hMtr]
    let A : ℝ := Real.sqrt d * (1 / p + 1 / (1 - p))
    let B : ℝ :=
      ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))
    let ρ : ℝ := (LipschitzSmoothApprox1D.mollifierBump k).rOut
    have hδ_eq : δ = C' * ρ := by
      simp [δ, C', ρ]
    have hδ_scale : Mtr * δ = (max Mtr C) * ρ := by
      calc
        Mtr * δ = Mtr * (C' * ρ) := by rw [hδ_eq]
        _ = (Mtr * C') * ρ := by ring
        _ = (max Mtr C) * ρ := by rw [hMC]
    have hbound :
        |avg (fun S : Slice n r => ψT (f S)) -
            gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|
          ≤ truncationPackagingRhs n d k p Mtr C τcube K3 := by
      calc
        |avg (fun S : Slice n r => ψT (f S)) -
            gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|
            = Mtr * |avg (fun S : Slice n r => φ (f S)) -
                gaussianMeanP n p (fun x => φ (harmonicExtension f x))| := by
                  simp [Slice, this, habs]
        _ ≤ (max Mtr C) * A + ((Mtr * K3) / 6) * B + 2 * (max Mtr C) * ρ := by
          simpa [mul_assoc] using
            (truncation_scale_back_four_sum hMtr hmainφ
            (by
              calc
                Mtr * (C' * Real.sqrt d * (1 / p + 1 / (1 - p)))
                    = (Mtr * C') * (Real.sqrt d * (1 / p + 1 / (1 - p))) := by ring
                _ = (max Mtr C) * (Real.sqrt d * (1 / p + 1 / (1 - p))) := by rw [hMC]
                _ = (max Mtr C) * A := by
                  show (max Mtr C) * (Real.sqrt d * (1 / p + 1 / (1 - p))) =
                    (max Mtr C) * (Real.sqrt d * (1 / p + 1 / (1 - p)))
                  rfl)
            (by
              calc
                Mtr * (((K3 / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
                    ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))))
                    = ((Mtr * K3) / 6) * B := by
                      simp [B, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
            )
            hδ_scale)
        _ = truncationPackagingRhs n d k p Mtr C τcube K3 := by
          simp [truncationPackagingRhs, A, B, ρ, add_assoc, add_comm,
            mul_assoc, mul_left_comm, mul_comm]
    exact hbound
  -- Truncation errors from `ψ0` to `ψT`.
  have hslice_trunc :
      |avg (fun S : Slice n r => ψ0 (f S)) - avg (fun S : Slice n r => ψT (f S))|
        ≤ ((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ 2 / Mtr * avg (fun S : Slice n r => (f S) ^ 2) := by
    -- `simpa`'s closing `exact` does not see through `((⟨C, _⟩ : ℝ≥0) : ℝ) = C`;
    -- a plain `exact` (whose defeq check does) closes it.
    exact abs_avg_centeredAtZero_sub_avg_truncate_le
        (f := f) (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ (M := Mtr) hMtr
  have hgauss_trunc :
      |gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|
        ≤ ((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ 2 / Mtr *
          gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
    exact abs_gaussianMeanP_centeredAtZero_sub_gaussianMeanP_truncate_le
        (f := f) (p := p) (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ (M := Mtr) hMtr
  -- Centering cancels the constant `ψ 0` in the final difference.
  have hcenter :
      avg (fun S : Slice n r => ψ (f S)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) =
        (avg (fun S : Slice n r => ψ0 (f S)) -
          gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))) := by
    have : Nonempty (Slice n r) := by
      -- `p = r/n` with `0 < p < 1` gives `0 < r < n`.
      have hr_pos : 0 < r := by
        by_contra hr0
        have : r = 0 := Nat.eq_zero_of_not_pos hr0
        subst this
        simp only [hp, CharP.cast_eq_zero, zero_div, lt_self_iff_false] at hp_pos
      have hr_lt : r < n := by
        have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have : (r : ℝ) / n < 1 := by
          have hp_lt_one' : p < 1 := hp_lt_one
          simpa [hp] using hp_lt_one'
        exact Nat.cast_lt.1 ((div_lt_one hn_posR).1 this)
      exact ⟨⟨baseSet n r, baseSet_card n r hr_pos hr_lt⟩⟩
    have hslice0 : avg (fun S : Slice n r => ψ0 (f S)) =
        avg (fun S : Slice n r => ψ (f S)) - ψ 0 := by
      simpa [ψ0] using avg_centeredAtZero_eq_avg_sub_const (f := f) (ψ := ψ)
    have hgauss0 :
        gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x)) =
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) - ψ 0 := by
      -- Integrability from the Lipschitz bound.
      have h_int :
          MeasureTheory.Integrable (fun x : Fin n → ℝ =>
              ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
        simpa [Gaussian.gaussianPi] using
          (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
            (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := ⟨C, le_of_lt hC_pos⟩) hψ)
      simpa [ψ0] using gaussianMeanP_centeredAtZero_eq_sub_const (p := p) (g := harmonicExtension f)
        (ψ := ψ) (h_int := h_int)
    rw [hslice0, hgauss0]
    ring
  -- Combine: centered truncation + scaled bounded invariance + truncation errors.
  have htri0 :=
    abs_sub_le (avg (fun S : Slice n r => ψ0 (f S)))
      (avg (fun S : Slice n r => ψT (f S)))
      (gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x)))
  have htri1 :
      |avg (fun S : Slice n r => ψ0 (f S)) -
          gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))|
        ≤
        |avg (fun S : Slice n r => ψ0 (f S)) - avg (fun S : Slice n r => ψT (f S))|
        + |avg (fun S : Slice n r => ψT (f S)) -
            gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|
        + |gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) -
            gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| := by
    -- Triangle inequality twice.
    have h₁ :=
      abs_sub_le
        (avg (fun S : Slice n r => ψ0 (f S)))
        (avg (fun S : Slice n r => ψT (f S)))
        (gaussianMeanP n p (fun x => ψT (harmonicExtension f x)))
    have h₂ :=
      abs_sub_le
        (avg (fun S : Slice n r => ψ0 (f S)))
        (gaussianMeanP n p (fun x => ψT (harmonicExtension f x)))
        (gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x)))
    calc
      |avg (fun S : Slice n r => ψ0 (f S)) - gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))|
          ≤ |avg (fun S : Slice n r => ψ0 (f S)) -
              gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|
            + |gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) -
                gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| := h₂
      _ ≤ (|avg (fun S : Slice n r => ψ0 (f S)) - avg (fun S : Slice n r => ψT (f S))|
            + |avg (fun S : Slice n r => ψT (f S)) -
                gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|)
            + |gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) -
                gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| := by
              have h₁' :=
                add_le_add_right h₁
                  |gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) -
                    gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))|
              simpa [add_assoc, add_left_comm, add_comm] using h₁'
      _ = |avg (fun S : Slice n r => ψ0 (f S)) - avg (fun S : Slice n r => ψT (f S))|
          + |avg (fun S : Slice n r => ψT (f S)) -
              gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|
          + |gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) -
              gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| := by
            rw [add_assoc]
  have hgauss_trunc' :
      |gaussianMeanP n p (fun x => ψT (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))|
        ≤ ((C : ℝ) ^ 2 / Mtr) * gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
    simpa [abs_sub_comm] using hgauss_trunc
  have hslice_trunc' :
      |avg (fun S : Slice n r => ψ0 (f S)) - avg (fun S : Slice n r => ψT (f S))|
        ≤ ((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) := by
    simpa using hslice_trunc
  have hcentered_bound :
      |avg (fun S : Slice n r => ψ0 (f S)) -
          gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| ≤
        ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
        (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
        (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
        ((C : ℝ) ^ 2 / Mtr) *
          (avg (fun S : Slice n r => f S ^ 2) +
            gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ))) := by
    have htri :
        |avg (fun S : Slice n r => ψ0 (f S)) -
            gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))|
          ≤ ((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) +
              (|avg (fun S : Slice n r => ψT (f S)) -
                gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|) +
              ((C : ℝ) ^ 2 / Mtr) * gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
      refine le_trans htri1 ?_
      have hmid := add_le_add hslice_trunc' hgauss_trunc'
      have hmid' := add_le_add_left hmid
        (|avg (fun S : Slice n r => ψT (f S)) -
            gaussianMeanP n p (fun x => ψT (harmonicExtension f x))|)
      simpa [add_assoc, add_left_comm, add_comm] using hmid'
    -- Replace the middle term by the invariance bound for `ψT`.
    have htri' :
        |avg (fun S : Slice n r => ψ0 (f S)) -
            gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))|
          ≤ ((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) +
              ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p)) +
                ((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
                  ((n : ℝ) *
                    Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) +
                (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)) +
              ((C : ℝ) ^ 2 / Mtr) *
                gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
      refine le_trans htri ?_
      have hreplace := add_le_add_right
        (add_le_add_left hscale (((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2)))
        (((C : ℝ) ^ 2 / Mtr) *
          gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)))
      simpa [add_assoc, add_left_comm, add_comm] using hreplace
    -- Fold the two truncation-error terms into a single factor.
    let invB : ℝ := truncationPackagingRhs n d k p Mtr C τcube K3
    have hrew :
        ((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) +
            invB +
            ((C : ℝ) ^ 2 / Mtr) *
              gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) =
          invB +
            ((C : ℝ) ^ 2 / Mtr) *
              (avg (fun S : Slice n r => (f S) ^ 2) +
                gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ))) := by
      ring
    have htri'' :
        |avg (fun S : Slice n r => ψ0 (f S)) -
            gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| ≤
          ((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) +
            invB +
            ((C : ℝ) ^ 2 / Mtr) *
              gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
      have hpack_eq :
          (((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) +
              (((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
                (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
                  ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
                (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut))) +
            ((C : ℝ) ^ 2 / Mtr) *
              gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) =
            ((C : ℝ) ^ 2 / Mtr) * avg (fun S : Slice n r => (f S) ^ 2) +
              invB +
              ((C : ℝ) ^ 2 / Mtr) *
                gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
        dsimp [invB, truncationPackagingRhs]
      exact le_trans htri' (le_of_eq hpack_eq)
    have htri_rew :
        |avg (fun S : Slice n r => ψ0 (f S)) -
            gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| ≤
          invB +
            ((C : ℝ) ^ 2 / Mtr) *
              (avg (fun S : Slice n r => (f S) ^ 2) +
                gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ))) :=
      le_trans htri'' (le_of_eq hrew)
    have htri_rew' := htri_rew
    dsimp [invB] at htri_rew'
    convert htri_rew' using 1
    simp only [truncationPackagingRhs]
  -- Undo the centering using `hcenter`.
  have hfin :
      |avg (fun S : Slice n r => ψ (f S)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| =
        |avg (fun S : Slice n r => ψ0 (f S)) -
          gaussianMeanP n p (fun x => ψ0 (harmonicExtension f x))| := by
    simp only [Slice, hcenter]
  rw [hfin]
  exact hcentered_bound

end Invariance.FKMW
