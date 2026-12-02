import Invariance.FKMW.Theorem.GaussianDeltaAbsorbK120Core
import Invariance.FKMW.Theorem.CubeDeltaAbsorbK120
open Finset

/-!
# Slice invariance at the paper's parameters: the cube endpoint

The cube endpoint `π = μ_p` of the invariance theorem (Theorem 5.8) of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice* (CCC 2016), with the paper's choice of `σ`
(`Invariance.FKMW.sigmaPaper`), the constant `IpPaper p` and exponent `K = 120`. It combines

- the Gaussian endpoint bound `thm_invariance_sigmaPaper_gaussian_IpPaper_K120`, and
- a cube↔Gaussian invariance bound in the same parameter regime,

by the triangle inequality. The statement is in explicit-inequality form:
`|E_{μ_p} ψ(f) - E_{ν_{pn}} ψ(f)| ≤ (CpPaperCubeGauss p + CpPaperGaussian p) · C · δ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Probability

open CubeGaussian

lemma cubeMeanP_const (n : ℕ) (p c : ℝ) :
    cubeMeanP n p (fun _ : (Fin n → Bool) => c) = c := by
  classical
  unfold cubeMeanP
  have hweights :
      (∑ x : Fin n → Bool, ∏ i : Fin n, (if x i then p else (1 - p))) = 1 := by
    -- `cubeMeanP` of the constant `1` is `1`.
    simpa [cubeMeanP, one_mul] using (cubeMeanP_const_one (n := n) (p := p))
  have hmul :
      (∑ x : Fin n → Bool, c * ∏ i : Fin n, (if x i then p else (1 - p))) =
        c * ∑ x : Fin n → Bool, ∏ i : Fin n, (if x i then p else (1 - p)) := by
    -- `c * (∑ w) = ∑ (c*w)`.
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset (Fin n → Bool))) (a := c)
        (f := fun x : Fin n → Bool => ∏ i : Fin n, (if x i then p else (1 - p)))).symm
  calc
    (∑ x : Fin n → Bool, c * ∏ i : Fin n, (if x i then p else (1 - p)))
        = c * ∑ x : Fin n → Bool, ∏ i : Fin n, (if x i then p else (1 - p)) := hmul
    _ = c := by simp [hweights]

set_option maxHeartbeats 30000 in
/-- Theorem 5.8 of FKMW, cube endpoint, at the paper's parameters: let `f` be a function on the
slice of degree at most `d` with variance at most `1`, `p = r/n ≤ 1/2`, `ψ` a `C`-Lipschitz
function, and `0 < δ ≤ 1`. If every slice influence of `f` is at most `I_p^{-d} δ^{120}` and
`n ≥ I_p^d / δ^{120}`, then
`|E_{μ_p} ψ(Hf) - E_{ν_{pn}} ψ(f)| ≤ (CpPaperCubeGauss p + CpPaperGaussian p) · C · δ`. -/
theorem thm_invariance_sigmaPaper_cube_IpPaper_K120
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hψ_lip : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
  classical
  -- Gaussian endpoint slice invariance in the paper regime.
  have hgauss_bound :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          CpPaperGaussian p * C * δ :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120_noPos
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (hτ_paper := hτ_paper)
      (hn_paper := hn_paper)

  by_cases hd0 : d = 0
  · -- Degree 0: `f` is constant on the slice, so cube and Gaussian expectations agree.
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      have : p = 0 := by simp [hp, hr0']
      exact (ne_of_gt hp_pos) this
    have hr_lt_n : r < n := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
      have hr_ne : r ≠ n := by
        intro hEq
        have : p = 1 := by
          simp [hp, hEq, hn0]
        exact (ne_of_lt hp_lt_one) this
      exact lt_of_le_of_ne hrn hr_ne
    have : Nonempty (Slice n r) :=
      ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt_n⟩⟩
    have hdeg0 : ∀ s : ℕ, 0 < s → degreeProj s f = 0 := by
      intro s hs
      have : d < s := by simpa [hd0] using hs
      exact hdeg s this
    have hf_const :
        f = fun _ : Slice n r => avg f :=
      slice_eq_const_avg_of_degreeProj_eq_zero_pos (n := n) (r := r)
        (hr := hr_pos) (hrn := hr_lt_n) (f := f) hdeg0
    have hharm :
        harmonicExtension (n := n) (r := r) f = fun _ : Fin n → ℝ => avg f := by
      -- `harmonicExtension` of a constant slice function is constant.
      have hrew :
          harmonicExtension (n := n) (r := r) f =
            harmonicExtension (n := n) (r := r) (fun _ : Slice n r => avg f) :=
        congrArg (fun g => harmonicExtension (n := n) (r := r) g) hf_const
      exact hrew.trans (harmonicExtension_const (n := n) (r := r) (hrn := hrn) (c := avg f))
    have hcube_eq_gauss :
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) := by
      have hcube :
          cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) = ψ (avg f) := by
        have hfun :
            (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
              (fun _ : (Fin n → Bool) => ψ (avg f)) := by
          funext x
          simp [harmonicExtensionBool, hharm]
        simpa [hfun] using (cubeMeanP_const (n := n) (p := p) (c := ψ (avg f)))
      have hgauss :
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) = ψ (avg f) := by
        -- Gaussian mean of a constant integrand.
        have hfun :
            (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) =
              (fun _ : (Fin n → ℝ) => ψ (avg f)) := by
          funext z
          simp [hharm]
        rw [hfun]
        unfold gaussianMeanP
        change _root_.gaussianMean n (fun _z : Fin n → ℝ => ψ (avg f)) = ψ (avg f)
        unfold _root_.gaussianMean
        simp
      exact hcube.trans hgauss.symm
    -- Rewrite cube expectation to Gaussian expectation and use the Gaussian endpoint bound.
    have hbase :
        |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            CpPaperGaussian p * C * δ := by
      simpa [hcube_eq_gauss] using hgauss_bound
    have hCp_nonneg : 0 ≤ CpPaperCubeGauss p := CpPaperCubeGauss_nonneg hp_pos hp_lt_one
    have hCp_le :
        CpPaperGaussian p ≤ CpPaperCubeGauss p + CpPaperGaussian p :=
      le_add_of_nonneg_left hCp_nonneg
    have hCδ_nonneg : 0 ≤ C * δ := mul_nonneg hC_nonneg (le_of_lt hδ_pos)
    have hmul :
        CpPaperGaussian p * C * δ ≤ (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
      -- Multiply `CpPaperGaussian p ≤ CpPaperCubeGauss p + CpPaperGaussian p` by `C*δ ≥ 0`.
      have := mul_le_mul_of_nonneg_right hCp_le hCδ_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    exact le_trans hbase hmul
  · -- Degree > 0: use cube↔Gaussian + Gaussian↔slice and triangle inequality.
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hcubeGauss_bound :
        |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
            CpPaperCubeGauss p * C * δ :=
      abs_cubeMeanP_sub_gaussianMeanP_le_of_paperRegime_IpPaper_K120
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ := hψ_lip)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
        (hτ_paper := hτ_paper) (hn_paper := hn_paper)
        (hd_pos := hd_pos)
    -- Triangle inequality.
    have htri :
        |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| +
            |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
                sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| :=
      abs_sub_le _ _ _
    calc
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))|
          ≤
          |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| +
            |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
                sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| := htri
      _ ≤ CpPaperCubeGauss p * C * δ + CpPaperGaussian p * C * δ :=
            add_le_add hcubeGauss_bound hgauss_bound
      _ = (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by ring

end

end

end

end Invariance.FKMW
