import Invariance.FKMW.Theorem.GaussianDeltaAbsorbK120
import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Helpers.ZeroLipschitz
open Finset

/-!
# Theorem 5.8 of FKMW, Gaussian endpoint

`thm_invariance_sigmaPaper_gaussian_IpPaper_K120`: the Gaussian endpoint of Theorem 5.8 of
Filmus–Kindler–Mossel–Wimmer (invariance principle on the slice) at the paper's parameters, for
every `d ≥ 0` and `C ≥ 0`. The cases `C = 0` (`ψ` constant) and `d = 0` (`f` constant) are
handled directly; the remaining case is
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- The bound of `abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120`
without the hypotheses `0 < d` and `0 < C`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120_noPos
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
    -- The `δ`-regime at `I = IpPaper p`.
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        CpPaperGaussian p * C * δ := by
  classical
  by_cases hC0 : C = 0
  · subst hC0
    -- `ψ` is constant; both expectations agree.
    have hconst : ∀ x : ℝ, ψ x = ψ 0 :=
      lipschitzWith_mk0_eq_const (ψ := ψ) (h0 := hC_nonneg) (hψ := hψ_lip)
    have hgauss : gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) = ψ 0 := by
      have hfun :
          (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) =
            fun _x : Fin n → ℝ => ψ 0 := by
        funext x
        simp [hconst]
      rw [hfun]
      unfold gaussianMeanP
      change _root_.gaussianMean n (fun _z : Fin n → ℝ => ψ 0) = ψ 0
      unfold _root_.gaussianMean
      simp
    have hslice : sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) = ψ 0 := by
      have hr_lt_n : r < n := by
        by_contra h
        have hnr : n ≤ r := Nat.le_of_not_gt h
        have hrn' : r = n := le_antisymm hrn hnr
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
        have : p = 1 := by
          have : p = (n : ℝ) / n := by simpa [hrn'] using hp
          simpa [div_self hn0] using this
        exact (ne_of_lt hp_lt_one) this
      have hchoose_ne : n.choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
      -- `sliceAvgBool` is the average of a constant integrand.
      have hred :
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
            avg (fun _ : Slice n r => ψ 0) := by
        simp [sliceAvgBool, hrn, hchoose_ne, hconst]
      rw [hred]
      simpa using (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) hr_lt_n (ψ 0))
    simp [hgauss, hslice]
  ·
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    by_cases hd0 : d = 0
    · subst hd0
      -- Degree 0 on the slice: `f` is constant.
      have hr_pos : 0 < r := by
        by_contra hr0
        have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
        have : p = 0 := by simpa [hr0'] using hp
        exact (ne_of_gt hp_pos) this
      have hr_lt_n : r < n := by
        by_contra h
        have hnr : n ≤ r := Nat.le_of_not_gt h
        have hrn' : r = n := le_antisymm hrn hnr
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
        have : p = 1 := by
          have : p = (n : ℝ) / n := by simpa [hrn'] using hp
          simpa [div_self hn0] using this
        exact (ne_of_lt hp_lt_one) this
      let : DecidableEq (Fin n) := instDecidableEqFin n
      have : Nonempty (Slice n r) :=
        Fintype.card_pos_iff.1 (card_slice_pos (n := n) (m := r) hrn)
      have hf_const : f = fun _ => avg f := by
        refine slice_eq_const_avg_of_degreeProj_eq_zero_pos (n := n) (r := r)
          (hr := hr_pos) (hrn := hr_lt_n) (f := f) ?_
        intro s hs_pos
        exact hdeg s (by
          simpa using hs_pos)
      -- With `f` constant, both expectations equal `ψ (avg f)`.
      set c : ℝ := avg f
      have hf' : f = fun _ : Slice n r => c := by simpa [c] using hf_const
      have hhe : harmonicExtension (n := n) (r := r) f = fun _ => c := by
        simpa [hf'] using (harmonicExtension_const (n := n) (r := r) (hrn := hrn) c)
      have hheb :
          harmonicExtensionBool (n := n) (r := r) f = fun _ => c := by
        funext x
        -- `harmonicExtensionBool` is `harmonicExtension` on `boolToReal`.
        dsimp [harmonicExtensionBool]
        simp [hhe]
      have hgauss :
          gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) =
            ψ c := by
        have hfun :
            (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) =
              fun _x : Fin n → ℝ => ψ c := by
          funext x
          simp [hhe]
        rw [hfun]
        unfold gaussianMeanP
        change _root_.gaussianMean n (fun _z : Fin n → ℝ => ψ c) = ψ c
        unfold _root_.gaussianMean
        simp
      have hslice :
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
            ψ c := by
        have hchoose_ne : n.choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
        have hred :
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
              avg (fun _ : Slice n r => ψ c) := by
          simp [sliceAvgBool, hrn, hchoose_ne, hheb]
        rw [hred]
        simpa using (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) hr_lt_n (ψ c))
      have hCp_nonneg : 0 ≤ CpPaperGaussian p := CpPaperGaussian_nonneg hp_pos hp_lt_one
      have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
      have hrhs_nonneg : 0 ≤ CpPaperGaussian p * C * δ :=
        mul_nonneg (mul_nonneg hCp_nonneg hC_nonneg) hδ_nonneg
      simpa [hgauss, hslice] using hrhs_nonneg
    ·
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      simpa using
        (abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
          (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := by
            simpa using hψ_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (hd_pos := hd_pos)
          (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
          (hτ_paper := hτ_paper)
          (hn_paper := hn_paper))

end

end

end

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Theorem 5.8 of FKMW, Gaussian endpoint, at the paper's parameters: let `f` be a function on the
slice of degree at most `d` with variance at most `1`, `p = r/n ≤ 1/2`, `ψ` a `C`-Lipschitz
function, and `0 < δ ≤ 1`. If every slice influence of `f` is at most `I_p^{-d} δ^{120}` and
`n ≥ I_p^d / δ^{120}` (with `I_p = IpPaper p`), then
`|E_{𝒢_p} ψ(Hf) - E_{ν_{pn}} ψ(f)| ≤ CpPaperGaussian p · C · δ`. -/
theorem thm_invariance_sigmaPaper_gaussian_IpPaper_K120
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
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        CpPaperGaussian p * C * δ := by
  simpa using
    (abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120_noPos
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
      (hn_paper := hn_paper))

end

end

end

end Invariance.FKMW
