import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Smooth.LipschitzConsequences
import Invariance.FKMW.Influence.CoarseTransfer
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Influence.RemoveCubeSlice
open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-!
# Slice invariance for Lipschitz test functions under low slice influence

The invariance principle of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*,
assumes that the slice influences of `f` are small, while the Lindeberg error on the cube is
controlled by the cube influences `cubeInfluenceBool` of `harmonicExtensionBool f`. The affine
bound `cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree` turns
`sliceInfluence ≤ τslice` into `cubeInfluence ≤ τcube := a τslice + b`, so
`invariance_Lipschitz_slice_uniformInfluence_lowDegree` applies with hypotheses on slice influences
only.

## Main results

* `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence`: the bound for a `C`-Lipschitz `ψ`,
  given a `C³` approximant `ψs` of `ψ`.
* `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify`: the same with `ψs` the
  mollification of a bounded `ψ`.
* `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_noExtra`: the same assuming only
  `Var f ≤ 1` (no mean bound, no `2d ≤ n`, and `d = 0` allowed).
-/
/-- Lipschitz slice invariance under low slice influence. Let `f` have degree at most `d`, with
`0 < d`, `2d ≤ n`, `p = r/n ≤ 1/2`, `n ≥ d²/(p(1-p))`, variance and squared mean at most `1`, and
all slice influences at most `τslice`. Let `ψ` be `C`-Lipschitz (`C ≥ 1`) and `ψs` a `C³` function
with `|ψs| ≤ 1`, `|ψs'''| ≤ M`, within `δs` of `ψ` at the slice values of `f` and within `δg` at the
values of `harmonicExtension f`. Then
`|E_slice ψ(f) - E_Gauss ψ(harmonicExtension f)| ≤ C√d(1/p + 1/(1-p))
  + (M/6)(1/√(p(1-p)) + 3) · n · √(K_p^(2d) τcube³) + δs + δg`,
where `K_p = CubeGaussian.replaceOnK p` and `τcube = a τslice + b` is the affine cube-influence
bound written out in the statement. -/
theorem invariance_Lipschitz_slice_lowDegree_lowSliceInfluence {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τslice : ℝ)
    (h_low_influence : ∀ k : Fin n, sliceInfluence (n := n) (r := r) f k ≤ τslice) :
    let τcube : ℝ :=
      ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
      δs + δg := by
  intro τcube
  -- Build the affine cube-influence transfer `cubeInfluence ≤ a * sliceInfluence + b`.
  have hcube_aff :
      ∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
          ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
              (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) *
            sliceInfluence (n := n) (r := r) f i +
          ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
    intro i
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
      (cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar) (hMean := hMean) i)
  -- The uniform cube-influence bound `cubeInfluence ≤ a τslice + b`.
  let a : ℝ :=
    ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)))
  let b : ℝ :=
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
      ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
  have ha_nonneg : 0 ≤ a := by
    -- The denominators are positive since `p ∈ (0, 1)` and `d < n`.
    have hd_lt_n : d < n := by
      omega
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hden_pos : 0 < p * (1 - p) * ((n : ℝ) - d) := by
      have hnd_pos : 0 < (n : ℝ) - d := sub_pos.mpr (by exact_mod_cast hd_lt_n)
      exact mul_pos (mul_pos hp_pos hp1_pos) hnd_pos
    have hfrac_nonneg : 0 ≤ 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) := by
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hden2_pos : 0 < p * (1 - p) * (n : ℝ) := mul_pos (mul_pos hp_pos hp1_pos) hn_posR
      exact div_nonneg (by positivity) (le_of_lt hden2_pos)
    have hleft_nonneg : 0 ≤ 2 * (n : ℝ) / (p * (1 - p) * (n - d)) := by
      exact div_nonneg (by positivity) (le_of_lt hden_pos)
    exact mul_nonneg hleft_nonneg (add_nonneg (by norm_num) hfrac_nonneg)
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ a * τslice + b := by
    intro k
    calc
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b := by
              simpa [a, b, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
                (hcube_aff k)
      _ ≤ a * τslice + b := by
            gcongr
            exact h_low_influence k
  have hτcube : τcube = a * τslice + b := by
    simp only [add_comm, mul_comm, mul_left_comm, τcube, a, b]
  -- Apply `invariance_Lipschitz_slice_uniformInfluence_lowDegree` with `τ = a τslice + b`.
  have hmain :=
    (invariance_Lipschitz_slice_uniformInfluence_lowDegree
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (ψs := ψs) (C := C) (hC_pos := hC_pos) (hψ := hψ) (hψs := hψs)
      (hψ_bdd := hψ_bdd) (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd)
      (hderiv2_bdd := hderiv2_bdd) (δs := δs) (δg := δg) (hδs := hδs) (hδg := hδg)
      (hslice_pointwise := hslice_pointwise) (hgauss_pointwise := hgauss_pointwise)
      (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (hVar := hVar) (hMean := hMean) (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (τ := a * τslice + b) h_infl_le)
  simpa [hτcube] using hmain

/-- `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence` for a `C`-Lipschitz `ψ` with
`|ψ| ≤ 1`, with `ψs` the mollification `LipschitzSmoothApprox1D.mollify k ψ`. The approximation
errors are `δs = δg = δ := C · rOut` (the outer radius of the `k`-th mollifier bump), and `M` is the
`L¹` norm of the third derivative of the mollifier kernel. -/
theorem invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (k : ℕ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    let τcube : ℝ :=
      ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
    let δ : ℝ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
    let M : ℝ := ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
      δ + δ := by
  intro τcube δ M
  classical
  -- Apply `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence` with `ψs := mollify k ψ`
  -- and `δs = δg = δ`.
  let ψs : ℝ → ℝ := LipschitzSmoothApprox1D.mollify k ψ
  have hψ_cont : Continuous ψ := hψ.continuous
  have hψs_contDiffTop : ContDiff ℝ (⊤ : ℕ∞) ψs := by
    have hψ_loc : MeasureTheory.LocallyIntegrable ψ (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      hψ_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    simpa [ψs] using LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψ) hψ_loc
  have hψs : ContDiff ℝ 3 ψs := by
    refine hψs_contDiffTop.of_le ?_
    -- Avoid `simp` rewriting the goal to `True`.
    change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact (WithTop.coe_le_coe (α := ℕ∞)).2 le_top
  have hψs_bdd : ∀ t : ℝ, |ψs t| ≤ 1 := by
    intro t
    simpa [ψs] using LipschitzSmoothApprox1D.abs_mollify_le_one_of_abs_le_one
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  let A1 : ℝ := ∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) t|
  let A2 : ℝ := ∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) t|
  have hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1 := by
    intro t
    simpa [ψs, A1] using LipschitzSmoothApprox1D.abs_deriv_mollify_le
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2 := by
    intro t
    simpa [ψs, A2] using LipschitzSmoothApprox1D.abs_iteratedDeriv_two_mollify_le
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hM : ∀ t : ℝ, |iteratedDeriv 3 ψs t| ≤ M := by
    intro t
    simpa [ψs, M] using LipschitzSmoothApprox1D.abs_iteratedDeriv_three_mollify_le
      (k := k) (f := ψ) hψ_cont hψ_bdd t
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ (fun t : ℝ => |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) := by
      intro t; exact abs_nonneg _
    simpa [M] using (MeasureTheory.integral_nonneg this)
  have hδ_nonneg : 0 ≤ δ := by
    have : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut :=
      le_of_lt (LipschitzSmoothApprox1D.mollifierRadius_pos k)
    exact mul_nonneg (le_of_lt hC_pos) this
  have hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δ := by
    intro S
    have := LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith
      (f := ψ) (C := ⟨C, le_of_lt hC_pos⟩) hψ k (f S)
    -- `simpa`'s closing `exact` does not see through `((⟨C, _⟩ : NNReal) : ℝ) = C`.
    rw [abs_sub_comm] at this
    exact this
  have hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δ := by
    intro x
    have := LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith
      (f := ψ) (C := ⟨C, le_of_lt hC_pos⟩) hψ k (harmonicExtension f x)
    -- `simpa`'s closing `exact` does not see through `((⟨C, _⟩ : NNReal) : ℝ) = C`.
    rw [abs_sub_comm] at this
    exact this
  have hmain :=
    invariance_Lipschitz_slice_lowDegree_lowSliceInfluence
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large)
      (ψ := ψ) (ψs := ψs) (C := C) (hC_pos := hC_pos) (hψ := hψ)
      (hψs := hψs) (hψ_bdd := hψs_bdd)
      (A1 := A1) (A2 := A2) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd)
      (δs := δ) (δg := δ) (hδs := hδ_nonneg) (hδg := hδ_nonneg)
      (hslice_pointwise := hslice_pointwise) (hgauss_pointwise := hgauss_pointwise)
      (M := M) (hM := hM) (hM_nonneg := hM_nonneg)
      (hVar := hVar) (hMean := hMean) (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
      (τslice := τslice) (h_low_influence := h_low_influence)
  simpa [ψs, δ, M] using hmain

 /-- `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify` with fewer hypotheses: only
 `Var f ≤ 1` is assumed of `f` besides degree and slice influence.
 - `2d ≤ n` follows from `hn_large` when `d > 0`;
 - the bound `(avg f)² ≤ 1` is removed by centering `f` and translating `ψ` by `avg f`;
 - for `d = 0`, `f` is constant and the left-hand side is `0`. -/
 theorem invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify_noExtra {n r : ℕ}
     [DecidableEq (Fin n)]
     (hrn : r ≤ n) (hn_pos : 0 < n)
     (f : Slice n r → ℝ)
     (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
     (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
     (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
     (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
     (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
     (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
     (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
     (k : ℕ)
     (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
     (hC_ge_one : (1 : ℝ) ≤ C)
     (τslice : ℝ)
     (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
     let τcube : ℝ :=
       ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
           (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
         ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
           ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
     let δ : ℝ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
     let M : ℝ := ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
     |avg (fun S : Slice n r => ψ (f S)) -
       gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
       (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
       ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
         ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
       δ + δ := by
   intro τcube δ M
   classical
   have : Nonempty (Slice n r) :=
     Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
   -- Use `instDecidableEqFin n`, the instance the `degreeProj` lemmas are stated with.
   have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
     exact Subsingleton.elim _ _
   subst hinst
   -- `d = 0` case: the hypothesis `hdeg` forces `f` to be constant, so the LHS is 0.
   by_cases hd0 : d = 0
   · -- Prove `f` is constant using the `degreeProj` decomposition.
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
           exact False.elim (h0not h0mem)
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
     have havgψ : avg (fun S : Slice n r => ψ (f S)) = ψ c := by
       have hfun : (fun S : Slice n r => ψ (f S)) = fun _ : Slice n r => ψ c := by
         funext S
         simp [hf_const']
       rw [hfun]
       simpa using (_root_.Slice.SpectralUtils.avg_const (n := n) (r := r) (hrn := hr_lt_n) (ψ c))
     have hgaussψ :
         gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) = ψ c := by
       simp [gaussianMeanP, Gaussian.gaussianMean, _root_.gaussianMean, hharm]
     have habs0 :
         |avg (fun S : Slice n r => ψ (f S)) -
             gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| = 0 := by
       simp [havgψ, hgaussψ]
     have hδ_nonneg : 0 ≤ δ := by
       have : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut :=
         le_of_lt (LipschitzSmoothApprox1D.mollifierRadius_pos k)
       simpa [δ] using mul_nonneg (le_of_lt hC_pos) this
     have h1 :
         0 ≤ (C * Real.sqrt d * (1 / p + 1 / (1 - p))) := by
       have hC : 0 ≤ C := le_of_lt hC_pos
       have hsqrt : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
       have hp_inv_nonneg : 0 ≤ (1 / p : ℝ) := le_of_lt (one_div_pos.mpr hp_pos)
       have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
       have hp1_inv_nonneg : 0 ≤ (1 / (1 - p) : ℝ) := le_of_lt (one_div_pos.mpr hp1_pos)
       have hsum : 0 ≤ (1 / p : ℝ) + (1 / (1 - p) : ℝ) :=
         add_nonneg hp_inv_nonneg hp1_inv_nonneg
       exact mul_nonneg (mul_nonneg hC hsqrt) hsum
     have h2 :
         0 ≤ ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
           ((n : ℝ) *
             Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) := by
       positivity
     have hRHS_nonneg :
         0 ≤ (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
             ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
               ((n : ℝ) *
                 Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
             δ + δ := by
       exact add_nonneg (add_nonneg (add_nonneg h1 h2) hδ_nonneg) hδ_nonneg
     simpa [habs0] using hRHS_nonneg
   · -- `d > 0`: center `f` and translate `ψ`, then apply
     -- `invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify`.
     have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
     -- Derive `hd_small : 2*d ≤ n` from `hn_large` (using `p(1-p) ≤ 1/4`).
     have hd_small : 2 * d ≤ n := by
       exact two_mul_d_le_of_n_large hp_pos hp_lt_one hn_large
     -- Center `f` and translate `ψ`.
     let μ : ℝ := avg f
     let f0 : Slice n r → ℝ := CenteredSlice.centered f
     let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
     have hψμ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψμ := by
       simpa [ψμ] using (CenteredSlice.translate_lipschitzWith (f := f) hψ)
     have hψμ_bdd : ∀ t : ℝ, |ψμ t| ≤ 1 := by
       intro t
       -- `translateByAvg` needs its unapplied (η-expanded) form for `simp`.
       have htba : CenteredSlice.translateByAvg f ψ = fun t : ℝ => ψ (t + avg f) := rfl
       simpa [ψμ, htba, μ] using hψ_bdd (t + μ)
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
       invariance_Lipschitz_slice_lowDegree_lowSliceInfluence_mollify
         (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
         (f := f0) (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
         (hdeg := hdeg0) (hd_small := hd_small)
         (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half) (hp_lt_one := hp_lt_one)
         (hn_large := hn_large)
         (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ := hψμ)
         (hψ_bdd := hψμ_bdd) (k := k)
         (hVar := hVar0) (hMean := hMean0)
         (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
         (τslice := τslice) (h_low_influence := h_low_influence0)
     simpa [hLHS, hRHS] using hmain

end Invariance.FKMW
