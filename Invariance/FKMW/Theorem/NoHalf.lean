import Invariance.FKMW.Theorem.Both
import Invariance.FKMW.Theorem.Complement
import Invariance.FKMW.Theorem.PSymmetry
import Slice.Johnson.DegreeProjComplement
open Finset

/-!
# Removing the hypothesis `p ≤ 1/2`

The bound of the slice invariance theorem (FKMW, Theorem 5.8) at the paper's choice of `σ` is first
proved under `p ≤ 1/2`. For `p > 1/2` this file reduces to `1 - p` by complementing the slice
(`r ↦ n - r`) and using the complement symmetry lemmas of `Invariance.FKMW.Theorem.Complement`
and `Invariance.FKMW.Theorem.PSymmetry`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Probability Slice

open CubeGaussian

/-! ### Symmetry of the paper constant `IpPaper` under `p ↦ 1 - p` -/

lemma cutoffMassConst_one_sub (p : ℝ) : cutoffMassConst (1 - p) = cutoffMassConst p := by
  dsimp [cutoffMassConst]
  -- Everything depends on `p * (1 - p)` and is symmetric under `p ↦ 1 - p`.
  simp [mul_comm]

lemma CubeGaussian.stdBoolThirdMoment_one_sub (p : ℝ) :
    CubeGaussian.stdBoolThirdMoment (1 - p) = -CubeGaussian.stdBoolThirdMoment p := by
  dsimp [CubeGaussian.stdBoolThirdMoment]
  have hsqrt : Real.sqrt ((1 - p) * (1 - (1 - p))) = Real.sqrt (p * (1 - p)) := by
    simp [mul_comm]
  have hnum1 : (1 - 2 * (1 - p) : ℝ) = 2 * p - 1 := by ring
  have hnum2 : (2 * p - 1 : ℝ) = -(1 - 2 * p) := by ring
  rw [hsqrt, hnum1]
  calc
    (2 * p - 1) / Real.sqrt (p * (1 - p)) = (-(1 - 2 * p)) / Real.sqrt (p * (1 - p)) := by
      rw [hnum2]
    _ = -((1 - 2 * p) / Real.sqrt (p * (1 - p))) := by
      -- `(-a)/b = -(a/b)`
      simpa using (neg_div (Real.sqrt (p * (1 - p))) (1 - 2 * p))

lemma CubeGaussian.stdBoolFourthMoment_one_sub (p : ℝ) :
    CubeGaussian.stdBoolFourthMoment (1 - p) = CubeGaussian.stdBoolFourthMoment p := by
  -- The explicit formula is symmetric in `p` and `1-p`.
  simp only [stdBoolFourthMoment, sub_sub_cancel, mul_comm, add_comm]

lemma CubeGaussian.replaceOnK_one_sub (p : ℝ) : CubeGaussian.replaceOnK (1 - p) = CubeGaussian.replaceOnK p := by
  -- Both component bounds are symmetric (`|thirdMoment|` and `fourthMoment`).
  simp only [replaceOnK, replaceOnThirdMomentBound, stdBoolThirdMoment_one_sub, abs_neg, sq_abs,
    replaceOnFourthMomentBound, stdBoolFourthMoment_one_sub, add_comm]

lemma IpPaper_one_sub (p : ℝ) : IpPaper (1 - p) = IpPaper p := by
  dsimp [IpPaper]
  -- Unfold the local `A,B` and use the symmetry facts.
  simp [CubeGaussian.replaceOnK_one_sub, cutoffMassConst_one_sub, mul_comm]

/-!
`Invariance.FKMW.Theorem.PSymmetry` defines its own complement transport `complFun` (via
`sliceComplInv`). It is extensionally equal to `Slice.complFun` from `Slice.Complement`.

The lemmas below record this, so that the variance and influence symmetry results of `PSymmetry`
apply to the theorem below, which is stated using `Slice.complFun`.
-/

lemma sliceComplInv_eq_Slice_complInv {n r : ℕ} (hrn : r ≤ n) (T : Slice n (n - r)) :
    sliceComplInv (n := n) (r := r) hrn T = Slice.complInv (n := n) (m := r) hrn T := by
  ext i
  rfl

lemma complFun_eq_Slice_complFun {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    complFun (n := n) (r := r) hrn f = Slice.complFun (n := n) (m := r) hrn f := by
  funext T
  simp [complFun, Slice.complFun, sliceComplInv_eq_Slice_complInv]

lemma varianceExpr_eq_varianceExpr_Slice_complFun
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    (avg (fun S : Slice n r => (f S) ^ 2) - (avg f) ^ 2)
      =
    (avg (fun T : Slice n (n - r) => (Slice.complFun (n := n) (m := r) hrn f T) ^ 2) -
      (avg (Slice.complFun (n := n) (m := r) hrn f)) ^ 2) := by
  simpa [complFun_eq_Slice_complFun (n := n) (r := r) hrn f] using
    (varianceExpr_eq_varianceExpr_complFun (n := n) (r := r) hrn f)

lemma sliceInfluence_eq_sliceInfluence_Slice_complFun
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) f i =
      sliceInfluence (n := n) (r := n - r) (Slice.complFun (n := n) (m := r) hrn f) i := by
  simpa [complFun_eq_Slice_complFun (n := n) (r := r) hrn f] using
    (sliceInfluence_eq_sliceInfluence_complFun (n := n) (r := r) hrn f i)

set_option maxHeartbeats 30000 in
/-- Slice invariance at the paper's parameters (FKMW, Theorem 5.8, both endpoints), for every
`0 < p < 1`: let `f` be a function on the slice of degree at most `d` with variance at most `1`,
`p = r/n`, `ψ` a `C`-Lipschitz function and `0 < δ ≤ 1`. If every slice influence of `f` is at
most `I_p^{-d} δ^{120}` and `n ≥ I_p^d / δ^{120}`, then for both endpoints `π ∈ {𝒢_p, μ_p}`,
`|E_π ψ(Hf) - E_{ν_{pn}} ψ(f)| ≤ (CpPaperCubeGauss p + CpPaperGaussian p) · C · δ`. -/
theorem thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hψ_lip : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    ∀ ep : Endpoint,
      |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (CpPaperCubeGauss p + CpPaperGaussian p) * C * δ := by
  classical
  by_cases hp_le_half : p ≤ 1 / 2
  ·
    -- Apply the `p ≤ 1/2` theorem.
    simpa using
      thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120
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
  ·
    have hp_gt_half : (1 / 2 : ℝ) < p := lt_of_not_ge hp_le_half
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)

    -- Complement parameters.
    have hrn' : n - r ≤ n := Nat.sub_le n r
    let p' : ℝ := 1 - p
    let f' : Slice n (n - r) → ℝ := Slice.complFun (n := n) (m := r) hrn f
    have hp' : p' = ((n - r : ℕ) : ℝ) / n := by
      dsimp [p']
      calc
        1 - p = 1 - (r : ℝ) / n := by simp [hp]
        _ = (n : ℝ) / n - (r : ℝ) / n := by simp [div_self hn0]
        _ = ((n : ℝ) - (r : ℝ)) / n := by
              -- `(a/b) - (c/b) = (a-c)/b`
              simp [sub_div]
        _ = ((n - r : ℕ) : ℝ) / n := by
              simp [Nat.cast_sub hrn]
    have hp'_pos : 0 < p' := by
      dsimp [p']
      exact sub_pos.2 hp_lt_one
    have hp'_lt_one : p' < 1 := by
      dsimp [p']
      simpa using sub_lt_self (1 : ℝ) hp_pos
    have hp'_le_half : p' ≤ 1 / 2 := by
      dsimp [p']
      have := sub_le_sub_left (le_of_lt hp_gt_half) 1
      norm_num at this ⊢
      exact this

    -- Transport degree constraints across complement using Johnson `degreeProj_complFun`.
    have hd' : d ≤ harmonicExtensionDegree (n := n) (r := n - r) f' := by
      -- `harmonicExtensionDegree` is `min r (n-r)` and is symmetric under `r ↦ n-r`.
      simpa [harmonicExtensionDegree, Nat.min_comm, Nat.sub_sub_self hrn, f']
        using hd
    have hdeg' : ∀ s : ℕ, d < s → degreeProj s f' = 0 := by
      intro s hs
      have hproj :=
        (_root_.Slice.Johnson.degreeProj_complFun (n := n) (k := r) (hk := hrn) s f)
      -- The projection of `f` itself vanishes.
      -- `simp` does not know that `Slice.complFun` of the zero function is zero, so we
      -- supply that (definitional) equation explicitly.
      have hzero : Slice.complFun hrn (0 : Slice n r → ℝ) = 0 := rfl
      simpa [f', hdeg s hs, hzero] using hproj

    -- Transport variance and influence bounds across complement.
    have hVar' :
        avg (fun T : Slice n (n - r) => f' T ^ 2) - (avg f') ^ 2 ≤ 1 := by
      have hEq := (varianceExpr_eq_varianceExpr_Slice_complFun (n := n) (r := r) hrn f)
      -- `hEq : varExpr(f) = varExpr(f')`
      simpa [f'] using (le_trans (le_of_eq hEq.symm) hVar)

    have h_low_influence' :
        ∀ i : Fin n, sliceInfluence (n := n) (r := n - r) f' i ≤ τslice := by
      intro i
      have hEq := (sliceInfluence_eq_sliceInfluence_Slice_complFun (n := n) (r := r) hrn f i)
      simpa [f'] using (hEq ▸ h_low_influence i)

    -- Apply the `p' ≤ 1/2` theorem on the complemented slice.
    have hbound :
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := n - r) ep p' f' ψ -
              sliceAvgBool n (n - r) (fun x => ψ (harmonicExtensionBool (n := n) (r := n - r) f' x))| ≤
            (CpPaperCubeGauss p' + CpPaperGaussian p') * C * δ := by
      simpa using
        thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120
          (n := n) (r := n - r)
          (hrn := hrn') (hn_pos := hn_pos)
          (f := f')
          (d := d) (hd := hd') (hdeg := hdeg')
          (p := p') (hp := hp') (hp_pos := hp'_pos) (hp_lt_one := hp'_lt_one) (hp_le_half := hp'_le_half)
          (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip)
          (hVar := by simpa [f'] using hVar')
          (τslice := τslice) (h_low_influence := h_low_influence')
          (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
          (hτ_paper := by simpa [p', IpPaper_one_sub] using hτ_paper)
          (hn_paper := by simpa [p', IpPaper_one_sub] using hn_paper)

    intro ep
    -- Transport the conclusion back using complement symmetry of endpoint means and slice averages.
    have hmean := endpointMean_complFun (n := n) (r := r) (hrn := hrn) (p := p) (ψ := ψ) (f := f) ep
    have hslice := sliceAvgBool_complFun (n := n) (r := r) (hrn := hrn) (ψ := ψ) (f := f)
    -- Rewrite `p' = 1 - p` and `f' = Slice.complFun ... f`.
    have hmean' :
        endpointMean (n := n) (r := r) ep p f ψ =
          endpointMean (n := n) (r := n - r) ep p' f' ψ := by
      simpa [p', f'] using hmean
    have hslice' :
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
          sliceAvgBool n (n - r) (fun x =>
            ψ (harmonicExtensionBool (n := n) (r := n - r) f' x)) := by
      simpa [f'] using hslice
    have htrans :
        |endpointMean (n := n) (r := r) ep p f ψ -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            (CpPaperCubeGauss p' + CpPaperGaussian p') * C * δ := by
      simpa [hmean', hslice'] using hbound ep
    -- Rewrite `p' = 1 - p` in the paper constant.
    simpa [p', CpPaperCubeGauss_one_sub, CpPaperGaussian_one_sub] using htrans

end

end

end

end Invariance.FKMW
