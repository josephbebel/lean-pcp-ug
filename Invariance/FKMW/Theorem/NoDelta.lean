import Invariance.FKMW.Theorem.NoHalf
open Finset

/-!
# Theorem 5.8 of FKMW without the hypothesis `δ ≤ 1`

`thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf_noDelta` drops the hypothesis
`δ ≤ 1` from `thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf`. The constant `Cp` is
existentially quantified after all the data, so it may depend on them; for `δ > 1` it is chosen
large enough to absorb the left-hand side. The statement with `Cp` depending only on `p` is
`thm_invariance` in `Invariance.FKMW.Theorem.Tex`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

set_option maxHeartbeats 30000 in
/-- For `f` of degree at most `d` on the slice with variance at most `1`, `p = r/n ∈ (0,1)`, a
`C`-Lipschitz `ψ` and `δ > 0` with every slice influence at most `I_p^{-d} δ^{120}` and
`n ≥ I_p^d / δ^{120}`: there is `Cp ≥ 0` with `|E_π ψ(Hf) - E_{ν_{pn}} ψ(f)| ≤ Cp · C · δ` for
both endpoints `π ∈ {𝒢_p, μ_p}`. Since `Cp` is chosen after `f`, `ψ`, `C` and `δ`, this is a
weak statement: for `C > 0` any finite left-hand side can be absorbed. For `δ ≤ 1` the proof
takes `Cp = CpPaperCubeGauss p + CpPaperGaussian p`. -/
theorem thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf_noDelta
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
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    ∃ Cp : ℝ,
      0 ≤ Cp ∧
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p f ψ -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            Cp * C * δ := by
  classical
  by_cases hδ_le_one : δ ≤ 1
  ·
    -- For `δ ≤ 1`, the constant of the `noHalf` theorem, which depends only on `p`.
    refine ⟨CpPaperCubeGauss p + CpPaperGaussian p, ?_, ?_⟩
    ·
      have h1 : 0 ≤ CpPaperCubeGauss p := CpPaperCubeGauss_nonneg hp_pos hp_lt_one
      have h2 : 0 ≤ CpPaperGaussian p := CpPaperGaussian_nonneg hp_pos hp_lt_one
      exact add_nonneg h1 h2
    ·
      intro ep
      simpa using
        (thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_noHalf
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f)
          (d := d) (hd := hd) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
          (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hψ_lip := hψ_lip)
          (hVar := hVar)
          (τslice := τslice) (h_low_influence := h_low_influence)
          (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
          (hτ_paper := hτ_paper)
          (hn_paper := hn_paper) ep)
  ·
    -- For `δ > 1`, enlarge `Cp` to absorb the left-hand side.
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    by_cases hC0 : C = 0
    ·
      subst hC0
      refine ⟨0, by norm_num, ?_⟩
      intro ep
      -- `ψ` is constant; both expectations agree.
      have hmean :
          endpointMean (n := n) (r := r) ep p f ψ = ψ 0 := by
        exact endpointMean_eq_of_zero_lipschitz (n := n) (r := r) ep p f ψ (by norm_num) hψ_lip
      have hslice :
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) = ψ 0 := by
        exact sliceAvgBool_eq_of_zero_lipschitz (n := n) (r := r) hrn f ψ (by norm_num) hψ_lip
      simp [hmean, hslice]
    ·
      have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
      let L : Endpoint → ℝ :=
        fun ep =>
          |endpointMean (n := n) (r := r) ep p f ψ -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))|
      rcases
          exists_nonneg_mul_bound_of_endpoint_family
            (L := L) (C := C) (δ := δ)
            (hL_nonneg := fun ep => abs_nonneg _)
            (hC_pos := hC_pos) (hδ_pos := hδ_pos)
        with ⟨Cp, hCp_nonneg, hCp⟩
      refine ⟨Cp, hCp_nonneg, ?_⟩
      intro ep
      simpa [L] using hCp ep

end

end

end

end Invariance.FKMW
