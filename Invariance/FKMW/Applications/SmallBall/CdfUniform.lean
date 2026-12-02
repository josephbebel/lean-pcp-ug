import Invariance.FKMW.Applications.Bourgain.UniformConst
import Invariance.FKMW.CDF.PaperForm

/-!
# The CDF-distance corollary, uniform in the density `p ∈ [p₀, 1-p₀]`

Corollary 5.11 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*, with
constants that depend only on `p₀`.  The proof is that of `cor_cdf_distance`, with the single
`p`-dependent constant `levyXp p` replaced by the uniform bound `M` of `uniform_constants`, and
`8/(p(1-p))` by `8/(p₀(1-p₀))`.
-/

open Invariance.FKMW Invariance.FKMW Set

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

noncomputable section

attribute [local irreducible] IpPaper levyXp
set_option maxRecDepth 4096

/-- **Corollary 5.11, uniform in `p ∈ [p₀, 1-p₀]`** (with the threshold of `ERRATA.md` E128).
There are `Yp, Y > 0`, depending only on `p₀`, such that for every slice function `f` of degree
`≤ d`, where `d ≤ min(r, n-r)`, with variance `1` and all influences `≤ τ`, every `0 < ε < 1/2`
with `τ ≤ (Yp d^Y)^{-d} ε^{Yd}` and `n ≥ (Yp d^Y)^d ε^{-Yd}`, every endpoint `π ∈ {𝒢_p, μ_p}`
(`p = r/n`) and every threshold `σ`, `|Pr_ν[f ≤ σ] - Pr_π[f ≤ σ]| ≤ ε`. -/
theorem cor_cdf_distance_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ∃ Yp Y : ℝ, 0 < Yp ∧ 0 < Y ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (d : ℕ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 - p₀ →
        ∀ (τslice : ℝ),
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 = 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        τslice ≤ (Yp * (d : ℝ) ^ Y) ^ (-(d : ℝ)) * ε ^ (Y * (d : ℝ)) →
        (Yp * (d : ℝ) ^ Y) ^ (d : ℝ) / ε ^ (Y * (d : ℝ)) ≤ (n : ℝ) →
        ∀ ep : Endpoint, ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
              endpointMean (n := n) (r := r) ep ((r : ℝ) / n) f (cdfIndicator σ)| ≤ ε := by
  classical
  obtain ⟨M, hM1, hM⟩ := uniform_constants hp₀ hp₀2
  have hc : 0 ≤ Gaussian.CarberyWright.cwConst := Gaussian.CarberyWright.cwConst_nonneg
  have hq₀ : 0 < p₀ * (1 - p₀) := mul_pos hp₀ (by linarith)
  refine ⟨M * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 +
      8 / (p₀ * (1 - p₀)), 240, by positivity, by norm_num, ?_⟩
  intro n r hrn hn_pos f d hd hdeg hlo hhi τslice hVar h_low_influence ε hε hε2 hτ hn ep σ
  set p : ℝ := (r : ℝ) / n with hp
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hlo
  have hp_lt_one : p < 1 := by linarith
  have hL : 0 < levyXp p := Invariance.FKMW.levyXp_pos p
  have hLM : levyXp p ≤ M := (hM p ⟨hlo, hhi⟩).2.2
  have hq : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hq1 : p * (1 - p) ≤ 1 := by nlinarith
  have hmono : p₀ * (1 - p₀) ≤ p * (1 - p) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlo) (by linarith : (0 : ℝ) ≤ 1 - p - p₀)]
  have hd1 : 1 ≤ d :=
    Invariance.FKMW.one_le_degree_of_var_eq_one hn_pos f d hdeg p hp hp_pos hp_lt_one hVar
  have hYp1 : levyXp p * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 ≤
      M * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 +
        8 / (p₀ * (1 - p₀)) := by
    have : levyXp p * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 ≤
        M * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 * 5 ^ 240 := by gcongr
    exact Gaussian.le_add_of_le_of_nonneg this (by positivity)
  have hYp2 : 8 / (p * (1 - p)) ≤ M * (2 * (Gaussian.CarberyWright.cwConst + 1)) ^ 240 *
      5 ^ 240 + 8 / (p₀ * (1 - p₀)) := by
    have : 8 / (p * (1 - p)) ≤ 8 / (p₀ * (1 - p₀)) :=
      div_le_div_of_nonneg_left (by norm_num) hq₀ hmono
    exact le_add_of_nonneg_of_le (by positivity) this
  have hnlarge := Invariance.FKMW.n_large_of_regime (p * (1 - p)) _ ε n d hd1 hq hq1 hYp2 hε hε2 hn
  have hvar_ge := gaussianVar_scaledHarmonicPoly_ge_half hn_pos f d hd hdeg p hp hp_pos
    hp_lt_one hnlarge hVar.ge
  obtain ⟨hη_pos, hη_lt⟩ := Invariance.FKMW.eta_facts Gaussian.CarberyWright.cwConst ε d hd1 hc hε hε2
  obtain ⟨hτ', hn'⟩ := Invariance.FKMW.regime_arith Gaussian.CarberyWright.cwConst (levyXp p) _ ε τslice n d hd1 hc
    hL hε hYp1 _ rfl hτ hn
  have hexp := cor_cdf_distance_explicit_of_carberyWright (n := n) (r := r) hrn hn_pos f d
    (Nat.pos_of_ne_zero (by omega)) hd hdeg p hp hp_pos hp_lt_one τslice hVar.le h_low_influence
    _ hη_pos hη_lt hτ' hn' (lt_of_lt_of_le (by norm_num) hvar_ge) ep σ
  exact le_trans hexp (Invariance.FKMW.eta_bound Gaussian.CarberyWright.cwConst ε _ d hd1 hc hε hε2 hvar_ge)

end

end Applications

end

end Invariance.FKMW
