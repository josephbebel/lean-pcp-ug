import Invariance.FKMW.CDF.PaperForm
open Finset

/-!
# Theorem 1.1 (CDF distance, introduction form) at the cube endpoint

Theorem 1.1 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice* (CCC 2016),
in a corrected form: for every `ε > 0` and degree `d` there is `τ = τ(p, ε, d) > 0` such that, for
`n ≥ 1/τ`, `p = r/n` and a function `f` of degree at most `d` on the slice with variance `1` and
influences at most `τ`, the CDFs of `f` under the slice measure `ν_{pn}` and under `μ_p` differ by
at most `ε` everywhere. It is derived from `cor_cdf_distance` (Corollary 5.11).

**Differences from the paper.** (1) The paper assumes `Var f ≤ 1`; as printed the theorem is false
(`not_cdfDistanceMainVarLeOne`, `ERRATA.md` E125), and the Carbery–Wright step of its proof needs
a lower bound on the variance, so here `Var f = 1`, the normalization of Corollary 5.11.
(2) The CDF is `Pr[f ≤ σ]` (`cdfIndicator`), not `Pr[f < σ]`. (3) `τ` is chosen first, depending
on `p`, `ε` and `d` only.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

lemma one_div_rpow_neg_mul (B E d : ℝ) (hB : 0 < B ∨ d = 0) (hE : 0 < E) :
    1 / (B ^ (-d) * E) = B ^ d / E := by
  rcases hB with hB | hd
  · rw [Real.rpow_neg hB.le]
    have : 0 < B ^ d := Real.rpow_pos_of_pos hB d
    field_simp
  · subst hd
    simp

lemma tau_pos (B E d : ℝ) (hB : 0 < B ∨ d = 0) (hE : 0 < E) : 0 < B ^ (-d) * E := by
  rcases hB with hB | hd
  · exact mul_pos (Real.rpow_pos_of_pos hB _) hE
  · subst hd
    simpa using hE

lemma eps_prime_facts (ε : ℝ) (hε : 0 < ε) :
    0 < min (ε / 2) (1 / 4) ∧ min (ε / 2) (1 / 4) < 1 / 2 ∧ min (ε / 2) (1 / 4) < ε := by
  refine ⟨lt_min (by linarith) (by norm_num), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- Theorem 1.1 with `Var f = 1`, at the cube endpoint: for `0 < p < 1`, `ε > 0` and `d` there is
`τ > 0` such that for all `n ≥ 1/τ`, `r` with `p = r/n`, and `f` on the slice of degree at most `d`
with variance `1` and all influences at most `τ`, the CDFs of `f` under the slice measure and under
`μ_p` differ by at most `ε` at every `σ`. -/
theorem cor_cdf_distance_main
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (ε : ℝ) (hε : 0 < ε) (d : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        1 / τ ≤ (n : ℝ) →
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 = 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
              endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ)| ≤ ε := by
  obtain ⟨Yp, Y, hYp, hY, H⟩ := cor_cdf_distance p hp_pos hp_lt_one
  obtain ⟨he0, he2, heε⟩ := eps_prime_facts ε hε
  set ε' : ℝ := min (ε / 2) (1 / 4) with hε'
  have hB : 0 < Yp * (d : ℝ) ^ Y ∨ (d : ℝ) = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact Or.inr (by simp [hd])
    · exact Or.inl (mul_pos hYp (Real.rpow_pos_of_pos (by exact_mod_cast hd) _))
  have hE : 0 < ε' ^ (Y * (d : ℝ)) := Real.rpow_pos_of_pos he0 _
  refine ⟨(Yp * (d : ℝ) ^ Y) ^ (-(d : ℝ)) * ε' ^ (Y * (d : ℝ)), tau_pos _ _ _ hB hE, ?_⟩
  intro n r hrn hn_pos f hd hdeg hp hτn hVar hinf σ
  have hn' : (Yp * (d : ℝ) ^ Y) ^ (d : ℝ) / ε' ^ (Y * (d : ℝ)) ≤ (n : ℝ) := by
    rw [← one_div_rpow_neg_mul _ _ _ hB hE]
    exact hτn
  have := H hrn hn_pos f d hd hdeg hp _ hVar hinf ε' he0 he2 le_rfl hn' Endpoint.cube σ
  exact le_trans this heε.le

end

end

end

end Invariance.FKMW
