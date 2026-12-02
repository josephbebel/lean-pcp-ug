import PCP.Dinur.Amplification.KVector

/-!
# The spectral bound on cross terms: Dinur's Proposition 6.5 and Lemma 6.3

This file combines the start-vector decay bound `crossTerm_le_assembled` of
`PCP.Dinur.Amplification.KVector` with the second-moment bookkeeping of
`PCP.Dinur.Amplification.MomentBounds`.

* `crossTerm_le_closed`: the per-pair bound for `i ≠ j` (either ordering), in the
  form `E[ZᵢZⱼ] ≤ ρ·(ρ + (λ/d)^{|j-i|-1})`, with `base = P.baseGraph` and the
  expander hypotheses (`hb` the all-ones top eigenvector, `hgap` the spectral gap)
  plus the regime splits on the *smaller* index.  Proven from `crossTerm_le_assembled`
  (the `(λ/2d)` base bound), the symmetry `expectZiZj_comm`, and the monotonicity
  `(λ/2d) ≤ (λ/d)`.

* `lemma_6_3_closed`: the **second moment** Lemma 6.3 in the form
  `E[N²] ≤ c₂√t·ρ` used by `amplification_envelope`, with the cross-term input of
  `offdiag_sum_le` supplied by `crossTerm_le_closed`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Monotonicity of the decay base: `(λ/(2d))^n ≤ (λ/d)^n` (since `λ/(2d) ≤ λ/d`
for `0 ≤ λ`, `0 < d`). -/
theorem pow_div_two_mul_le_pow_div {lam : ℝ} (hlam0 : 0 ≤ lam) (d : ℕ) (hd : 0 < d)
    (n : ℕ) : (lam / (2 * d)) ^ n ≤ (lam / d) ^ n := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_left hlam0 hdR
  linarith

/-- **Dinur Proposition 6.5 (`i ≠ j`).**  For middle indices `i ≠ j`
with the regime splits on the smaller index `m := min i j` (`1 ≤ m`, the prefix /
suffix length splits, and `M - m ≤ t-(m-1)-1` with `M := max i j`), and the
expander structural facts on `P.baseGraph` (`hb` the all-ones top eigenvector at
index `i₀`, `hgap` the spectral gap `λ`), the per-pair second moment satisfies

  `E[ZᵢZⱼ] ≤ ρ · (ρ + (λ/d)^{|j-i|-1})`   (ρ = rejectingEdgeFrac P.baseGraph).

`crossTerm_le_assembled` gives the sharper `(λ/2d)` base for the `i < j`
ordering; `expectZiZj_comm` handles `i > j`; and `pow_div_two_mul_le_pow_div`
relaxes `(λ/2d)` to `(λ/d)`. -/
theorem crossTerm_le_closed (P : PoweringData V S) (hd : 0 < P.d) [Nonempty V]
    [Nonempty S] (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (i j : ℕ) (hij : i ≠ j)
    (hi : 1 ≤ min i j) (hit : min i j - 1 + (t - (min i j - 1)) = t)
    (hbb : 1 + (t - (min i j - 1) - 1) = t - (min i j - 1))
    (hk : max i j - min i j ≤ t - (min i j - 1) - 1)
    (hK : 1 ≤ t - (min i j - 1) - 1) :
    P.expectZiZj t sigmaTilde i j ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
          (lam / P.d) ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
  classical
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, rejectingEdgeFrac]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- The exponent is `|j-i| - 1 = max i j - min i j - 1`, symmetric in `i,j`.
  have hexp : Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = max i j - min i j - 1 := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [max_eq_right (le_of_lt h), min_eq_left (le_of_lt h)]
      have : ((j : ℤ) - (i : ℤ)).natAbs = j - i := by omega
      rw [this]
    · rw [max_eq_left (le_of_lt h), min_eq_right (le_of_lt h)]
      have : ((j : ℤ) - (i : ℤ)).natAbs = i - j := by omega
      rw [this]
  rw [hexp]
  -- the assembled bound for the (min, max) ordering, base λ/2d.
  have hassembled :
      P.expectZiZj t sigmaTilde (min i j) (max i j) ≤
        ρ * (ρ + (lam / (2 * P.d)) ^ (max i j - min i j - 1)) := by
    have hlt : min i j < max i j := by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    have := P.crossTerm_le_assembled hd t sigmaTilde lam hlam0 hlamd i₀ cc hb hgap
      (min i j) (max i j) hi hlt hit hbb hk hK
    rw [← hρ] at this
    exact this
  -- relax (λ/2d) to (λ/d) and rewrite expectZiZj (min,max) = expectZiZj i j.
  have hmono : (lam / (2 * P.d)) ^ (max i j - min i j - 1) ≤
      (lam / P.d) ^ (max i j - min i j - 1) :=
    pow_div_two_mul_le_pow_div hlam0 P.d hd _
  have hcomm : P.expectZiZj t sigmaTilde (min i j) (max i j) =
      P.expectZiZj t sigmaTilde i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact P.expectZiZj_comm t sigmaTilde j i
  rw [← hcomm]
  refine le_trans hassembled ?_
  apply mul_le_mul_of_nonneg_left _ hρ0
  linarith [hmono]

/-- **Dinur Lemma 6.3 (second moment).**  `E[N²] ≤ c₂√t·ρ`, in the form used by
`amplification_envelope`. The second moment is bounded by the diagonal term, given by `hdiag`,
plus the off-diagonal terms, bounded by `offdiag_sum_le` with per-pair input
`crossTerm_le_closed` (decay base `λ/d`). The index conditions for each pair are the hypothesis
`hreg`, and `henv` is the final inequality comparing the resulting bound
`|W|ρ + |W|²ρ² + |W|ρ·2/(1 - λ/d)` (with `W = middleWindow t`) with `c₂√t·ρ`. -/
theorem lemma_6_3_closed (P : PoweringData V S) (hd : 0 < P.d) [Nonempty V]
    [Nonempty S] (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ P.d) (c2 : ℝ)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (hr1 : lam / P.d < 1)
    (hreg : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      1 ≤ min i j ∧ min i j - 1 + (t - (min i j - 1)) = t ∧
      1 + (t - (min i j - 1) - 1) = t - (min i j - 1) ∧
      max i j - min i j ≤ t - (min i j - 1) - 1 ∧
      1 ≤ t - (min i j - 1) - 1)
    (hdiag : ∑ i ∈ middleWindow t, P.expectZi t sigmaTilde i =
      ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (henv :
      ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
        (((middleWindow t).card : ℝ) ^ 2 *
            P.rejectingEdgeFrac t sigmaTilde P.baseGraph ^ 2 +
          ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
            (2 / (1 - lam / P.d)))
        ≤ c2 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph) :
    P.expectNcountSq t sigmaTilde ≤
      c2 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph := by
  have hdecay : (0 : ℝ) ≤ lam / P.d := div_nonneg hlam0 (Nat.cast_nonneg _)
  refine le_trans (P.expectNcountSq_le_expectZcountSq t sigmaTilde) ?_
  rw [expectZcountSq_eq_diag_add_offdiag, hdiag]
  refine le_trans ?_ henv
  gcongr
  refine P.offdiag_sum_le t sigmaTilde (P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (lam / P.d) hrho hdecay hr1 ?_
  intro i hi j hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := hreg i hi j hj
  exact P.crossTerm_le_closed hd t sigmaTilde lam hlam0 hlamd i₀ cc hb hgap i j
    (Finset.ne_of_mem_erase hj).symm h1 h2 h3 h4 h5

end PoweringData

end
end PCP.Dinur
