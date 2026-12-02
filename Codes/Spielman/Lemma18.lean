import Mathlib

/-!
# The numerical inequality of Spielman's Lemma 18

Lemma 18 of Spielman, *Linear-time encodable and decodable error-correcting codes*, bounds the
errors left after one parallel error-reduction round. Its combinatorial part produces four finite
counts: confused clusters, clean message flips, unhelpful clusters, and residual message errors.
This file proves the paper's final aggregate inequality from those four counts
(`lemma18_numeric_bound`); its hypotheses are the inequalities that the counting arguments
provide. It also proves the choice of parameters made after the lemma
(`exists_lemma18_parameter`).
-/

namespace Codes.Spielman

noncomputable section

/-- The aggregate inequality of Lemma 18. With `v ≤ α d n / 2` and `t ≤ β d n / 2` (real casts
of the paper's cardinalities), the confused-cluster, clean-flip, unhelpful-cluster and
expander-mixing bounds give
`output ≤ (2α + β) (1/5 + 9 (2α + β) / ε² + 3 λ / (ε d)) d n / 2`. -/

theorem lemma18_numeric_bound
    (eps d n alpha beta lam v t confused unhelpful clean residual output : ℝ)
    (heps : 0 < eps) (hd : 0 < d) (hn : 0 < n)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hlam : 0 ≤ lam)
    (hu : 0 ≤ unhelpful)
    (hvbd : v ≤ alpha * d * n / 2)
    (htbd : t ≤ beta * d * n / 2)
    (hconf : (5 * eps * d / 6) * confused ≤ 2 * v + t)
    (hclean : clean ≤ (eps * d / 6) * confused)
    (hunhelp : (eps * d / 6) * unhelpful ≤ 2 * v + t)
    (hmix : residual ≤ d * n / 2 *
      ((unhelpful / n) ^ 2 + lam / d * (unhelpful / n)))
    (hout : output ≤ clean + residual) :
    output ≤ (2 * alpha + beta) *
      (1 / 5 + 9 * (2 * alpha + beta) / eps ^ 2 + 3 * lam / (eps * d)) * d * n / 2 := by
  have htotal : 2 * v + t ≤ (2 * alpha + beta) * d * n / 2 := by
    nlinarith
  have hclean' : clean ≤ (2 * v + t) / 5 := by
    calc
      clean ≤ (eps * d / 6) * confused := hclean
      _ = (1 / 5 : ℝ) * ((5 * eps * d / 6) * confused) := by ring
      _ ≤ (1 / 5 : ℝ) * (2 * v + t) := by gcongr
      _ = (2 * v + t) / 5 := by ring
  have hunhelp' : unhelpful ≤ 6 * (2 * v + t) / (eps * d) := by
    apply (le_div_iff₀ (mul_pos heps hd)).2
    nlinarith
  have hmul : unhelpful ≤ 3 * (2 * alpha + beta) * n / eps := by
    apply (le_div_iff₀ heps).2
    nlinarith
  have hq : unhelpful / n ≤ 3 * (2 * alpha + beta) / eps := by
    apply (div_le_iff₀ hn).2
    calc
      unhelpful ≤ 3 * (2 * alpha + beta) * n / eps := hmul
      _ = (3 * (2 * alpha + beta) / eps) * n := by ring
  have hq0 : 0 ≤ unhelpful / n := div_nonneg hu (le_of_lt hn)
  have hQ0 : 0 ≤ 3 * (2 * alpha + beta) / eps := by positivity
  have hquad : (unhelpful / n) ^ 2 ≤
      (3 * (2 * alpha + beta) / eps) ^ 2 := by
    nlinarith [sq_nonneg (3 * (2 * alpha + beta) / eps - unhelpful / n)]
  have hlin : lam / d * (unhelpful / n) ≤
      lam / d * (3 * (2 * alpha + beta) / eps) := by
    gcongr
  have hmix' : residual ≤ d * n / 2 *
      ((3 * (2 * alpha + beta) / eps) ^ 2 +
        lam / d * (3 * (2 * alpha + beta) / eps)) := by
    calc
      residual ≤ d * n / 2 *
          ((unhelpful / n) ^ 2 + lam / d * (unhelpful / n)) := hmix
      _ ≤ d * n / 2 *
          ((3 * (2 * alpha + beta) / eps) ^ 2 +
            lam / d * (3 * (2 * alpha + beta) / eps)) := by
        gcongr
  calc
    output ≤ clean + residual := hout
    _ ≤ (2 * v + t) / 5 + residual := by linarith
    _ ≤ (2 * alpha + beta) * d * n / 2 / 5 + residual := by
      gcongr
    _ ≤ (2 * alpha + beta) * d * n / 2 / 5 +
        d * n / 2 *
          ((3 * (2 * alpha + beta) / eps) ^ 2 +
            lam / d * (3 * (2 * alpha + beta) / eps)) := by
      gcongr
    _ = (2 * alpha + beta) *
      (1 / 5 + 9 * (2 * alpha + beta) / eps ^ 2 + 3 * lam / (eps * d)) * d * n / 2 := by
      field_simp
      ring

/-! ### The parameter-selection step used after Lemma 18 -/

/-- If `1/5 + 3 λ / (ε d) < 1/4`, there is `γ > 0` with `1/5 + 27 γ / ε² + 3 λ / (ε d) < 1/4`.
The recursive construction needs a nonempty error rectangle `α, β ≤ γ` (on which
`9 (2α + β) ≤ 27 γ`) where the one-round coefficient of `lemma18_numeric_bound` is below `1/4`;
the term depending on `γ` is continuous at zero, so the strict spectral margin suffices. -/
theorem exists_lemma18_parameter
    {eps d lam : ℝ} (heps : 0 < eps)
    (hbase : 1 / 5 + 3 * lam / (eps * d) < 1 / 4) :
    ∃ gamma : ℝ, 0 < gamma ∧
      1 / 5 + 27 * gamma / eps ^ 2 + 3 * lam / (eps * d) < 1 / 4 := by
  have hmargin : 0 < 1 / 4 - (1 / 5 + 3 * lam / (eps * d)) := by
    linarith
  have hepssq : 0 < eps ^ 2 := sq_pos_of_pos heps
  let gamma : ℝ := min 1 (eps ^ 2 * (1 / 4 - (1 / 5 + 3 * lam / (eps * d))) / 54)
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    exact lt_min one_pos (div_pos (mul_pos hepssq hmargin) (by norm_num))
  have hgamma_le : gamma ≤ eps ^ 2 *
      (1 / 4 - (1 / 5 + 3 * lam / (eps * d))) / 54 := by
    exact min_le_right _ _
  have hsmall : 27 * gamma / eps ^ 2 ≤
      (1 / 2) * (1 / 4 - (1 / 5 + 3 * lam / (eps * d))) := by
    apply (div_le_iff₀ hepssq).2
    nlinarith [hgamma_le]
  refine ⟨gamma, hgamma, ?_⟩
  linarith

end

end Codes.Spielman
