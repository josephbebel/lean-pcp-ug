import Codes.Spielman.LocalDistance
import Codes.Spielman.Lemma18

/-!
# The quantitative parameters for Spielman's explicit error-reduction layers

The fiber-power expander of `Codes.Spielman.StrongExpander` has normalized spectral bound
`strongFiberTheta = 10⁻⁵`, and the systematic Gilbert–Varshamov local code has relative distance
`1/1024` with respect to its `1024 n` message coordinates. This file checks that these values
satisfy the strict numerical inequalities of Lemma 18 of Spielman, *Linear-time encodable and
decodable error-correcting codes*, used in the recursive proof of Theorem 19.
-/

namespace Codes.Spielman

noncomputable section

/-- There are `eps, gamma > 0` with `1/5 + 27 gamma / eps² + 3 theta / eps < 1/4` for
`theta = strongFiberTheta`; `eps = 1/1024` and `gamma` comes from `exists_lemma18_parameter`. -/
theorem exists_strong_lemma18_parameters :
    ∃ eps gamma : ℝ,
      0 < eps ∧ 0 < gamma ∧
      1 / 5 + 27 * gamma / eps ^ 2 +
          3 * strongFiberTheta / eps < 1 / 4 := by
  let eps : ℝ := 1 / 1024
  have heps : 0 < eps := by
    norm_num [eps]
  have hD : (0 : ℝ) < strongFiberDegree := by
    exact_mod_cast strongFiberDegree_pos
  have hbase : 1 / 5 +
      3 * (strongFiberTheta * (strongFiberDegree : ℝ)) /
        (eps * (strongFiberDegree : ℝ)) < 1 / 4 := by
    rw [show strongFiberTheta = 1 / 100000 by rfl, show eps = 1 / 1024 by rfl]
    field_simp
    norm_num
  obtain ⟨gamma, hgamma, hmargin⟩ := exists_lemma18_parameter heps hbase
  refine ⟨eps, gamma, heps, hgamma, ?_⟩
  have hDne : (strongFiberDegree : ℝ) ≠ 0 := ne_of_gt hD
  have hrewrite :
      3 * (strongFiberTheta * (strongFiberDegree : ℝ)) /
          (eps * (strongFiberDegree : ℝ)) = 3 * strongFiberTheta / eps := by
    field_simp
  rw [← hrewrite]
  exact hmargin

/-- The fixed choice `eps = 1/1024`, `gamma = 2⁻³²` satisfies both parameter inequalities, which
is convenient when the reduction round is iterated a constant number of times. The first
inequality is the coefficient bound for an arbitrary pair of message and check errors; the second
is the sharper bound for the exact-check case. -/

theorem strong_fixed_lemma18_parameters :
    let eps : ℝ := 1 / 1024
    let gamma : ℝ := 1 / (2 ^ 32)
    0 < eps ∧ 0 < gamma ∧
      1 / 5 + 27 * gamma / eps ^ 2 +
          3 * strongFiberTheta / eps ≤ 6 / 25 ∧
      1 / 5 + 18 * gamma / eps ^ 2 +
          3 * strongFiberTheta / eps ≤ 1 / 4 := by
  norm_num [strongFiberTheta]

end
end Codes.Spielman
