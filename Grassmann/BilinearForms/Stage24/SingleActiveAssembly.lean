import Grassmann.BilinearForms.Stage24.SingleActive
import Grassmann.BilinearForms.Stage24.PhaseConsequences

/-!
# The single-active dichotomy for two-row functions

The three nonzero vectors of `F₂²` index the first-row, second-row and diagonal ruling marginals
of a two-row sign function `g`. This file converts the three even-direction bounds of
`exists_stage24PhaseConsequences` into the pairwise hypothesis of the single-active lemma, and
proves `exists_stage24SingleActiveDichotomy`: on the kernel of the phase character `v`, either
all three ruling marginals are inactive or exactly one is strongly active, together with the
odd-direction sign estimates for all three marginals.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The ruling marginal of `g : F₂^{2×q} → {±1}` along a nonzero vector `r ∈ F₂²`. -/
def stage24RulingComponent {q : ℕ} (g : MatrixSpace 2 q → Sign)
    (r : NonzeroVector 2) : (Fin q → F2) → ℝ :=
  rowRulingMarginal (fun T ↦ (g T : ℝ)) r

/-- The pairwise bounds for (first, second), (first, diagonal) and (second, diagonal) imply the
same minimum-energy bound for every pair of distinct nonzero vectors of `F₂²`. -/
theorem stage24_pairwise_min_energy_of_three
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (t : Fin q → F2) (kappa : ℝ)
    (hFirstSecond :
      min (additiveDerivativeEnergy (stage24RulingComponent g twoRowFirst) t)
          (additiveDerivativeEnergy (stage24RulingComponent g twoRowSecond) t) ≤ kappa)
    (hFirstDiagonal :
      min (additiveDerivativeEnergy (stage24RulingComponent g twoRowFirst) t)
          (additiveDerivativeEnergy (stage24RulingComponent g twoRowDiagonal) t) ≤ kappa)
    (hSecondDiagonal :
      min (additiveDerivativeEnergy (stage24RulingComponent g twoRowSecond) t)
          (additiveDerivativeEnergy (stage24RulingComponent g twoRowDiagonal) t) ≤ kappa)
    (r r' : NonzeroVector 2) (hne : r ≠ r') :
    min (additiveDerivativeEnergy (stage24RulingComponent g r) t)
        (additiveDerivativeEnergy (stage24RulingComponent g r') t) ≤ kappa := by
  rcases twoRow_nonzeroVector_classification r with hr | hr | hr <;>
    rcases twoRow_nonzeroVector_classification r' with hr' | hr' | hr'
  · exact False.elim (hne (hr.trans hr'.symm))
  · rw [hr, hr']
    exact hFirstSecond
  · rw [hr, hr']
    exact hFirstDiagonal
  · rw [hr, hr']
    simpa only [min_comm] using hFirstSecond
  · exact False.elim (hne (hr.trans hr'.symm))
  · rw [hr, hr']
    exact hSecondDiagonal
  · rw [hr, hr']
    simpa only [min_comm] using hFirstDiagonal
  · rw [hr, hr']
    simpa only [min_comm] using hSecondDiagonal
  · exact False.elim (hne (hr.trans hr'.symm))

/-- Single-active dichotomy for two-row functions. If `0 ≤ η ≤ 1/20` and four times the
high-rank tail of `g` is at most `η²`, there is `v ∈ F₂^q` such that: either every ruling
component has derivative energy at most `4 · 50η` in every direction of `ker v`, or some
component `r` is strongly active on `ker v` (threshold `4 · 50η`) and every other component has
energy at most `4 · 50η` there; and for every `t` with `v ⬝ t = 1`, the `t`-derivative of each
ruling component has mean-square distance at most `110η²` from `{-1, 1}`. -/
theorem exists_stage24SingleActiveDichotomy
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (htail : 4 * highRankTail (fun T ↦ (g T : ℝ)) ≤ eta ^ 2) :
    ∃ v : Fin q → F2,
      ((∀ r : NonzeroVector 2, ∀ t : DotKernel v,
          additiveDerivativeEnergy (stage24RulingComponent g r) t.1 ≤
            4 * (50 * eta)) ∨
        ∃ r : NonzeroVector 2,
          ComponentStronglyActiveOn (DotKernel v)
              (stage24RulingComponent g) (50 * eta) r ∧
            ∀ r' : NonzeroVector 2, r' ≠ r → ∀ t : DotKernel v,
              additiveDerivativeEnergy (stage24RulingComponent g r') t.1 ≤
                4 * (50 * eta)) ∧
      ∀ t : Fin q → F2, dotProduct v t = 1 → ∀ r : NonzeroVector 2,
        Probability.avg (fun x ↦ phaseTypeSignDistance
          (additiveDerivative t (stage24RulingComponent g r) x) ^ 2) ≤
            110 * eta ^ 2 := by
  obtain ⟨v, heven, hodd⟩ := exists_stage24PhaseConsequences g eta heta hetaSmall htail
  have hkappa : 0 ≤ 50 * eta := mul_nonneg (by norm_num) heta
  have hpairwise : ∀ (t : DotKernel v) (r r' : NonzeroVector 2), r ≠ r' →
      min (additiveDerivativeEnergy (stage24RulingComponent g r) t.1)
        (additiveDerivativeEnergy (stage24RulingComponent g r') t.1) ≤ 50 * eta := by
    intro t r r' hne
    have ht : dotProduct v t.1 = 0 := by
      exact t.2
    obtain ⟨hFirstSecond, hFirstDiagonal, hSecondDiagonal⟩ := heven t.1 ht
    apply stage24_pairwise_min_energy_of_three g t.1 (50 * eta)
    · exact hFirstSecond
    · exact hFirstDiagonal
    · exact hSecondDiagonal
    · exact hne
  have hdichotomy := componentStrongActivity_dichotomy
    (DotKernel v) (stage24RulingComponent g) (50 * eta) hkappa hpairwise
  refine ⟨v, hdichotomy, ?_⟩
  intro t ht r
  obtain ⟨hFirst, hSecond, hDiagonal⟩ := hodd t ht
  rcases twoRow_nonzeroVector_classification r with hr | hr | hr
  · rw [hr]
    exact hFirst
  · rw [hr]
    exact hSecond
  · rw [hr]
    exact hDiagonal

end
end Grassmann.BilinearForms
