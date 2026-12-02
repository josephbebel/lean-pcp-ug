import Grassmann.BilinearForms.Stage24.PhaseCharacter
import Grassmann.BilinearForms.Stage24.MasterDerivative

/-!
# Row width two: the common phase character

For a sign function `g` on `F₂^{2×q}` with high-rank tail `ε(g)` and `4 ε(g) ≤ η²`, the master
derivative bounds and Steps 1 and 2 of `phaseTypeLemma` give, for each direction `t` and each pair
of the three ruling components `A`, `B`, `C`, a parity phase shared by the two derivatives `D_t`
(each derivative is antisymmetric under `x ↦ x + t`). Phase uniqueness makes the phases of the
three pairs agree, and the additive character lemma makes the common phase a character
`t ↦ v ⬝ t` (`exists_stage24PhaseCharacter`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The common phase character: if `0 ≤ eta ≤ 1/20` and `4 ε(g) ≤ eta ^ 2`, there is `v ∈ F₂^q`
such that for every direction `t`, each of the derivatives `D_t A`, `D_t B`, `D_t C` of the three
ruling components has mean squared distance at most `4 * eta ^ 2` from the parity lattice
`v ⬝ t + 2 * ℤ`. -/
theorem exists_stage24PhaseCharacter
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (htail : 4 * highRankTail (fun T ↦ (g T : ℝ)) ≤ eta ^ 2) :
    ∃ v : Fin q → F2, ∀ t : Fin q → F2,
      Probability.avg (fun x ↦ parityLatticeDistance (dotProduct v t)
        (additiveDerivative t
          (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) x) ^ 2) ≤
          4 * eta ^ 2 ∧
      Probability.avg (fun x ↦ parityLatticeDistance (dotProduct v t)
        (additiveDerivative t
          (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) x) ^ 2) ≤
          4 * eta ^ 2 ∧
      Probability.avg (fun x ↦ parityLatticeDistance (dotProduct v t)
        (additiveDerivative t
          (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal) x) ^ 2) ≤
          4 * eta ^ 2 := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let A := rowRulingMarginal f twoRowFirst
  let B := rowRulingMarginal f twoRowSecond
  let C := rowRulingMarginal f twoRowDiagonal
  have hAB : ∀ t : Fin q → F2, ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta
        (additiveDerivative t A x) ^ 2) ≤ 4 * eta ^ 2 ∧
      Probability.avg (fun x ↦ parityLatticeDistance theta
        (additiveDerivative t B x) ^ 2) ≤ 4 * eta ^ 2 := by
    intro t
    apply exists_commonParityPhase_of_antisymmetric_trit_sum_close
      (Equiv.vaddConst t) (Equiv.vaddConst t)
      (additiveDerivative t A) (additiveDerivative t B) eta heta hetaSmall
    · intro x
      exact additiveDerivative_translate_self t A x
    · intro x
      exact additiveDerivative_translate_self t B x
    · exact (avg_sq_phaseTypeTritDistance_first_second_derivatives_le g t).trans htail
  have hAC : ∀ t : Fin q → F2, ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta
        (additiveDerivative t A x) ^ 2) ≤ 4 * eta ^ 2 ∧
      Probability.avg (fun x ↦ parityLatticeDistance theta
        (additiveDerivative t C x) ^ 2) ≤ 4 * eta ^ 2 := by
    intro t
    apply exists_commonParityPhase_of_antisymmetric_trit_sum_close
      (Equiv.vaddConst t) (Equiv.vaddConst t)
      (additiveDerivative t A) (additiveDerivative t C) eta heta hetaSmall
    · intro x
      exact additiveDerivative_translate_self t A x
    · intro x
      exact additiveDerivative_translate_self t C x
    · exact (avg_sq_phaseTypeTritDistance_first_diagonal_derivatives_le g t).trans htail
  let theta : (Fin q → F2) → F2 := fun t ↦ Classical.choose (hAB t)
  have hthetaA : ∀ t,
      Probability.avg (fun x ↦ parityLatticeDistance (theta t)
        (additiveDerivative t A x) ^ 2) ≤ 4 * eta ^ 2 := by
    intro t
    exact (Classical.choose_spec (hAB t)).1
  have hthetaB : ∀ t,
      Probability.avg (fun x ↦ parityLatticeDistance (theta t)
        (additiveDerivative t B x) ^ 2) ≤ 4 * eta ^ 2 := by
    intro t
    exact (Classical.choose_spec (hAB t)).2
  have hetaQuarter : eta < 1 / 4 := by
    linarith
  have hthetaC : ∀ t,
      Probability.avg (fun x ↦ parityLatticeDistance (theta t)
        (additiveDerivative t C x) ^ 2) ≤ 4 * eta ^ 2 := by
    intro t
    obtain ⟨thetaAC, hthetaACA, hthetaACC⟩ := hAC t
    have heq : theta t = thetaAC := parityPhase_unique_of_avg_sq_le
      (additiveDerivative t A) (theta t) thetaAC eta heta hetaQuarter
        (hthetaA t) hthetaACA
    rw [heq]
    exact hthetaACC
  have hthetaZero : theta 0 = 0 := by
    have hzeroDistance : parityLatticeDistance 0 0 = 0 := by
      apply Metric.infDist_zero_of_mem
      exact ⟨0, by norm_num [parityLattice]⟩
    have hzero : Probability.avg (fun x : Fin q → F2 ↦
        parityLatticeDistance 0 (additiveDerivative 0 A x) ^ 2) ≤
        4 * eta ^ 2 := by
      rw [show (fun x : Fin q → F2 ↦
          parityLatticeDistance 0 (additiveDerivative 0 A x) ^ 2) =
          fun _x ↦ (0 : ℝ) by
        funext x
        rw [show additiveDerivative 0 A x = 0 by
          simp [additiveDerivative]]
        rw [hzeroDistance]
        norm_num]
      rw [Probability.avg_const]
      positivity
    exact parityPhase_unique_of_avg_sq_le
      (additiveDerivative 0 A) (theta 0) 0 eta heta hetaQuarter
        (hthetaA 0) hzero
  have hetaCharacter : 20 * eta ^ 2 < 1 / 2 := by
    nlinarith [sq_nonneg (eta - 1 / 20)]
  obtain ⟨_, v, hv⟩ :=
    exists_dotProduct_eq_phase_of_avg_sq_parityLatticeDistance_le
      A theta eta hthetaZero hthetaA hetaCharacter
  refine ⟨v, ?_⟩
  intro t
  rw [← hv t]
  exact ⟨hthetaA t, hthetaB t, hthetaC t⟩

end
end Grassmann.BilinearForms
