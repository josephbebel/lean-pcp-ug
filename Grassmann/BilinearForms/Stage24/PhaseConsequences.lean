import Grassmann.BilinearForms.ConditionalRulingIdentification
import Grassmann.BilinearForms.PhaseKernel.ActiveRuling
import Grassmann.BilinearForms.Stage24.PhaseCharacterAssembly

/-!
# Even and odd phase consequences for two-row functions

For a sign function `g` on `F₂^{2×q}` with small high-rank tail, this file applies the
phase-type lemma (`phaseTypeLemma`) to additive derivatives of the three two-row ruling
marginals (first row, second row, diagonal). The common phase character `v` of
`exists_stage24PhaseCharacter` splits the directions `t` into even ones (`v ⬝ t = 0`), where
for every pair of marginals one of the two derivative energies is at most `50η`, and odd ones
(`v ⬝ t = 1`), where every derivative is mean-square close to `{-1, 1}`. The even estimates are
used in the single-active analysis, the odd ones in gap pinning.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A derivative of a function bounded by two is bounded by four. -/
theorem abs_additiveDerivative_le_four_of_abs_le_two {q : ℕ}
    (F : (Fin q → F2) → ℝ) (hF : ∀ x, |F x| ≤ 2)
    (t x : Fin q → F2) :
    |additiveDerivative t F x| ≤ 4 := by
  unfold additiveDerivative
  calc
    |F (x + t) - F x| ≤ |F (x + t)| + |F x| := abs_sub _ _
    _ ≤ 2 + 2 := add_le_add (hF (x + t)) (hF x)
    _ = 4 := by norm_num

/-- Translation on a binary vector space is an involution. -/
theorem vaddConst_involutive_f2 {q : ℕ} (t x : Fin q → F2) :
    Equiv.vaddConst t (Equiv.vaddConst t x) = x := by
  change x + t + t = x
  funext i
  simp only [Pi.add_apply]
  rw [add_assoc, f2_add_self, add_zero]

/-- Translation by a nonzero binary vector has no fixed point. -/
theorem vaddConst_ne_self_of_ne_zero_f2 {q : ℕ} {t : Fin q → F2}
    (ht : t ≠ 0) (x : Fin q → F2) :
    Equiv.vaddConst t x ≠ x := by
  change x + t ≠ x
  intro hx
  apply ht
  funext i
  have hi := congrFun hx i
  simp only [Pi.add_apply] at hi
  apply add_left_cancel (a := x i)
  simpa only [Pi.zero_apply, add_zero] using hi

/-- The derivative energy in the zero direction vanishes. -/
@[simp] theorem additiveDerivativeEnergy_zero {q : ℕ}
    (F : (Fin q → F2) → ℝ) :
    additiveDerivativeEnergy F 0 = 0 := by
  unfold additiveDerivativeEnergy
  rw [show (fun z ↦ additiveDerivative 0 F z ^ 2) = fun _z ↦ (0 : ℝ) by
    funext z
    simp [additiveDerivative]]
  exact Probability.avg_const 0

/-- Even case of the phase-type lemma for additive derivatives. Let `F, G` be bounded by `2`,
`t ≠ 0` and `0 ≤ η ≤ 1/20`. If `∂_t F(x) + ∂_t G(y)` has mean-square distance at most `η²`
from `{-2, 0, 2}` and `∂_t F` has mean-square distance at most `4η²` from the even integers,
then `min (E_t F) (E_t G) ≤ 50η`, where `E_t` is the derivative energy. -/
theorem min_additiveDerivativeEnergy_le_of_phaseType_even
    {q : ℕ} (F G : (Fin q → F2) → ℝ)
    (hF : ∀ x, |F x| ≤ 2) (hG : ∀ x, |G x| ≤ 2)
    (t : Fin q → F2) (ht : t ≠ 0) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hSum : Probability.avg (fun pair : (Fin q → F2) × (Fin q → F2) ↦
      phaseTypeTritDistance
        (additiveDerivative t F pair.1 + additiveDerivative t G pair.2) ^ 2) ≤
          eta ^ 2)
    (hphaseF : Probability.avg (fun x ↦ parityLatticeDistance 0
      (additiveDerivative t F x) ^ 2) ≤ 4 * eta ^ 2) :
    min (additiveDerivativeEnergy F t) (additiveDerivativeEnergy G t) ≤
      50 * eta := by
  obtain ⟨theta, hthetaF, _hthetaG, _hodd, heven⟩ := phaseTypeLemma
    (Equiv.vaddConst t) (Equiv.vaddConst t)
    (additiveDerivative t F) (additiveDerivative t G) eta heta hetaSmall
    (abs_additiveDerivative_le_four_of_abs_le_two F hF t)
    (abs_additiveDerivative_le_four_of_abs_le_two G hG t)
    (vaddConst_involutive_f2 t) (vaddConst_ne_self_of_ne_zero_f2 ht)
    (vaddConst_involutive_f2 t) (vaddConst_ne_self_of_ne_zero_f2 ht)
    (additiveDerivative_translate_self t F)
    (additiveDerivative_translate_self t G) hSum
  have hetaQuarter : eta < 1 / 4 := by linarith
  have htheta : theta = 0 := parityPhase_unique_of_avg_sq_le
    (additiveDerivative t F) theta 0 eta heta hetaQuarter hthetaF hphaseF
  exact (heven htheta).2.2

/-- Odd case of the phase-type lemma for additive derivatives. Under the hypotheses of
`min_additiveDerivativeEnergy_le_of_phaseType_even`, but with `∂_t F` mean-square close to the
odd integers, both `∂_t F` and `∂_t G` have mean-square distance at most `110η²` from
`{-1, 1}`. -/
theorem phaseTypeSignDistance_bounds_of_phaseType_odd
    {q : ℕ} (F G : (Fin q → F2) → ℝ)
    (hF : ∀ x, |F x| ≤ 2) (hG : ∀ x, |G x| ≤ 2)
    (t : Fin q → F2) (ht : t ≠ 0) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hSum : Probability.avg (fun pair : (Fin q → F2) × (Fin q → F2) ↦
      phaseTypeTritDistance
        (additiveDerivative t F pair.1 + additiveDerivative t G pair.2) ^ 2) ≤
          eta ^ 2)
    (hphaseF : Probability.avg (fun x ↦ parityLatticeDistance 1
      (additiveDerivative t F x) ^ 2) ≤ 4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeSignDistance (additiveDerivative t F x) ^ 2) ≤
        110 * eta ^ 2 ∧
      Probability.avg (fun x ↦ phaseTypeSignDistance (additiveDerivative t G x) ^ 2) ≤
        110 * eta ^ 2 := by
  obtain ⟨theta, hthetaF, _hthetaG, hodd, _heven⟩ := phaseTypeLemma
    (Equiv.vaddConst t) (Equiv.vaddConst t)
    (additiveDerivative t F) (additiveDerivative t G) eta heta hetaSmall
    (abs_additiveDerivative_le_four_of_abs_le_two F hF t)
    (abs_additiveDerivative_le_four_of_abs_le_two G hG t)
    (vaddConst_involutive_f2 t) (vaddConst_ne_self_of_ne_zero_f2 ht)
    (vaddConst_involutive_f2 t) (vaddConst_ne_self_of_ne_zero_f2 ht)
    (additiveDerivative_translate_self t F)
    (additiveDerivative_translate_self t G) hSum
  have hetaQuarter : eta < 1 / 4 := by linarith
  have htheta : theta = 1 := parityPhase_unique_of_avg_sq_le
    (additiveDerivative t F) theta 1 eta heta hetaQuarter hthetaF hphaseF
  exact hodd htheta

/-- Phase consequences in the two-row case. If `0 ≤ η ≤ 1/20` and four times the high-rank tail
of `g : F₂^{2×q} → {±1}` is at most `η²`, there is a character `v ∈ F₂^q` such that: for every
`t` with `v ⬝ t = 0`, each pair among the first-row, second-row and diagonal ruling marginals
has one `t`-derivative energy at most `50η`; and for every `t` with `v ⬝ t = 1`, the
`t`-derivative of each of the three marginals has mean-square distance at most `110η²` from
`{-1, 1}`. -/
theorem exists_stage24PhaseConsequences
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (htail : 4 * highRankTail (fun T ↦ (g T : ℝ)) ≤ eta ^ 2) :
    ∃ v : Fin q → F2,
      (∀ t : Fin q → F2, dotProduct v t = 0 →
        min (additiveDerivativeEnergy
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) t)
            (additiveDerivativeEnergy
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) t) ≤ 50 * eta ∧
        min (additiveDerivativeEnergy
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) t)
            (additiveDerivativeEnergy
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal) t) ≤ 50 * eta ∧
        min (additiveDerivativeEnergy
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) t)
            (additiveDerivativeEnergy
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal) t) ≤ 50 * eta) ∧
      (∀ t : Fin q → F2, dotProduct v t = 1 →
        Probability.avg (fun x ↦ phaseTypeSignDistance
          (additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) x) ^ 2) ≤
            110 * eta ^ 2 ∧
        Probability.avg (fun x ↦ phaseTypeSignDistance
          (additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) x) ^ 2) ≤
            110 * eta ^ 2 ∧
        Probability.avg (fun x ↦ phaseTypeSignDistance
          (additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal) x) ^ 2) ≤
            110 * eta ^ 2) := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let A := rowRulingMarginal f twoRowFirst
  let B := rowRulingMarginal f twoRowSecond
  let C := rowRulingMarginal f twoRowDiagonal
  have hA : ∀ x, |A x| ≤ 2 := abs_rowRulingMarginal_le_two g twoRowFirst
  have hB : ∀ x, |B x| ≤ 2 := abs_rowRulingMarginal_le_two g twoRowSecond
  have hC : ∀ x, |C x| ≤ 2 := abs_rowRulingMarginal_le_two g twoRowDiagonal
  obtain ⟨v, hphase⟩ := exists_stage24PhaseCharacter g eta heta hetaSmall htail
  refine ⟨v, ?_, ?_⟩
  · intro t hvt
    by_cases ht : t = 0
    · subst t
      simp [heta]
    · have hAB := min_additiveDerivativeEnergy_le_of_phaseType_even
        A B hA hB t ht eta heta hetaSmall
          ((avg_sq_phaseTypeTritDistance_first_second_derivatives_le g t).trans htail)
          (by rw [← hvt]; exact (hphase t).1)
      have hAC := min_additiveDerivativeEnergy_le_of_phaseType_even
        A C hA hC t ht eta heta hetaSmall
          ((avg_sq_phaseTypeTritDistance_first_diagonal_derivatives_le g t).trans htail)
          (by rw [← hvt]; exact (hphase t).1)
      have hBC := min_additiveDerivativeEnergy_le_of_phaseType_even
        B C hB hC t ht eta heta hetaSmall
          ((avg_sq_phaseTypeTritDistance_second_diagonal_derivatives_le g t).trans htail)
          (by rw [← hvt]; exact (hphase t).2.1)
      exact ⟨hAB, hAC, hBC⟩
  · intro t hvt
    have ht : t ≠ 0 := by
      intro ht
      subst t
      simp [dotProduct] at hvt
    have hAB := phaseTypeSignDistance_bounds_of_phaseType_odd
      A B hA hB t ht eta heta hetaSmall
        ((avg_sq_phaseTypeTritDistance_first_second_derivatives_le g t).trans htail)
        (by rw [← hvt]; exact (hphase t).1)
    have hAC := phaseTypeSignDistance_bounds_of_phaseType_odd
      A C hA hC t ht eta heta hetaSmall
        ((avg_sq_phaseTypeTritDistance_first_diagonal_derivatives_le g t).trans htail)
        (by rw [← hvt]; exact (hphase t).1)
    exact ⟨hAB.1, hAB.2, hAC.2⟩

end
end Grassmann.BilinearForms
