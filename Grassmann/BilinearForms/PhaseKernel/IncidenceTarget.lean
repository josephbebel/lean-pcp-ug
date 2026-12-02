import Mathlib.Algebra.Order.Chebyshev
import Grassmann.BilinearForms.Phase.FlatIdentity
import Grassmann.BilinearForms.PhaseKernel.IncidenceRigidity

/-!
# Sign-difference target for incidence rigidity

This file supplies the target readout used in the incidence-rigidity step (Phase J in the
outline of `Grassmann.BilinearForms.MainTheorem`). For a row vector `s` and a column direction
`t`, the derivatives in direction `t` of the real row-ruling marginals over the rulings `u` with
`⟨s, u⟩ = 1` sum to the difference of the rank-at-most-one projection under translation by
`s tᵀ`. The corresponding difference of the sign function itself, divided by two, is an integer
in `{-1, 0, 1}` (`signTranslationTritTarget`). The main result
`incidenceReadoutError_signTranslationTarget_le` bounds the incidence-readout error of integer
models of the derivatives against this target by the model error and the Fourier tail.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Half the difference of two signs, `(x - y) / 2 ∈ {-1, 0, 1}`, as an integer. -/
def signDifferenceTrit (x y : Sign) : ℤ :=
  if (x : ℝ) = 1 then
    if (y : ℝ) = -1 then 1 else 0
  else if (y : ℝ) = 1 then -1 else 0

/-- `signDifferenceTrit` always lies in `{-1, 0, 1}`. -/
theorem signDifferenceTrit_eq_neg_one_or_zero_or_one (x y : Sign) :
    signDifferenceTrit x y = -1 ∨ signDifferenceTrit x y = 0 ∨
      signDifferenceTrit x y = 1 := by
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
    norm_num [signDifferenceTrit, hx, hy]

/-- As a real number, `signDifferenceTrit` is exactly half the sign difference. -/
theorem signDifferenceTrit_cast (x y : Sign) :
    (signDifferenceTrit x y : ℝ) = ((x : ℝ) - (y : ℝ)) / 2 := by
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
    norm_num [signDifferenceTrit, hx, hy]

/-- The target readout `(g (T + s tᵀ) - g T) / 2 ∈ {-1, 0, 1}` for translation by the rank-one
matrix `s tᵀ`. -/
def signTranslationTritTarget {p q : ℕ} (g : MatrixSpace p q → Sign)
    (t : Fin q → F2) (T : MatrixSpace p q) (s : Fin p → F2) : ℤ :=
  signDifferenceTrit (g (T + outerProduct s t)) (g T)

/-- Every translated sign-difference target is trit-valued. -/
theorem signTranslationTritTarget_eq_neg_one_or_zero_or_one
    {p q : ℕ} (g : MatrixSpace p q → Sign) (t : Fin q → F2)
    (T : MatrixSpace p q) (s : Fin p → F2) :
    signTranslationTritTarget g t T s = -1 ∨
      signTranslationTritTarget g t T s = 0 ∨
      signTranslationTritTarget g t T s = 1 := by
  exact signDifferenceTrit_eq_neg_one_or_zero_or_one _ _

/-- The translated target coerces to half the translated real sign difference. -/
theorem signTranslationTritTarget_cast
    {p q : ℕ} (g : MatrixSpace p q → Sign) (t : Fin q → F2)
    (T : MatrixSpace p q) (s : Fin p → F2) :
    (signTranslationTritTarget g t T s : ℝ) =
      ((g (T + outerProduct s t) : ℝ) - (g T : ℝ)) / 2 := by
  exact signDifferenceTrit_cast _ _

/-- The sum over the rulings `u` with `⟨s, u⟩ = 1` of the derivatives in direction `t` of the
row-ruling marginals equals the difference of the rank-at-most-one projection of `f` under
translation by `s tᵀ`. -/
theorem sum_active_additiveDerivative_rowRulingMarginal_eq_projection_sub
    {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (s : Fin p → F2) (t : Fin q → F2) (T : MatrixSpace p q) :
    (∑ u ∈ activeRowRulings s,
      additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T)) =
      rankAtMostOneProjection f (T + outerProduct s t) -
        rankAtMostOneProjection f T := by
  let K : MatrixSpace p q := outerProduct s t
  have hread (u : NonzeroVector p) :
      rowReadout u.1 (T + K) =
        rowReadout u.1 T + fun j => dotProduct u.1 s * t j := by
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    change rowReadout u.1 T + rowReadout u.1 (outerProduct s t) = _
    rw [rowReadout_outerProduct]
  have hprojectionDifference :
      rankAtMostOneProjection f (T + K) - rankAtMostOneProjection f T =
        ∑ u : NonzeroVector p,
          (rowRulingMarginal f u (rowReadout u.1 (T + K)) -
            rowRulingMarginal f u (rowReadout u.1 T)) := by
    rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
    rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
    rw [Finset.sum_sub_distrib]
    abel
  rw [hprojectionDifference]
  rw [activeRowRulings, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hactive : dotProduct u.1 s = 1
  · simp [hactive, additiveDerivative, hread]
  · have hinactive : dotProduct u.1 s = 0 := by
      rcases f2_eq_zero_or_one (dotProduct u.1 s) with hzero | hone
      · exact hzero
      · exact False.elim (hactive hone)
    have hshift : (fun j => dotProduct u.1 s * t j) = 0 := by
      funext j
      simp [hinactive]
    simp [hactive, hread, hshift]

/-- The incidence action of the half-derivative profile is half the translated projection
difference. -/
theorem rowIncidenceAction_halfDerivative_eq_projection_sub_div_two
    {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (s : Fin p → F2) (t : Fin q → F2) (T : MatrixSpace p q) :
    rowIncidenceAction
        (fun u => additiveDerivative t (rowRulingMarginal f u)
          (rowReadout u.1 T) / 2) s =
      (rankAtMostOneProjection f (T + outerProduct s t) -
        rankAtMostOneProjection f T) / 2 := by
  calc
    rowIncidenceAction
        (fun u => additiveDerivative t (rowRulingMarginal f u)
          (rowReadout u.1 T) / 2) s =
        ∑ u ∈ activeRowRulings s,
          additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T) / 2 := by
      unfold rowIncidenceAction rowIncidenceIndicator activeRowRulings
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hactive : dotProduct u.1 s = 1
      · have hactive' : dotProduct s u.1 = 1 := by
          rw [dotProduct_comm]
          exact hactive
        simp [hactive, hactive']
      · have hinactive : dotProduct s u.1 ≠ 1 := by
          rw [dotProduct_comm]
          exact hactive
        simp [hactive, hinactive]
    _ = (∑ u ∈ activeRowRulings s,
          additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T)) / 2 := by
      rw [Finset.sum_div]
    _ = (rankAtMostOneProjection f (T + outerProduct s t) -
        rankAtMostOneProjection f T) / 2 := by
      rw [sum_active_additiveDerivative_rowRulingMarginal_eq_projection_sub]

/-- The residual `P f - f` of the rank-at-most-one projection `P f`. -/
def rankAtMostOneProjectionResidual {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (T : MatrixSpace p q) : ℝ :=
  rankAtMostOneProjection f T - f T

/-- Parseval identifies the projection residual's mean square with the high-rank tail. -/
theorem avg_sq_rankAtMostOneProjectionResidual_eq_highRankTail
    {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun T => rankAtMostOneProjectionResidual f T ^ 2) = highRankTail f := by
  rw [show (fun T => rankAtMostOneProjectionResidual f T ^ 2) =
      fun T => (f T - rankAtMostOneProjection f T) ^ 2 by
    funext T
    unfold rankAtMostOneProjectionResidual
    ring]
  exact avg_sq_sub_rankAtMostOneProjection_eq_highRankTail f

/-- For each incidence row, the mean squared discrepancy between the half-derivative profile
and the sign-difference target is bounded by the high-rank Fourier tail. -/
theorem avg_sq_halfDerivativeIncidence_sub_signTarget_le_highRankTail
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (s : Fin p → F2) (t : Fin q → F2) :
    Probability.avg (fun T =>
      (rowIncidenceAction
          (fun u => additiveDerivative t
            (rowRulingMarginal (fun S => (g S : ℝ)) u) (rowReadout u.1 T) / 2) s -
        (signTranslationTritTarget g t T s : ℝ)) ^ 2) ≤
      highRankTail (fun T => (g T : ℝ)) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  let residual : MatrixSpace p q → ℝ := rankAtMostOneProjectionResidual f
  let K : MatrixSpace p q := outerProduct s t
  have herror : (fun T =>
      (rowIncidenceAction
          (fun u => additiveDerivative t (rowRulingMarginal f u)
            (rowReadout u.1 T) / 2) s -
        (signTranslationTritTarget g t T s : ℝ)) ^ 2) =
      fun T => ((residual (T + K) - residual T) / 2) ^ 2 := by
    funext T
    rw [rowIncidenceAction_halfDerivative_eq_projection_sub_div_two]
    rw [signTranslationTritTarget_cast]
    unfold residual rankAtMostOneProjectionResidual K f
    ring
  have hpointwise (T : MatrixSpace p q) :
      ((residual (T + K) - residual T) / 2) ^ 2 ≤
        (1 / 2 : ℝ) * residual (T + K) ^ 2 +
          (1 / 2 : ℝ) * residual T ^ 2 := by
    nlinarith [sq_nonneg (residual (T + K) + residual T)]
  have htranslate : Probability.avg (fun T => residual (T + K) ^ 2) =
      Probability.avg (fun T => residual T ^ 2) := by
    exact Probability.avg_equiv (Equiv.vaddConst K) (fun T => residual T ^ 2)
  rw [show (fun T =>
      (rowIncidenceAction
          (fun u => additiveDerivative t
            (rowRulingMarginal (fun S => (g S : ℝ)) u) (rowReadout u.1 T) / 2) s -
        (signTranslationTritTarget g t T s : ℝ)) ^ 2) =
      fun T => ((residual (T + K) - residual T) / 2) ^ 2 by
    change (fun T =>
      (rowIncidenceAction
          (fun u => additiveDerivative t (rowRulingMarginal f u)
            (rowReadout u.1 T) / 2) s -
        (signTranslationTritTarget g t T s : ℝ)) ^ 2) = _
    exact herror]
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left, htranslate]
  rw [show Probability.avg (fun T => residual T ^ 2) = highRankTail f by
    exact avg_sq_rankAtMostOneProjectionResidual_eq_highRankTail f]
  dsimp [f]
  ring_nf
  exact le_rfl

/-- If `E[(Δ_t a_u - 2 · family u)²] ≤ ε` for every ruling `u`, then for every incidence row `s`
the incidence readouts of the integer models and of the half-derivatives differ in mean square
by at most `N²/4 · ε`, where `N` is the number of nonzero row directions. -/
theorem avg_sq_integerIncidence_sub_halfDerivativeIncidence_le
    {p q : ℕ} (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (family : NonzeroVector p → (Fin q → F2) → ℤ)
    (t : Fin q → F2) (ε : ℝ)
    (happrox : ∀ u, Probability.avg (fun z =>
      (additiveDerivative t (a u) z - 2 * (family u z : ℝ)) ^ 2) ≤ ε)
    (s : Fin p → F2) :
    Probability.avg (fun T =>
      (rowIncidenceAction (fun u => (family u (rowReadout u.1 T) : ℝ)) s -
        rowIncidenceAction
          (fun u => additiveDerivative t (a u) (rowReadout u.1 T) / 2) s) ^ 2) ≤
      (Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 4 * ε := by
  let error : NonzeroVector p → (Fin q → F2) → ℝ :=
    fun u z => (family u z : ℝ) - additiveDerivative t (a u) z / 2
  have herrorAvg (u : NonzeroVector p) :
      Probability.avg (fun z => error u z ^ 2) ≤ ε / 4 := by
    calc
      Probability.avg (fun z => error u z ^ 2) =
          (1 / 4 : ℝ) * Probability.avg (fun z =>
            (additiveDerivative t (a u) z - 2 * (family u z : ℝ)) ^ 2) := by
        rw [← Probability.avg_mul_left]
        congr 1
        funext z
        dsimp [error]
        ring
      _ ≤ (1 / 4 : ℝ) * ε := by
        exact mul_le_mul_of_nonneg_left (happrox u) (by norm_num)
      _ = ε / 4 := by ring
  have hreadoutAvg (u : NonzeroVector p) :
      Probability.avg (fun T : MatrixSpace p q => error u (rowReadout u.1 T) ^ 2) ≤ ε / 4 := by
    have huniform : Probability.avg (fun T : MatrixSpace p q =>
        error u (rowReadout u.1 T) ^ 2) = Probability.avg (fun z => error u z ^ 2) := by
      change Probability.avg (fun T : MatrixSpace p q =>
        error u (rowReadoutLinear u.1 T) ^ 2) = _
      exact Grassmann.avg_comp_surjective_linearMap
        (rowReadoutLinear (q := q) u.1) (rowReadoutLinear_surjective (q := q) u.2)
        (fun z : Fin q → F2 => error u z ^ 2)
    rw [huniform]
    exact herrorAvg u
  have haction (T : MatrixSpace p q) :
      rowIncidenceAction (fun u => (family u (rowReadout u.1 T) : ℝ)) s -
          rowIncidenceAction
            (fun u => additiveDerivative t (a u) (rowReadout u.1 T) / 2) s =
        rowIncidenceAction (fun u => error u (rowReadout u.1 T)) s := by
    rw [← rowIncidenceAction_sub]
  have hpointwise (T : MatrixSpace p q) :
      rowIncidenceAction (fun u => error u (rowReadout u.1 T)) s ^ 2 ≤
        (Fintype.card (NonzeroVector p) : ℝ) *
          ∑ u : NonzeroVector p, error u (rowReadout u.1 T) ^ 2 := by
    unfold rowIncidenceAction
    have hcauchy :
        (∑ u : NonzeroVector p,
          rowIncidenceIndicator s u.1 * error u (rowReadout u.1 T)) ^ 2 ≤
          (Fintype.card (NonzeroVector p) : ℝ) *
            ∑ u : NonzeroVector p,
              (rowIncidenceIndicator s u.1 * error u (rowReadout u.1 T)) ^ 2 := by
      exact sq_sum_le_card_mul_sum_sq
    apply le_trans hcauchy
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro u hu
    unfold rowIncidenceIndicator
    split
    · simp
    · simp
      positivity
  rw [show (fun T =>
      (rowIncidenceAction (fun u => (family u (rowReadout u.1 T) : ℝ)) s -
        rowIncidenceAction
          (fun u => additiveDerivative t (a u) (rowReadout u.1 T) / 2) s) ^ 2) =
      fun T => rowIncidenceAction (fun u => error u (rowReadout u.1 T)) s ^ 2 by
    funext T
    rw [haction]]
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_mul_left, Probability.avg_sum_comm]
  calc
    (Fintype.card (NonzeroVector p) : ℝ) *
        ∑ u : NonzeroVector p,
          Probability.avg (fun T : MatrixSpace p q => error u (rowReadout u.1 T) ^ 2) ≤
        (Fintype.card (NonzeroVector p) : ℝ) *
          ∑ _u : NonzeroVector p, ε / 4 := by
      gcongr with u
      exact hreadoutAvg u
    _ = (Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 4 * ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_univ]
      ring

/-- Incidence-readout estimate for the sign target. If `E[(Δ_t a_u - 2 · family u)²] ≤ ε` for
every ruling `u`, where `a_u` is the `u`-th row-ruling marginal of `g`, then the
incidence-readout error of `family` against `signTranslationTritTarget g t` is at most
`|F₂ᵖ| · (N²/2 · ε + 2 · tail(g))`. -/
theorem incidenceReadoutError_signTranslationTarget_le
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (family : NonzeroVector p → (Fin q → F2) → ℤ)
    (t : Fin q → F2) (ε : ℝ)
    (happrox : ∀ u, Probability.avg (fun z =>
      (additiveDerivative t
        (rowRulingMarginal (fun T => (g T : ℝ)) u) z -
          2 * (family u z : ℝ)) ^ 2) ≤ ε) :
    incidenceReadoutError family (signTranslationTritTarget g t) ≤
      (Fintype.card (Fin p → F2) : ℝ) *
        ((Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 * ε +
          2 * highRankTail (fun T => (g T : ℝ))) := by
  let a : NonzeroVector p → (Fin q → F2) → ℝ :=
    fun u => rowRulingMarginal (fun T => (g T : ℝ)) u
  have hrow (s : Fin p → F2) :
      Probability.avg (fun T =>
        (rowIncidenceAction
            (fun u => (family u (rowReadout u.1 T) : ℝ)) s -
          (signTranslationTritTarget g t T s : ℝ)) ^ 2) ≤
        (Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 * ε +
          2 * highRankTail (fun T => (g T : ℝ)) := by
    let integerAction : MatrixSpace p q → ℝ := fun T =>
      rowIncidenceAction (fun u => (family u (rowReadout u.1 T) : ℝ)) s
    let halfDerivativeAction : MatrixSpace p q → ℝ := fun T =>
      rowIncidenceAction
        (fun u => additiveDerivative t (a u) (rowReadout u.1 T) / 2) s
    let target : MatrixSpace p q → ℝ := fun T => signTranslationTritTarget g t T s
    have hpointwise (T : MatrixSpace p q) :
        (integerAction T - target T) ^ 2 ≤
          2 * (integerAction T - halfDerivativeAction T) ^ 2 +
            2 * (halfDerivativeAction T - target T) ^ 2 := by
      nlinarith [sq_nonneg
        ((integerAction T - halfDerivativeAction T) -
          (halfDerivativeAction T - target T))]
    have hcoeff := avg_sq_integerIncidence_sub_halfDerivativeIncidence_le
      a family t ε happrox s
    have htail := avg_sq_halfDerivativeIncidence_sub_signTarget_le_highRankTail g s t
    change Probability.avg (fun T => (integerAction T - target T) ^ 2) ≤ _
    apply le_trans (Probability.avg_le_avg hpointwise)
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    change 2 * Probability.avg (fun T =>
        (rowIncidenceAction (fun u => (family u (rowReadout u.1 T) : ℝ)) s -
          rowIncidenceAction
            (fun u => additiveDerivative t (a u) (rowReadout u.1 T) / 2) s) ^ 2) +
      2 * Probability.avg (fun T =>
        (rowIncidenceAction
            (fun u => additiveDerivative t (a u) (rowReadout u.1 T) / 2) s -
          (signTranslationTritTarget g t T s : ℝ)) ^ 2) ≤ _
    dsimp [a] at hcoeff htail
    nlinarith
  unfold incidenceReadoutError
  rw [Probability.avg_sum_comm]
  calc
    (∑ s : Fin p → F2, Probability.avg (fun T : MatrixSpace p q =>
        (rowIncidenceAction
            (fun r => (family r (rowReadout r.1 T) : ℝ)) s -
          (signTranslationTritTarget g t T s : ℝ)) ^ 2)) ≤
        ∑ _s : Fin p → F2,
          ((Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 * ε +
            2 * highRankTail (fun T => (g T : ℝ))) := by
      exact Finset.sum_le_sum fun s hs => hrow s
    _ = (Fintype.card (Fin p → F2) : ℝ) *
        ((Fintype.card (NonzeroVector p) : ℝ) ^ 2 / 2 * ε +
          2 * highRankTail (fun T => (g T : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end
end Grassmann.BilinearForms
