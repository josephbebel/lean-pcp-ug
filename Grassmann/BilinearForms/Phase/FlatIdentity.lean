import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Grassmann.BilinearForms.Phase.Derivatives
import Grassmann.BilinearForms.JointRowReadout

/-!
# Exact flat phase identity

The flat identity (4.1) of Lemma 4.2 of "Boolean Degree-One Functions on Binary Bilinear Forms
Graphs": for a sign function `g` whose Fourier mass above rank one vanishes, the derivative
phases `Φ_{u,t}` of its row ruling marginals multiply to one over the row directions `u` with
`⟨u, r⟩ = 1`. Translating a matrix by `r tᵀ` shifts exactly those row readouts `uᵀT` by `t`, so
by the ruling decomposition of Lemma 4.1 the sum of their derivatives is the difference
`g(T + r tᵀ) - g(T)` of two sign values, whose `π i` exponential is one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The nonzero row directions `u` with `⟨u, r⟩ = 1`. -/
def activeRowRulings {p : ℕ} (r : Fin p → F2) : Finset (NonzeroVector p) :=
  Finset.univ.filter (fun u => dotProduct u.1 r = 1)

/-- The `π i` exponential of the difference of two sign values is one. -/
theorem exp_pi_mul_sign_sub_sign_mul_I (x y : Sign) :
    Complex.exp (Real.pi * ((((x : ℝ) - (y : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
  · rw [hx, hy]
    norm_num
  · rw [hx, hy]
    norm_num
    rw [show -(Real.pi * 2 * Complex.I) = -(2 * Real.pi * Complex.I) by ring]
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp
  · rw [hx, hy]
    norm_num
    rw [show Real.pi * 2 * Complex.I = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  · rw [hx, hy]
    norm_num

/-- Flat identity (4.1): if `g` has zero high-rank tail, then for every `r`, `t` and `T`, the
product over the `u` with `⟨u, r⟩ = 1` of `exp(π i D_t a_u(uᵀT))` is one, where `a_u` is the
row ruling marginal of `g`. -/
theorem prod_derivativePhase_rowRulingMarginal_eq_one_of_highRankTail_eq_zero
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (htail : highRankTail (fun T => ((g T : Sign) : ℝ)) = 0)
    (r : Fin p → F2) (t : Fin q → F2) (T : MatrixSpace p q) :
    ∏ u ∈ activeRowRulings r,
      derivativePhase (rowRulingMarginal (fun S => ((g S : Sign) : ℝ)) u)
        t (rowReadout u.1 T) = 1 := by
  let f : MatrixSpace p q → ℝ := fun S => ((g S : Sign) : ℝ)
  let K : MatrixSpace p q := outerProduct r t
  have hprojection : ∀ S, f S = rankAtMostOneProjection f S := by
    intro S
    exact eq_rankAtMostOneProjection_of_highRankTail_eq_zero f htail S
  have hread (u : NonzeroVector p) :
      rowReadout u.1 (T + K) =
        rowReadout u.1 T + fun j => dotProduct u.1 r * t j := by
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    change rowReadout u.1 T + rowReadout u.1 (outerProduct r t) = _
    rw [rowReadout_outerProduct]
  have hdiff :
      f (T + K) - f T =
        ∑ u : NonzeroVector p,
          (rowRulingMarginal f u (rowReadout u.1 (T + K)) -
            rowRulingMarginal f u (rowReadout u.1 T)) := by
    calc
      f (T + K) - f T =
          (Probability.avg f + ∑ u : NonzeroVector p,
            rowRulingMarginal f u (rowReadout u.1 (T + K))) -
          (Probability.avg f + ∑ u : NonzeroVector p,
            rowRulingMarginal f u (rowReadout u.1 T)) := by
        rw [hprojection (T + K), hprojection T]
        rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
        rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
      _ = (∑ u : NonzeroVector p,
          rowRulingMarginal f u (rowReadout u.1 (T + K))) -
          ∑ u : NonzeroVector p, rowRulingMarginal f u (rowReadout u.1 T) := by
        ring
      _ = ∑ u : NonzeroVector p,
          (rowRulingMarginal f u (rowReadout u.1 (T + K)) -
            rowRulingMarginal f u (rowReadout u.1 T)) := by
        rw [Finset.sum_sub_distrib]
  have hactive :
      (∑ u ∈ activeRowRulings r,
        additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T)) =
        ∑ u : NonzeroVector p,
          (rowRulingMarginal f u (rowReadout u.1 (T + K)) -
            rowRulingMarginal f u (rowReadout u.1 T)) := by
    rw [activeRowRulings, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : dotProduct u.1 r = 1
    · have hshift : (fun j => dotProduct u.1 r * t j) = t := by
        funext j
        simp [hu]
      simp [hu, additiveDerivative, hread]
    · have hzero : dotProduct u.1 r = 0 := by
        rcases f2_eq_zero_or_one (dotProduct u.1 r) with hzero | hone
        · exact hzero
        · exact False.elim (hu hone)
      have hshift : (fun j => dotProduct u.1 r * t j) = 0 := by
        funext j
        simp [hzero]
      simp [hu, hread, hshift]
  have hsum :
      (∑ u ∈ activeRowRulings r,
        additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T)) =
        f (T + K) - f T := by
    rw [hactive, ← hdiff]
  calc
    (∏ u ∈ activeRowRulings r,
        derivativePhase (rowRulingMarginal f u) t (rowReadout u.1 T)) =
        Complex.exp
          (∑ u ∈ activeRowRulings r,
            Real.pi *
              (additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T) : ℂ) *
              Complex.I) := by
      unfold derivativePhase
      rw [← Complex.exp_sum]
    _ = Complex.exp
        (Real.pi *
          ((∑ u ∈ activeRowRulings r,
            additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T) : ℝ) : ℂ) *
          Complex.I) := by
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = Complex.exp (Real.pi * ((f (T + K) - f T : ℝ) : ℂ) * Complex.I) := by
      rw [hsum]
    _ = 1 := by
      exact exp_pi_mul_sign_sub_sign_mul_I (g (T + K)) (g T)

end
end Grassmann.BilinearForms
