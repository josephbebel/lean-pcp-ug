import Grassmann.BilinearForms.Phase.CompatibleRounding
import Grassmann.BilinearForms.PhaseKernel.IncidenceTarget

/-!
# Derivative phase systems from Fourier tail

The derivative phases of the row-ruling marginals of a sign function `g` form a phase system
`signDerivativePhaseSystem g` satisfying the derivative cocycle exactly. This file shows that its
flat products are controlled quantitatively by the rank-at-least-two Fourier tail of `g`, and
combines this with compatible phase-system rounding (Phase F in
`Grassmann.BilinearForms.MainTheorem`) to obtain an exactly flat bounded-degree phase system
close to it when the tail is small (`exists_compatiblePhaseSystem_of_highRankTail_lt`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The derivative phase system of a sign-valued matrix function `g` (Phase E): at a nonzero
row ruling `u` and direction `t`, the derivative unit phase of the row-ruling marginal of `g`. -/
def signDerivativePhaseSystem {p q : ℕ} (g : MatrixSpace p q → Sign) :
    PhaseSystem p q :=
  fun u t => derivativeUnitPhase (rowRulingMarginal (fun T => (g T : ℝ)) u) t

/-- Each value of `signDerivativePhaseSystem g` is the circle exponential of `π` times an
additive derivative of a row-ruling marginal, the form used by integer lifting (Phase J). -/
theorem signDerivativePhaseSystem_eq_circleExp {p q : ℕ}
    (g : MatrixSpace p q → Sign) (u : NonzeroVector p)
    (t z : Fin q → F2) :
    signDerivativePhaseSystem g u t z =
      Circle.exp (Real.pi * additiveDerivative t
        (rowRulingMarginal (fun T => (g T : ℝ)) u) z) := by
  apply Subtype.ext
  unfold signDerivativePhaseSystem derivativeUnitPhase derivativePhase
  rw [Circle.coe_exp]
  push_cast
  ring

/-- The derivative phase system is normalized at the zero direction. -/
theorem signDerivativePhaseSystem_zero {p q : ℕ} (g : MatrixSpace p q → Sign) :
    ∀ u z, signDerivativePhaseSystem g u 0 z = 1 := by
  intro u z
  apply Subtype.ext
  simp [signDerivativePhaseSystem, derivativeUnitPhase, derivativePhase,
    additiveDerivative]

/-- The derivative phase system satisfies the exact derivative cocycle. -/
theorem signDerivativePhaseSystem_cocycle {p q : ℕ} (g : MatrixSpace p q → Sign) :
    ∀ u s t z, signDerivativePhaseSystem g u (s + t) z =
      signDerivativePhaseSystem g u s (z + t) * signDerivativePhaseSystem g u t z := by
  intro u s t z
  apply Subtype.ext
  exact derivativePhase_add (rowRulingMarginal (fun T => (g T : ℝ)) u) s t z

/-- The derivative phase system satisfies exact translation antisymmetry. -/
theorem signDerivativePhaseSystem_translate_self {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    ∀ u t z, signDerivativePhaseSystem g u t (z + t) =
      (signDerivativePhaseSystem g u t z)⁻¹ := by
  intro u t z
  apply Subtype.ext
  change derivativePhase (rowRulingMarginal (fun T => (g T : ℝ)) u) t (z + t) =
    ((derivativeUnitPhase (rowRulingMarginal (fun T => (g T : ℝ)) u) t z)⁻¹ : Circle)
  rw [derivativePhase_translate_self]
  change starRingEnd ℂ (derivativePhase
    (rowRulingMarginal (fun T => (g T : ℝ)) u) t z) =
      (derivativePhase (rowRulingMarginal (fun T => (g T : ℝ)) u) t z)⁻¹
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_derivativePhase]
  simp

/-- A flat product of the derivative phase system is the exponential of `π i` times the
difference of the rank-at-most-one projection at `T + a tᵀ` and at `T`. -/
theorem signDerivativePhaseSystem_flatProduct_coe {p q : ℕ}
    (g : MatrixSpace p q → Sign) (a : NonzeroVector p)
    (t : Fin q → F2) (T : MatrixSpace p q) :
    ((phaseSystemFlatProduct (signDerivativePhaseSystem g) a t T : Circle) : ℂ) =
      Complex.exp (Real.pi *
        ((rankAtMostOneProjection (fun S => (g S : ℝ))
          (T + outerProduct a.1 t) -
          rankAtMostOneProjection (fun S => (g S : ℝ)) T : ℝ) : ℂ) *
        Complex.I) := by
  let f : MatrixSpace p q → ℝ := fun S => (g S : ℝ)
  have hsum := sum_active_additiveDerivative_rowRulingMarginal_eq_projection_sub
    f a.1 t T
  let coeCircle : Circle →* ℂ :=
    { toFun := fun z => z
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  unfold phaseSystemFlatProduct
  change coeCircle (∏ u ∈ activeRowRulings a.1,
    signDerivativePhaseSystem g u t (rowReadout u.1 T)) = _
  simp only [map_prod]
  unfold signDerivativePhaseSystem derivativeUnitPhase
  change (∏ u ∈ activeRowRulings a.1,
      derivativePhase (rowRulingMarginal f u) t (rowReadout u.1 T)) = _
  rw [show (∏ u ∈ activeRowRulings a.1,
      derivativePhase (rowRulingMarginal f u) t (rowReadout u.1 T)) =
      Complex.exp
        (∑ u ∈ activeRowRulings a.1,
          Real.pi *
            (additiveDerivative t (rowRulingMarginal f u)
              (rowReadout u.1 T) : ℂ) * Complex.I) by
    unfold derivativePhase
    rw [← Complex.exp_sum]]
  congr 1
  rw [show (∑ u ∈ activeRowRulings a.1,
      Real.pi *
        (additiveDerivative t (rowRulingMarginal f u) (rowReadout u.1 T) : ℂ) *
        Complex.I) =
      Real.pi *
        (((∑ u ∈ activeRowRulings a.1,
          additiveDerivative t (rowRulingMarginal f u)
            (rowReadout u.1 T)) : ℝ) : ℂ) * Complex.I by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]]
  rw [hsum]

/-- The flat product depends only on the translated difference of the high-rank residual. -/
theorem signDerivativePhaseSystem_flatProduct_eq_residualExp {p q : ℕ}
    (g : MatrixSpace p q → Sign) (a : NonzeroVector p)
    (t : Fin q → F2) (T : MatrixSpace p q) :
    ((phaseSystemFlatProduct (signDerivativePhaseSystem g) a t T : Circle) : ℂ) =
      Complex.exp (Real.pi *
        ((rankAtMostOneProjectionResidual (fun S => (g S : ℝ))
          (T + outerProduct a.1 t) -
          rankAtMostOneProjectionResidual (fun S => (g S : ℝ)) T : ℝ) : ℂ) *
        Complex.I) := by
  let f : MatrixSpace p q → ℝ := fun S => (g S : ℝ)
  let K : MatrixSpace p q := outerProduct a.1 t
  change ((phaseSystemFlatProduct (signDerivativePhaseSystem g) a t T : Circle) : ℂ) =
    Complex.exp (Real.pi *
      ((rankAtMostOneProjectionResidual f (T + K) -
        rankAtMostOneProjectionResidual f T : ℝ) : ℂ) * Complex.I)
  rw [signDerivativePhaseSystem_flatProduct_coe]
  change Complex.exp (Real.pi *
      ((rankAtMostOneProjection f (T + K) - rankAtMostOneProjection f T : ℝ) : ℂ) *
      Complex.I) = _
  rw [show Real.pi *
      ((rankAtMostOneProjection f (T + K) - rankAtMostOneProjection f T : ℝ) : ℂ) *
      Complex.I =
      Real.pi * ((f (T + K) - f T : ℝ) : ℂ) * Complex.I +
        Real.pi *
          ((rankAtMostOneProjectionResidual f (T + K) -
            rankAtMostOneProjectionResidual f T : ℝ) : ℂ) * Complex.I by
    unfold rankAtMostOneProjectionResidual
    push_cast
    ring]
  rw [Complex.exp_add]
  rw [show Complex.exp (Real.pi * ((f (T + K) - f T : ℝ) : ℂ) * Complex.I) = 1 by
    exact exp_pi_mul_sign_sub_sign_mul_I (g (T + K)) (g T)]
  simp

/-- Pointwise flat-product error is Lipschitz in the translated projection residual. -/
theorem norm_signDerivativePhaseSystem_flatProduct_sub_one_sq_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (a : NonzeroVector p)
    (t : Fin q → F2) (T : MatrixSpace p q) :
    ‖((phaseSystemFlatProduct (signDerivativePhaseSystem g) a t T : Circle) : ℂ) - 1‖ ^ 2 ≤
      Real.pi ^ 2 *
        (rankAtMostOneProjectionResidual (fun S => (g S : ℝ))
          (T + outerProduct a.1 t) -
          rankAtMostOneProjectionResidual (fun S => (g S : ℝ)) T) ^ 2 := by
  let residual : MatrixSpace p q → ℝ :=
    rankAtMostOneProjectionResidual (fun S => (g S : ℝ))
  let K : MatrixSpace p q := outerProduct a.1 t
  let error : ℝ := residual (T + K) - residual T
  rw [signDerivativePhaseSystem_flatProduct_eq_residualExp]
  change ‖Complex.exp (Real.pi * (error : ℂ) * Complex.I) - 1‖ ^ 2 ≤
    Real.pi ^ 2 * error ^ 2
  have hlipschitz := Real.norm_exp_I_mul_ofReal_sub_one_le
    (x := Real.pi * error)
  have hexp : Complex.exp (Real.pi * (error : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (Real.pi * error : ℝ)) := by
    congr 1
    push_cast
    ring
  rw [hexp]
  calc
    ‖Complex.exp (Complex.I * (Real.pi * error : ℝ)) - 1‖ ^ 2 ≤
        ‖Real.pi * error‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hlipschitz
    _ = Real.pi ^ 2 * error ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      ring

/-- The translated projection residual has mean square at most four times the Fourier tail. -/
theorem avg_sq_rankAtMostOneProjectionResidual_translate_sub_le {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (K : MatrixSpace p q) :
    Probability.avg (fun T =>
      (rankAtMostOneProjectionResidual f (T + K) -
        rankAtMostOneProjectionResidual f T) ^ 2) ≤
      4 * highRankTail f := by
  let residual : MatrixSpace p q → ℝ := rankAtMostOneProjectionResidual f
  have hpointwise (T : MatrixSpace p q) :
      (residual (T + K) - residual T) ^ 2 ≤
        2 * residual (T + K) ^ 2 + 2 * residual T ^ 2 := by
    nlinarith [sq_nonneg (residual (T + K) + residual T)]
  have htranslate : Probability.avg (fun T => residual (T + K) ^ 2) =
      Probability.avg (fun T => residual T ^ 2) := by
    exact Probability.avg_equiv (Equiv.vaddConst K) (fun T => residual T ^ 2)
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left, htranslate]
  rw [show Probability.avg (fun T => residual T ^ 2) = highRankTail f by
    exact avg_sq_rankAtMostOneProjectionResidual_eq_highRankTail f]
  ring_nf
  exact le_rfl

/-- Quantitative approximate flatness: every flat defect of the derivative phase system is at
most `4π²` times the rank-at-least-two Fourier tail. -/
theorem phaseSystemFlatDefectSq_signDerivativePhaseSystem_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (a : NonzeroVector p) (t : Fin q → F2) :
    phaseSystemFlatDefectSq (signDerivativePhaseSystem g) a t ≤
      4 * Real.pi ^ 2 * highRankTail (fun T => (g T : ℝ)) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  let K : MatrixSpace p q := outerProduct a.1 t
  unfold phaseSystemFlatDefectSq
  apply le_trans (Probability.avg_le_avg fun T =>
    norm_signDerivativePhaseSystem_flatProduct_sub_one_sq_le g a t T)
  rw [Probability.avg_mul_left]
  have hresidual := avg_sq_rankAtMostOneProjectionResidual_translate_sub_le f K
  change Probability.avg (fun T =>
      (rankAtMostOneProjectionResidual f (T + K) -
        rankAtMostOneProjectionResidual f T) ^ 2) ≤
    4 * highRankTail f at hresidual
  nlinarith [sq_nonneg Real.pi]

/-- For `p ≥ 2` and `ε > 0` there is `η > 0`, uniform in the column width `q`, such that every
sign function with high-rank tail below `η` has a phase system `Ψ` of degree at most `p - 2`,
within `ε` of `signDerivativePhaseSystem g` in every ruling and direction, normalized, cocyclic,
exactly flat and antisymmetric under translation. This is the phase system used in Phases
G–K. -/
theorem exists_compatiblePhaseSystem_of_highRankTail_lt
    (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        highRankTail (fun T => (g T : ℝ)) < η →
          ∃ Ψ : PhaseSystem p q,
            (∀ u t, PhaseDegreeAtMost (p - 2) (Ψ u t)) ∧
            (∀ u t,
              phaseL2DistanceSq (signDerivativePhaseSystem g u t) (Ψ u t) < ε) ∧
            (∀ u z, Ψ u 0 z = 1) ∧
            (∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z) ∧
            (∀ a t T, phaseSystemFlatProduct Ψ a t T = 1) ∧
            (∀ u t z, Ψ u t (z + t) = (Ψ u t z)⁻¹) := by
  obtain ⟨δ, hδ, hround⟩ := compatiblePhaseSystemRounding p hp ε hε
  let C : ℝ := 4 * Real.pi ^ 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let η : ℝ := δ / C
  refine ⟨η, div_pos hδ hC, ?_⟩
  intro q g htail
  apply hround q (signDerivativePhaseSystem g)
  · exact signDerivativePhaseSystem_zero g
  · exact signDerivativePhaseSystem_cocycle g
  · intro a t
    have hdefect := phaseSystemFlatDefectSq_signDerivativePhaseSystem_le g a t
    have hscaled : C * highRankTail (fun T => (g T : ℝ)) < C * η :=
      mul_lt_mul_of_pos_left htail hC
    change C * highRankTail (fun T => (g T : ℝ)) < C * η at hscaled
    have hCeta : C * η = δ := by
      dsimp [η]
      field_simp
    rw [hCeta] at hscaled
    exact hdefect.trans_lt hscaled

end
end Grassmann.BilinearForms
