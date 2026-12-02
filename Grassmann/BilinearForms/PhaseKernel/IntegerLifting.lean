import Grassmann.BilinearForms.Phase.CocycleGauge
import Grassmann.BilinearForms.Phase.Stability

/-!
# Integer lifting of circle phases

This file turns closeness of circle phases into closeness of real phases modulo even integers,
the analytic input of the incidence-rigidity step (Phase J in the outline of
`Grassmann.BilinearForms.MainTheorem`). A real phase `x` and a circle model `ψ` determine an
integer `k` with `x = arg ψ / π + r + 2k`, where the residual `r` and `arg ψ / π` are controlled
by the chordal distances `‖e^{iπx} - ψ‖` and `‖ψ - 1‖`. For the derivatives `Δ_t a` of a real
phase, the integer corrections are made exactly antisymmetric under translation by `t`
(`antisymmetricPhaseDerivativeIntegerCorrection`), at the cost of a factor two in the squared
error (`avg_sq_antisymmetricPhaseDerivativeIntegerCorrection_error_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Principal circle argument normalized so that one full turn has length two. -/
def normalizedCircleArg (ψ : Circle) : ℝ :=
  Complex.arg (ψ : ℂ) / Real.pi

/-- Principal residual between the real phase `x` and the circle model `ψ`. -/
def phaseLiftResidual (x : ℝ) (ψ : Circle) : ℝ :=
  Complex.arg ((ψ⁻¹ * Circle.exp (Real.pi * x) : Circle) : ℂ) / Real.pi

/-- A real phase is its model's principal argument plus the principal residual, modulo an
even integer. -/
theorem exists_phaseIntegerCorrection (x : ℝ) (ψ : Circle) :
    ∃ k : ℤ,
      x = normalizedCircleArg ψ + phaseLiftResidual x ψ + 2 * (k : ℝ) := by
  let residualPhase : Circle := ψ⁻¹ * Circle.exp (Real.pi * x)
  have hexp : Circle.exp (Real.pi * x) =
      Circle.exp (Complex.arg (ψ : ℂ) + Complex.arg (residualPhase : ℂ)) := by
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    dsimp [residualPhase]
    simp
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
  refine ⟨k, ?_⟩
  unfold normalizedCircleArg phaseLiftResidual
  change x = Complex.arg (ψ : ℂ) / Real.pi +
    Complex.arg (residualPhase : ℂ) / Real.pi + 2 * (k : ℝ)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  apply (mul_left_cancel₀ hpi)
  rw [hk]
  field_simp

/-- An integer `k` with `x = normalizedCircleArg ψ + phaseLiftResidual x ψ + 2k`, chosen using
`exists_phaseIntegerCorrection`. -/
def phaseIntegerCorrection (x : ℝ) (ψ : Circle) : ℤ :=
  Classical.choose (exists_phaseIntegerCorrection x ψ)

/-- Exact decomposition associated with `phaseIntegerCorrection`. -/
theorem phaseIntegerCorrection_spec (x : ℝ) (ψ : Circle) :
    x = normalizedCircleArg ψ + phaseLiftResidual x ψ +
      2 * (phaseIntegerCorrection x ψ : ℝ) := by
  exact Classical.choose_spec (exists_phaseIntegerCorrection x ψ)

/-- The normalized principal argument of a circle phase lies in `[-1, 1]`. -/
theorem abs_normalizedCircleArg_le_one (ψ : Circle) :
    |normalizedCircleArg ψ| ≤ 1 := by
  unfold normalizedCircleArg
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).2 (Complex.abs_arg_le_pi (ψ : ℂ))

/-- Every derivative of a normalized circle argument has magnitude at most two. -/
theorem abs_additiveDerivative_normalizedCircleArg_le_two {q : ℕ}
    (f : (Fin q → F2) → Circle) (t z : Fin q → F2) :
    |additiveDerivative t (fun y => normalizedCircleArg (f y)) z| ≤ 2 := by
  unfold additiveDerivative
  apply le_trans (abs_sub _ _)
  have hleft := abs_normalizedCircleArg_le_one (f (z + t))
  have hright := abs_normalizedCircleArg_le_one (f z)
  linarith

/-- The normalized principal lifting residual lies in `[-1, 1]`. -/
theorem abs_phaseLiftResidual_le_one (x : ℝ) (ψ : Circle) :
    |phaseLiftResidual x ψ| ≤ 1 := by
  unfold phaseLiftResidual
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).2
    (Complex.abs_arg_le_pi (((ψ⁻¹ * Circle.exp (Real.pi * x) : Circle) : ℂ)))

/-- The principal even-integer correction grows at most linearly with the real phase. -/
theorem abs_phaseIntegerCorrection_le (x : ℝ) (ψ : Circle) :
    |(phaseIntegerCorrection x ψ : ℝ)| ≤ |x| / 2 + 1 := by
  have hspec := phaseIntegerCorrection_spec x ψ
  have heq : 2 * (phaseIntegerCorrection x ψ : ℝ) =
      x - normalizedCircleArg ψ - phaseLiftResidual x ψ := by
    linarith
  have htriangle :
      |x - normalizedCircleArg ψ - phaseLiftResidual x ψ| ≤
        |x| + |normalizedCircleArg ψ| + |phaseLiftResidual x ψ| := by
    apply le_trans (abs_sub _ _)
    gcongr
    exact abs_sub x (normalizedCircleArg ψ)
  have hnorm := abs_normalizedCircleArg_le_one ψ
  have hresidual := abs_phaseLiftResidual_le_one x ψ
  have hcorrection : 2 * |(phaseIntegerCorrection x ψ : ℝ)| ≤ |x| + 2 := by
    have htwoAbs : |2 * (phaseIntegerCorrection x ψ : ℝ)| =
        2 * |(phaseIntegerCorrection x ψ : ℝ)| := by
      rw [abs_mul]
      norm_num
    rw [← htwoAbs, heq]
    linarith
  linarith

/-- A real phase in `[-2, 2]` has principal integer correction of magnitude at most two. -/
theorem abs_phaseIntegerCorrection_le_two_of_abs_le_two
    (x : ℝ) (ψ : Circle) (hx : |x| ≤ 2) :
    |(phaseIntegerCorrection x ψ : ℝ)| ≤ 2 := by
  have hcorrection := abs_phaseIntegerCorrection_le x ψ
  linarith

/-- The integer correction attached to a derivative of normalized circle arguments has the
uniform bound two required by robust incidence rigidity. -/
theorem abs_phaseIntegerCorrection_additiveDerivative_normalizedCircleArg_le_two
    {q : ℕ} (f : (Fin q → F2) → Circle)
    (ψ : (Fin q → F2) → Circle) (t z : Fin q → F2) :
    |(phaseIntegerCorrection
      (additiveDerivative t (fun y => normalizedCircleArg (f y)) z) (ψ z) : ℝ)| ≤ 2 := by
  apply abs_phaseIntegerCorrection_le_two_of_abs_le_two
  exact abs_additiveDerivative_normalizedCircleArg_le_two f t z

/-- Chordal distance from one controls the normalized principal argument. -/
theorem abs_normalizedCircleArg_le_half_norm_sub_one (ψ : Circle) :
    |normalizedCircleArg ψ| ≤
      (1 / 2 : ℝ) * ‖(ψ : ℂ) - 1‖ := by
  have hnonzero : (ψ : ℂ) ≠ 0 := Circle.coe_ne_zero ψ
  have hangle := Complex.angle_le_mul_norm_sub
    (x := (ψ : ℂ)) (y := (1 : ℂ)) (Circle.norm_coe ψ) (by simp)
  rw [Complex.angle_one_right hnonzero] at hangle
  unfold normalizedCircleArg
  rw [abs_div, abs_of_pos Real.pi_pos]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    |Complex.arg (ψ : ℂ)| / Real.pi ≤
        (Real.pi / 2 * ‖(ψ : ℂ) - 1‖) / Real.pi := by
      exact div_le_div_of_nonneg_right hangle hpi.le
    _ = (1 / 2 : ℝ) * ‖(ψ : ℂ) - 1‖ := by
      field_simp

/-- Squared chordal distance from one controls the squared normalized principal argument. -/
theorem sq_normalizedCircleArg_le (ψ : Circle) :
    normalizedCircleArg ψ ^ 2 ≤
      (1 / 4 : ℝ) * ‖(ψ : ℂ) - 1‖ ^ 2 := by
  have habs := abs_normalizedCircleArg_le_half_norm_sub_one ψ
  have hleft : 0 ≤ |normalizedCircleArg ψ| := abs_nonneg _
  have hright : 0 ≤ (1 / 2 : ℝ) * ‖(ψ : ℂ) - 1‖ := by positivity
  have hsq := (sq_le_sq₀ hleft hright).2 habs
  rw [sq_abs] at hsq
  nlinarith

/-- Chordal phase error controls the normalized principal residual with the universal factor
`1/2`. -/
theorem abs_phaseLiftResidual_le (x : ℝ) (ψ : Circle) :
    |phaseLiftResidual x ψ| ≤
      (1 / 2 : ℝ) * ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ := by
  let residualPhase : Circle := ψ⁻¹ * Circle.exp (Real.pi * x)
  have hnonzero : (residualPhase : ℂ) ≠ 0 := by
    exact Circle.coe_ne_zero residualPhase
  have hangle := Complex.angle_le_mul_norm_sub
    (x := (residualPhase : ℂ)) (y := (1 : ℂ))
    (Circle.norm_coe residualPhase) (by simp)
  rw [Complex.angle_one_right hnonzero] at hangle
  have hnorm : ‖(residualPhase : ℂ) - 1‖ =
      ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ := by
    dsimp [residualPhase]
    rw [mul_comm]
    exact norm_phase_mul_inv_sub_one (Circle.exp (Real.pi * x)) ψ
  rw [hnorm] at hangle
  unfold phaseLiftResidual
  change |Complex.arg (residualPhase : ℂ) / Real.pi| ≤ _
  rw [abs_div, abs_of_pos Real.pi_pos]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    |Complex.arg (residualPhase : ℂ)| / Real.pi ≤
        (Real.pi / 2 *
          ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖) / Real.pi := by
      exact div_le_div_of_nonneg_right hangle hpi.le
    _ = (1 / 2 : ℝ) *
        ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ := by
      field_simp

/-- Squared circle-phase error controls the squared real lifting residual. -/
theorem sq_phaseLiftResidual_le (x : ℝ) (ψ : Circle) :
    phaseLiftResidual x ψ ^ 2 ≤
      (1 / 4 : ℝ) *
        ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ ^ 2 := by
  have habs := abs_phaseLiftResidual_le x ψ
  have hleft : 0 ≤ |phaseLiftResidual x ψ| := abs_nonneg _
  have hright : 0 ≤ (1 / 2 : ℝ) *
      ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ := by positivity
  have hsq := (sq_le_sq₀ hleft hright).2 habs
  rw [sq_abs] at hsq
  nlinarith

/-- The distance from `x` to twice its integer correction is controlled by two chordal errors:
`(x - 2k)² ≤ ‖e^{iπx} - ψ‖²/2 + ‖ψ - 1‖²/2`. -/
theorem sq_phaseIntegerCorrection_even_error_le (x : ℝ) (ψ : Circle) :
    (x - 2 * (phaseIntegerCorrection x ψ : ℝ)) ^ 2 ≤
      (1 / 2 : ℝ) *
          ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(ψ : ℂ) - 1‖ ^ 2 := by
  have hspec := phaseIntegerCorrection_spec x ψ
  have heq : x - 2 * (phaseIntegerCorrection x ψ : ℝ) =
      normalizedCircleArg ψ + phaseLiftResidual x ψ := by
    linarith
  rw [heq]
  have hsum :
      (normalizedCircleArg ψ + phaseLiftResidual x ψ) ^ 2 ≤
        2 * normalizedCircleArg ψ ^ 2 + 2 * phaseLiftResidual x ψ ^ 2 := by
    nlinarith [sq_nonneg (normalizedCircleArg ψ - phaseLiftResidual x ψ)]
  have harg := sq_normalizedCircleArg_le ψ
  have hresidual := sq_phaseLiftResidual_le x ψ
  nlinarith

/-- `(x - arg ψ / π - 2k)² ≤ ‖e^{iπx} - ψ‖²/4` for the integer correction `k`. -/
theorem sq_phaseIntegerCorrection_error_le (x : ℝ) (ψ : Circle) :
    (x - normalizedCircleArg ψ - 2 * (phaseIntegerCorrection x ψ : ℝ)) ^ 2 ≤
      (1 / 4 : ℝ) *
        ‖((Circle.exp (Real.pi * x) : Circle) : ℂ) - (ψ : ℂ)‖ ^ 2 := by
  have hspec := phaseIntegerCorrection_spec x ψ
  have heq : x - normalizedCircleArg ψ - 2 * (phaseIntegerCorrection x ψ : ℝ) =
      phaseLiftResidual x ψ := by
    linarith
  rw [heq]
  exact sq_phaseLiftResidual_le x ψ

/-- Averaged form of `sq_phaseIntegerCorrection_error_le`: the mean of
`(x - arg ψ / π - 2k)²` is at most a quarter of the squared phase distance between `e^{iπx}` and
`ψ`. -/
theorem avg_sq_phaseIntegerCorrection_error_le
    {X : Type*} [Fintype X] (x : X → ℝ) (ψ : X → Circle) :
    Probability.avg (fun z =>
      (x z - normalizedCircleArg (ψ z) -
        2 * (phaseIntegerCorrection (x z) (ψ z) : ℝ)) ^ 2) ≤
      (1 / 4 : ℝ) * phaseL2DistanceSq
        (fun z => Circle.exp (Real.pi * x z)) ψ := by
  apply le_trans (Probability.avg_le_avg fun z => sq_phaseIntegerCorrection_error_le (x z) (ψ z))
  rw [Probability.avg_mul_left]
  rfl

/-- Averaged form of `sq_phaseIntegerCorrection_even_error_le`: the mean of `(x - 2k)²` is at most
half the squared phase distance between `e^{iπx}` and `ψ` plus half that between `ψ` and `1`. -/
theorem avg_sq_phaseIntegerCorrection_even_error_le
    {X : Type*} [Fintype X] (x : X → ℝ) (ψ : X → Circle) :
    Probability.avg (fun z =>
      (x z - 2 * (phaseIntegerCorrection (x z) (ψ z) : ℝ)) ^ 2) ≤
      (1 / 2 : ℝ) * phaseL2DistanceSq
          (fun z => Circle.exp (Real.pi * x z)) ψ +
        (1 / 2 : ℝ) * phaseL2DistanceSq ψ (fun _ => 1) := by
  apply le_trans
    (Probability.avg_le_avg fun z => sq_phaseIntegerCorrection_even_error_le (x z) (ψ z))
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
  rfl

/-- Antisymmetrization of an integer function along translation by `t`: on each orbit
`{z, z + t}` it keeps the value of `k` at the endpoint that comes first in a fixed enumeration of
`F₂^q`, and takes the negated value at the other endpoint. -/
noncomputable def antisymmetricIntegerModel {q : ℕ} (t : Fin q → F2)
    (k : (Fin q → F2) → ℤ) (z : Fin q → F2) : ℤ :=
  if (Fintype.equivFin (Fin q → F2) z).val ≤
      (Fintype.equivFin (Fin q → F2) (z + t)).val
    then k z else -k (z + t)

/-- For a nonzero direction, `antisymmetricIntegerModel` negates exactly under translation by
that direction. -/
theorem antisymmetricIntegerModel_translate_self {q : ℕ}
    (t : Fin q → F2) (ht : t ≠ 0) (k : (Fin q → F2) → ℤ)
    (z : Fin q → F2) :
    antisymmetricIntegerModel t k (z + t) = -antisymmetricIntegerModel t k z := by
  have hself : z + t + t = z := by
    funext i
    simp [f2_add_self, add_assoc]
  have hshiftNe : z + t ≠ z := by
    intro h
    have hzero : t = 0 := by
      apply add_left_cancel (a := z)
      simpa using h
    exact ht hzero
  have hcodeNe :
      (Fintype.equivFin (Fin q → F2) (z + t)).val ≠
        (Fintype.equivFin (Fin q → F2) z).val := by
    intro h
    apply hshiftNe
    exact (Fintype.equivFin (Fin q → F2)).injective (Fin.ext h)
  by_cases hle : (Fintype.equivFin (Fin q → F2) z).val ≤
      (Fintype.equivFin (Fin q → F2) (z + t)).val
  · have hnotReverse : ¬(Fintype.equivFin (Fin q → F2) (z + t)).val ≤
        (Fintype.equivFin (Fin q → F2) z).val := by
      omega
    simp [antisymmetricIntegerModel, hself, hle, hnotReverse]
  · have hreverse : (Fintype.equivFin (Fin q → F2) (z + t)).val ≤
        (Fintype.equivFin (Fin q → F2) z).val := by
      omega
    simp [antisymmetricIntegerModel, hself, hle, hreverse]

/-- Antisymmetrization preserves a uniform absolute bound on the integral model. -/
theorem abs_antisymmetricIntegerModel_le {q : ℕ}
    (t : Fin q → F2) (k : (Fin q → F2) → ℤ) (B : ℝ)
    (hbound : ∀ z, |(k z : ℝ)| ≤ B) (z : Fin q → F2) :
    |(antisymmetricIntegerModel t k z : ℝ)| ≤ B := by
  unfold antisymmetricIntegerModel
  split
  · exact hbound z
  · simp
    exact hbound (z + t)

/-- Orbitwise antisymmetrization costs at most a factor two in squared approximation error
for an antisymmetric real model. -/
theorem avg_sq_sub_two_antisymmetricIntegerModel_le {q : ℕ}
    (t : Fin q → F2) (x : (Fin q → F2) → ℝ)
    (k : (Fin q → F2) → ℤ) (hx : ∀ z, x (z + t) = -x z) :
    Probability.avg (fun z =>
      (x z - 2 * (antisymmetricIntegerModel t k z : ℝ)) ^ 2) ≤
      2 * Probability.avg (fun z => (x z - 2 * (k z : ℝ)) ^ 2) := by
  let error : (Fin q → F2) → ℝ :=
    fun z => (x z - 2 * (k z : ℝ)) ^ 2
  have hpointwise (z : Fin q → F2) :
      (x z - 2 * (antisymmetricIntegerModel t k z : ℝ)) ^ 2 ≤
        error z + error (z + t) := by
    unfold antisymmetricIntegerModel
    split
    · dsimp [error]
      nlinarith [sq_nonneg (x (z + t) - 2 * (k (z + t) : ℝ))]
    · have heq : x z - 2 * (-(k (z + t) : ℤ) : ℝ) =
          -(x (z + t) - 2 * (k (z + t) : ℝ)) := by
        rw [hx]
        ring
      rw [Int.cast_neg, heq, neg_sq]
      dsimp [error]
      nlinarith [sq_nonneg (x z - 2 * (k z : ℝ))]
  have htranslate : Probability.avg (fun z => error (z + t)) = Probability.avg error := by
    exact Probability.avg_equiv (Equiv.vaddConst t) error
  calc
    Probability.avg (fun z =>
        (x z - 2 * (antisymmetricIntegerModel t k z : ℝ)) ^ 2) ≤
        Probability.avg (fun z => error z + error (z + t)) := Probability.avg_le_avg hpointwise
    _ = Probability.avg error + Probability.avg (fun z => error (z + t)) := by
      rw [Probability.avg_add]
    _ = 2 * Probability.avg error := by rw [htranslate]; ring
    _ = 2 * Probability.avg (fun z => (x z - 2 * (k z : ℝ)) ^ 2) := rfl

/-- A uniformly `A`-bounded real phase has additive derivatives bounded by `2A`. -/
theorem abs_additiveDerivative_le_two_mul {q : ℕ}
    (a : (Fin q → F2) → ℝ) (A : ℝ) (ha : ∀ z, |a z| ≤ A)
    (t z : Fin q → F2) :
    |additiveDerivative t a z| ≤ 2 * A := by
  unfold additiveDerivative
  apply le_trans (abs_sub _ _)
  nlinarith [ha (z + t), ha z]

/-- The integer correction `phaseIntegerCorrection` of the derivative `Δ_t a z` against the model
phase `ψ z`, pointwise in `z`. -/
noncomputable def phaseDerivativeIntegerCorrection {q : ℕ}
    (a : (Fin q → F2) → ℝ) (ψ : (Fin q → F2) → Circle)
    (t z : Fin q → F2) : ℤ :=
  phaseIntegerCorrection (additiveDerivative t a z) (ψ z)

/-- The antisymmetrization (`antisymmetricIntegerModel`) along `t` of the pointwise integer
corrections of `Δ_t a`. -/
noncomputable def antisymmetricPhaseDerivativeIntegerCorrection {q : ℕ}
    (a : (Fin q → F2) → ℝ) (ψ : (Fin q → F2) → Circle)
    (t z : Fin q → F2) : ℤ :=
  antisymmetricIntegerModel t (phaseDerivativeIntegerCorrection a ψ t) z

/-- The orbitwise phase-derivative correction has the exact antisymmetry required by the
incidence pair-activity theorem. -/
theorem antisymmetricPhaseDerivativeIntegerCorrection_translate_self {q : ℕ}
    (a : (Fin q → F2) → ℝ) (ψ : (Fin q → F2) → Circle)
    (t : Fin q → F2) (ht : t ≠ 0) (z : Fin q → F2) :
    antisymmetricPhaseDerivativeIntegerCorrection a ψ t (z + t) =
      -antisymmetricPhaseDerivativeIntegerCorrection a ψ t z := by
  unfold antisymmetricPhaseDerivativeIntegerCorrection
  exact antisymmetricIntegerModel_translate_self t ht
    (phaseDerivativeIntegerCorrection a ψ t) z

/-- If the real phase is uniformly `A`-bounded, its orbitwise integer correction is bounded by
`A + 1`. -/
theorem abs_antisymmetricPhaseDerivativeIntegerCorrection_le {q : ℕ}
    (a : (Fin q → F2) → ℝ) (ψ : (Fin q → F2) → Circle)
    (A : ℝ) (ha : ∀ z, |a z| ≤ A) (t z : Fin q → F2) :
    |(antisymmetricPhaseDerivativeIntegerCorrection a ψ t z : ℝ)| ≤ A + 1 := by
  apply abs_antisymmetricIntegerModel_le
  intro y
  change |(phaseIntegerCorrection (additiveDerivative t a y) (ψ y) : ℝ)| ≤ A + 1
  have hcorrection := abs_phaseIntegerCorrection_le (additiveDerivative t a y) (ψ y)
  have hderivative := abs_additiveDerivative_le_two_mul a A ha t y
  linarith

/-- The antisymmetric integer correction approximates the derivative:
`E[(Δ_t a - 2k)²]` is at most the squared phase distance between `e^{iπ Δ_t a}` and `ψ` plus
the squared phase distance between `ψ` and `1`. -/
theorem avg_sq_antisymmetricPhaseDerivativeIntegerCorrection_error_le {q : ℕ}
    (a : (Fin q → F2) → ℝ) (ψ : (Fin q → F2) → Circle)
    (t : Fin q → F2) :
    Probability.avg (fun z =>
      (additiveDerivative t a z -
        2 * (antisymmetricPhaseDerivativeIntegerCorrection a ψ t z : ℝ)) ^ 2) ≤
      phaseL2DistanceSq
          (fun z => Circle.exp (Real.pi *
            additiveDerivative t a z)) ψ +
        phaseL2DistanceSq ψ (fun _ => 1) := by
  let x : (Fin q → F2) → ℝ :=
    fun z => additiveDerivative t a z
  have hx : ∀ z, x (z + t) = -x z := by
    intro z
    exact additiveDerivative_translate_self t a z
  have horbit := avg_sq_sub_two_antisymmetricIntegerModel_le
    t x (phaseDerivativeIntegerCorrection a ψ t) hx
  have hlift := avg_sq_phaseIntegerCorrection_even_error_le x ψ
  change Probability.avg (fun z =>
      (x z - 2 * (antisymmetricIntegerModel t
        (phaseDerivativeIntegerCorrection a ψ t) z : ℝ)) ^ 2) ≤ _
  calc
    Probability.avg (fun z =>
        (x z - 2 * (antisymmetricIntegerModel t
          (phaseDerivativeIntegerCorrection a ψ t) z : ℝ)) ^ 2) ≤
        2 * Probability.avg (fun z =>
          (x z - 2 * (phaseDerivativeIntegerCorrection a ψ t z : ℝ)) ^ 2) := horbit
    _ ≤ 2 * ((1 / 2 : ℝ) * phaseL2DistanceSq
          (fun z => Circle.exp (Real.pi * x z)) ψ +
        (1 / 2 : ℝ) * phaseL2DistanceSq ψ (fun _ => 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hlift
    _ = phaseL2DistanceSq
          (fun z => Circle.exp (Real.pi *
            additiveDerivative t a z)) ψ +
        phaseL2DistanceSq ψ (fun _ => 1) := by
      dsimp [x]
      ring

end
end Grassmann.BilinearForms
