import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Probability.Average.Fubini

/-!
# Scalar cocycle gauge repair

A circle-valued two-cocycle `c` on a finite abelian group whose values all lie in the open
right half-plane (`|arg c(h,k)| < π/2`) is a coboundary `c(h,k) = b(h) b(k) b(h+k)⁻¹`: the
principal arguments of `c` form a real two-cocycle, and a real two-cocycle is the coboundary of
its average `h ↦ 𝔼_r c(h,r)` (`real_twoCocycle_eq_coboundary`). If moreover
`‖c(h,k) - 1‖ ≤ η` everywhere, the gauge satisfies `‖b(h) - 1‖ ≤ (π/2) η`. Multiplying a phase
family that is a cocycle up to `c` by `b` gives an exact cocycle (`circleGaugeCorrected_cocycle`).
This is the scalar step of the compatible phase rounding (Proposition 3.4 of "Dimension-Free
Stability of Boolean Degree One on Binary Bilinear Forms Graphs").
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The principal argument `arg c(h,k) ∈ (-π, π]`, a real lift of a circle-valued two-cochain. -/
def circleCocycleRealLift {G : Type*} (c : G → G → Circle) (h k : G) : ℝ :=
  Complex.arg (c h k : ℂ)

@[simp] theorem circle_exp_circleCocycleRealLift {G : Type*}
    (c : G → G → Circle) (h k : G) :
    Circle.exp (circleCocycleRealLift c h k) = c h k := by
  exact Circle.exp_arg (c h k)

/-- If a circle two-cocycle has all principal arguments in `(-π/2, π/2)`, its principal
arguments satisfy the real cocycle identity exactly. -/
theorem circleCocycleRealLift_cocycle {G : Type*} [Add G]
    (c : G → G → Circle)
    (hcocycle : ∀ h k r, c h k * c (h + k) r = c k r * c h (k + r))
    (hsmall : ∀ h k, |circleCocycleRealLift c h k| < Real.pi / 2) :
    ∀ h k r,
      circleCocycleRealLift c h k + circleCocycleRealLift c (h + k) r =
        circleCocycleRealLift c k r + circleCocycleRealLift c h (k + r) := by
  intro h k r
  have hhk := (abs_lt.mp (hsmall h k))
  have hhkr := (abs_lt.mp (hsmall (h + k) r))
  have hkr := (abs_lt.mp (hsmall k r))
  have hhkr' := (abs_lt.mp (hsmall h (k + r)))
  have hleftLower : -Real.pi <
      circleCocycleRealLift c h k + circleCocycleRealLift c (h + k) r := by
    linarith [Real.pi_pos]
  have hleftUpper :
      circleCocycleRealLift c h k + circleCocycleRealLift c (h + k) r ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hrightLower : -Real.pi <
      circleCocycleRealLift c k r + circleCocycleRealLift c h (k + r) := by
    linarith [Real.pi_pos]
  have hrightUpper :
      circleCocycleRealLift c k r + circleCocycleRealLift c h (k + r) ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hexp : Circle.exp
      (circleCocycleRealLift c h k + circleCocycleRealLift c (h + k) r) =
      Circle.exp
        (circleCocycleRealLift c k r + circleCocycleRealLift c h (k + r)) := by
    rw [Circle.exp_add, Circle.exp_add]
    rw [circle_exp_circleCocycleRealLift, circle_exp_circleCocycleRealLift]
    rw [circle_exp_circleCocycleRealLift, circle_exp_circleCocycleRealLift]
    exact hcocycle h k r
  calc
    circleCocycleRealLift c h k + circleCocycleRealLift c (h + k) r =
        Complex.arg ((Circle.exp
          (circleCocycleRealLift c h k + circleCocycleRealLift c (h + k) r) : Circle) : ℂ) :=
      (Circle.arg_exp hleftLower hleftUpper).symm
    _ = Complex.arg ((Circle.exp
          (circleCocycleRealLift c k r + circleCocycleRealLift c h (k + r)) : Circle) : ℂ) := by
      rw [hexp]
    _ = circleCocycleRealLift c k r + circleCocycleRealLift c h (k + r) :=
      Circle.arg_exp hrightLower hrightUpper

/-- The one-cochain `h ↦ 𝔼_r c(h,r)` obtained by averaging a real two-cochain. -/
def realCocyclePotential {G : Type*} [Fintype G] (c : G → G → ℝ) (h : G) : ℝ :=
  Probability.avg (fun r => c h r)

/-- A real two-cocycle on a finite additive group is the coboundary of its averaged potential. -/
theorem real_twoCocycle_eq_coboundary {G : Type*} [Fintype G] [Nonempty G]
    [AddCommGroup G] (c : G → G → ℝ)
    (hcocycle : ∀ h k r, c h k + c (h + k) r = c k r + c h (k + r)) :
    ∀ h k, c h k = realCocyclePotential c h + realCocyclePotential c k -
      realCocyclePotential c (h + k) := by
  intro h k
  have havg : Probability.avg (fun r => c h k + c (h + k) r) =
      Probability.avg (fun r => c k r + c h (k + r)) := by
    congr 1
    funext r
    exact hcocycle h k r
  rw [Probability.avg_const_add, Probability.avg_add] at havg
  have htranslate : Probability.avg (fun r => c h (k + r)) = Probability.avg (fun r => c h r) := by
    rw [show (fun r => c h (k + r)) = fun r => c h ((Equiv.vaddConst k) r) by
      funext r
      simp [Equiv.vaddConst, add_comm]]
    exact Probability.avg_equiv (Equiv.vaddConst k) (fun r => c h r)
  rw [htranslate] at havg
  unfold realCocyclePotential
  linarith

/-- The real phase family `Q h x + 𝔼_r c(h,r)`: `Q` corrected by the averaged potential of `c`. -/
def realGaugeCorrected {G : Type*} [Fintype G]
    (Q : G → G → ℝ) (c : G → G → ℝ) (h x : G) : ℝ :=
  Q h x + realCocyclePotential c h

/-- If `Q(h+k, x) = Q(h, x+k) + Q(k, x) + c(h,k)` with `c` a real two-cocycle, the corrected
family `realGaugeCorrected Q c` satisfies the exact additive cocycle law. -/
theorem realGaugeCorrected_cocycle {G : Type*} [Fintype G] [Nonempty G]
    [AddCommGroup G] (Q : G → G → ℝ) (c : G → G → ℝ)
    (hQ : ∀ h k x, Q (h + k) x = Q h (x + k) + Q k x + c h k)
    (hcocycle : ∀ h k r, c h k + c (h + k) r = c k r + c h (k + r)) :
    ∀ h k x, realGaugeCorrected Q c (h + k) x =
      realGaugeCorrected Q c h (x + k) + realGaugeCorrected Q c k x := by
  intro h k x
  have hcoboundary := real_twoCocycle_eq_coboundary c hcocycle h k
  unfold realGaugeCorrected
  rw [hQ]
  linarith

/-- A circle two-cocycle on a finite abelian group with all principal arguments in
`(-π/2, π/2)` is a coboundary `c(h,k) = b(h) b(k) b(h+k)⁻¹`. -/
theorem small_circle_twoCocycle_is_coboundary {G : Type*} [Fintype G] [Nonempty G]
    [AddCommGroup G] (c : G → G → Circle)
    (hcocycle : ∀ h k r, c h k * c (h + k) r = c k r * c h (k + r))
    (hsmall : ∀ h k, |circleCocycleRealLift c h k| < Real.pi / 2) :
    ∃ b : G → Circle, ∀ h k, c h k = b h * b k * (b (h + k))⁻¹ := by
  let lift := circleCocycleRealLift c
  let potential := realCocyclePotential lift
  have hliftCocycle : ∀ h k r,
      lift h k + lift (h + k) r = lift k r + lift h (k + r) :=
    circleCocycleRealLift_cocycle c hcocycle hsmall
  have hcoboundary := real_twoCocycle_eq_coboundary lift hliftCocycle
  refine ⟨fun h => Circle.exp (potential h), ?_⟩
  intro h k
  have hexpNeg : Circle.exp (-potential (h + k)) = (Circle.exp (potential (h + k)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Circle.exp_add]
    simp
  calc
    c h k = Circle.exp (lift h k) := (circle_exp_circleCocycleRealLift c h k).symm
    _ = Circle.exp (potential h + potential k - potential (h + k)) := by
      rw [hcoboundary]
    _ = Circle.exp (potential h) * Circle.exp (potential k) *
        (Circle.exp (potential (h + k)))⁻¹ := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_add, hexpNeg]

/-- Chordal squared distance below `2` places a circle phase in the principal open semicircle. -/
theorem abs_circle_arg_lt_pi_div_two_of_norm_sub_one_sq_lt_two (z : Circle)
    (hclose : ‖(z : ℂ) - 1‖ ^ 2 < 2) :
    |Complex.arg (z : ℂ)| < Real.pi / 2 := by
  rw [Complex.abs_arg_lt_pi_div_two_iff]
  left
  rw [← Complex.normSq_eq_norm_sq] at hclose
  have hnorm : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
  simp [Complex.normSq_apply] at hnorm hclose
  nlinarith

/-- A circle two-cocycle with `‖c(h,k) - 1‖² < 2` for all `h, k` is a coboundary. -/
theorem close_circle_twoCocycle_is_coboundary {G : Type*} [Fintype G] [Nonempty G]
    [AddCommGroup G] (c : G → G → Circle)
    (hcocycle : ∀ h k r, c h k * c (h + k) r = c k r * c h (k + r))
    (hclose : ∀ h k, ‖(c h k : ℂ) - 1‖ ^ 2 < 2) :
    ∃ b : G → Circle, ∀ h k, c h k = b h * b k * (b (h + k))⁻¹ := by
  apply small_circle_twoCocycle_is_coboundary c hcocycle
  intro h k
  exact abs_circle_arg_lt_pi_div_two_of_norm_sub_one_sq_lt_two (c h k) (hclose h k)

/-- Quantitative form of `close_circle_twoCocycle_is_coboundary`: if moreover
`‖c(h,k) - 1‖ ≤ η` for all `h, k`, the coboundary can be chosen with `‖b(h) - 1‖ ≤ (π/2) η`. -/
theorem close_circle_twoCocycle_is_coboundary_quantitative
    {G : Type*} [Fintype G] [Nonempty G] [AddCommGroup G]
    (c : G → G → Circle)
    (hcocycle : ∀ h k r, c h k * c (h + k) r = c k r * c h (k + r))
    (η : ℝ)
    (hsemicircle : ∀ h k, ‖(c h k : ℂ) - 1‖ ^ 2 < 2)
    (hclose : ∀ h k, ‖(c h k : ℂ) - 1‖ ≤ η) :
    ∃ b : G → Circle,
      (∀ h k, c h k = b h * b k * (b (h + k))⁻¹) ∧
      (∀ h, ‖(b h : ℂ) - 1‖ ≤ Real.pi / 2 * η) := by
  let lift := circleCocycleRealLift c
  let potential := realCocyclePotential lift
  have hliftSmall : ∀ h k, |lift h k| < Real.pi / 2 := by
    intro h k
    exact abs_circle_arg_lt_pi_div_two_of_norm_sub_one_sq_lt_two (c h k)
      (hsemicircle h k)
  have hliftCocycle : ∀ h k r,
      lift h k + lift (h + k) r = lift k r + lift h (k + r) :=
    circleCocycleRealLift_cocycle c hcocycle hliftSmall
  have hcoboundary := real_twoCocycle_eq_coboundary lift hliftCocycle
  have hliftBound : ∀ h k, |lift h k| ≤ Real.pi / 2 * η := by
    intro h k
    have hnonzero : (c h k : ℂ) ≠ 0 := by
      intro hz
      have hnorm : ‖(c h k : ℂ)‖ = 0 := by rw [hz, norm_zero]
      simp at hnorm
    have hangle := Complex.angle_le_mul_norm_sub
      (x := (c h k : ℂ)) (y := (1 : ℂ))
      (Circle.norm_coe (c h k)) norm_one
    rw [Complex.angle_one_right hnonzero] at hangle
    apply hangle.trans
    exact mul_le_mul_of_nonneg_left (hclose h k) (by positivity)
  refine ⟨fun h => Circle.exp (potential h), ?_, ?_⟩
  · intro h k
    have hexpNeg : Circle.exp (-potential (h + k)) =
        (Circle.exp (potential (h + k)))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Circle.exp_add]
      simp
    calc
      c h k = Circle.exp (lift h k) := (circle_exp_circleCocycleRealLift c h k).symm
      _ = Circle.exp (potential h + potential k - potential (h + k)) := by
        rw [hcoboundary]
      _ = Circle.exp (potential h) * Circle.exp (potential k) *
          (Circle.exp (potential (h + k)))⁻¹ := by
        rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_add, hexpNeg]
  · intro h
    have hpotential : |potential h| ≤ Real.pi / 2 * η := by
      calc
        |potential h| ≤ Probability.avg (fun k => |lift h k|) := by
          exact Probability.abs_avg_le_avg_abs (fun k => lift h k)
        _ ≤ Probability.avg (fun _k : G => Real.pi / 2 * η) := by
          apply Probability.avg_le_avg
          intro k
          exact hliftBound h k
        _ = Real.pi / 2 * η := Probability.avg_const _
    change ‖((Circle.exp (potential h) : Circle) : ℂ) - 1‖ ≤ Real.pi / 2 * η
    calc
      ‖((Circle.exp (potential h) : Circle) : ℂ) - 1‖ ≤ ‖potential h‖ := by
        simpa [Circle.coe_exp, mul_comm] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := potential h))
      _ = |potential h| := Real.norm_eq_abs _
      _ ≤ Real.pi / 2 * η := hpotential

/-- The circle-valued phase family `Q` multiplied by a scalar one-cochain `b`:
`(h, x) ↦ b(h) Q(h, x)`. -/
def circleGaugeCorrected {G : Type*}
    (Q : G → G → Circle) (b : G → Circle) (h x : G) : Circle :=
  b h * Q h x

/-- If `Q(h+k, x) = c(h,k) Q(h, x+k) Q(k, x)` and `c` is the coboundary of `b`, then
`circleGaugeCorrected Q b` satisfies the exact multiplicative cocycle law. -/
theorem circleGaugeCorrected_cocycle {G : Type*} [AddCommGroup G]
    (Q : G → G → Circle) (c : G → G → Circle) (b : G → Circle)
    (hQ : ∀ h k x, Q (h + k) x = c h k * Q h (x + k) * Q k x)
    (hcoboundary : ∀ h k, c h k = b h * b k * (b (h + k))⁻¹) :
    ∀ h k x, circleGaugeCorrected Q b (h + k) x =
      circleGaugeCorrected Q b h (x + k) * circleGaugeCorrected Q b k x := by
  intro h k x
  unfold circleGaugeCorrected
  rw [hQ, hcoboundary]
  simp [mul_assoc, mul_left_comm, mul_comm]

end
end Grassmann.BilinearForms
