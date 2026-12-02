import Grassmann.BilinearForms.Phase.AffineCube
import Grassmann.BilinearForms.Phase.CocycleGauge
import Grassmann.BilinearForms.Phase.Polynomial
import Probability.Average.Fubini
import Probability.Average.GroupDensity

/-!
# Dimension-free phase stability

This file proves the analytic part of Phase F of the robust generalized-cross theorem (the
phase letters are explained in `Grassmann.BilinearForms.MainTheorem`). Phase distance
`phaseL2DistanceSq` is normalized squared `L²` distance between unit-circle-valued functions,
and the Gowers defect `gowersCubeDefectSq` is the mean squared distance of the alternating
affine-cube product from one. The file proves bounded-degree phase separation (two close
degree-`d` phases differ by a constant), the scalar cocycle repair and integration of derivative
models, and the main result `dimensionFreePhaseStability`: for fixed degree `d`, a phase on
`F₂^q` with small `(d+1)`-cube defect is close to a degree-`d` phase, with a threshold
independent of `q`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Normalized squared `L²` distance between two unit-circle-valued functions. -/
def phaseL2DistanceSq {α : Type*} [Fintype α] (f ψ : α → Circle) : ℝ :=
  Probability.avg (fun x => ‖(f x : ℂ) - (ψ x : ℂ)‖ ^ 2)

theorem phaseL2DistanceSq_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (f ψ : α → Circle) :
    0 ≤ phaseL2DistanceSq f ψ := by
  unfold phaseL2DistanceSq
  apply Probability.avg_nonneg
  intro x
  positivity

@[simp] theorem phaseL2DistanceSq_self {α : Type*} [Fintype α] (f : α → Circle) :
    phaseL2DistanceSq f f = 0 := by
  simp [phaseL2DistanceSq, Probability.avg]

theorem phaseL2DistanceSq_comm {α : Type*} [Fintype α] (f ψ : α → Circle) :
    phaseL2DistanceSq f ψ = phaseL2DistanceSq ψ f := by
  unfold phaseL2DistanceSq
  congr 1
  funext x
  rw [norm_sub_rev]

/-- A common unit-circle scalar does not change normalized squared `L²` distance. -/
theorem phaseL2DistanceSq_const_mul {α : Type*} [Fintype α]
    (c : Circle) (f ψ : α → Circle) :
    phaseL2DistanceSq (fun x => c * f x) (fun x => c * ψ x) =
      phaseL2DistanceSq f ψ := by
  unfold phaseL2DistanceSq
  congr 1
  funext x
  change ‖(c : ℂ) * (f x : ℂ) - (c : ℂ) * (ψ x : ℂ)‖ ^ 2 =
    ‖(f x : ℂ) - (ψ x : ℂ)‖ ^ 2
  rw [← mul_sub, norm_mul]
  rw [Circle.norm_coe, one_mul]

/-- Moving a phase by a scalar has exactly the squared chordal cost of that scalar. -/
theorem phaseL2DistanceSq_const_mul_self {α : Type*} [Fintype α] [Nonempty α]
    (c : Circle) (ψ : α → Circle) :
    phaseL2DistanceSq (fun x => c * ψ x) ψ = ‖(c : ℂ) - 1‖ ^ 2 := by
  unfold phaseL2DistanceSq
  rw [show (fun x => ‖((c * ψ x : Circle) : ℂ) - (ψ x : ℂ)‖ ^ 2) =
      fun _ => ‖(c : ℂ) - 1‖ ^ 2 by
    funext x
    change ‖(c : ℂ) * (ψ x : ℂ) - (ψ x : ℂ)‖ ^ 2 = ‖(c : ℂ) - 1‖ ^ 2
    have hfactor : (c : ℂ) * (ψ x : ℂ) - (ψ x : ℂ) =
        ((c : ℂ) - 1) * (ψ x : ℂ) := by
      ring
    rw [hfactor, norm_mul]
    rw [Circle.norm_coe, mul_one]]
  simp [Probability.avg]

theorem norm_phase_mul_inv_sub_one (a b : Circle) :
    ‖((a * b⁻¹ : Circle) : ℂ) - 1‖ = ‖(a : ℂ) - (b : ℂ)‖ := by
  have hb : (b : ℂ) ≠ 0 := by
    intro hb
    have hnorm : ‖(b : ℂ)‖ = 0 := by rw [hb, norm_zero]
    simp at hnorm
  have hfactor : (((a * b⁻¹ : Circle) : ℂ) - 1) * (b : ℂ) =
      (a : ℂ) - (b : ℂ) := by
    change ((a : ℂ) * (b : ℂ)⁻¹ - 1) * (b : ℂ) = (a : ℂ) - (b : ℂ)
    field_simp
  rw [← hfactor, norm_mul]
  rw [Circle.norm_coe, mul_one]

theorem norm_circle_sub_one_sq (z : Circle) :
    ‖(z : ℂ) - 1‖ ^ 2 = 2 - 2 * (z : ℂ).re := by
  rw [← Complex.normSq_eq_norm_sq]
  have hnorm : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    rw [Circle.norm_coe]
    norm_num
  simp [Complex.normSq_apply] at hnorm ⊢
  nlinarith

theorem phaseL2DistanceSq_mul_inv_one {α : Type*} [Fintype α]
    (f ψ : α → Circle) :
    phaseL2DistanceSq (fun x => f x * (ψ x)⁻¹) (fun _ => 1) =
      phaseL2DistanceSq f ψ := by
  unfold phaseL2DistanceSq
  congr 1
  funext x
  change ‖((f x * (ψ x)⁻¹ : Circle) : ℂ) - 1‖ ^ 2 =
    ‖(f x : ℂ) - (ψ x : ℂ)‖ ^ 2
  rw [norm_phase_mul_inv_sub_one]

theorem norm_sub_sq_le_two_sq_add_two_sq (a b c : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have htriangle : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
    calc
      ‖a - b‖ = ‖(a - c) - (b - c)‖ := by ring_nf
      _ ≤ ‖a - c‖ + ‖b - c‖ := norm_sub_le _ _
  have hsquare : ‖a - b‖ ^ 2 ≤ (‖a - c‖ + ‖b - c‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 htriangle
  nlinarith [sq_nonneg (‖a - c‖ - ‖b - c‖)]

/-- Squared `L²` distance satisfies a triangle inequality with factor two. -/
theorem phaseL2DistanceSq_le_two_add_two {α : Type*} [Fintype α]
    (f g ψ : α → Circle) :
    phaseL2DistanceSq f ψ ≤
      2 * phaseL2DistanceSq f g + 2 * phaseL2DistanceSq g ψ := by
  unfold phaseL2DistanceSq
  rw [← Probability.avg_mul_left, ← Probability.avg_mul_left, ← Probability.avg_add]
  apply Probability.avg_le_avg
  intro x
  calc
    ‖(f x : ℂ) - (ψ x : ℂ)‖ ^ 2 ≤
        2 * ‖(f x : ℂ) - (g x : ℂ)‖ ^ 2 +
          2 * ‖(ψ x : ℂ) - (g x : ℂ)‖ ^ 2 :=
      norm_sub_sq_le_two_sq_add_two_sq (f x : ℂ) (ψ x : ℂ) (g x : ℂ)
    _ = 2 * ‖(f x : ℂ) - (g x : ℂ)‖ ^ 2 +
        2 * ‖(g x : ℂ) - (ψ x : ℂ)‖ ^ 2 := by
      rw [norm_sub_rev (ψ x : ℂ) (g x : ℂ)]

theorem norm_phase_product_sub_product_sq_le
    (a b c d : Circle) :
    ‖((a * b : Circle) : ℂ) - ((c * d : Circle) : ℂ)‖ ^ 2 ≤
      2 * ‖(a : ℂ) - (c : ℂ)‖ ^ 2 + 2 * ‖(b : ℂ) - (d : ℂ)‖ ^ 2 := by
  calc
    ‖((a * b : Circle) : ℂ) - ((c * d : Circle) : ℂ)‖ ^ 2 ≤
        2 * ‖((a * b : Circle) : ℂ) - ((c * b : Circle) : ℂ)‖ ^ 2 +
          2 * ‖((c * b : Circle) : ℂ) - ((c * d : Circle) : ℂ)‖ ^ 2 :=
      calc
        _ ≤ 2 * ‖((a * b : Circle) : ℂ) - ((c * b : Circle) : ℂ)‖ ^ 2 +
            2 * ‖((c * d : Circle) : ℂ) - ((c * b : Circle) : ℂ)‖ ^ 2 :=
          norm_sub_sq_le_two_sq_add_two_sq ((a * b : Circle) : ℂ)
            ((c * d : Circle) : ℂ) ((c * b : Circle) : ℂ)
        _ = _ := by
          rw [norm_sub_rev ((c * d : Circle) : ℂ) ((c * b : Circle) : ℂ)]
    _ = 2 * ‖(a : ℂ) - (c : ℂ)‖ ^ 2 + 2 * ‖(b : ℂ) - (d : ℂ)‖ ^ 2 := by
      change 2 * ‖(a : ℂ) * (b : ℂ) - (c : ℂ) * (b : ℂ)‖ ^ 2 +
          2 * ‖(c : ℂ) * (b : ℂ) - (c : ℂ) * (d : ℂ)‖ ^ 2 = _
      rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
      rw [Circle.norm_coe, Circle.norm_coe, mul_one, one_mul]

/-- Pointwise multiplication is Lipschitz in squared normalized `L²` distance. -/
theorem phaseL2DistanceSq_mul_le {α : Type*} [Fintype α]
    (f g ψ φ : α → Circle) :
    phaseL2DistanceSq (fun x => f x * g x) (fun x => ψ x * φ x) ≤
      2 * phaseL2DistanceSq f ψ + 2 * phaseL2DistanceSq g φ := by
  unfold phaseL2DistanceSq
  rw [← Probability.avg_mul_left, ← Probability.avg_mul_left, ← Probability.avg_add]
  apply Probability.avg_le_avg
  intro x
  exact norm_phase_product_sub_product_sq_le (f x) (g x) (ψ x) (φ x)

/-- Multiplication by a common phase function is an isometry. -/
theorem phaseL2DistanceSq_mul_right {α : Type*} [Fintype α]
    (f ψ θ : α → Circle) :
    phaseL2DistanceSq (fun x => f x * θ x) (fun x => ψ x * θ x) =
      phaseL2DistanceSq f ψ := by
  unfold phaseL2DistanceSq
  congr 1
  funext x
  change ‖(f x : ℂ) * (θ x : ℂ) - (ψ x : ℂ) * (θ x : ℂ)‖ ^ 2 =
    ‖(f x : ℂ) - (ψ x : ℂ)‖ ^ 2
  rw [← sub_mul, norm_mul]
  rw [Circle.norm_coe, mul_one]

/-- Translation is an isometry for normalized squared `L²` phase distance. -/
theorem phaseL2DistanceSq_translate {q : ℕ}
    (a : Fin q → F2) (f ψ : (Fin q → F2) → Circle) :
    phaseL2DistanceSq (translatePhase a f) (translatePhase a ψ) =
      phaseL2DistanceSq f ψ := by
  unfold phaseL2DistanceSq translatePhase
  rw [show (fun x => ‖(f (x + a) : ℂ) - (ψ (x + a) : ℂ)‖ ^ 2) =
      fun x => ‖(f ((Equiv.vaddConst a) x) : ℂ) -
        (ψ ((Equiv.vaddConst a) x) : ℂ)‖ ^ 2 by
    funext x
    simp [Equiv.vaddConst, add_comm]]
  exact Probability.avg_equiv (Equiv.vaddConst a)
    (fun x => ‖(f x : ℂ) - (ψ x : ℂ)‖ ^ 2)

/-- Taking one multiplicative derivative increases squared distance from one by at most four. -/
theorem phaseL2DistanceSq_derivative_one_le {G : Type*}
    [Fintype G] [Nonempty G] [AddCommGroup G]
    (ψ : G → Circle) (h : G) :
    phaseL2DistanceSq (multiplicativeDerivative h ψ) (fun _ => 1) ≤
      4 * phaseL2DistanceSq ψ (fun _ => 1) := by
  unfold phaseL2DistanceSq
  calc
    Probability.avg (fun x =>
        ‖((multiplicativeDerivative h ψ x : Circle) : ℂ) - (1 : ℂ)‖ ^ 2) ≤
        Probability.avg (fun x =>
          2 * ‖(ψ (x + h) : ℂ) - 1‖ ^ 2 + 2 * ‖(ψ x : ℂ) - 1‖ ^ 2) := by
      apply Probability.avg_le_avg
      intro x
      rw [show multiplicativeDerivative h ψ x = ψ (x + h) * (ψ x)⁻¹ by rfl]
      rw [norm_phase_mul_inv_sub_one]
      exact norm_sub_sq_le_two_sq_add_two_sq (ψ (x + h) : ℂ) (ψ x : ℂ) 1
    _ = 4 * Probability.avg (fun x => ‖(ψ x : ℂ) - 1‖ ^ 2) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
      have htranslate : Probability.avg (fun x => ‖(ψ (x + h) : ℂ) - 1‖ ^ 2) =
          Probability.avg (fun x => ‖(ψ x : ℂ) - 1‖ ^ 2) := by
        rw [show (fun x => ‖(ψ (x + h) : ℂ) - 1‖ ^ 2) =
            fun x => ‖(ψ ((Equiv.vaddConst h) x) : ℂ) - 1‖ ^ 2 by
          funext x
          simp [Equiv.vaddConst, add_comm]]
        exact Probability.avg_equiv (Equiv.vaddConst h) (fun x => ‖(ψ x : ℂ) - 1‖ ^ 2)
      rw [htranslate]
      ring

theorem norm_neg_phase_sub_one_sq_add_norm_phase_sub_one_sq (z : Circle) :
    ‖((-z : Circle) : ℂ) - 1‖ ^ 2 + ‖(z : ℂ) - 1‖ ^ 2 = 4 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hz : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    rw [Circle.norm_coe]
    norm_num
  simp [Complex.normSq_apply] at hz ⊢
  nlinarith

/-- A degree-one phase within squared distance `1/2` of one is constant. -/
theorem phaseDegreeAtMost_one_constant_of_close {G : Type*}
    [Fintype G] [Nonempty G] [AddCommGroup G] [Module F2 G]
    (ψ : G → Circle) (hdegree : PhaseDegreeAtMost 1 ψ)
    (hclose : phaseL2DistanceSq ψ (fun _ => 1) < (1 / 2 : ℝ)) :
    ∃ c : Circle, ψ = fun _ => c := by
  by_cases hconstant : ∀ x, ψ x = ψ 0
  · exact ⟨ψ 0, funext hconstant⟩
  · push Not at hconstant
    obtain ⟨h, hh⟩ := hconstant
    have hderivativeDegree : PhaseDegreeAtMost 0 (multiplicativeDerivative h ψ) := by
      exact hdegree.derivative h
    obtain ⟨c, hc⟩ :=
      (phaseDegreeAtMost_zero_iff_const (multiplicativeDerivative h ψ)).mp
        hderivativeDegree
    have hcne : c ≠ 1 := by
      intro hcOne
      have hvalue := congrFun hc 0
      change ψ (0 + h) * (ψ 0)⁻¹ = c at hvalue
      rw [zero_add, hcOne] at hvalue
      exact hh (mul_inv_eq_one.mp hvalue)
    have hself : h + h = 0 := by
      rw [← two_nsmul h]
      rw [← Nat.cast_smul_eq_nsmul F2]
      have hcast : ((2 : ℕ) : F2) = 0 := by decide
      rw [hcast, zero_smul]
    have hcSquare : c * c = 1 := by
      have hzero := congrFun hc 0
      have hshift := congrFun hc h
      change ψ (0 + h) * (ψ 0)⁻¹ = c at hzero
      change ψ (h + h) * (ψ h)⁻¹ = c at hshift
      rw [zero_add] at hzero
      rw [hself] at hshift
      calc
        c * c = (ψ h * (ψ 0)⁻¹) * (ψ 0 * (ψ h)⁻¹) :=
          congrArg₂ (· * ·) hzero.symm hshift.symm
        _ = 1 := by simp
    have hcNeg : c = -1 := by
      have hcSquareComplex : (c : ℂ) * (c : ℂ) = 1 := by
        exact congrArg Subtype.val hcSquare
      rcases mul_self_eq_one_iff.mp hcSquareComplex with hcOne | hcMinusOne
      · exfalso
        apply hcne
        apply Circle.coe_injective
        exact hcOne
      · apply Circle.coe_injective
        exact hcMinusOne
    have hshiftPhase : ∀ x, ψ (x + h) = -ψ x := by
      intro x
      have hvalue := congrFun hc x
      change ψ (x + h) * (ψ x)⁻¹ = c at hvalue
      calc
        ψ (x + h) = (ψ (x + h) * (ψ x)⁻¹) * ψ x := by simp
        _ = c * ψ x := by rw [hvalue]
        _ = -ψ x := by rw [hcNeg]; simp
    let distance : G → ℝ := fun x => ‖(ψ x : ℂ) - 1‖ ^ 2
    have htranslate : Probability.avg (fun x => distance (x + h)) = Probability.avg distance := by
      rw [show (fun x => distance (x + h)) =
          fun x => distance ((Equiv.vaddConst h) x) by
        funext x
        simp [Equiv.vaddConst, add_comm]]
      exact Probability.avg_equiv (Equiv.vaddConst h) distance
    have hsum : Probability.avg (fun x => distance (x + h) + distance x) = 4 := by
      rw [show (fun x => distance (x + h) + distance x) = fun _ => 4 by
        funext x
        unfold distance
        rw [hshiftPhase]
        exact norm_neg_phase_sub_one_sq_add_norm_phase_sub_one_sq (ψ x)]
      exact Probability.avg_const 4
    rw [Probability.avg_add, htranslate] at hsum
    have hdistance : phaseL2DistanceSq ψ (fun _ => 1) = 2 := by
      unfold phaseL2DistanceSq
      change Probability.avg distance = 2
      linarith
    rw [hdistance] at hclose
    norm_num at hclose

/-- Squared-distance threshold used by bounded-degree phase separation. -/
def phaseSeparationThresholdSq (d : ℕ) : ℝ :=
  2 / 4 ^ d

theorem phaseSeparationThresholdSq_pos (d : ℕ) :
    0 < phaseSeparationThresholdSq d := by
  unfold phaseSeparationThresholdSq
  positivity

theorem phaseSeparationThresholdSq_le_two (d : ℕ) :
    phaseSeparationThresholdSq d ≤ 2 := by
  unfold phaseSeparationThresholdSq
  have hpow : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have hpowPos : (0 : ℝ) < 4 ^ d := by positivity
  apply (div_le_iff₀ hpowPos).2
  nlinarith

theorem four_mul_phaseSeparationThresholdSq_succ (d : ℕ) :
    4 * phaseSeparationThresholdSq (d + 1) = phaseSeparationThresholdSq d := by
  unfold phaseSeparationThresholdSq
  rw [pow_succ]
  have hpow : (4 : ℝ) ^ d ≠ 0 := by positivity
  field_simp

theorem phaseSeparationThresholdSq_succ_le_half (d : ℕ) :
    phaseSeparationThresholdSq (d + 1) ≤ (1 / 2 : ℝ) := by
  unfold phaseSeparationThresholdSq
  rw [pow_succ]
  have hpow : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have hden : (0 : ℝ) < 4 ^ d * 4 := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith

/-- A degree-`d` phase within squared distance `phaseSeparationThresholdSq d` of the constant
`1` is constant, uniformly in the dimension. -/
theorem phaseDegreeAtMost_constant_of_close {G : Type*}
    [Fintype G] [Nonempty G] [AddCommGroup G] [Module F2 G] (d : ℕ)
    (ψ : G → Circle) (hdegree : PhaseDegreeAtMost d ψ)
    (hclose : phaseL2DistanceSq ψ (fun _ => 1) < phaseSeparationThresholdSq d) :
    ∃ c : Circle, ψ = fun _ => c := by
  induction d generalizing ψ with
  | zero =>
      exact (phaseDegreeAtMost_zero_iff_const ψ).mp hdegree
  | succ d ih =>
      have hdegreeSucc : PhaseDegreeAtMost (d + 1) ψ := by
        rw [← Nat.succ_eq_add_one]
        exact hdegree
      have hderivatives : ∀ h, ∃ c : Circle,
          multiplicativeDerivative h ψ = fun _ => c := by
        intro h
        apply ih (multiplicativeDerivative h ψ)
        · exact (phaseDegreeAtMost_succ_iff_derivatives d ψ).mp hdegreeSucc h
        · apply lt_of_le_of_lt (phaseL2DistanceSq_derivative_one_le ψ h)
          have hscaled := mul_lt_mul_of_pos_left hclose (by norm_num : (0 : ℝ) < 4)
          rw [four_mul_phaseSeparationThresholdSq_succ] at hscaled
          exact hscaled
      have hdegreeOne : PhaseDegreeAtMost 1 ψ := by
        apply (phaseDegreeAtMost_succ_iff_derivatives 0 ψ).2
        intro h
        exact (phaseDegreeAtMost_zero_iff_const (multiplicativeDerivative h ψ)).2
          (hderivatives h)
      apply phaseDegreeAtMost_one_constant_of_close ψ hdegreeOne
      exact lt_of_lt_of_le hclose (phaseSeparationThresholdSq_succ_le_half d)

/-- Two sufficiently close degree-`d` phases differ by one constant scalar. -/
theorem phaseDegreeAtMost_eq_const_mul_of_close {G : Type*}
    [Fintype G] [Nonempty G] [AddCommGroup G] [Module F2 G] (d : ℕ)
    (ψ φ : G → Circle)
    (hψ : PhaseDegreeAtMost d ψ) (hφ : PhaseDegreeAtMost d φ)
    (hclose : phaseL2DistanceSq φ ψ < phaseSeparationThresholdSq d) :
    ∃ c : Circle, φ = fun x => c * ψ x := by
  have hratioDegree : PhaseDegreeAtMost d (fun x => φ x * (ψ x)⁻¹) :=
    hφ.mul hψ.inv
  have hratioClose : phaseL2DistanceSq (fun x => φ x * (ψ x)⁻¹) (fun _ => 1) <
      phaseSeparationThresholdSq d := by
    rw [phaseL2DistanceSq_mul_inv_one]
    exact hclose
  obtain ⟨c, hc⟩ :=
    phaseDegreeAtMost_constant_of_close d (fun x => φ x * (ψ x)⁻¹)
      hratioDegree hratioClose
  refine ⟨c, ?_⟩
  funext x
  have hvalue := congrFun hc x
  calc
    φ x = (φ x * (ψ x)⁻¹) * ψ x := by simp
    _ = c * ψ x := by rw [hvalue]

/-- Degree-preserving model obtained by composing models for directions `a` and `b`. -/
def composedDerivativeModel {q : ℕ} (b : Fin q → F2)
    (ψa ψb : (Fin q → F2) → Circle) : (Fin q → F2) → Circle :=
  fun x => translatePhase b ψa x * ψb x

theorem phaseDegreeAtMost_composedDerivativeModel {q d : ℕ}
    (b : Fin q → F2) (ψa ψb : (Fin q → F2) → Circle)
    (hψa : PhaseDegreeAtMost d ψa) (hψb : PhaseDegreeAtMost d ψb) :
    PhaseDegreeAtMost d (composedDerivativeModel b ψa ψb) := by
  exact (hψa.translate b).mul hψb

/-- Composing two derivative models adds their squared errors with the product factor two. -/
theorem phaseL2DistanceSq_derivative_add_composed_le {q : ℕ}
    (f : (Fin q → F2) → Circle) (a b : Fin q → F2)
    (ψa ψb : (Fin q → F2) → Circle) :
    phaseL2DistanceSq (multiplicativeDerivative (a + b) f)
        (composedDerivativeModel b ψa ψb) ≤
      2 * phaseL2DistanceSq (multiplicativeDerivative a f) ψa +
        2 * phaseL2DistanceSq (multiplicativeDerivative b f) ψb := by
  rw [multiplicativeDerivative_add]
  change phaseL2DistanceSq
      (fun x => translatePhase b (multiplicativeDerivative a f) x *
        multiplicativeDerivative b f x)
      (fun x => translatePhase b ψa x * ψb x) ≤ _
  calc
    phaseL2DistanceSq
        (fun x => translatePhase b (multiplicativeDerivative a f) x *
          multiplicativeDerivative b f x)
        (fun x => translatePhase b ψa x * ψb x) ≤
      2 * phaseL2DistanceSq (translatePhase b (multiplicativeDerivative a f))
          (translatePhase b ψa) +
        2 * phaseL2DistanceSq (multiplicativeDerivative b f) ψb :=
      phaseL2DistanceSq_mul_le _ _ _ _
    _ = 2 * phaseL2DistanceSq (multiplicativeDerivative a f) ψa +
        2 * phaseL2DistanceSq (multiplicativeDerivative b f) ψb := by
      rw [phaseL2DistanceSq_translate]

/-- Models close to the same target below a quarter threshold differ by one scalar. -/
theorem phaseDegreeAtMost_eq_const_mul_of_common_approx {G : Type*}
    [Fintype G] [Nonempty G] [AddCommGroup G] [Module F2 G] (d : ℕ)
    (target ψ φ : G → Circle)
    (hψ : PhaseDegreeAtMost d ψ) (hφ : PhaseDegreeAtMost d φ)
    (hψclose : phaseL2DistanceSq target ψ < phaseSeparationThresholdSq d / 4)
    (hφclose : phaseL2DistanceSq target φ < phaseSeparationThresholdSq d / 4) :
    ∃ c : Circle, φ = fun x => c * ψ x := by
  apply phaseDegreeAtMost_eq_const_mul_of_close d ψ φ hψ hφ
  apply lt_of_le_of_lt (phaseL2DistanceSq_le_two_add_two φ target ψ)
  rw [phaseL2DistanceSq_comm φ target]
  have hthreshold := phaseSeparationThresholdSq_pos d
  nlinarith

/-- Gauge discrepancies of derivative models. If degree-`d` models `Q h` approximate the
derivatives of `f` within `ρ` and `16ρ` is below the separation threshold, then
`Q (h + k) = c h k · composedDerivativeModel k (Q h) (Q k)` for scalars `c h k` that satisfy
the `2`-cocycle identity and have squared distance less than `10ρ` from one. -/
theorem exists_close_scalar_cocycle_of_derivative_models {q d : ℕ}
    (f : (Fin q → F2) → Circle)
    (Q : (Fin q → F2) → (Fin q → F2) → Circle)
    (hdegree : ∀ h, PhaseDegreeAtMost d (Q h))
    (ρ : ℝ) (hρ : 0 < ρ)
    (happrox : ∀ h, phaseL2DistanceSq (multiplicativeDerivative h f) (Q h) < ρ)
    (hseparate : 16 * ρ < phaseSeparationThresholdSq d) :
    ∃ c : (Fin q → F2) → (Fin q → F2) → Circle,
      (∀ h k, Q (h + k) = fun x => c h k * composedDerivativeModel k (Q h) (Q k) x) ∧
      (∀ h k r, c h k * c (h + k) r = c k r * c h (k + r)) ∧
      (∀ h k, ‖(c h k : ℂ) - 1‖ ^ 2 < 10 * ρ) := by
  let modelProduct : (Fin q → F2) → (Fin q → F2) →
      (Fin q → F2) → Circle := fun h k => composedDerivativeModel k (Q h) (Q k)
  have hmodelDegree : ∀ h k, PhaseDegreeAtMost d (modelProduct h k) := by
    intro h k
    exact phaseDegreeAtMost_composedDerivativeModel k (Q h) (Q k)
      (hdegree h) (hdegree k)
  have hmodelApprox : ∀ h k,
      phaseL2DistanceSq (multiplicativeDerivative (h + k) f) (modelProduct h k) < 4 * ρ := by
    intro h k
    apply lt_of_le_of_lt
      (phaseL2DistanceSq_derivative_add_composed_le f h k (Q h) (Q k))
    nlinarith [happrox h, happrox k]
  have hscalarExists : ∀ h k, ∃ scalar : Circle,
      Q (h + k) = fun x => scalar * modelProduct h k x := by
    intro h k
    apply phaseDegreeAtMost_eq_const_mul_of_common_approx d
      (multiplicativeDerivative (h + k) f) (modelProduct h k) (Q (h + k))
      (hmodelDegree h k) (hdegree (h + k))
    · nlinarith [hmodelApprox h k]
    · nlinarith [happrox (h + k)]
  let c : (Fin q → F2) → (Fin q → F2) → Circle := fun h k =>
    Classical.choose (hscalarExists h k)
  have hc : ∀ h k,
      Q (h + k) = fun x => c h k * modelProduct h k x := by
    intro h k
    exact Classical.choose_spec (hscalarExists h k)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro h k
    exact hc h k
  · intro h k r
    have hleft := congrFun (hc (h + k) r) 0
    have hright := congrFun (hc h (k + r)) 0
    have hhk := congrFun (hc h k) r
    have hkr := congrFun (hc k r) 0
    unfold modelProduct composedDerivativeModel translatePhase at hleft hright hhk hkr
    simp only [zero_add] at hleft hright hkr
    rw [hhk] at hleft
    rw [hkr] at hright
    rw [add_assoc h k r] at hleft
    have hcomparison := hleft.symm.trans hright
    let base : Circle := Q h (k + r) * Q k r * Q r 0
    have hfactored : (c h k * c (h + k) r) * base =
        (c k r * c h (k + r)) * base := by
      simpa [base, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm]
        using hcomparison
    exact mul_right_cancel hfactored
  · intro h k
    have hdistance : phaseL2DistanceSq (Q (h + k)) (modelProduct h k) < 10 * ρ := by
      apply lt_of_le_of_lt
        (phaseL2DistanceSq_le_two_add_two (Q (h + k))
          (multiplicativeDerivative (h + k) f) (modelProduct h k))
      rw [phaseL2DistanceSq_comm (Q (h + k))
        (multiplicativeDerivative (h + k) f)]
      nlinarith [happrox (h + k), hmodelApprox h k]
    have hscalarDistance : ‖(c h k : ℂ) - 1‖ ^ 2 =
        phaseL2DistanceSq (Q (h + k)) (modelProduct h k) := by
      rw [hc h k]
      exact (phaseL2DistanceSq_const_mul_self (c h k) (modelProduct h k)).symm
    rw [hscalarDistance]
    exact hdistance

/-- Scalar gauge repair: under the hypotheses of
`exists_close_scalar_cocycle_of_derivative_models` there is a degree-`d` model family `Q'`
satisfying the translated cocycle identity exactly, with derivative error less than
`2ρ + 2(π/2 · √(10ρ))²`. -/
theorem exists_exact_cocyclic_derivative_models {q d : ℕ}
    (f : (Fin q → F2) → Circle)
    (Q : (Fin q → F2) → (Fin q → F2) → Circle)
    (hdegree : ∀ h, PhaseDegreeAtMost d (Q h))
    (ρ : ℝ) (hρ : 0 < ρ)
    (happrox : ∀ h, phaseL2DistanceSq (multiplicativeDerivative h f) (Q h) < ρ)
    (hseparate : 16 * ρ < phaseSeparationThresholdSq d) :
    ∃ Q' : (Fin q → F2) → (Fin q → F2) → Circle,
      (∀ h, PhaseDegreeAtMost d (Q' h)) ∧
      (∀ h k x, Q' (h + k) x = Q' h (x + k) * Q' k x) ∧
      (∀ h, phaseL2DistanceSq (multiplicativeDerivative h f) (Q' h) <
        2 * ρ + 2 * (Real.pi / 2 * √(10 * ρ)) ^ 2) := by
  obtain ⟨c, hc, hcocycle, hcclose⟩ :=
    exists_close_scalar_cocycle_of_derivative_models f Q hdegree ρ hρ happrox hseparate
  have hsemicircle : ∀ h k, ‖(c h k : ℂ) - 1‖ ^ 2 < 2 := by
    intro h k
    have hthresholdLe := phaseSeparationThresholdSq_le_two d
    nlinarith [hcclose h k]
  have hchord : ∀ h k, ‖(c h k : ℂ) - 1‖ ≤ √(10 * ρ) := by
    intro h k
    exact (Real.lt_sqrt_of_sq_lt (hcclose h k)).le
  obtain ⟨b, hbCoboundary, hbClose⟩ :=
    close_circle_twoCocycle_is_coboundary_quantitative c hcocycle
      (√(10 * ρ)) hsemicircle hchord
  let Q' : (Fin q → F2) → (Fin q → F2) → Circle :=
    circleGaugeCorrected Q b
  have hQScalar : ∀ h k x,
      Q (h + k) x = c h k * Q h (x + k) * Q k x := by
    intro h k x
    have hvalue := congrFun (hc h k) x
    simpa [composedDerivativeModel, translatePhase, mul_assoc] using hvalue
  have hQ'Cocycle : ∀ h k x, Q' (h + k) x = Q' h (x + k) * Q' k x := by
    exact circleGaugeCorrected_cocycle Q c b hQScalar hbCoboundary
  refine ⟨Q', ?_, hQ'Cocycle, ?_⟩
  · intro h
    unfold Q' circleGaugeCorrected
    exact phaseDegreeAtMost_const_mul (hdegree h) (b h)
  · intro h
    have hboundNonneg : 0 ≤ Real.pi / 2 * √(10 * ρ) := by positivity
    have hbSquare : ‖(b h : ℂ) - 1‖ ^ 2 ≤
        (Real.pi / 2 * √(10 * ρ)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hboundNonneg).2 (hbClose h)
    have hmodelShift : phaseL2DistanceSq (Q h) (Q' h) ≤
        (Real.pi / 2 * √(10 * ρ)) ^ 2 := by
      unfold Q' circleGaugeCorrected
      rw [phaseL2DistanceSq_comm]
      rw [phaseL2DistanceSq_const_mul_self]
      exact hbSquare
    apply lt_of_le_of_lt
      (phaseL2DistanceSq_le_two_add_two (multiplicativeDerivative h f) (Q h) (Q' h))
    nlinarith [happrox h]

/-- Integrate a derivative family by evaluating the direction-indexed phase at zero. -/
def integratedDerivativeFamily {q : ℕ}
    (Q : (Fin q → F2) → (Fin q → F2) → Circle) : (Fin q → F2) → Circle :=
  fun x => Q x 0

/-- An exact translated cocycle is the derivative family of its integrated phase. -/
theorem multiplicativeDerivative_integratedDerivativeFamily {q : ℕ}
    (Q : (Fin q → F2) → (Fin q → F2) → Circle)
    (hcocycle : ∀ h k x, Q (h + k) x = Q h (x + k) * Q k x) :
    ∀ h, multiplicativeDerivative h (integratedDerivativeFamily Q) = Q h := by
  intro h
  funext x
  change Q (x + h) 0 * (Q x 0)⁻¹ = Q h x
  rw [add_comm x h, hcocycle h x 0]
  simp

/-- Integrating degree-`d` derivative models produces a phase of degree at most `d+1`. -/
theorem phaseDegreeAtMost_integratedDerivativeFamily {q d : ℕ}
    (Q : (Fin q → F2) → (Fin q → F2) → Circle)
    (hdegree : ∀ h, PhaseDegreeAtMost d (Q h))
    (hcocycle : ∀ h k x, Q (h + k) x = Q h (x + k) * Q k x) :
    PhaseDegreeAtMost (d + 1) (integratedDerivativeFamily Q) := by
  apply (phaseDegreeAtMost_succ_iff_derivatives d (integratedDerivativeFamily Q)).2
  intro h
  rw [multiplicativeDerivative_integratedDerivativeFamily Q hcocycle h]
  exact hdegree h

/-- Uniformly almost-trivial first derivatives force closeness to one constant phase. -/
theorem exists_const_phase_of_derivatives_close_one {q : ℕ}
    (g : (Fin q → F2) → Circle) (ε : ℝ)
    (hderivatives : ∀ h,
      phaseL2DistanceSq (multiplicativeDerivative h g) (fun _ => 1) < ε) :
    ∃ c : Circle, phaseL2DistanceSq g (fun _ => c) < ε := by
  let pairDistance : (Fin q → F2) → (Fin q → F2) → ℝ := fun x h =>
    ‖(g (x + h) : ℂ) - (g x : ℂ)‖ ^ 2
  have hfiber : ∀ h, Probability.avg (fun x => pairDistance x h) < ε := by
    intro h
    have hderivative := hderivatives h
    unfold phaseL2DistanceSq at hderivative
    change Probability.avg (fun x =>
      ‖((multiplicativeDerivative h g x : Circle) : ℂ) - 1‖ ^ 2) < ε at hderivative
    rw [show (fun x =>
        ‖((multiplicativeDerivative h g x : Circle) : ℂ) - (1 : ℂ)‖ ^ 2) =
        fun x => pairDistance x h by
      funext x
      change ‖((g (x + h) * (g x)⁻¹ : Circle) : ℂ) - 1‖ ^ 2 =
        ‖(g (x + h) : ℂ) - (g x : ℂ)‖ ^ 2
      rw [norm_phase_mul_inv_sub_one]] at hderivative
    exact hderivative
  have havgDirections : Probability.avg (fun h => Probability.avg (fun x => pairDistance x h)) < ε :=
    Probability.avg_lt_of_forall_lt _ ε hfiber
  have havgBasepoints : Probability.avg (fun x => Probability.avg (fun h => pairDistance x h)) < ε := by
    rw [Probability.avg_avg_comm]
    exact havgDirections
  have hproduct : Probability.avg (fun input : (Fin q → F2) × (Fin q → F2) =>
      pairDistance input.1 input.2) < ε := by
    rw [Probability.avg_prod_eq_avg_avg]
    exact havgBasepoints
  obtain ⟨x₀, hx₀⟩ :=
    Probability.exists_avg_lt_of_avg_prod_lt pairDistance ε hproduct
  refine ⟨g x₀, ?_⟩
  unfold phaseL2DistanceSq
  rw [← Probability.avg_equiv (Equiv.vaddConst x₀)
    (fun y => ‖(g y : ℂ) - (g x₀ : ℂ)‖ ^ 2)]
  rw [show (fun h =>
      ‖(g ((Equiv.vaddConst x₀) h) : ℂ) - (g x₀ : ℂ)‖ ^ 2) =
      fun h => pairDistance x₀ h by
    funext h
    simp [pairDistance, Equiv.vaddConst, add_comm]]
  exact hx₀

/-- An exact cocyclic family uniformly approximating the derivatives integrates quantitatively. -/
theorem exists_phase_of_cocyclic_derivative_models {q d : ℕ}
    (f : (Fin q → F2) → Circle)
    (Q : (Fin q → F2) → (Fin q → F2) → Circle)
    (hdegree : ∀ h, PhaseDegreeAtMost d (Q h))
    (hcocycle : ∀ h k x, Q (h + k) x = Q h (x + k) * Q k x)
    (ε : ℝ)
    (happrox : ∀ h, phaseL2DistanceSq (multiplicativeDerivative h f) (Q h) < ε) :
    ∃ ψ : (Fin q → F2) → Circle,
      PhaseDegreeAtMost (d + 1) ψ ∧ phaseL2DistanceSq f ψ < ε := by
  let φ := integratedDerivativeFamily Q
  let residual : (Fin q → F2) → Circle := fun x => f x * (φ x)⁻¹
  have hφDegree : PhaseDegreeAtMost (d + 1) φ :=
    phaseDegreeAtMost_integratedDerivativeFamily Q hdegree hcocycle
  have hresidualDerivatives : ∀ h,
      phaseL2DistanceSq (multiplicativeDerivative h residual) (fun _ => 1) < ε := by
    intro h
    unfold residual
    rw [multiplicativeDerivative_mul, multiplicativeDerivative_inv]
    rw [multiplicativeDerivative_integratedDerivativeFamily Q hcocycle h]
    rw [phaseL2DistanceSq_mul_inv_one]
    exact happrox h
  obtain ⟨c, hc⟩ :=
    exists_const_phase_of_derivatives_close_one residual ε hresidualDerivatives
  refine ⟨fun x => c * φ x, phaseDegreeAtMost_const_mul hφDegree c, ?_⟩
  rw [show f = fun x => residual x * φ x by
    funext x
    simp [residual]]
  rw [phaseL2DistanceSq_mul_right]
  exact hc

/--
Mean squared failure of the `k`-dimensional alternating affine-cube identity on `F₂^q`.
-/
def gowersCubeDefectSq (k q : ℕ) (f : (Fin q → F2) → Circle) : ℝ :=
  Probability.avg (fun input : (Fin q → F2) × (Fin k → Fin q → F2) =>
    ‖((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ) - 1‖ ^ 2)

/-- Real correlation of the alternating `k`-cube product. -/
def gowersCubeCorrelationRe (k q : ℕ) (f : (Fin q → F2) → Circle) : ℝ :=
  Probability.avg (fun input : (Fin q → F2) × (Fin k → Fin q → F2) =>
    ((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ).re)

theorem gowersCubeDefectSq_eq_two_sub_two_mul_correlation
    (k q : ℕ) (f : (Fin q → F2) → Circle) :
    gowersCubeDefectSq k q f = 2 - 2 * gowersCubeCorrelationRe k q f := by
  unfold gowersCubeDefectSq gowersCubeCorrelationRe
  rw [show (fun input : (Fin q → F2) × (Fin k → Fin q → F2) =>
      ‖((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ) - 1‖ ^ 2) =
      fun input => 2 - 2 *
        ((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ).re by
    funext input
    exact norm_circle_sub_one_sq _]
  rw [Probability.avg_sub]
  rw [Probability.avg_const]
  rw [Probability.avg_mul_left]

theorem one_sub_half_mul_lt_gowersCubeCorrelationRe_of_defect_lt
    (k q : ℕ) (f : (Fin q → F2) → Circle) (δ : ℝ)
    (hdefect : gowersCubeDefectSq k q f < δ) :
    1 - δ / 2 < gowersCubeCorrelationRe k q f := by
  rw [gowersCubeDefectSq_eq_two_sub_two_mul_correlation] at hdefect
  linarith

theorem gowersCubeDefectSq_nonneg (k q : ℕ) (f : (Fin q → F2) → Circle) :
    0 ≤ gowersCubeDefectSq k q f := by
  unfold gowersCubeDefectSq
  apply Probability.avg_nonneg
  intro input
  positivity

/-- Exact degree-`d` phases have zero `(d+1)`-cube defect. -/
theorem gowersCubeDefectSq_eq_zero_of_phaseDegreeAtMost {d q : ℕ}
    (f : (Fin q → F2) → Circle) (hf : PhaseDegreeAtMost d f) :
    gowersCubeDefectSq (d + 1) q f = 0 := by
  unfold gowersCubeDefectSq
  rw [show (fun input : (Fin q → F2) × (Fin (d + 1) → Fin q → F2) =>
      ‖((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ) - 1‖ ^ 2) =
      fun _ => 0 by
    funext input
    rcases input with ⟨x, hs⟩
    have hlen : (List.ofFn hs).length = d + 1 := by simp
    rw [hf.affineCubeProduct_eq_one (List.ofFn hs) hlen x]
    norm_num]
  simp [Probability.avg]

/-- Vanishing `(d+1)`-cube defect forces the exact degree-`d` phase identity. -/
theorem phaseDegreeAtMost_of_gowersCubeDefectSq_eq_zero {d q : ℕ}
    (f : (Fin q → F2) → Circle) (hzero : gowersCubeDefectSq (d + 1) q f = 0) :
    PhaseDegreeAtMost d f := by
  have hall : ∀ input : (Fin q → F2) × (Fin (d + 1) → Fin q → F2),
      ‖((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ) - 1‖ ^ 2 = 0 := by
    apply (Probability.avg_eq_zero_iff_of_nonneg _ (fun input => by positivity)).mp
    exact hzero
  rw [phaseDegreeAtMost_iff_affineCubeProduct]
  intro hs hlen x
  let directions : Fin (d + 1) → Fin q → F2 := fun i =>
    hs.get (Fin.cast hlen.symm i)
  have hofFn : List.ofFn directions = hs := by
    rw [← List.ofFn_congr hlen hs.get]
    apply List.ext_get
    · simp
    · intro n hleft hright
      simp
  have hsquare := hall (x, directions)
  have hnorm : ‖((affineCubeProduct (List.ofFn directions) f x : Circle) : ℂ) - 1‖ = 0 :=
    sq_eq_zero_iff.mp hsquare
  have hcube : affineCubeProduct (List.ofFn directions) f x = 1 := by
    apply Circle.coe_injective
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  rw [hofFn] at hcube
  exact hcube

/-- Gowers cube defect satisfies the exact derivative recursion. -/
theorem gowersCubeDefectSq_succ (k q : ℕ) (f : (Fin q → F2) → Circle) :
    gowersCubeDefectSq (k + 1) q f =
      Probability.avg (fun h : Fin q → F2 =>
        gowersCubeDefectSq k q (multiplicativeDerivative h f)) := by
  let G := Fin q → F2
  let A : G → (Fin (k + 1) → G) → ℝ := fun x hs =>
    ‖((affineCubeProduct (List.ofFn hs) f x : Circle) : ℂ) - 1‖ ^ 2
  let B : G → G → (Fin k → G) → ℝ := fun h x hs =>
    ‖((affineCubeProduct (List.ofFn hs) (multiplicativeDerivative h f) x : Circle) : ℂ) - 1‖ ^ 2
  have hAB : ∀ h x hs, A x (Fin.cons h hs) = B h x hs := by
    intro h x hs
    unfold A B
    congr 2
    rw [← iteratedMultiplicativeDerivative_eq_affineCubeProduct]
    rw [← iteratedMultiplicativeDerivative_eq_affineCubeProduct]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      iteratedMultiplicativeDerivative]
  unfold gowersCubeDefectSq
  change Probability.avg (fun input : G × (Fin (k + 1) → G) => A input.1 input.2) =
    Probability.avg (fun h : G =>
      Probability.avg (fun input : G × (Fin k → G) => B h input.1 input.2))
  rw [Probability.avg_prod_eq_avg_avg]
  rw [show (fun x : G => Probability.avg (fun hs : Fin (k + 1) → G => A x hs)) =
      fun x => Probability.avg (fun pair : G × (Fin k → G) => A x (Fin.cons pair.1 pair.2)) by
    funext x
    exact (Probability.avg_equiv (Fin.consEquiv fun _ : Fin (k + 1) => G)
      (fun hs => A x hs)).symm]
  rw [show (fun x : G =>
      Probability.avg (fun pair : G × (Fin k → G) => A x (Fin.cons pair.1 pair.2))) =
      fun x => Probability.avg (fun h : G =>
        Probability.avg (fun hs : Fin k → G => A x (Fin.cons h hs))) by
    funext x
    exact Probability.avg_prod_eq_avg_avg (fun h hs => A x (Fin.cons h hs))]
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext h
  rw [Probability.avg_prod_eq_avg_avg]
  apply congrArg Probability.avg
  funext x
  apply congrArg Probability.avg
  funext hs
  exact hAB h x hs

/-- Markov control of the directions whose derivative has large lower-order cube defect. -/
theorem avg_badDerivative_le_cubeDefect_div (k q : ℕ)
    (f : (Fin q → F2) → Circle) (threshold : ℝ) (hthreshold : 0 < threshold) :
    Probability.avg (fun h : Fin q → F2 =>
      if threshold ≤ gowersCubeDefectSq k q (multiplicativeDerivative h f) then 1 else 0) ≤
      gowersCubeDefectSq (k + 1) q f / threshold := by
  rw [gowersCubeDefectSq_succ]
  exact Probability.avg_indicator_ge_le_div_avg _
    (fun h => gowersCubeDefectSq_nonneg k q (multiplicativeDerivative h f))
    threshold hthreshold

/-- If the Markov bound is below one half, every direction splits into two good directions. -/
theorem exists_add_goodDerivatives_of_cubeDefect_div_lt_half (k q : ℕ)
    (f : (Fin q → F2) → Circle) (threshold : ℝ) (hthreshold : 0 < threshold)
    (hsmall : gowersCubeDefectSq (k + 1) q f / threshold < (1 / 2 : ℝ)) :
    ∀ h : Fin q → F2, ∃ a b : Fin q → F2,
      gowersCubeDefectSq k q (multiplicativeDerivative a f) < threshold ∧
      gowersCubeDefectSq k q (multiplicativeDerivative b f) < threshold ∧
      a + b = h := by
  let bad : (Fin q → F2) → Prop := fun h =>
    threshold ≤ gowersCubeDefectSq k q (multiplicativeDerivative h f)
  let good : Finset (Fin q → F2) := Finset.univ.filter fun h => ¬bad h
  have havgBad : Probability.avg (fun h : Fin q → F2 => if bad h then 1 else 0) <
      (1 / 2 : ℝ) := by
    apply lt_of_le_of_lt (avg_badDerivative_le_cubeDefect_div k q f threshold hthreshold)
    exact hsmall
  have hgoodCard : Fintype.card (Fin q → F2) < 2 * good.card := by
    exact Probability.card_lt_two_mul_card_filter_not_of_avg_indicator_lt_half bad havgBad
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Probability.exists_add_of_card_lt_two_mul_card good hgoodCard h
  refine ⟨a, b, ?_, ?_, hab⟩
  · have haGood : ¬bad a := by
      exact (Finset.mem_filter.mp ha).2
    exact lt_of_not_ge haGood
  · have hbGood : ¬bad b := by
      exact (Finset.mem_filter.mp hb).2
    exact lt_of_not_ge hbGood

/-- Lower-order stability on good directions extends to a uniform model family on all directions. -/
theorem exists_uniform_derivative_models_of_lower_stability {q k d : ℕ}
    (f : (Fin q → F2) → Circle) (η ρ : ℝ) (hη : 0 < η)
    (hlower : ∀ g : (Fin q → F2) → Circle,
      gowersCubeDefectSq k q g < η →
        ∃ ψ : (Fin q → F2) → Circle,
          PhaseDegreeAtMost d ψ ∧ phaseL2DistanceSq g ψ < ρ)
    (hsmall : gowersCubeDefectSq (k + 1) q f / η < (1 / 2 : ℝ)) :
    ∃ Q : (Fin q → F2) → (Fin q → F2) → Circle,
      (∀ h, PhaseDegreeAtMost d (Q h)) ∧
      (∀ h, phaseL2DistanceSq (multiplicativeDerivative h f) (Q h) < 4 * ρ) := by
  have hdecomposition :=
    exists_add_goodDerivatives_of_cubeDefect_div_lt_half k q f η hη hsmall
  let a : (Fin q → F2) → (Fin q → F2) := fun h =>
    Classical.choose (hdecomposition h)
  have hafterA : ∀ h, ∃ b : Fin q → F2,
      gowersCubeDefectSq k q (multiplicativeDerivative (a h) f) < η ∧
      gowersCubeDefectSq k q (multiplicativeDerivative b f) < η ∧
      a h + b = h := by
    intro h
    exact Classical.choose_spec (hdecomposition h)
  let b : (Fin q → F2) → (Fin q → F2) := fun h =>
    Classical.choose (hafterA h)
  have hab : ∀ h,
      gowersCubeDefectSq k q (multiplicativeDerivative (a h) f) < η ∧
      gowersCubeDefectSq k q (multiplicativeDerivative (b h) f) < η ∧
      a h + b h = h := by
    intro h
    exact Classical.choose_spec (hafterA h)
  have hmodelAExists : ∀ h, ∃ ψ : (Fin q → F2) → Circle,
      PhaseDegreeAtMost d ψ ∧
      phaseL2DistanceSq (multiplicativeDerivative (a h) f) ψ < ρ := by
    intro h
    exact hlower (multiplicativeDerivative (a h) f) (hab h).1
  have hmodelBExists : ∀ h, ∃ ψ : (Fin q → F2) → Circle,
      PhaseDegreeAtMost d ψ ∧
      phaseL2DistanceSq (multiplicativeDerivative (b h) f) ψ < ρ := by
    intro h
    exact hlower (multiplicativeDerivative (b h) f) (hab h).2.1
  let ψa : (Fin q → F2) → (Fin q → F2) → Circle := fun h =>
    Classical.choose (hmodelAExists h)
  let ψb : (Fin q → F2) → (Fin q → F2) → Circle := fun h =>
    Classical.choose (hmodelBExists h)
  have hψa : ∀ h, PhaseDegreeAtMost d (ψa h) ∧
      phaseL2DistanceSq (multiplicativeDerivative (a h) f) (ψa h) < ρ := by
    intro h
    exact Classical.choose_spec (hmodelAExists h)
  have hψb : ∀ h, PhaseDegreeAtMost d (ψb h) ∧
      phaseL2DistanceSq (multiplicativeDerivative (b h) f) (ψb h) < ρ := by
    intro h
    exact Classical.choose_spec (hmodelBExists h)
  let Q : (Fin q → F2) → (Fin q → F2) → Circle := fun h =>
    composedDerivativeModel (b h) (ψa h) (ψb h)
  refine ⟨Q, ?_, ?_⟩
  · intro h
    exact phaseDegreeAtMost_composedDerivativeModel (b h) (ψa h) (ψb h)
      (hψa h).1 (hψb h).1
  · intro h
    have hbound := phaseL2DistanceSq_derivative_add_composed_le
      f (a h) (b h) (ψa h) (ψb h)
    rw [(hab h).2.2] at hbound
    apply lt_of_le_of_lt hbound
    nlinarith [(hψa h).2, (hψb h).2]

/-- The degree-zero case of dimension-free phase stability. -/
theorem dimensionFreePhaseStability_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (q : ℕ) (f : (Fin q → F2) → Circle),
        gowersCubeDefectSq 1 q f < η →
          ∃ ψ : (Fin q → F2) → Circle,
            PhaseDegreeAtMost 0 ψ ∧ phaseL2DistanceSq f ψ < ε := by
  refine ⟨ε, hε, ?_⟩
  intro q f hdefect
  let G := Fin q → F2
  let integrand : G → (Fin 1 → G) → ℝ := fun x hs =>
    ‖((affineCubeProduct (List.ofFn hs) f x : Circle) : ℂ) - 1‖ ^ 2
  have hproduct : Probability.avg (fun input : G × (Fin 1 → G) =>
      integrand input.1 input.2) < ε := by
    exact hdefect
  obtain ⟨x₀, hx₀⟩ := Probability.exists_avg_lt_of_avg_prod_lt integrand ε hproduct
  refine ⟨fun _ => f x₀, phaseDegreeAtMost_const 0 (f x₀), ?_⟩
  have hdirections : Probability.avg (fun h : G =>
      integrand x₀ ((Equiv.funUnique (Fin 1) G).symm h)) < ε := by
    rw [Probability.avg_equiv (Equiv.funUnique (Fin 1) G).symm]
    exact hx₀
  have htranslated : Probability.avg (fun h : G =>
      ‖(f (x₀ + h) : ℂ) - (f x₀ : ℂ)‖ ^ 2) < ε := by
    rw [show (fun h : G => ‖(f (x₀ + h) : ℂ) - (f x₀ : ℂ)‖ ^ 2) =
        fun h => integrand x₀ ((Equiv.funUnique (Fin 1) G).symm h) by
      funext h
      change ‖(f (x₀ + h) : ℂ) - (f x₀ : ℂ)‖ ^ 2 =
        ‖((affineCubeProduct
          (List.ofFn ((Equiv.funUnique (Fin 1) G).symm h)) f x₀ : Circle) : ℂ) - 1‖ ^ 2
      rw [show affineCubeProduct
          (List.ofFn ((Equiv.funUnique (Fin 1) G).symm h)) f x₀ =
          f (x₀ + h) * (f x₀)⁻¹ by
        simp [affineCubeProduct]]
      rw [norm_phase_mul_inv_sub_one]]
    exact hdirections
  unfold phaseL2DistanceSq
  rw [← Probability.avg_equiv (Equiv.vaddConst x₀)]
  rw [show (fun h : G =>
      ‖(f ((Equiv.vaddConst x₀) h) : ℂ) - (f x₀ : ℂ)‖ ^ 2) =
      fun h => ‖(f (x₀ + h) : ℂ) - (f x₀ : ℂ)‖ ^ 2 by
    funext h
    simp [Equiv.vaddConst, add_comm]]
  exact htranslated

/--
Dimension-free phase stability, in epsilon–delta form: for every `d` and `ε > 0` there is
`η > 0` such that, for every `q`, a phase `f` on `F₂^q` with `(d+1)`-cube defect below `η` is
within squared distance `ε` of a phase of degree at most `d`.

The proof is by induction on `d`: Markov control of the derivatives with large cube defect,
bounded-degree phase separation, scalar `2`-cocycle repair, and integration of the repaired
derivative models.
-/
theorem dimensionFreePhaseStability (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (q : ℕ) (f : (Fin q → F2) → Circle),
        gowersCubeDefectSq (d + 1) q f < η →
          ∃ ψ : (Fin q → F2) → Circle,
            PhaseDegreeAtMost d ψ ∧ phaseL2DistanceSq f ψ < ε := by
  induction d generalizing ε with
  | zero =>
      exact dimensionFreePhaseStability_zero ε hε
  | succ d ih =>
      let C : ℝ := 8 + 20 * Real.pi ^ 2
      have hC : 0 < C := by
        unfold C
        positivity
      let ρ₀ : ℝ := min (ε / (2 * C)) (phaseSeparationThresholdSq d / 128)
      have hρ₀ : 0 < ρ₀ := by
        unfold ρ₀
        apply lt_min
        · exact div_pos hε (mul_pos (by norm_num) hC)
        · exact div_pos (phaseSeparationThresholdSq_pos d) (by norm_num)
      have hρ₀Epsilon : ρ₀ ≤ ε / (2 * C) := by
        unfold ρ₀
        exact min_le_left _ _
      have hρ₀Separation : ρ₀ ≤ phaseSeparationThresholdSq d / 128 := by
        unfold ρ₀
        exact min_le_right _ _
      have hrepairError :
          2 * (4 * ρ₀) + 2 * (Real.pi / 2 * √(10 * (4 * ρ₀))) ^ 2 < ε := by
        have hsqrt : (√(10 * (4 * ρ₀))) ^ 2 = 10 * (4 * ρ₀) := by
          rw [Real.sq_sqrt]
          positivity
        have hscaled := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp hρ₀Epsilon
        rw [mul_pow, hsqrt]
        unfold C at hscaled
        nlinarith [Real.pi_pos, sq_nonneg Real.pi]
      have hrepairSeparation : 16 * (4 * ρ₀) < phaseSeparationThresholdSq d := by
        have hscaled := (le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mp hρ₀Separation
        have hthresholdPos := phaseSeparationThresholdSq_pos d
        nlinarith
      obtain ⟨η, hη, hlower⟩ := ih ρ₀ hρ₀
      refine ⟨η / 4, div_pos hη (by norm_num), ?_⟩
      intro q f hdefect
      have hgoodDirections : gowersCubeDefectSq (d + 1 + 1) q f / η <
          (1 / 2 : ℝ) := by
        apply (div_lt_iff₀ hη).2
        nlinarith
      obtain ⟨Q, hQDegree, hQApprox⟩ :=
        exists_uniform_derivative_models_of_lower_stability
          (q := q) (k := d + 1) (d := d) f η ρ₀ hη
          (fun g hg => hlower q g hg) hgoodDirections
      obtain ⟨Q', hQ'Degree, hQ'Cocycle, hQ'Approx⟩ :=
        exists_exact_cocyclic_derivative_models f Q hQDegree (4 * ρ₀)
          (mul_pos (by norm_num) hρ₀) hQApprox hrepairSeparation
      obtain ⟨ψ, hψDegree, hψApprox⟩ :=
        exists_phase_of_cocyclic_derivative_models f Q' hQ'Degree hQ'Cocycle
          (2 * (4 * ρ₀) + 2 * (Real.pi / 2 * √(10 * (4 * ρ₀))) ^ 2) hQ'Approx
      refine ⟨ψ, ?_, hψApprox.trans hrepairError⟩
      exact hψDegree

end
end Grassmann.BilinearForms
