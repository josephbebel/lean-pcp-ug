import Invariance.MOO.FiniteLp
import Boolean.Hypercontractivity.Gross
import Boolean.Hypercontractivity.OneBit
import Mathlib.Tactic

/-!
# Bonami–Beckner inequality for a Rademacher variable

The Bonami–Beckner theorem, as stated in Section 3.2 of Mossel–O'Donnell–Oleszkiewicz (MOO),
"Noise stability of functions with low influences: invariance and optimality", says that a
symmetric Rademacher variable is `(2,q,(q-1)^(-1/2))`-hypercontractive. Appendix A of MOO uses
it in affine form, with a fixed real coefficient, to prove the bounded-moment proposition.

This file defines the two-point probability space, proves the elementary moment identities,
and proves the affine Rademacher form of the theorem (`rademacher_affine_bonami`).
-/

namespace Invariance.MOO
section


open scoped BigOperators
open Probability

noncomputable section

/-- A concrete universe choice for the one-bit cube index. -/
abbrev OneBitIndex : Type := PUnit

/-- The one-bit Boolean cube, with universe fixed to avoid polymorphic `PUnit` ambiguity. -/
abbrev OneBitCube : Type := Boolean.Cube.Ω OneBitIndex

/-- Uniform probability mass on the two-point Boolean space. -/
def uniformBoolMass : FiniteProbabilityMass Bool where
  weight _ := 1 / 2
  nonneg _ := by norm_num
  total := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by
      ext b
      cases b <;> simp
    rw [huniv]
    norm_num

/-- The symmetric Rademacher variable on `Bool`. -/
def rademacher (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] lemma rademacher_true : rademacher true = 1 := by
  simp [rademacher]

@[simp] lemma rademacher_false : rademacher false = -1 := by
  simp [rademacher]

@[simp] lemma rademacher_sq (b : Bool) :
    rademacher b ^ (2 : ℕ) = 1 := by
  cases b <;> norm_num [rademacher]

/-- Expectation under the uniform two-point mass. -/
theorem uniformBoolMass_avg (f : Bool → ℝ) :
    uniformBoolMass.avg f = (f false + f true) / 2 := by
  unfold uniformBoolMass FiniteProbabilityMass.avg
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [huniv]
  simp
  ring

@[simp] theorem uniformBoolMass_avg_rademacher :
    uniformBoolMass.avg rademacher = 0 := by
  rw [uniformBoolMass_avg]
  norm_num

@[simp] theorem uniformBoolMass_secondMoment_rademacher :
    uniformBoolMass.secondMoment rademacher = 1 := by
  unfold FiniteProbabilityMass.secondMoment
  rw [uniformBoolMass_avg]
  norm_num

/-- Rademacher as a function on the one-coordinate Boolean cube. -/
def cubeRademacher (x : OneBitCube) : ℝ :=
  rademacher (x PUnit.unit)

@[simp] lemma cubeRademacher_true :
    cubeRademacher Boolean.Cube.xT = 1 := by
  simp [cubeRademacher, Boolean.Cube.xT]

@[simp] lemma cubeRademacher_false :
    cubeRademacher Boolean.Cube.xF = -1 := by
  simp [cubeRademacher, Boolean.Cube.xF]

/-- The cube noise operator scales the one-coordinate Rademacher variable. -/
theorem cubeTρ_affine_rademacher (ρ a b : ℝ) :
    Boolean.Cube.Tρ (ι := OneBitIndex) ρ (fun x : OneBitCube => a + b * cubeRademacher x)
      = fun x : OneBitCube => a + ρ * b * cubeRademacher x := by
  ext x
  cases hx : x PUnit.unit
  · simp [Boolean.Cube.Tρ, Boolean.Cube.Tρ_coord, Boolean.Cube.flipAt, cubeRademacher, rademacher, hx]
    ring
  · simp [Boolean.Cube.Tρ, Boolean.Cube.Tρ_coord, Boolean.Cube.flipAt, cubeRademacher, rademacher, hx]
    ring

/-- The exponent paired with noise parameter `eta` in the Gross curve. -/
def rademacherBonamiQ (eta : ℝ) : ℝ :=
  1 + eta⁻¹ ^ (2 : ℕ)

/--
If `eta <= x^{-1/2}` with `x, eta > 0`, then `x <= eta^{-2}`.

This is the exponent comparison needed to pass from the Gross endpoint
`1 + eta^{-2}` down to an arbitrary `q`.
-/
lemma le_inv_sq_of_le_rpow_neg_half
    {x eta : ℝ} (hx : 0 < x) (heta_pos : 0 < eta)
    (heta : eta ≤ x ^ (-(1 / 2 : ℝ))) :
    x ≤ eta⁻¹ ^ (2 : ℕ) := by
  have hc_pos : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
  have hinv :
      (x ^ (-(1 / 2 : ℝ)))⁻¹ ≤ eta⁻¹ :=
    (inv_le_inv₀ hc_pos heta_pos).2 heta
  have hc_inv :
      (x ^ (-(1 / 2 : ℝ)))⁻¹ = x ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_neg hx.le]
    simp
  rw [hc_inv] at hinv
  have hsqrt_le : x ^ ((1 : ℝ) / 2) ≤ eta⁻¹ := by
    exact hinv
  have hsq :
      (x ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (eta⁻¹) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hsqrt_le 2
  have hsqrt_sq :
      (x ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = x := by
    simpa [one_div] using
      (Real.rpow_inv_natCast_pow hx.le (by norm_num : (2 : ℕ) ≠ 0))
  rwa [hsqrt_sq] at hsq

lemma eta_le_one_of_eta_le_bonami_bound
    {q eta : ℝ} (hq : 2 ≤ q)
    (heta : eta ≤ (q - 1) ^ (-(1 / 2 : ℝ))) :
    eta ≤ 1 := by
  have hx : 1 ≤ q - 1 := by linarith
  have hbound : (q - 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  exact heta.trans hbound

lemma q_le_rademacherBonamiQ_of_eta_le_bonami_bound
    {q eta : ℝ} (hq : 2 ≤ q) (heta_pos : 0 < eta)
    (heta : eta ≤ (q - 1) ^ (-(1 / 2 : ℝ))) :
    q ≤ rademacherBonamiQ eta := by
  have hx : 0 < q - 1 := by linarith
  have hle :
      q - 1 ≤ eta⁻¹ ^ (2 : ℕ) :=
    le_inv_sq_of_le_rpow_neg_half (x := q - 1) hx heta_pos heta
  unfold rademacherBonamiQ
  linarith

/-- Averages over `Bool` agree with averages over the one-coordinate cube. -/
theorem cube_avg_eq_uniformBoolMass_avg (F : Bool → ℝ) :
    Boolean.Cube.avg (fun x : OneBitCube => F (x PUnit.unit))
      = uniformBoolMass.avg F := by
  rw [Boolean.Cube.avg_onebit, uniformBoolMass_avg]
  simp [Boolean.Cube.xT, Boolean.Cube.xF]
  ring

/-- The `Bool` `L^q` norm as a one-coordinate cube average. -/
theorem lpNormReal_uniformBoolMass_eq_cube_avg (q : ℝ) (F : Bool → ℝ) :
    lpNormReal uniformBoolMass q F
      = (Boolean.Cube.avg (fun x : OneBitCube => |F (x PUnit.unit)| ^ q)) ^ q⁻¹ := by
  unfold lpNormReal lpMomentReal
  rw [← cube_avg_eq_uniformBoolMass_avg]
  rfl

/-- The `Bool` `L^2` norm as a one-coordinate cube average. -/
theorem l2Norm_uniformBoolMass_eq_cube_avg (F : Bool → ℝ) :
    l2Norm uniformBoolMass F
      = (Boolean.Cube.avg (fun x : OneBitCube => |F (x PUnit.unit)| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
  rw [← lpNormReal_two_eq_l2Norm]
  rw [lpNormReal_uniformBoolMass_eq_cube_avg]
  norm_num

/--
The exact second moment of an affine Rademacher function:
`E (a + b epsilon)^2 = a^2 + b^2`.
-/
theorem uniformBoolMass_secondMoment_affine_rademacher (a b : ℝ) :
    uniformBoolMass.secondMoment (fun ε : Bool => a + b * rademacher ε)
      = a ^ (2 : ℕ) + b ^ (2 : ℕ) := by
  unfold FiniteProbabilityMass.secondMoment
  rw [uniformBoolMass_avg]
  norm_num [pow_two]
  ring

theorem l2Norm_uniformBoolMass_affine_rademacher (a b : ℝ) :
    l2Norm uniformBoolMass (fun ε : Bool => a + b * rademacher ε)
      = Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ)) := by
  unfold l2Norm
  rw [uniformBoolMass_secondMoment_affine_rademacher]

lemma abs_le_l2Norm_affine_rademacher (a b : ℝ) :
    |a| ≤ l2Norm uniformBoolMass (fun ε : Bool => a + b * rademacher ε) := by
  unfold l2Norm
  rw [uniformBoolMass_secondMoment_affine_rademacher]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  nlinarith [sq_nonneg b]

/--
The exact real-`q` moment of an affine Rademacher function.

This is the algebraic two-point expression used in the sharp Rademacher
Bonami-Beckner inequality.
-/
theorem lpMomentReal_affine_rademacher (q a b : ℝ) :
    lpMomentReal uniformBoolMass q (fun ε : Bool => a + b * rademacher ε)
      = (|a - b| ^ q + |a + b| ^ q) / 2 := by
  unfold lpMomentReal
  rw [uniformBoolMass_avg]
  norm_num
  ring_nf

/--
Gross hypercontractivity specialized to one Rademacher coordinate.

For `0 < eta <= 1`, the Boolean noise operator with parameter `eta` maps
`L^2` to `L^(1 + eta^{-2})`.
-/
theorem rademacher_affine_bonami_at_eta
    {eta : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) :
    ScalarAffineHypercontractive2qReal
      uniformBoolMass (rademacherBonamiQ eta) eta rademacher := by
  intro a b
  let t : ℝ := -Real.log eta
  have ht : 0 ≤ t := by
    dsimp [t]
    exact neg_nonneg.mpr (Real.log_nonpos heta_pos.le heta_le_one)
  have h_exp_neg_t : Real.exp (-t) = eta := by
    dsimp [t]
    simp [Real.exp_log heta_pos]
  have h_exp_t : Real.exp t = eta⁻¹ := by
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log heta_pos]
  have hq : Boolean.Cube.grossQ t = rademacherBonamiQ eta := by
    unfold Boolean.Cube.grossQ rademacherBonamiQ
    have h_exp_two :
        Real.exp (2 * t) = eta⁻¹ ^ (2 : ℕ) := by
      calc
        Real.exp (2 * t) = (Real.exp t) ^ (2 : ℕ) := by
          simpa [two_mul] using (Real.exp_natCast_mul 2 t)
        _ = eta⁻¹ ^ (2 : ℕ) := by rw [h_exp_t]
    rw [h_exp_two]
  let f : OneBitCube → ℝ := fun x => a + b * cubeRademacher x
  have hgross :=
    Boolean.Cube.cubeSemigroup_hypercontractive (ι := OneBitIndex) t ht f
  have hsemigroup :
      Boolean.Cube.cubeSemigroup (ι := OneBitIndex) t f =
        fun x : OneBitCube => a + eta * b * cubeRademacher x := by
    ext x
    rw [Boolean.Cube.cubeSemigroup_apply_eq_Tρ]
    rw [h_exp_neg_t]
    simpa [f] using congrFun (cubeTρ_affine_rademacher eta a b) x
  have hleft :
      (Boolean.Cube.avg
          (fun x : OneBitCube =>
            |Boolean.Cube.cubeSemigroup (ι := OneBitIndex) t f x| ^ Boolean.Cube.grossQ t))
          ^ (1 / Boolean.Cube.grossQ t)
        =
      lpNormReal uniformBoolMass (rademacherBonamiQ eta)
        (fun ε : Bool => a + eta * b * rademacher ε) := by
    rw [hsemigroup, hq]
    rw [lpNormReal_uniformBoolMass_eq_cube_avg]
    simp [cubeRademacher, one_div]
  have hright :
      (Boolean.Cube.avg (fun x : OneBitCube => |f x| ^ (2 : ℝ))) ^ ((1 : ℝ) / 2)
        =
      l2Norm uniformBoolMass (fun ε : Bool => a + b * rademacher ε) := by
    rw [l2Norm_uniformBoolMass_eq_cube_avg]
    simp [f, cubeRademacher]
  rw [hleft, hright] at hgross
  exact hgross

/--
The Bonami–Beckner theorem for the symmetric Rademacher variable, in the affine finite form used
in MOO's Appendix A to prove the bounded-moment proposition: for `2 ≤ q` and
`0 ≤ eta ≤ (q-1)^(-1/2)`, `‖a + eta b ε‖_q ≤ ‖a + b ε‖_2` for all real `a, b`.

For positive `eta`, the proof applies `rademacher_affine_bonami_at_eta`
and monotonicity in the norm exponent. At `eta = 0`, it bounds the constant
term by the affine function's `L²` norm.
-/
theorem rademacher_affine_bonami
    {q eta : ℝ}
    (hq : 2 ≤ q)
    (heta0 : 0 ≤ eta)
    (heta : eta ≤ (q - 1) ^ (-(1 / 2 : ℝ))) :
    ScalarAffineHypercontractive2qReal uniformBoolMass q eta rademacher := by
  have hq_pos : 0 < q := by linarith
  by_cases heta_eq : eta = 0
  · intro a b
    rw [heta_eq]
    calc
      lpNormReal uniformBoolMass q
          (fun ε : Bool => a + 0 * b * rademacher ε)
          = |a| := by
            simpa using lpNormReal_const uniformBoolMass hq_pos a
      _ ≤ l2Norm uniformBoolMass (fun ε : Bool => a + b * rademacher ε) :=
            abs_le_l2Norm_affine_rademacher a b
  · have heta_pos : 0 < eta := lt_of_le_of_ne heta0 (Ne.symm heta_eq)
    have heta_le_one : eta ≤ 1 :=
      eta_le_one_of_eta_le_bonami_bound hq heta
    have hq_le : q ≤ rademacherBonamiQ eta :=
      q_le_rademacherBonamiQ_of_eta_le_bonami_bound hq heta_pos heta
    have hbonami :=
      rademacher_affine_bonami_at_eta heta_pos heta_le_one
    intro a b
    exact
      (lpNormReal_mono_exponent uniformBoolMass
        (fun ε : Bool => a + eta * b * rademacher ε) hq_pos hq_le).trans
        (hbonami a b)

end

end
end Invariance.MOO
