import Invariance.FKMW.PolySplit.L2Identity
import Boolean.Cube.Character
open Finset

/-!
# The stage `L²` norm equals a cube `L²` norm at `p = 1/2`

For a multilinear polynomial `q` and any stage `s` (the hybrid vector `replaceOn X Y s`, Gaussian
on `s` and standardized uniform bits elsewhere), the second moment of `q` at stage `s` equals
`cubeL2Sq` of `evalOnStdBoolHalf q`, the function obtained by evaluating `q` on standardized
uniform bits. Both sides equal `∑_S q.coeff S ²`: the cube side by Parseval, since
`cubeCharacter n p S x = ∏ i∈S stdBool p (x i)`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-! ### Cube-side: evaluation on standardized bits -/

/-- The function `x ↦ q((stdBool (1/2) (x i))ᵢ)` on the cube: `q` evaluated on standardized
uniform bits. -/
noncomputable def evalOnStdBoolHalf (q : MultilinearPoly n) : (Fin n → Bool) → ℝ :=
  fun x => q.eval (fun i => stdBool (1 / 2 : ℝ) (x i))

lemma evalOnStdBoolHalf_eq_sum_coeff_mul_cubeCharacter (q : MultilinearPoly n) (x : Fin n → Bool) :
    evalOnStdBoolHalf (n := n) q x =
      ∑ S : Finset (Fin n), q.coeff S * MultilinearPoly.cubeCharacter n (1 / 2 : ℝ) S x := by
  classical
  simp [evalOnStdBoolHalf, MultilinearPoly.eval, MultilinearPoly.cubeCharacter, stdBool]

lemma cubeL2Sq_evalOnStdBoolHalf_eq_sum_coeff_sq (q : MultilinearPoly n) :
    cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q)
      =
    ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) := by
  classical
  have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hp_lt_one : (1 / 2 : ℝ) < 1 := by norm_num
  have hexp :
      (fun x => evalOnStdBoolHalf (n := n) q x) =
        fun x => ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
          q.coeff S * MultilinearPoly.cubeCharacter n (1 / 2 : ℝ) S x := by
    funext x
    simp [evalOnStdBoolHalf_eq_sum_coeff_mul_cubeCharacter (n := n) (q := q) (x := x)]
  have hparseval :=
    MultilinearPoly.cubeL2Sq_sum_cubeCharacter n (1 / 2 : ℝ) hp_pos hp_lt_one
      (Finset.univ : Finset (Finset (Fin n))) (fun S : Finset (Fin n) => q.coeff S)
  simpa [hexp, pow_two] using hparseval

/-! ### The stage `L²` identity at `p = 1/2` -/

/-- For every stage `s`, `∫ |q(replaceOn X Y s)|² = cubeL2Sq n (1/2) (evalOnStdBoolHalf q)` at
`p = 1/2`. -/
lemma integral_eval_abs_pow_two_replaceOn_half_eq_cubeL2Sq_evalOnStdBoolHalf
    (q : MultilinearPoly n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q) := by
  classical
  have habs2_stage :
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp
  have hcub :
      cubeL2Sq n (1 / 2 : ℝ) (evalOnStdBoolHalf (n := n) q)
        =
      ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) :=
    cubeL2Sq_evalOnStdBoolHalf_eq_sum_coeff_sq (n := n) q
  have hstage :
      (∫ ω : Ω n,
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) :=
    integral_eval_sq_replaceOn_half_eq_sum_coeff_sq (n := n) q s
  rw [habs2_stage, hstage, hcub]

end CubeGaussian

end

end Invariance.FKMW
