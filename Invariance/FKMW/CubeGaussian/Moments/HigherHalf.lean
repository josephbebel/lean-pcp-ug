import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Invariance.FKMW.CubeGaussian.Moments.Basic
open Finset

/-!
# Third and fourth coordinate moments at `p = 1/2`

At `p = 1/2` the standardized Bernoulli variable `stdBool (1/2)` is a Rademacher sign, so
`stdBool³ = stdBool` and `stdBool⁴ = 1`. Consequently, in the hybrid
`replaceOn (X n (1/2)) (Y n) s` on `Ω n`:
* for `k ∉ s`, coordinate `k` is Rademacher, with third moment `0` and fourth moment `1`;
* in `replaceOn … (insert k s)`, coordinate `k` is Gaussian, with third moment `0` and fourth
  moment `3`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

lemma stdBool_half_pow_three_eq_self (b : Bool) :
    (stdBool (1 / 2 : ℝ) b) ^ (3 : ℕ) = stdBool (1 / 2 : ℝ) b := by
  cases b
  · norm_num [stdBool]
  · norm_num [stdBool]

lemma stdBool_half_pow_four_eq_one (b : Bool) :
    (stdBool (1 / 2 : ℝ) b) ^ (4 : ℕ) = 1 := by
  cases b
  · norm_num [stdBool]
  · norm_num [stdBool]

lemma integral_stdBool_half_pow_three_eq_zero :
    ∫ b : Bool, (stdBool (1 / 2 : ℝ) b) ^ (3 : ℕ)
      ∂(CubeMeasure.bernoulliBool (1 / 2 : ℝ)) = 0 := by
  calc
    (∫ b : Bool, (stdBool (1 / 2 : ℝ) b) ^ (3 : ℕ)
        ∂(CubeMeasure.bernoulliBool (1 / 2 : ℝ)))
      =
        (∫ b : Bool, stdBool (1 / 2 : ℝ) b
          ∂(CubeMeasure.bernoulliBool (1 / 2 : ℝ))) := by
            refine integral_congr_ae ?_
            filter_upwards with b
            cases b <;> norm_num [stdBool]
    _ = 0 := by
          simpa using
            (integral_stdBool_eq_zero (p0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

lemma integral_stdBool_half_pow_four_eq_one :
    ∫ b : Bool, (stdBool (1 / 2 : ℝ) b) ^ (4 : ℕ)
      ∂(CubeMeasure.bernoulliBool (1 / 2 : ℝ)) = 1 := by
  calc
    (∫ b : Bool, (stdBool (1 / 2 : ℝ) b) ^ (4 : ℕ)
        ∂(CubeMeasure.bernoulliBool (1 / 2 : ℝ)))
      =
        (∫ b : Bool, (stdBool (1 / 2 : ℝ) b) ^ (2 : ℕ)
          ∂(CubeMeasure.bernoulliBool (1 / 2 : ℝ))) := by
            refine integral_congr_ae ?_
            filter_upwards with b
            cases b <;> norm_num [stdBool]
    _ = 1 := by
          simpa using
            (integral_stdBool_sq_eq_one (p0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

lemma integral_replaceOn_pow_three_eq_zero_of_not_mem_half
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (3 : ℕ)
      ∂(μ (n := n) (1 / 2 : ℝ)) = 0 := by
  have hpow :
      (fun ω : Ω n =>
          (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (3 : ℕ))
        =
      (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) := by
    funext ω
    have hs : (stdBool (1 / 2 : ℝ) ((ω k).1)) ^ (3 : ℕ) = stdBool (1 / 2 : ℝ) ((ω k).1) :=
      stdBool_half_pow_three_eq_self ((ω k).1)
    simpa [LindebergTelescope.replaceOn, hk, X] using hs
  rw [hpow]
  simpa using
    (integral_replaceOn_eq_zero_of_not_mem (n := n) (p0 := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) s k hk)

lemma integral_replaceOn_pow_four_eq_one_of_not_mem_half
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
      ∂(μ (n := n) (1 / 2 : ℝ)) = 1 := by
  have hpow :
      (fun ω : Ω n =>
          (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ))
        =
      (fun ω : Ω n =>
          (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (2 : ℕ)) := by
    funext ω
    have hs : (stdBool (1 / 2 : ℝ) ((ω k).1)) ^ (4 : ℕ) = (stdBool (1 / 2 : ℝ) ((ω k).1)) ^ (2 : ℕ) := by
      cases (ω k).1 <;> norm_num [stdBool]
    simpa [LindebergTelescope.replaceOn, hk, X] using hs
  rw [hpow]
  simpa using
    (integral_replaceOn_sq_eq_one_of_not_mem (n := n) (p0 := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) s k hk)

lemma integral_replaceOn_insert_pow_three_eq_zero_half
    (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) (insert k s) k ω) ^ (3 : ℕ)
      ∂(μ (n := n) (1 / 2 : ℝ)) = 0 := by
  have hk_mem : k ∈ insert k s := by simp
  calc
    (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) (insert k s) k ω) ^ (3 : ℕ)
          ∂(μ (n := n) (1 / 2 : ℝ)))
      =
        (∫ ω : Ω n, (Y n k ω) ^ (3 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) := by
            simp [LindebergTelescope.replaceOn, hk_mem]
    _ = (∫ ω : Ω n, ((ω k).2) ^ (3 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) := by
          simp [Y]
    _ = 0 := by
          simpa using
            (integral_gaussCoord_pow_three_eq_zero (n := n) (p0 := (1 / 2 : ℝ))
              (by norm_num) (by norm_num) k)

lemma integral_replaceOn_insert_pow_four_eq_three_half
    (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) (insert k s) k ω) ^ (4 : ℕ)
      ∂(μ (n := n) (1 / 2 : ℝ)) = 3 := by
  have hk_mem : k ∈ insert k s := by simp
  calc
    (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) (insert k s) k ω) ^ (4 : ℕ)
          ∂(μ (n := n) (1 / 2 : ℝ)))
      =
        (∫ ω : Ω n, (Y n k ω) ^ (4 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) := by
            simp [LindebergTelescope.replaceOn, hk_mem]
    _ = (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) := by
          simp [Y]
    _ = 3 := by
          simpa using
            (integral_gaussCoord_pow_four_eq_three (n := n) (p0 := (1 / 2 : ℝ))
              (by norm_num) (by norm_num) k)

end CubeGaussian

end
