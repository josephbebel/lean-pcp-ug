import Boolean.Cube.Influence
import Boolean.Cube.MonomialCoeff

/-!
# Cube influences are invariant under adding constants

Adding a constant to a cube function changes only its Fourier coefficient on `∅`, so cube
influences `cubeInfluenceBool` are unchanged by adding or subtracting a constant.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real

namespace MultilinearPoly
open Boolean.MultilinearPoly

noncomputable section

lemma cubeFourierCoeff_const_eq_zero_of_mem {n : ℕ} {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    {i : Fin n} {S : Finset (Fin n)} (hiS : i ∈ S) (c : ℝ) :
    cubeFourierCoeff n p (fun _x : Fin n → Bool => c) S = 0 := by
  classical
  -- If `i ∈ S` then `S ≠ ∅`, so the constant term has zero Fourier coefficient on `S`.
  have hS_ne : S ≠ (∅ : Finset (Fin n)) := by
    intro hS0
    have : i ∈ (∅ : Finset (Fin n)) := by simp [hS0] at hiS
    simp at this
  -- Write the constant function as `c * monomialBool n ∅`.
  have hconst :
      (fun _x : Fin n → Bool => c) = fun x : Fin n → Bool => c * monomialBool n (∅ : Finset (Fin n)) x := by
    funext x
    simp [monomialBool]
  -- Then use linearity of `cubeFourierCoeff`.
  calc
    cubeFourierCoeff n p (fun _x : Fin n → Bool => c) S
        = cubeFourierCoeff n p (fun x : Fin n → Bool => c * monomialBool n (∅ : Finset (Fin n)) x) S := by
            simp [hconst]
    _ = c * cubeFourierCoeff n p (monomialBool n (∅ : Finset (Fin n))) S := by
          simpa [mul_assoc] using (cubeFourierCoeff_smul (n := n) (p := p) (f := monomialBool n (∅ : Finset (Fin n))) (S := S) c)
    _ = c * (if S = (∅ : Finset (Fin n)) then (Real.sqrt (p * (1 - p))) ^ S.card else 0) := by
          -- `T = ∅`, so `S ⊆ T` iff `S = ∅`, and `T.card = 0` removes the `p ^ ...` factor.
          simpa using congrArg (fun t => c * t)
            (cubeFourierCoeff_monomialBool (n := n) (p := p) hp_pos hp_lt_one (S := S)
              (T := (∅ : Finset (Fin n))))
    _ = 0 := by simp [hS_ne]

/-- For `0 < p < 1`, adding a constant `c` to `f` does not change its `μ_p`-influence at `i`. -/
lemma cubeInfluenceBool_add_const {n : ℕ} {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) (i : Fin n) (c : ℝ) :
    cubeInfluenceBool n p (fun x => f x + c) i = cubeInfluenceBool n p f i := by
  classical
  unfold cubeInfluenceBool
  -- The constant only changes the Fourier coefficient on `S = ∅`, but those terms never appear
  -- in the influence sum since `i ∈ ∅` is false.
  refine congrArg (fun t : ℝ => (1 / (p * (1 - p))) * t) ?_
  refine Finset.sum_congr rfl ?_
  intro S hS
  by_cases hiS : i ∈ S
  ·
    have hcoeff :
        cubeFourierCoeff n p (fun x => f x + c) S = cubeFourierCoeff n p f S := by
      have hconst0 : cubeFourierCoeff n p (fun _x : Fin n → Bool => c) S = 0 :=
        cubeFourierCoeff_const_eq_zero_of_mem (n := n) (p := p) hp_pos hp_lt_one (i := i) (S := S) hiS c
      -- Linearity of `cubeFourierCoeff` in the function.
      have hadd :
          cubeFourierCoeff n p (fun x => f x + c) S =
            cubeFourierCoeff n p f S + cubeFourierCoeff n p (fun _x : Fin n → Bool => c) S := by
        unfold cubeFourierCoeff cubeInner
        simp [Finset.sum_add_distrib, add_mul, add_comm]
      simp [hadd, hconst0]
    have hl :
        (if i ∈ S then cubeFourierCoeff n p (fun x => f x + c) S ^ 2 else 0) =
          cubeFourierCoeff n p (fun x => f x + c) S ^ 2 := by
      simp [hiS]
    have hr :
        (if i ∈ S then cubeFourierCoeff n p f S ^ 2 else 0) =
          cubeFourierCoeff n p f S ^ 2 := by
      simp [hiS]
    calc
      (if i ∈ S then cubeFourierCoeff n p (fun x => f x + c) S ^ 2 else 0)
          = cubeFourierCoeff n p (fun x => f x + c) S ^ 2 := hl
      _ = cubeFourierCoeff n p f S ^ 2 := by simp [hcoeff]
      _ = (if i ∈ S then cubeFourierCoeff n p f S ^ 2 else 0) := by simp [hr]
  ·
    -- `i ∉ S`: both sides are `0`.
    have hl :
        (if i ∈ S then cubeFourierCoeff n p (fun x => f x + c) S ^ 2 else 0) = 0 := by
      simp [hiS]
    have hr :
        (if i ∈ S then cubeFourierCoeff n p f S ^ 2 else 0) = 0 := by
      simp [hiS]
    simp [hl, hr]

lemma cubeInfluenceBool_sub_const {n : ℕ} {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) (i : Fin n) (c : ℝ) :
    cubeInfluenceBool n p (fun x => f x - c) i = cubeInfluenceBool n p f i := by
  simpa [sub_eq_add_neg] using cubeInfluenceBool_add_const (n := n) (p := p) hp_pos hp_lt_one f i (-c)

end

end MultilinearPoly

end Invariance.FKMW
