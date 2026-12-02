import Gaussian.BakryLedoux.Derivatives.EFourthDerivIterated
import ForMathlib.Analysis.MultilinearCoordinateBound

/-!
# Operator-norm bound for the fourth derivative

The fourth iterated derivative of a `C⁴` function on `GaussianSpaceEuc n` has operator norm at
most `n³` times a bound on its entries `eFourthDeriv f x i j k l`
(`iteratedFDeriv_4_le_n_cubed_mul_max_eFourthDeriv`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- If every entry `|eFourthDeriv f x i j k l|` of the fourth derivative of a `C⁴` function `f` at
`x` is at most `C ≥ 0`, then `‖iteratedFDeriv ℝ 4 f x‖ ≤ n³ C`.

The argument gives `n² C` (each of the four `ℓ¹` norms is at most `√n` times the Euclidean
norm); the statement uses the weaker `n³ C`. This is the quadrilinear analogue of
`iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv`. -/
lemma iteratedFDeriv_4_le_n_cubed_mul_max_eFourthDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f) (x : GaussianSpaceEuc n) (C : ℝ) (hC : 0 ≤ C)
    (h_bound : ∀ i j k l, |eFourthDeriv f x i j k l| ≤ C) :
    ‖iteratedFDeriv ℝ 4 f x‖ ≤ n^3 * C := by
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let S := iteratedFDeriv ℝ 4 (f ∘ L) x.ofLp
  have h_chain : S = (iteratedFDeriv ℝ 4 f x).compContinuousLinearMap (fun _ => L) := by
    have heq := L.iteratedFDeriv_comp_right hf x.ofLp (le_refl 4)
    exact heq
  have hbasis (a : Fin 4 → Fin n) : |S (fun i => Pi.single (a i) 1)| ≤ C := by
    have ha : (fun i => Pi.single (a i) (1 : ℝ)) =
        ![Pi.single (a 0) 1, Pi.single (a 1) 1, Pi.single (a 2) 1, Pi.single (a 3) 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ha]
    exact (eFourthDeriv_eq_iteratedFDeriv f hf x (a 3) (a 2) (a 1) (a 0)) ▸
      h_bound (a 3) (a 2) (a 1) (a 0)
  have hnonneg : 0 ≤ (n : ℝ)^3 * C := mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) hC
  rw [ContinuousMultilinearMap.opNorm_le_iff hnonneg]
  intro m
  by_cases hn : n = 0
  · subst n
    have hzero : m 0 = 0 := by ext i; exact Fin.elim0 i
    have hmap := ContinuousMultilinearMap.map_coord_zero (iteratedFDeriv ℝ 4 f x) 0 hzero
    rw [hmap, norm_zero]
    positivity
  let y : Fin 4 → Fin n → ℝ := fun i => (m i).ofLp
  have hm : (iteratedFDeriv ℝ 4 f x) m = S y := by
    rw [h_chain, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rfl
  have hprod : (∏ i : Fin 4, ∑ j : Fin n, |y i j|) ≤
      (Real.sqrt n)^4 * ∏ i : Fin 4, ‖m i‖ := by
    calc
      _ ≤ ∏ i : Fin 4, Real.sqrt n * ‖m i‖ :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
          (fun i _ => sum_abs_ofLp_le_sqrt_n_mul_norm (m i))
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  have hsqrt : (Real.sqrt n)^4 ≤ (n : ℝ)^3 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact pow_le_pow_right₀ hn1 (by decide)
  rw [hm, Real.norm_eq_abs]
  calc
    |S y| ≤ C * ∏ i : Fin 4, ∑ j : Fin n, |y i j| :=
      ForMathlib.abs_multilinear_apply_le_prod_sum_abs S.toMultilinearMap C hbasis y
    _ ≤ C * ((Real.sqrt n)^4 * ∏ i : Fin 4, ‖m i‖) :=
      mul_le_mul_of_nonneg_left hprod hC
    _ ≤ C * ((n : ℝ)^3 * ∏ i : Fin 4, ‖m i‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsqrt (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hC
    _ = _ := by ring

end Gaussian
