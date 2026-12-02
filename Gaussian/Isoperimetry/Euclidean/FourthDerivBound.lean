import Gaussian.BakryLedoux.Derivatives.EFourthDerivIterated
open Finset
namespace Gaussian

open BigOperators Real
open Classical

variable {n : ℕ}

/-!
# Bounding `eFourthDeriv` by `‖iteratedFDeriv‖`

Each fourth-order coordinate derivative of a `C⁴` function on `GaussianSpaceEuc n` is bounded by
the norm of its fourth Fréchet derivative. This is the fourth-order analogue of
`eThirdDeriv_le_iteratedFDeriv_norm` (in `Gaussian.BakryLedoux.Curvature`).
-/


/-- For `f` of class `C⁴`, `|eFourthDeriv f x i j k l| ≤ ‖iteratedFDeriv ℝ 4 f x‖`. -/
lemma eFourthDeriv_le_iteratedFDeriv_norm {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f) (x : GaussianSpaceEuc n) (i j k l : Fin n) :
    |eFourthDeriv f x i j k l| ≤ ‖iteratedFDeriv ℝ 4 f x‖ := by
  classical
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hg : ContDiff ℝ 4 g := hf.comp L.contDiff
  -- Convert `eFourthDeriv` to `iteratedFDeriv` on the coordinate model.
  rw [eFourthDeriv_eq_iteratedFDeriv f hf x i j k l]
  -- Chain rule for `iteratedFDeriv` under the linear equivalence.
  have h_chain : iteratedFDeriv ℝ 4 g x.ofLp =
      (iteratedFDeriv ℝ 4 f (L x.ofLp)).compContinuousLinearMap fun _ => L := by
    exact L.iteratedFDeriv_comp_right hf x.ofLp (le_refl 4)
  have h_Lx : L x.ofLp = x := rfl
  rw [h_chain, h_Lx]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  -- Build the transformed argument vector.
  let v' : Fin 4 → GaussianSpaceEuc n := fun m =>
    L (![Pi.single l (1 : ℝ), Pi.single k (1 : ℝ), Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] m)
  -- Each unit vector has norm 1 in `GaussianSpaceEuc`.
  have h_norm (i0 : Fin n) : ‖L (Pi.single i0 (1 : ℝ))‖ = 1 := by
    simp only [ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.toLp_single, PiLp.norm_single, one_mem,
      CStarRing.norm_of_mem_unitary, L]
  have h_norm_l : ‖L (Pi.single l (1 : ℝ))‖ = 1 := h_norm l
  have h_norm_k : ‖L (Pi.single k (1 : ℝ))‖ = 1 := h_norm k
  have h_norm_j : ‖L (Pi.single j (1 : ℝ))‖ = 1 := h_norm j
  have h_norm_i : ‖L (Pi.single i (1 : ℝ))‖ = 1 := h_norm i
  have h_v'_norm : ‖v'‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro m
    fin_cases m
    · simpa [v'] using le_of_eq h_norm_l
    · simpa [v'] using le_of_eq h_norm_k
    · simpa [v'] using le_of_eq h_norm_j
    · simpa [v'] using le_of_eq h_norm_i
  -- Apply the operator norm bound.
  calc
    |iteratedFDeriv ℝ 4 f x v'|
        = ‖iteratedFDeriv ℝ 4 f x v'‖ := Real.norm_eq_abs _
    _ ≤ ‖iteratedFDeriv ℝ 4 f x‖ * ‖v'‖ ^ 4 :=
        (iteratedFDeriv ℝ 4 f x).le_opNorm_mul_pow_of_le (le_refl ‖v'‖)
    _ ≤ ‖iteratedFDeriv ℝ 4 f x‖ * 1 ^ 4 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply pow_le_pow_left₀ (norm_nonneg _) h_v'_norm
    _ = ‖iteratedFDeriv ℝ 4 f x‖ := by ring

end Gaussian
