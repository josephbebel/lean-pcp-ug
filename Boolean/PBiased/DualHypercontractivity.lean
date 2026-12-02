import Boolean.PBiased.CubeTensorization
import Invariance.MOO.FiniteLp
import Mathlib.Tactic

/-!
# Dual p-biased hypercontractivity

This module proves the dual `L^(4/3) → L²` consequence of the p-biased cube estimate
`pBiasedCube_hypercontractive`, `‖T_η f‖₂ ≤ ‖f‖_{4/3}` for `η = pBiasedHypercontractiveEta q 4`,
by self-adjointness of `T_η` and Hölder's inequality. It also shows that the `L^(4/3)` norm of the
derivative of a family indicator is its influence to the power `3/4`. Both are used for the
attenuated influence bound in the proof of Friedgut's junta theorem.
-/

open scoped BigOperators
open BigOperators Finset

namespace Boolean
namespace PBiasedDualHypercontractivity


open FriedgutApproximation
open RussoMargulis
open Invariance.MOO
open Invariance.MOO
open PBiasedHypercontractivity
open PBiasedCubeTensorization
open Gaussian
open Probability Boolean.MultilinearPoly

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Hölder on a finite weighted probability mass for the exponents `4/3` and `4`. -/
lemma weighted_holder_four_three
    (μ : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    μ.avg (fun ω => |f ω| * |g ω|) ≤
      (μ.avg (fun ω => |f ω| ^ (4 / 3 : ℝ))) ^ (3 / 4 : ℝ) *
        (μ.avg (fun ω => |g ω| ^ (4 : ℝ))) ^ (1 / 4 : ℝ) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    refine ⟨?_, by norm_num, by norm_num⟩
    norm_num [one_div]
  let a : Ω → ℝ := fun ω => (μ.weight ω) ^ (3 / 4 : ℝ) * |f ω|
  let b : Ω → ℝ := fun ω => (μ.weight ω) ^ (1 / 4 : ℝ) * |g ω|
  have ha_nonneg : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ a ω := by
    intro ω hω
    exact mul_nonneg (Real.rpow_nonneg (μ.nonneg ω) _) (abs_nonneg _)
  have hb_nonneg : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ b ω := by
    intro ω hω
    exact mul_nonneg (Real.rpow_nonneg (μ.nonneg ω) _) (abs_nonneg _)
  have hraw := Real.inner_le_Lp_mul_Lq_of_nonneg
    (s := (Finset.univ : Finset Ω)) (f := a) (g := b)
    (p := (4 / 3 : ℝ)) (q := (4 : ℝ)) hpq ha_nonneg hb_nonneg
  have hleft : (∑ ω : Ω, a ω * b ω) =
      μ.avg (fun ω => |f ω| * |g ω|) := by
    unfold a b FiniteProbabilityMass.avg
    apply Finset.sum_congr rfl
    intro ω hω
    have hw : 0 ≤ μ.weight ω := μ.nonneg ω
    have hpow :
        (μ.weight ω) ^ (3 / 4 : ℝ) *
            (μ.weight ω) ^ (1 / 4 : ℝ) = μ.weight ω := by
      by_cases hw0 : μ.weight ω = 0
      · simp [hw0]
      · have hwpos : 0 < μ.weight ω := lt_of_le_of_ne hw (Ne.symm hw0)
        calc
          (μ.weight ω) ^ (3 / 4 : ℝ) *
              (μ.weight ω) ^ (1 / 4 : ℝ) =
              (μ.weight ω) ^ ((3 / 4 : ℝ) + (1 / 4 : ℝ)) := by
                rw [Real.rpow_add hwpos]
          _ = μ.weight ω := by norm_num
    dsimp [a, b]
    calc
      (μ.weight ω) ^ (3 / 4 : ℝ) * |f ω| *
          ((μ.weight ω) ^ (1 / 4 : ℝ) * |g ω|) =
          ((μ.weight ω) ^ (3 / 4 : ℝ) *
            (μ.weight ω) ^ (1 / 4 : ℝ)) * (|f ω| * |g ω|) := by ring
      _ = μ.weight ω * (|f ω| * |g ω|) := by rw [hpow]
  have ha_power :
      (∑ ω : Ω, a ω ^ (4 / 3 : ℝ)) =
        μ.avg (fun ω => |f ω| ^ (4 / 3 : ℝ)) := by
    unfold a FiniteProbabilityMass.avg
    apply Finset.sum_congr rfl
    intro ω hω
    have hw : 0 ≤ μ.weight ω := μ.nonneg ω
    have hbase : 0 ≤ (μ.weight ω) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hw _
    have hf : 0 ≤ |f ω| := abs_nonneg _
    have hpow :
        ((μ.weight ω) ^ (3 / 4 : ℝ) * |f ω|) ^ (4 / 3 : ℝ) =
          μ.weight ω * |f ω| ^ (4 / 3 : ℝ) := by
      rw [Real.mul_rpow hbase hf]
      rw [← Real.rpow_mul hw]
      norm_num
    exact hpow
  have hb_power :
      (∑ ω : Ω, b ω ^ (4 : ℝ)) =
        μ.avg (fun ω => |g ω| ^ (4 : ℝ)) := by
    unfold b FiniteProbabilityMass.avg
    apply Finset.sum_congr rfl
    intro ω hω
    have hw : 0 ≤ μ.weight ω := μ.nonneg ω
    have hbase : 0 ≤ (μ.weight ω) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hw _
    have hg : 0 ≤ |g ω| := abs_nonneg _
    have hpow :
        ((μ.weight ω) ^ (1 / 4 : ℝ) * |g ω|) ^ (4 : ℝ) =
          μ.weight ω * |g ω| ^ (4 : ℝ) := by
      rw [Real.mul_rpow hbase hg]
      rw [← Real.rpow_mul hw]
      norm_num
    exact hpow
  rw [hleft, ha_power, hb_power] at hraw
  convert hraw using 1; norm_num

/-- The p-biased spectral noise operator is self-adjoint for `cubeInner`. -/
lemma biasedNoiseOperator_cubeInner_selfAdjoint
    {n : ℕ} (q ρ : ℝ) (f g : (Fin n → Bool) → ℝ) :
    cubeInner n q (biasedNoiseOperator n q ρ f) g =
      cubeInner n q f (biasedNoiseOperator n q ρ g) := by
  let s : Finset (Finset (Fin n)) := Finset.univ
  have hleft :
      cubeInner n q
          (fun x => ∑ S ∈ s,
            (ρ ^ S.card * cubeFourierCoeff n q f S) *
              cubeCharacter n q S x) g =
        ∑ S ∈ s, ρ ^ S.card * cubeFourierCoeff n q f S *
          cubeFourierCoeff n q g S := by
    have hsum := cubeInner_sum_left n q s
      (fun S x => (ρ ^ S.card * cubeFourierCoeff n q f S) *
        cubeCharacter n q S x) g
    calc
      cubeInner n q
          (fun x => ∑ S ∈ s,
            (ρ ^ S.card * cubeFourierCoeff n q f S) *
              cubeCharacter n q S x) g =
          ∑ S ∈ s, cubeInner n q
            (fun x => (ρ ^ S.card * cubeFourierCoeff n q f S) *
              cubeCharacter n q S x) g := hsum
      _ = ∑ S ∈ s, ρ ^ S.card * cubeFourierCoeff n q f S *
            cubeFourierCoeff n q g S := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [cubeInner_smul_left]
        simp [cubeInner_cubeCharacter_left_eq_cubeFourierCoeff]
  have hright :
      cubeInner n q f
          (fun x => ∑ S ∈ s,
            (ρ ^ S.card * cubeFourierCoeff n q g S) *
              cubeCharacter n q S x) =
        ∑ S ∈ s, ρ ^ S.card * cubeFourierCoeff n q g S *
          cubeFourierCoeff n q f S := by
    have hsum := cubeInner_sum_right n q s f
      (fun S x => (ρ ^ S.card * cubeFourierCoeff n q g S) *
        cubeCharacter n q S x)
    calc
      cubeInner n q f
          (fun x => ∑ S ∈ s,
            (ρ ^ S.card * cubeFourierCoeff n q g S) *
              cubeCharacter n q S x) =
          ∑ S ∈ s, cubeInner n q f
            (fun x => (ρ ^ S.card * cubeFourierCoeff n q g S) *
              cubeCharacter n q S x) := hsum
      _ = ∑ S ∈ s, ρ ^ S.card * cubeFourierCoeff n q g S *
            cubeFourierCoeff n q f S := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [cubeInner_smul_right]
        rfl
  calc
    cubeInner n q (biasedNoiseOperator n q ρ f) g =
        cubeInner n q
          (fun x => ∑ S ∈ s,
            (ρ ^ S.card * cubeFourierCoeff n q f S) *
              cubeCharacter n q S x) g := by
      rfl
    _ = ∑ S ∈ s, ρ ^ S.card * cubeFourierCoeff n q f S *
          cubeFourierCoeff n q g S := hleft
    _ = ∑ S ∈ s, ρ ^ S.card * cubeFourierCoeff n q g S *
          cubeFourierCoeff n q f S := by
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = cubeInner n q f
          (fun x => ∑ S ∈ s,
            (ρ ^ S.card * cubeFourierCoeff n q g S) *
              cubeCharacter n q S x) := hright.symm
    _ = cubeInner n q f (biasedNoiseOperator n q ρ g) := by rfl

/-- Dual `L^(4/3) → L²` hypercontractivity for the p-biased cube:
`‖T_η f‖₂ ≤ ‖f‖_{4/3}` for `η = pBiasedHypercontractiveEta q 4`. -/
theorem pBiasedCube_dual_hypercontractive_four
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (f : (Fin n → Bool) → ℝ) :
    l2Norm (pBiasedCubeMass n q hq0.le hq1.le)
        (biasedNoiseOperator n q (pBiasedHypercontractiveEta q 4) f) ≤
      lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) (4 / 3 : ℝ) f := by
  let μ := pBiasedCubeMass n q hq0.le hq1.le
  let ρ := pBiasedHypercontractiveEta q 4
  let Tf := biasedNoiseOperator n q ρ f
  let A := l2Norm μ Tf
  by_cases hAz : A = 0
  · have hL : 0 ≤ lpNormReal μ (4 / 3 : ℝ) f :=
      lpNormReal_nonneg μ (4 / 3 : ℝ) f
    have hA0 : l2Norm μ Tf = 0 := by
      simpa [A] using hAz
    have hLHS :
        l2Norm (pBiasedCubeMass n q hq0.le hq1.le)
            (biasedNoiseOperator n q (pBiasedHypercontractiveEta q 4) f) = 0 := by
      simpa [μ, Tf, ρ] using hA0
    rw [hLHS]
    exact hL
  · have hApos : 0 < A := lt_of_le_of_ne (l2Norm_nonneg μ Tf) (Ne.symm hAz)
    let h : (Fin n → Bool) → ℝ := fun x => A⁻¹ * Tf x
    have hnorm : l2Norm μ h = 1 := by
      dsimp [h]
      rw [l2Norm_smul μ A⁻¹ Tf]
      rw [abs_of_pos (inv_pos.mpr hApos)]
      change A⁻¹ * A = 1
      exact inv_mul_cancel₀ (ne_of_gt hApos)
    have hsecond :
        μ.secondMoment Tf = cubeL2Sq n q Tf := by
      unfold μ pBiasedCubeMass FiniteProbabilityMass.secondMoment
        FiniteProbabilityMass.avg cubeL2Sq cubeWeight
      apply Finset.sum_congr rfl
      intro x hx
      ring
    have hinner_self : cubeInner n q Tf Tf = A ^ (2 : ℕ) := by
      have hcube_nonneg : 0 ≤ cubeL2Sq n q Tf := by
        rw [← hsecond]
        exact FiniteProbabilityMass.secondMoment_nonneg μ Tf
      rw [← cubeL2Sq_eq_cubeInner]
      dsimp [A]
      unfold l2Norm
      rw [hsecond]
      exact (Real.sq_sqrt hcube_nonneg).symm
    have hinner_norm : cubeInner n q Tf h = A := by
      calc
        cubeInner n q Tf h = A⁻¹ * cubeInner n q Tf Tf := by
          dsimp [h]
          rw [cubeInner_smul_right]
        _ = A⁻¹ * A ^ (2 : ℕ) := by rw [hinner_self]
        _ = A := by
          field_simp
    have hholder :
        cubeInner n q f
            (biasedNoiseOperator n q ρ h) ≤
          lpNormReal μ (4 / 3 : ℝ) f *
            lpNormReal μ 4 (biasedNoiseOperator n q ρ h) := by
      calc
        cubeInner n q f (biasedNoiseOperator n q ρ h) =
            μ.avg (fun x => f x *
              biasedNoiseOperator n q ρ h x) := by
          unfold cubeInner μ pBiasedCubeMass FiniteProbabilityMass.avg cubeWeight
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ ≤ μ.avg (fun x => |f x| *
              |biasedNoiseOperator n q ρ h x|) := by
          apply μ.avg_le_of_pointwise
          intro x
          exact le_trans (le_abs_self _) (by rw [abs_mul])
        _ ≤ lpNormReal μ (4 / 3 : ℝ) f *
            lpNormReal μ 4 (biasedNoiseOperator n q ρ h) := by
          simpa [lpNormReal, lpMomentReal] using weighted_holder_four_three μ f
            (biasedNoiseOperator n q ρ h)
    have hhc :
        lpNormReal μ 4 (biasedNoiseOperator n q ρ h) ≤ l2Norm μ h := by
      simpa [μ, ρ] using
        (pBiasedCube_hypercontractive q hq0 hq1 (r := (4 : ℝ)) (by norm_num) h)
    calc
      A = cubeInner n q Tf h := hinner_norm.symm
      _ = cubeInner n q f (biasedNoiseOperator n q ρ h) := by
        exact biasedNoiseOperator_cubeInner_selfAdjoint q ρ f h
      _ ≤ lpNormReal μ (4 / 3 : ℝ) f *
          lpNormReal μ 4 (biasedNoiseOperator n q ρ h) := hholder
      _ ≤ lpNormReal μ (4 / 3 : ℝ) f * l2Norm μ h := by
        exact mul_le_mul_of_nonneg_left hhc
          (lpNormReal_nonneg μ (4 / 3 : ℝ) f)
      _ = lpNormReal μ (4 / 3 : ℝ) f := by rw [hnorm, mul_one]

/-- The `L^(4/3)` norm of the derivative of a family indicator is its influence to the power
`3/4`: `‖D_i 1_F‖_{4/3} = Inf_i(1_F)^{3/4}`. -/
lemma pBiasedFamilyIndicator_derivative_lp_four_three
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n)) (i : Fin n)
    (hq0 : 0 < q) (hq1 : q < 1) :
    lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) (4 / 3 : ℝ)
        (discreteDerivativeBool (familyIndicator F) i) =
      (cubeInfluenceBool n q (familyIndicator F) i) ^ (3 / 4 : ℝ) := by
  let μ := pBiasedCubeMass n q hq0.le hq1.le
  let D := discreteDerivativeBool (familyIndicator F) i
  have hD_cases (x : Boolean.BooleanCube n) :
      D x = 0 ∨ D x = 1 ∨ D x = -1 := by
    by_cases hxi : x i
    · have htrue : Function.update x i true = x := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [hxi]
        · simp [Function.update_of_ne hji]
      have hfalse : Function.update x i false = Boolean.flipCoord i x := by
        simp [Boolean.flipCoord, hxi]
      by_cases hxF : x ∈ F <;>
        by_cases hflipF : Boolean.flipCoord i x ∈ F <;>
          simp [D, discreteDerivativeBool, familyIndicator, htrue, hfalse,
            hxF, hflipF]
    · have hfalse : Function.update x i false = x := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [hxi]
        · simp [Function.update_of_ne hji]
      have htrue : Function.update x i true = Boolean.flipCoord i x := by
        simp [Boolean.flipCoord, hxi]
      by_cases hxF : x ∈ F <;>
        by_cases hflipF : Boolean.flipCoord i x ∈ F <;>
          simp [D, discreteDerivativeBool, familyIndicator, htrue, hfalse,
            hxF, hflipF]
  have hpoint (x : Boolean.BooleanCube n) :
      |D x| ^ (4 / 3 : ℝ) = (D x) ^ (2 : ℕ) := by
    rcases hD_cases x with hzero | hone | hneg
    · rw [hzero]
      norm_num
    · rw [hone]
      norm_num
    · rw [hneg]
      norm_num
  have hmoment :
      lpMomentReal μ (4 / 3 : ℝ) D = cubeL2Sq n q D := by
    unfold lpMomentReal μ pBiasedCubeMass FiniteProbabilityMass.avg
      cubeL2Sq cubeWeight
    apply Finset.sum_congr rfl
    intro x hx
    change cubeWeight n q x * |D x| ^ (4 / 3 : ℝ) =
      (D x) ^ (2 : ℕ) * cubeWeight n q x
    rw [hpoint]
    ring
  have hmoment_influence :
      lpMomentReal μ (4 / 3 : ℝ) D = cubeInfluenceBool n q
          (familyIndicator F) i := by
    rw [hmoment]
    exact cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n q hq0 hq1
      (familyIndicator F) i
  change Real.rpow (lpMomentReal μ (4 / 3 : ℝ) D)
      ((4 / 3 : ℝ)⁻¹) =
      (cubeInfluenceBool n q (familyIndicator F) i) ^ (3 / 4 : ℝ)
  rw [hmoment_influence]
  norm_num

end
end Boolean.PBiasedDualHypercontractivity
