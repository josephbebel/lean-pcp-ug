import Boolean.PBiased.DualHypercontractivity
import Mathlib.Tactic

/-!
# The p-biased attenuated-influence identity

This file proves that the influence of `T_ρ f` on coordinate `i` is `ρ²` times the squared
norm of `T_ρ` applied to the derivative of `f` in direction `i`, and uses it with the dual
hypercontractive estimate to bound the attenuated influences of a Boolean family:
`Inf_i(T_η 1_F) ≤ Inf_i(1_F)^{3/2}` for `η = pBiasedHypercontractiveEta q 4`.
-/

open scoped BigOperators
open BigOperators Finset

namespace Boolean
namespace PBiasedAttenuatedInfluence


open FriedgutApproximation
open Invariance.MOO
open Invariance.MOO
open PBiasedHypercontractivity
open PBiasedCubeTensorization
open PBiasedDualHypercontractivity
open RussoMargulis
open Gaussian
open Boolean.MultilinearPoly Probability

noncomputable section

/-- The `q`-biased influence of `T_ρ f` at coordinate `i` is
`ρ² ‖T_ρ (D_i f)‖²`, where `D_i f = discreteDerivativeBool f i`. -/
lemma pBiasedCubeInfluence_biasedNoiseOperator_eq_sq_mul_derivative
    {n : ℕ} (q ρ : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (hq0 : 0 < q) (hq1 : q < 1) :
    cubeInfluenceBool n q (biasedNoiseOperator n q ρ f) i =
      ρ ^ (2 : ℕ) * cubeL2Sq n q
        (biasedNoiseOperator n q ρ (discreteDerivativeBool f i)) := by
  classical
  have hpq_pos : 0 < q * (1 - q) :=
    mul_pos hq0 (sub_pos.mpr hq1)
  have hpq_ne : q * (1 - q) ≠ 0 := ne_of_gt hpq_pos
  have hsqrt_sq : Real.sqrt (q * (1 - q)) ^ (2 : ℕ) = q * (1 - q) :=
    Real.sq_sqrt hpq_pos.le
  have hderiv_noise :
      cubeL2Sq n q (biasedNoiseOperator n q ρ
        (discreteDerivativeBool f i)) =
        ∑ R : Finset (Fin n),
          (ρ ^ R.card *
            (if i ∈ R then 0 else
              cubeFourierCoeff n q f (insert i R) /
                Real.sqrt (q * (1 - q)))) ^ (2 : ℕ) := by
    rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n q hq0 hq1]
    apply Finset.sum_congr rfl
    intro R hR
    rw [cubeFourierCoeff_biasedNoiseOperator q ρ
      (discreteDerivativeBool f i) hq0 hq1 R]
    rw [cubeFourierCoeff_discreteDerivativeBool
      (n := n) (p := q) hq0 hq1 f i R]
  have hterm (R : Finset (Fin n)) :
      ρ ^ (2 : ℕ) *
          (ρ ^ R.card *
            (if i ∈ R then 0 else
              cubeFourierCoeff n q f (insert i R) /
                Real.sqrt (q * (1 - q)))) ^ (2 : ℕ) =
        if i ∈ R then 0 else
          (1 / (q * (1 - q))) *
            (ρ ^ (insert i R).card *
              cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ) := by
    by_cases hi : i ∈ R
    · simp [hi]
    · have hpow : ρ ^ (insert i R).card = ρ ^ R.card * ρ := by
        rw [Finset.card_insert_of_notMem hi, pow_succ]
      simp only [ite_eq_right hi]
      rw [hpow]
      have hsqrt_ne : Real.sqrt (q * (1 - q)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr hpq_pos
      have hq_ne : q ≠ 0 := ne_of_gt hq0
      have hp1_ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
      field_simp [hsqrt_ne, hpq_ne, hq_ne, hp1_ne]
      rw [hsqrt_sq]
      ring
  have hreindex :
      (∑ R : Finset (Fin n),
        if i ∈ R then 0 else
          (1 / (q * (1 - q))) *
            (ρ ^ (insert i R).card *
              cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ)) =
        ∑ T : Finset (Fin n),
          if i ∈ T then
            (1 / (q * (1 - q))) *
              (ρ ^ T.card * cubeFourierCoeff n q f T) ^ (2 : ℕ)
          else 0 := by
    have hlhs :
        (∑ R : Finset (Fin n),
          if i ∈ R then 0 else
            (1 / (q * (1 - q))) *
              (ρ ^ (insert i R).card *
                cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ)) =
          (Finset.univ.filter (fun R : Finset (Fin n) => i ∉ R)).sum
            (fun R =>
              (1 / (q * (1 - q))) *
                (ρ ^ (insert i R).card *
                  cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ)) := by
      have hswap : ∀ R : Finset (Fin n),
          (if i ∈ R then 0 else
            (1 / (q * (1 - q))) *
              (ρ ^ (insert i R).card *
                cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ)) =
            (if i ∉ R then
              (1 / (q * (1 - q))) *
                (ρ ^ (insert i R).card *
                  cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ)
            else 0) := by
        intro R
        split_ifs <;> simp_all
      simp_rw [hswap]
      rw [← Finset.sum_filter]
    have hrhs :
        (∑ T : Finset (Fin n),
          if i ∈ T then
            (1 / (q * (1 - q))) *
              (ρ ^ T.card * cubeFourierCoeff n q f T) ^ (2 : ℕ)
          else 0) =
          (Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T)).sum
            (fun T =>
              (1 / (q * (1 - q))) *
                (ρ ^ T.card * cubeFourierCoeff n q f T) ^ (2 : ℕ)) := by
      rw [← Finset.sum_filter]
    have hbij :
        (Finset.univ.filter (fun R : Finset (Fin n) => i ∉ R)).sum
            (fun R =>
              (1 / (q * (1 - q))) *
                (ρ ^ (insert i R).card *
                  cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ)) =
          (Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T)).sum
            (fun T =>
              (1 / (q * (1 - q))) *
                (ρ ^ T.card * cubeFourierCoeff n q f T) ^ (2 : ℕ)) := by
      refine Finset.sum_bij' (fun R _ => insert i R) (fun T _ => T.erase i)
        ?_ ?_ ?_ ?_ ?_
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
        exact Finset.mem_insert_self i R
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact Finset.notMem_erase i T
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
        exact Finset.erase_insert hR
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact Finset.insert_erase hT
      · intro R hR
        rfl
    rw [hlhs, hrhs, hbij]
  calc
    cubeInfluenceBool n q (biasedNoiseOperator n q ρ f) i =
        (1 / (q * (1 - q))) *
          ∑ T : Finset (Fin n),
            if i ∈ T then
              (ρ ^ T.card * cubeFourierCoeff n q f T) ^ (2 : ℕ)
            else 0 := by
      unfold cubeInfluenceBool
      simp_rw [cubeFourierCoeff_biasedNoiseOperator q ρ f hq0 hq1]
    _ = ∑ T : Finset (Fin n),
          if i ∈ T then
            (1 / (q * (1 - q))) *
              (ρ ^ T.card * cubeFourierCoeff n q f T) ^ (2 : ℕ)
          else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      split_ifs <;> ring
    _ = ∑ R : Finset (Fin n),
          if i ∈ R then 0 else
            (1 / (q * (1 - q))) *
              (ρ ^ (insert i R).card *
                cubeFourierCoeff n q f (insert i R)) ^ (2 : ℕ) :=
      hreindex.symm
    _ = ρ ^ (2 : ℕ) *
          ∑ R : Finset (Fin n),
            (ρ ^ R.card *
              (if i ∈ R then 0 else
                cubeFourierCoeff n q f (insert i R) /
                  Real.sqrt (q * (1 - q)))) ^ (2 : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R hR
      exact (hterm R).symm
    _ = ρ ^ (2 : ℕ) * cubeL2Sq n q
          (biasedNoiseOperator n q ρ (discreteDerivativeBool f i)) := by
      rw [hderiv_noise]

/-- Attenuated influences of a Boolean family: for the indicator `1_F` of `F` and
`η = pBiasedHypercontractiveEta q 4`, `Inf_i(T_η 1_F) ≤ Inf_i(1_F)^{3/2}`. -/
lemma pBiasedFamilyIndicator_noisyInfluence_le
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n)) (i : Fin n)
    (hq0 : 0 < q) (hq1 : q < 1) :
    cubeInfluenceBool n q
        (biasedNoiseOperator n q (pBiasedHypercontractiveEta q 4)
          (familyIndicator F)) i ≤
      (cubeInfluenceBool n q (familyIndicator F) i) ^ (3 / 2 : ℝ) := by
  let μ := pBiasedCubeMass n q hq0.le hq1.le
  let η := pBiasedHypercontractiveEta q 4
  let D := discreteDerivativeBool (familyIndicator F) i
  have hsecond :
      μ.secondMoment (biasedNoiseOperator n q η D) =
        cubeL2Sq n q (biasedNoiseOperator n q η D) := by
    unfold μ pBiasedCubeMass FiniteProbabilityMass.secondMoment
      FiniteProbabilityMass.avg cubeL2Sq cubeWeight
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hcube_nonneg :
      0 ≤ cubeL2Sq n q (biasedNoiseOperator n q η D) := by
    rw [← hsecond]
    exact FiniteProbabilityMass.secondMoment_nonneg μ _
  have hnormsq :
      (l2Norm μ (biasedNoiseOperator n q η D)) ^ (2 : ℕ) =
        cubeL2Sq n q (biasedNoiseOperator n q η D) := by
    unfold l2Norm
    rw [hsecond]
    exact Real.sq_sqrt hcube_nonneg
  have heta_sq : η ^ (2 : ℕ) = q * (1 - q) / 12 := by
    unfold η pBiasedHypercontractiveEta
    have hsqrt3 : Real.sqrt ((4 : ℝ) - 1) ≠ 0 := by positivity
    field_simp [hsqrt3]
    rw [Real.sq_sqrt (mul_nonneg hq0.le (sub_nonneg.mpr hq1.le))]
    norm_num
    ring
  have heta_sq_le : η ^ (2 : ℕ) ≤ 1 := by
    rw [heta_sq]
    nlinarith [sq_nonneg (q - (1 / 2 : ℝ))]
  have hdual :
      l2Norm μ (biasedNoiseOperator n q η D) ≤
        lpNormReal μ (4 / 3 : ℝ) D := by
    simpa [μ, η, D] using
      (pBiasedCube_dual_hypercontractive_four q hq0 hq1
        (discreteDerivativeBool (familyIndicator F) i))
  have hdual_sq :
      (l2Norm μ (biasedNoiseOperator n q η D)) ^ (2 : ℕ) ≤
        (lpNormReal μ (4 / 3 : ℝ) D) ^ (2 : ℕ) := by
    apply (sq_le_sq₀ (l2Norm_nonneg μ _) (lpNormReal_nonneg μ _ _)).mpr
    exact hdual
  have hmoment :
      lpNormReal μ (4 / 3 : ℝ) D =
        (cubeInfluenceBool n q (familyIndicator F) i) ^ (3 / 4 : ℝ) := by
    simpa [μ, D] using
      pBiasedFamilyIndicator_derivative_lp_four_three q F i hq0 hq1
  have hinfluence_nonneg :
      0 ≤ cubeInfluenceBool n q (familyIndicator F) i := by
    unfold cubeInfluenceBool
    positivity
  have hmoment_sq :
      (lpNormReal μ (4 / 3 : ℝ) D) ^ (2 : ℕ) =
        (cubeInfluenceBool n q (familyIndicator F) i) ^ (3 / 2 : ℝ) := by
    rw [hmoment]
    rw [← Real.rpow_natCast
      (cubeInfluenceBool n q (familyIndicator F) i ^ (3 / 4 : ℝ)) 2]
    rw [← Real.rpow_mul hinfluence_nonneg]
    norm_num
  calc
    cubeInfluenceBool n q
          (biasedNoiseOperator n q (pBiasedHypercontractiveEta q 4)
            (familyIndicator F)) i =
        η ^ (2 : ℕ) * cubeL2Sq n q (biasedNoiseOperator n q η D) := by
      simpa [η, D] using
        pBiasedCubeInfluence_biasedNoiseOperator_eq_sq_mul_derivative
          q η (familyIndicator F) i hq0 hq1
    _ = η ^ (2 : ℕ) *
          (l2Norm μ (biasedNoiseOperator n q η D)) ^ (2 : ℕ) := by
      rw [hnormsq]
    _ ≤ (l2Norm μ (biasedNoiseOperator n q η D)) ^ (2 : ℕ) := by
      simpa using mul_le_mul_of_nonneg_right heta_sq_le
        (sq_nonneg (l2Norm μ (biasedNoiseOperator n q η D)))
    _ ≤ (lpNormReal μ (4 / 3 : ℝ) D) ^ (2 : ℕ) := hdual_sq
    _ = (cubeInfluenceBool n q (familyIndicator F) i) ^ (3 / 2 : ℝ) :=
      hmoment_sq

end
end Boolean.PBiasedAttenuatedInfluence
