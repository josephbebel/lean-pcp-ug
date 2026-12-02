import Boolean.PBiased.AttenuatedInfluence
import Mathlib.Tactic

/-!
# Noisy influence of low-influence coordinates in the p-biased Friedgut proof

For the indicator `f` of a family `F` on the `q`-biased cube and the noise rate
`η = pBiasedHypercontractiveEta q 4`, the attenuated influence bound
`Inf_i(T_η f) ≤ Inf_i(f)^{3/2}` (`pBiasedFamilyIndicator_noisyInfluence_le`) is summed over
the coordinates `i` with `Inf_i(f) < τ`. This gives
`∑_{i : Inf_i(f) < τ} Inf_i(T_η f) ≤ √τ · ∑_i Inf_i(f)`, the step of Friedgut's junta
theorem that bounds the noisy influence carried by coordinates outside the junta.
-/

open scoped BigOperators
open BigOperators Finset

namespace Boolean
namespace PBiasedInfluenceSelection


open FriedgutApproximation
open Invariance.MOO
open Invariance.MOO
open PBiasedHypercontractivity
open PBiasedCubeTensorization
open PBiasedDualHypercontractivity
open PBiasedAttenuatedInfluence
open RussoMargulis
open Gaussian
open Boolean.MultilinearPoly

noncomputable section

/--
For the indicator `f` of `F` and `0 < q < 1`, the total noisy influence
`∑ Inf_i(T_η f)` over the coordinates with `Inf_i(f) < τ` is at most `√τ · ∑_i Inf_i(f)`,
where `η = pBiasedHypercontractiveEta q 4`.
-/
lemma pBiasedFamilyIndicator_noisyOutsideInfluence_le
    {n : ℕ} (q τ : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ i ∈ (Finset.univ.filter (fun i : Fin n =>
        cubeInfluenceBool n q (familyIndicator F) i < τ)),
      cubeInfluenceBool n q
        (biasedNoiseOperator n q (pBiasedHypercontractiveEta q 4)
          (familyIndicator F)) i) ≤
      Real.sqrt τ * ∑ i : Fin n,
        cubeInfluenceBool n q (familyIndicator F) i := by
  let f := familyIndicator F
  let η := pBiasedHypercontractiveEta q 4
  let outside : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
    cubeInfluenceBool n q f i < τ)
  have hpoint (i : Fin n) (hi : i ∈ outside) :
      cubeInfluenceBool n q (biasedNoiseOperator n q η f) i ≤
        Real.sqrt τ * cubeInfluenceBool n q f i := by
    have hI0 : 0 ≤ cubeInfluenceBool n q f i := by
      unfold cubeInfluenceBool
      positivity
    have hIlt : cubeInfluenceBool n q f i < τ :=
      (Finset.mem_filter.mp hi).2
    have hnoisy :
        cubeInfluenceBool n q (biasedNoiseOperator n q η f) i ≤
          (cubeInfluenceBool n q f i) ^ (3 / 2 : ℝ) := by
      simpa [η, f] using
        pBiasedFamilyIndicator_noisyInfluence_le q F i hq0 hq1
    have hpow :
        (cubeInfluenceBool n q f i) ^ (3 / 2 : ℝ) =
          Real.sqrt (cubeInfluenceBool n q f i) *
            cubeInfluenceBool n q f i := by
      by_cases hIz : cubeInfluenceBool n q f i = 0
      · simp [hIz]
      · have hIpos : 0 < cubeInfluenceBool n q f i :=
          lt_of_le_of_ne hI0 (Ne.symm hIz)
        calc
          (cubeInfluenceBool n q f i) ^ (3 / 2 : ℝ) =
              (cubeInfluenceBool n q f i) ^ ((1 / 2 : ℝ) + 1) := by
                congr 1
                norm_num
          _ = (cubeInfluenceBool n q f i) ^ (1 / 2 : ℝ) *
              (cubeInfluenceBool n q f i) ^ (1 : ℝ) := by
                rw [Real.rpow_add hIpos]
          _ = Real.sqrt (cubeInfluenceBool n q f i) *
              cubeInfluenceBool n q f i := by
                rw [Real.sqrt_eq_rpow, Real.rpow_one]
    calc
      cubeInfluenceBool n q (biasedNoiseOperator n q η f) i ≤
          (cubeInfluenceBool n q f i) ^ (3 / 2 : ℝ) := hnoisy
      _ = Real.sqrt (cubeInfluenceBool n q f i) *
          cubeInfluenceBool n q f i := hpow
      _ ≤ Real.sqrt τ * cubeInfluenceBool n q f i := by
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt hIlt.le) hI0
  have hsum :
      (∑ i ∈ outside,
        cubeInfluenceBool n q (biasedNoiseOperator n q η f) i) ≤
        ∑ i ∈ outside, Real.sqrt τ * cubeInfluenceBool n q f i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hpoint i hi
  have houtside_nonneg : ∀ i : Fin n, 0 ≤ cubeInfluenceBool n q f i := by
    intro i
    unfold cubeInfluenceBool
    positivity
  have houtside_total :
      (∑ i ∈ outside, cubeInfluenceBool n q f i) ≤
        ∑ i : Fin n, cubeInfluenceBool n q f i := by
    exact Finset.sum_le_univ_sum_of_nonneg (s := outside) houtside_nonneg
  calc
    (∑ i ∈ (Finset.univ.filter (fun i : Fin n =>
        cubeInfluenceBool n q (familyIndicator F) i < τ)),
      cubeInfluenceBool n q
        (biasedNoiseOperator n q (pBiasedHypercontractiveEta q 4)
          (familyIndicator F)) i) =
        ∑ i ∈ outside, cubeInfluenceBool n q
          (biasedNoiseOperator n q η f) i := by
      rfl
    _ ≤ ∑ i ∈ outside, Real.sqrt τ * cubeInfluenceBool n q f i := hsum
    _ = Real.sqrt τ * ∑ i ∈ outside, cubeInfluenceBool n q f i := by
      rw [Finset.mul_sum]
    _ ≤ Real.sqrt τ * ∑ i : Fin n, cubeInfluenceBool n q f i := by
      exact mul_le_mul_of_nonneg_left houtside_total (Real.sqrt_nonneg _)
    _ = Real.sqrt τ * ∑ i : Fin n,
          cubeInfluenceBool n q (familyIndicator F) i := by
      rfl

end
end Boolean.PBiasedInfluenceSelection
