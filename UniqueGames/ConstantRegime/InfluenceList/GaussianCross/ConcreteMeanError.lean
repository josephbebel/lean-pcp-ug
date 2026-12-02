import UniqueGames.ConstantRegime.InfluenceList.Borell.Continuity
import UniqueGames.ConstantRegime.InfluenceList.GaussianCross.Concrete

/-!
# Concrete Gaussian cross-Borell with mean error

This file combines the concrete measurable `[0,1]` Gaussian cross-Borell
endpoint with the local continuity of the Borell profile near the balanced mean
`1 / q`.  It is the Gaussian endpoint needed after smoothing/replacement when
the individual answer fibers are balanced only up to a small error.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
Concrete approximate-mean Gaussian cross-Borell for one answer fiber.

The assumptions are exactly the post-replacement Gaussian hypotheses: measurable
`[0,1]` fibers and means lying in a Borell-continuity neighborhood of `1 / q`.
-/
theorem gaussian_cross_borell_approx_mean_le_fiberBenchmark_measurable_range01
    {q : ℕ} [NeZero q] {ρ δ eps : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hctrl : BorellGammaMeanNeighborhoodBound q ρ δ (eps / q))
    (hfmean : |_root_.gaussianMean n f - 1 / q| ≤ δ)
    (hgmean : |_root_.gaussianMean n g - 1 / q| ≤ δ) :
    Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y)
      ≤ longCodeBorellFiberBenchmark q ρ eps := by
  have hcross :=
    gaussian_cross_borell_bound_measurable_range01
      (n := n) hρ f g hf_meas hg_meas hf_range hg_range
  have hfGamma :
      borelGamma ρ (_root_.gaussianMean n f) ≤
        borelGamma ρ (1 / q) + eps / q :=
    hctrl (_root_.gaussianMean n f) hfmean
  have hgGamma :
      borelGamma ρ (_root_.gaussianMean n g) ≤
        borelGamma ρ (1 / q) + eps / q :=
    hctrl (_root_.gaussianMean n g) hgmean
  unfold longCodeBorellFiberBenchmark
  linarith

/--
Concrete approximate-mean q-ary Gaussian partition cross-Borell.

This is the summed endpoint used by the long-code soundness route when each
answer fiber has only approximately balanced Gaussian mean.
-/
theorem gaussian_partition_cross_borell_approx_mean_bound_measurable_range01
    (q : ℕ) [NeZero q] {ρ δ eps : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (F G : LongCodeValue q → (Fin n → ℝ) → ℝ)
    (hF_meas : ∀ a : LongCodeValue q, Measurable (F a))
    (hG_meas : ∀ a : LongCodeValue q, Measurable (G a))
    (hF_range : ∀ a x, 0 ≤ F a x ∧ F a x ≤ 1)
    (hG_range : ∀ a x, 0 ≤ G a x ∧ G a x ≤ 1)
    (hctrl : BorellGammaMeanNeighborhoodBound q ρ δ (eps / q))
    (hF_mean : ∀ a : LongCodeValue q, |_root_.gaussianMean n (F a) - 1 / q| ≤ δ)
    (hG_mean : ∀ a : LongCodeValue q, |_root_.gaussianMean n (G a) - 1 / q| ≤ δ) :
    (∑ a : LongCodeValue q,
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y))
      ≤ longCodeBorellPartitionBenchmark q ρ eps := by
  calc
    (∑ a : LongCodeValue q,
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y))
        ≤ ∑ _a : LongCodeValue q, longCodeBorellFiberBenchmark q ρ eps := by
          exact Finset.sum_le_sum fun a _ha =>
            gaussian_cross_borell_approx_mean_le_fiberBenchmark_measurable_range01
              (n := n) (q := q) hρ (F a) (G a)
              (hF_meas a) (hG_meas a) (hF_range a) (hG_range a)
              hctrl (hF_mean a) (hG_mean a)
    _ = (q : ℝ) * longCodeBorellFiberBenchmark q ρ eps := by
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
    _ = longCodeBorellPartitionBenchmark q ρ eps :=
          q_mul_longCodeBorellFiberBenchmark_eq q ρ eps

/--
There is a positive mean radius around `1 / q` for the concrete one-fiber
Gaussian endpoint.
-/
theorem exists_delta_gaussian_cross_borell_approx_mean_le_fiberBenchmark_measurable_range01
    {q : ℕ} [NeZero q] {ρ eps : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (heps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (f g : (Fin n → ℝ) → ℝ),
        Measurable f → Measurable g →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |_root_.gaussianMean n f - 1 / q| ≤ δ →
        |_root_.gaussianMean n g - 1 / q| ≤ δ →
        Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y)
          ≤ longCodeBorellFiberBenchmark q ρ eps := by
  rcases exists_borellGammaMeanNeighborhoodBound_div_q q hρ heps with
    ⟨δ, hδ, hctrl⟩
  refine ⟨δ, hδ, ?_⟩
  intro f g hf_meas hg_meas hf_range hg_range hfmean hgmean
  exact gaussian_cross_borell_approx_mean_le_fiberBenchmark_measurable_range01
    (n := n) (q := q) hρ f g
    hf_meas hg_meas hf_range hg_range hctrl hfmean hgmean

/--
There is a positive mean radius around `1 / q` for the concrete q-ary Gaussian
partition endpoint.
-/
theorem exists_delta_gaussian_partition_cross_borell_approx_mean_bound_measurable_range01
    (q : ℕ) [NeZero q] {ρ eps : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (heps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F G : LongCodeValue q → (Fin n → ℝ) → ℝ),
        (∀ a : LongCodeValue q, Measurable (F a)) →
        (∀ a : LongCodeValue q, Measurable (G a)) →
        (∀ a x, 0 ≤ F a x ∧ F a x ≤ 1) →
        (∀ a x, 0 ≤ G a x ∧ G a x ≤ 1) →
        (∀ a : LongCodeValue q, |_root_.gaussianMean n (F a) - 1 / q| ≤ δ) →
        (∀ a : LongCodeValue q, |_root_.gaussianMean n (G a) - 1 / q| ≤ δ) →
        (∑ a : LongCodeValue q,
          Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y))
          ≤ longCodeBorellPartitionBenchmark q ρ eps := by
  rcases exists_borellGammaMeanNeighborhoodBound_div_q q hρ heps with
    ⟨δ, hδ, hctrl⟩
  refine ⟨δ, hδ, ?_⟩
  intro F G hF_meas hG_meas hF_range hG_range hF_mean hG_mean
  exact gaussian_partition_cross_borell_approx_mean_bound_measurable_range01
    (n := n) q hρ F G
    hF_meas hG_meas hF_range hG_range hctrl hF_mean hG_mean

end

end UniqueGames.ConstantRegime
