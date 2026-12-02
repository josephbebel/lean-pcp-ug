import Invariance.Mossel.MIST.Recursive.Bound
import Invariance.Mossel.Condorcet.Correlation

/-!
# Condorcet bound from the recursive Majority-is-Stablest bound

This file proves the main deterministic step of Theorem 1.5 of Mossel, "Gaussian bounds for noise
correlation of functions" (majority is best for Condorcet, MIBFC): after reducing the event that
candidate `1` is maximal to a product of balanced pairwise comparison indicators, the recursive
Majority-is-Stablest (MIST) upper bound gives the corresponding recursive Gaussian threshold
with the reduced Condorcet correlation `rhoMaxVote`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- If every observable in a list is balanced, the list of means is constant `1/2`. -/
theorem listMeans_eq_replicate_half_of_forall_avg_eq_half
    (p : FiniteProbabilityMass Ω) (F : List (Ω → ℝ))
    (hmean : ∀ f ∈ F, p.avg f = 1 / 2) :
    listMeans p F = List.replicate F.length (1 / 2 : ℝ) := by
  have hrep :
      listMeans p F = List.replicate (listMeans p F).length (1 / 2 : ℝ) := by
    rw [List.eq_replicate_length]
    intro μ hμ
    rw [listMeans, List.mem_map] at hμ
    rcases hμ with ⟨f, hf, rfl⟩
    exact hmean f hf
  rwa [listMeans, List.length_map] at hrep

end FiniteProbabilityMass

namespace Condorcet

namespace FiniteProbabilityMass

open Invariance.Mossel.FiniteProbabilityMass Probability

variable {Ω : Type*} [Fintype Ω]

/-- The reduced Condorcet correlation is strictly below `1`. -/
theorem rhoMaxVote_lt_one {r : ℕ} (hr : 1 < r) :
    rhoMaxVote r < 1 := by
  have hle : rhoMaxVote r ≤ 1 / Real.sqrt 3 :=
    rhoMaxVote_le_inv_sqrt_three (r := r) (Nat.zero_lt_of_lt hr)
  have hsqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 3)
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hinv_lt_one : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_iff₀ hsqrt3_pos]
    simpa using hsqrt3_gt_one
  exact hle.trans_lt hinv_lt_one

/--
One-candidate bound for Mossel's Theorem 1.5.

For a list of `m + 1` balanced `[0,1]` observables, if every two-function split satisfies the
MIST upper bound at the reduced Condorcet correlation `rhoMaxVote r`, then the expectation of
their product is bounded by the recursive Gaussian threshold with `m` copies of
`rhoMaxVote r` and `m + 1` copies of mean `1/2`.
-/
theorem avg_listPointwiseProduct_le_condorcetRecursiveGaussian
    (p : FiniteProbabilityMass Ω)
    {r m : ℕ} (hr : 1 < r)
    (F : List (Ω → ℝ)) (hlen : F.length = m + 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hF : listFunctionsMemIcc F)
    (hmean : ∀ f ∈ F, p.avg f = 1 / 2)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    p.avg (listPointwiseProduct F)
      ≤
    stabThrMaxList (List.replicate m (rhoMaxVote r))
        (List.replicate (m + 1) (1 / 2 : ℝ)) +
      (m : ℝ) * ε := by
  have hρ_range :
      ∀ ρ ∈ List.replicate m (rhoMaxVote r), 0 < ρ ∧ ρ < 1 := by
    intro ρ hρ
    have hρeq : ρ = rhoMaxVote r := List.eq_of_mem_replicate hρ
    subst ρ
    exact ⟨rhoMaxVote_pos hr, rhoMaxVote_lt_one hr⟩
  have hTwoList :
      ∀ {ρ : ℝ}, ρ ∈ List.replicate m (rhoMaxVote r) →
        ∀ (f g : Ω → ℝ),
          (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
          (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
          p.avg (fun ω : Ω => f ω * g ω)
            ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
    intro ρ hρ f g hf hg
    have hρeq : ρ = rhoMaxVote r := List.eq_of_mem_replicate hρ
    subst ρ
    exact hTwo f g hf hg
  have hrec :=
    mistUpperBound_of_listTwoFunctionBound p hε
      (List.replicate m (rhoMaxVote r)) F
      (by simp [hlen]) hρ_range hF hTwoList
  have hmeans :
      listMeans p F = List.replicate (m + 1) (1 / 2 : ℝ) := by
    rw [listMeans_eq_replicate_half_of_forall_avg_eq_half p F hmean]
    rw [hlen]
  rwa [hmeans, List.length_replicate] at hrec

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
