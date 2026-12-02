import Invariance.Mossel.LongCode.AnalyticInput

/-!
# Local soundness of the `q`-ary long-code test from Mossel's product-influence bound

Assuming Mossel's product-influence Gaussian bound for `q`-ary long-code functions
(`ProductInfluenceGaussianBoundQary`, a form of Theorem 6.3 of Mossel, *Gaussian bounds for noise
correlation of functions*), this file proves the two local statements about balanced `q`-ary
partitions used by the influence-list soundness argument: the product-influence local bound
`LongCodeProductInfluenceLocalBound` and the thresholded list soundness
`LongCodeInfluenceListLocalSoundness`, both with Gaussian benchmark `q · J(1/q, 1/q, ρ)` plus an
arbitrarily small error.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames

noncomputable section

/--
Mossel's product-influence bound implies the long-code product-influence local bound: for
`ρ ∈ [0, 1]` and `ε > 0` there are `L`, `κ > 0` and `Λ ≥ 0` such that
`LongCodeProductInfluenceLocalBound q ρ (q · J(1/q, 1/q, ρ) + ε) Λ L` holds.

The proof applies the analytic bound to each same-answer fiber with error `ε/q` and sums the `q`
fiber inequalities when the score overlap is at most `κ`; above `κ` it uses that the cross
acceptance is at most `1`, which the linear penalty `Λ · overlap` covers for
`Λ = (1 + |σ|) / κ`, where `σ = q · J(1/q, 1/q, ρ) + ε`.
-/
theorem productInfluenceLocalBound_of_gaussianBound
    {q : ℕ} [NeZero q] {ρ ε : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hε : 0 < ε) :
    ∃ L : ℕ, ∃ κ : ℝ, ∃ Λ : ℝ,
      0 < κ ∧
        0 ≤ Λ ∧
          LongCodeProductInfluenceLocalBound q ρ
            ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + ε) Λ L := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hε_div : 0 < ε / q := div_pos hε hq_pos
  rcases H.bound (ε := ε / q) hε_div with ⟨L, κ, hκ, hbound⟩
  let σ : ℝ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + ε
  let Λ : ℝ := (1 + |σ|) / κ
  have hΛ_nonneg : 0 ≤ Λ := by
    exact div_nonneg (by positivity) (le_of_lt hκ)
  refine ⟨L, κ, Λ, hκ, hΛ_nonneg, ?_⟩
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  let overlap : ℝ := longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
  change
    longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
      ≤ σ + Λ * overlap
  have hoverlap_nonneg : 0 ≤ overlap := by
    exact longCodeInfluenceScoreOverlap_nonneg (q := q) (R := R) L π h0 h1
  by_cases hoverlap_small : overlap ≤ κ
  · unfold longCodeTransportedPartitionCrossAcceptance
      longCodePartitionCrossAcceptance longCodeTransportPartition
    calc
      ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h0 a)
            (longCodeNoise (q := q) (R := R) ρ
              (longCodePermuteRealFunc (q := q) (R := R) π (h1 a)))
          ≤
        ∑ _a : LongCodeValue q,
          (borellJ (1 / q) (1 / q) ρ + ε / q) := by
            refine Finset.sum_le_sum ?_
            intro a _ha
            have hfiber_overlap :
                longCodeFiberInfluenceProductOverlap
                    (q := q) (R := R) L π (h0 a) (h1 a)
                  ≤ κ := by
              exact (longCodeFiberInfluenceProductOverlap_le_scoreOverlap
                (q := q) (R := R) L π h0 h1 a).trans hoverlap_small
            have hfiber :=
              hbound (R := R) π (h0 a) (h1 a)
                (fun x => h0non a x)
                (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
                (fun x => h1non a x)
                (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
                hfiber_overlap
            simpa [h0bal a, h1bal a] using hfiber
      _ = σ := by
            have hq_ne : (q : ℝ) ≠ 0 := by
              exact_mod_cast (NeZero.ne q)
            simp [σ, Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
            field_simp [hq_ne]
      _ ≤ σ + Λ * overlap := by
            exact le_add_of_nonneg_right (mul_nonneg hΛ_nonneg hoverlap_nonneg)
  · have hoverlap_gt : κ < overlap := lt_of_not_ge hoverlap_small
    have hlocal_le_one :
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1 ≤ 1 :=
      longCodeTransportedPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum
    have hΛ_mul_ge : 1 + |σ| ≤ Λ * overlap := by
      have hκ_le_overlap : κ ≤ overlap := le_of_lt hoverlap_gt
      calc
        1 + |σ| = Λ * κ := by
          have hκ_ne : κ ≠ 0 := ne_of_gt hκ
          simp [Λ]
          field_simp [hκ_ne]
        _ ≤ Λ * overlap := by
          exact mul_le_mul_of_nonneg_left hκ_le_overlap hΛ_nonneg
    have hone_le_rhs : 1 ≤ σ + Λ * overlap := by
      have hσ_abs : 0 ≤ σ + |σ| := by
        linarith [neg_le_abs σ]
      linarith
    exact hlocal_le_one.trans hone_le_rhs

/--
Mossel's product-influence bound implies thresholded influence-list local soundness: for
`ρ ∈ [0, 1]` and `η > 0` there are `L` and `θ > 0` such that
`LongCodeInfluenceListLocalSoundness q ρ (q · J(1/q, 1/q, ρ) + η) L θ` holds.

The proof applies `productInfluenceLocalBound_of_gaussianBound` with error `η/2` and chooses the
list threshold `θ` so that the overlap penalty contributes at most the remaining `η/2`.
-/
theorem influenceListLocalSoundness_of_gaussianBound
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) L θ := by
  have hη_half : 0 < η / 2 := by linarith
  rcases productInfluenceLocalBound_of_gaussianBound
      (q := q) (ρ := ρ) (ε := η / 2) H hρ hη_half with
    ⟨L, _κ, Λ, _hκ, hΛ_nonneg, hprod⟩
  let B : ℝ := longCodeInfluenceScoreBudget q L
  have hB_nonneg : 0 ≤ B := by
    exact longCodeInfluenceScoreBudget_nonneg q L
  by_cases hΛ_zero : Λ = 0
  · refine ⟨L, 1, by norm_num, ?_⟩
    refine influenceListLocalSoundness_of_productInfluence_unitInterval
      (q := q) (ρ := ρ)
      (σ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2)
      (Λ := Λ) (θ := 1)
      (τ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)
      (L := L) hprod hρ (by norm_num) hΛ_nonneg ?_
    simp [hΛ_zero]
    linarith
  · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ_nonneg (Ne.symm hΛ_zero)
    have hδ_pos : 0 < (η / 2) / Λ := div_pos hη_half hΛ_pos
    rcases exists_pos_threshold_two_mul_budget_le hB_nonneg hδ_pos with
      ⟨θ, hθ_pos, hθ_budget⟩
    refine ⟨L, θ, hθ_pos, ?_⟩
    refine influenceListLocalSoundness_of_productInfluence_unitInterval
      (q := q) (ρ := ρ)
      (σ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2)
      (Λ := Λ) (θ := θ)
      (τ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)
      (L := L) hprod hρ hθ_pos hΛ_nonneg ?_
    have hpenalty : Λ * (θ * longCodeInfluenceScoreBudget q L +
        θ * longCodeInfluenceScoreBudget q L) ≤ η / 2 := by
      have hbudget :
          θ * longCodeInfluenceScoreBudget q L +
              θ * longCodeInfluenceScoreBudget q L
            ≤ (η / 2) / Λ := by
        simpa [B] using hθ_budget
      calc
        Λ * (θ * longCodeInfluenceScoreBudget q L +
              θ * longCodeInfluenceScoreBudget q L)
            ≤ Λ * ((η / 2) / Λ) := by
              exact mul_le_mul_of_nonneg_left hbudget hΛ_nonneg
        _ = η / 2 := by
              field_simp [ne_of_gt hΛ_pos]
    have hpenalty' :
        Λ * (θ * ((L : ℝ) * (1 - 1 / q)) +
            θ * ((L : ℝ) * (1 - 1 / q))) ≤ η / 2 := by
      simpa [longCodeInfluenceScoreBudget] using hpenalty
    linarith

end

end Invariance.Mossel
