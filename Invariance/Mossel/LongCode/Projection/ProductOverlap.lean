import UniqueGames.InfluenceList.Projection.LabelCoverProduct
import Invariance.Mossel.LongCode.LocalProductSoundness
import Gaussian.Borell.J.Basic

/-!
# Projection product-overlap soundness

This file is the projection analogue of `Invariance.Mossel.LongCode.LocalProductSoundness`. It
states the analytic Gaussian bound for the bipartite long-code projection sampler (the
block form of the Majority is Stablest theorem of Mossel, *Gaussian bounds for noise correlation
of functions*) as a small-product-overlap statement, `ProjectionProductInfluenceGaussianBoundQary`,
and proves the finite consequences used in the soundness analysis of projection Label Cover:

* same-answer fiber product overlap is bounded by the partition score overlap;
* small-overlap soundness linearizes to `LongCodeProjectionProductInfluenceLocalBoundLR`;
* for a bounded-multiplicity projection edge this yields the thresholded local list-soundness
  statement `LongCodeProjectionInfluenceListLocalSoundnessLR`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open UniqueGames

noncomputable section

/--
Fiberwise product overlap for a bipartite projection edge: the sum over left coordinates `i` of
the left low-degree influence of `f` at `i` times the right low-degree influence of `g` at the
projected coordinate `π i`. This is the statistic that appears in the one-fiber projection
replacement theorem.
-/
def longCodeProjectionFiberInfluenceProductOverlapLR
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) : ℝ :=
  ∑ i : Fin RL,
    longCodeLowDegreeInfluence (q := q) (R := RL) L f i *
      longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i)

/-- Bipartite projection fiber product-overlap is nonnegative. -/
theorem longCodeProjectionFiberInfluenceProductOverlapLR_nonneg
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) :
    0 ≤ longCodeProjectionFiberInfluenceProductOverlapLR
      (q := q) (RL := RL) (RR := RR) L π f g := by
  unfold longCodeProjectionFiberInfluenceProductOverlapLR
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg
      (longCodeLowDegreeInfluence_nonneg (q := q) (R := RL) L f i)
      (longCodeLowDegreeInfluence_nonneg (q := q) (R := RR) L g (π i))

/--
The sum of same-answer fiber product overlaps is bounded by the bipartite projection score
overlap.
-/
theorem sum_longCodeProjectionFiberInfluenceProductOverlapLR_le_scoreOverlap
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) :
    (∑ a : LongCodeValue q,
      longCodeProjectionFiberInfluenceProductOverlapLR
        (q := q) (RL := RL) (RR := RR) L π (hL a) (hR a))
      ≤
    longCodeProjectionInfluenceScoreOverlapLR
      (q := q) (RL := RL) (RR := RR) L π hL hR := by
  classical
  unfold longCodeProjectionFiberInfluenceProductOverlapLR
    longCodeProjectionInfluenceScoreOverlapLR
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro i _hi
  let IL : LongCodeValue q → ℝ :=
    fun a => longCodeLowDegreeInfluence (q := q) (R := RL) L (hL a) i
  let IR : LongCodeValue q → ℝ :=
    fun a => longCodeLowDegreeInfluence (q := q) (R := RR) L (hR a) (π i)
  have hIL_nonneg : ∀ a, 0 ≤ IL a := by
    intro a
    exact longCodeLowDegreeInfluence_nonneg (q := q) (R := RL) L (hL a) i
  have hIR_nonneg : ∀ a, 0 ≤ IR a := by
    intro a
    exact longCodeLowDegreeInfluence_nonneg (q := q) (R := RR) L (hR a) (π i)
  have hIR_le_sum : ∀ a, IR a ≤ ∑ b : LongCodeValue q, IR b := by
    intro a
    exact Finset.single_le_sum
      (fun b _hb => hIR_nonneg b) (Finset.mem_univ a)
  calc
    ∑ a : LongCodeValue q, IL a * IR a
        ≤ ∑ a : LongCodeValue q, IL a * (∑ b : LongCodeValue q, IR b) := by
          exact Finset.sum_le_sum fun a _ha =>
            mul_le_mul_of_nonneg_left (hIR_le_sum a) (hIL_nonneg a)
    _ = (∑ a : LongCodeValue q, IL a) * (∑ b : LongCodeValue q, IR b) := by
          rw [Finset.sum_mul]
    _ =
        longCodeInfluenceScore (q := q) (R := RL) L hL i *
          longCodeInfluenceScore (q := q) (R := RR) L hR (π i) := by
          rfl

/-- A single same-answer fiber overlap is bounded by the partition score overlap. -/
theorem longCodeProjectionFiberInfluenceProductOverlapLR_le_scoreOverlap
    {q RL RR : ℕ} [NeZero q] (L : ℕ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR) (a : LongCodeValue q) :
    longCodeProjectionFiberInfluenceProductOverlapLR
        (q := q) (RL := RL) (RR := RR) L π (hL a) (hR a)
      ≤
    longCodeProjectionInfluenceScoreOverlapLR
      (q := q) (RL := RL) (RR := RR) L π hL hR := by
  have hsingle :
      longCodeProjectionFiberInfluenceProductOverlapLR
          (q := q) (RL := RL) (RR := RR) L π (hL a) (hR a)
        ≤
      ∑ b : LongCodeValue q,
        longCodeProjectionFiberInfluenceProductOverlapLR
          (q := q) (RL := RL) (RR := RR) L π (hL b) (hR b) := by
    exact Finset.single_le_sum
      (fun b _hb =>
        longCodeProjectionFiberInfluenceProductOverlapLR_nonneg
          (q := q) (RL := RL) (RR := RR) L π (hL b) (hR b))
      (Finset.mem_univ a)
  exact hsingle.trans
    (sum_longCodeProjectionFiberInfluenceProductOverlapLR_le_scoreOverlap
      (q := q) (RL := RL) (RR := RR) L π hL hR)

/--
Small-overlap soundness for the bipartite projection sampler at value `τ`: there are a degree
cutoff `L` and a threshold `κ > 0` such that every pair of nonnegative, balanced influence
partitions summing to one whose projection score overlap is at most `κ` has partition cross
acceptance at most `τ`.

For a projection with right-fiber multiplicity `D`, `τ` is meant to be the Borell benchmark for a
uniform block maximal-correlation constant strictly below one.
-/
def ProjectionPartitionProductOverlapSoundnessQary
    (q : ℕ) [NeZero q] (ρ τ : ℝ) : Prop :=
  ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ {RL RR : ℕ},
      ∀ (π : Fin RL → Fin RR)
        (hL : LongCodeInfluencePartition q RL)
        (hR : LongCodeInfluencePartition q RR),
        LongCodeInfluencePartitionNonneg hL →
        LongCodeInfluencePartitionNonneg hR →
        LongCodeInfluencePartitionSumsToOne hL →
        LongCodeInfluencePartitionSumsToOne hR →
        LongCodeInfluencePartitionBalanced hL →
        LongCodeInfluencePartitionBalanced hR →
        longCodeProjectionInfluenceScoreOverlapLR
          (q := q) (RL := RL) (RR := RR) L π hL hR ≤ κ →
          longCodeProjectionPartitionCrossAcceptanceLR
              (q := q) (RL := RL) (RR := RR) ρ π hL hR
            ≤ τ

/--
The projection product-influence Gaussian bound at benchmark `σ`: for every `ε > 0`,
`ProjectionPartitionProductOverlapSoundnessQary q ρ (σ + ε)` holds. The results below take it as a
hypothesis.
-/
def ProjectionProductInfluenceGaussianBoundQary
    (q : ℕ) [NeZero q] (ρ σ : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ProjectionPartitionProductOverlapSoundnessQary q ρ (σ + ε)

/--
Small-overlap projection soundness linearizes to the local product-overlap bound
`LongCodeProjectionProductInfluenceLocalBoundLR`, with penalty `Λ = (1 + |τ|) / κ`.
-/
theorem projectionProductInfluenceLocalBoundLR_of_partitionProductOverlapSoundness
    {q : ℕ} [NeZero q] {ρ τ : ℝ}
    (H : ProjectionPartitionProductOverlapSoundnessQary q ρ τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ∃ L : ℕ, ∃ κ : ℝ, ∃ Λ : ℝ,
      0 < κ ∧ 0 ≤ Λ ∧
        LongCodeProjectionProductInfluenceLocalBoundLR q ρ τ Λ L := by
  rcases H with ⟨L, κ, hκ, hsmall⟩
  let Λ : ℝ := (1 + |τ|) / κ
  have hΛ_nonneg : 0 ≤ Λ := by
    exact div_nonneg (by positivity) (le_of_lt hκ)
  refine ⟨L, κ, Λ, hκ, hΛ_nonneg, ?_⟩
  intro RL RR π hL hR hLnon hRnon hLsum hRsum hLbal hRbal
  let overlap : ℝ :=
    longCodeProjectionInfluenceScoreOverlapLR
      (q := q) (RL := RL) (RR := RR) L π hL hR
  change
    longCodeProjectionPartitionCrossAcceptanceLR
        (q := q) (RL := RL) (RR := RR) ρ π hL hR
      ≤ τ + Λ * overlap
  have hoverlap_nonneg : 0 ≤ overlap := by
    exact longCodeProjectionInfluenceScoreOverlapLR_nonneg
      (q := q) (RL := RL) (RR := RR) L π hL hR
  by_cases hoverlap_small : overlap ≤ κ
  · have hacc :=
      hsmall π hL hR hLnon hRnon hLsum hRsum hLbal hRbal hoverlap_small
    exact hacc.trans
      (le_add_of_nonneg_right (mul_nonneg hΛ_nonneg hoverlap_nonneg))
  · have hoverlap_gt : κ < overlap := lt_of_not_ge hoverlap_small
    have hlocal_le_one :
        longCodeProjectionPartitionCrossAcceptanceLR
            (q := q) (RL := RL) (RR := RR) ρ π hL hR ≤ 1 :=
      longCodeProjectionPartitionCrossAcceptanceLR_le_one
        (q := q) (RL := RL) (RR := RR) hρ π hLnon hRnon hLsum hRsum
    have hΛ_mul_ge : 1 + |τ| ≤ Λ * overlap := by
      have hκ_le_overlap : κ ≤ overlap := le_of_lt hoverlap_gt
      calc
        1 + |τ| = Λ * κ := by
          have hκ_ne : κ ≠ 0 := ne_of_gt hκ
          simp [Λ]
          field_simp [hκ_ne]
        _ ≤ Λ * overlap := by
          exact mul_le_mul_of_nonneg_left hκ_le_overlap hΛ_nonneg
    have hone_le_rhs : 1 ≤ τ + Λ * overlap := by
      have hτ_abs : 0 ≤ τ + |τ| := by
        linarith [neg_le_abs τ]
      linarith
    exact hlocal_le_one.trans hone_le_rhs

/--
The projection Gaussian bound gives the local product-overlap bound at value `σ + ε` with a
linear penalty.
-/
theorem projectionProductInfluenceLocalBoundLR_of_gaussianBound
    {q : ℕ} [NeZero q] {ρ σ ε : ℝ}
    (H : ProjectionProductInfluenceGaussianBoundQary q ρ σ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hε : 0 < ε) :
    ∃ L : ℕ, ∃ κ : ℝ, ∃ Λ : ℝ,
      0 < κ ∧ 0 ≤ Λ ∧
        LongCodeProjectionProductInfluenceLocalBoundLR q ρ (σ + ε) Λ L :=
  projectionProductInfluenceLocalBoundLR_of_partitionProductOverlapSoundness
    (q := q) (ρ := ρ) (τ := σ + ε) (H hε) hρ

/--
Choose a positive threshold so the multiplicity-aware projection product
penalty is at most a requested tolerance.
-/
theorem exists_pos_threshold_projection_mul_budget_le
    (D : ℕ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ * B + θ * ((D : ℝ) * B) ≤ δ := by
  let A : ℝ := B + (D : ℝ) * B
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg hB (mul_nonneg (by positivity) hB)
  let θ : ℝ := δ / (2 * (A + 1))
  have hden_pos : 0 < 2 * (A + 1) := by nlinarith
  refine ⟨θ, ?_, ?_⟩
  · positivity
  · have hden_ne : 2 * (A + 1) ≠ 0 := ne_of_gt hden_pos
    have hrewrite : θ * B + θ * ((D : ℝ) * B) = δ * A / (2 * (A + 1)) := by
      unfold θ A
      field_simp [hden_ne]
    rw [hrewrite]
    rw [div_le_iff₀ hden_pos]
    nlinarith

/--
The projection Gaussian bound gives thresholded local list soundness at value `σ + η` for
projection edges of right-fiber multiplicity at most `D`.
-/
theorem projectionInfluenceListLocalSoundnessLR_of_gaussianBound
    {q : ℕ} [NeZero q] {ρ σ η : ℝ} {D : ℕ}
    (H : ProjectionProductInfluenceGaussianBoundQary q ρ σ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeProjectionInfluenceListLocalSoundnessLR
          q ρ (σ + η) L θ D := by
  have hη_half : 0 < η / 2 := by linarith
  rcases projectionProductInfluenceLocalBoundLR_of_gaussianBound
      (q := q) (ρ := ρ) (σ := σ) (ε := η / 2)
      H hρ hη_half with
    ⟨L, _κ, Λ, _hκ, hΛ_nonneg, hprod⟩
  let B : ℝ := longCodeInfluenceScoreBudget q L
  have hB_nonneg : 0 ≤ B := by
    exact longCodeInfluenceScoreBudget_nonneg q L
  by_cases hΛ_zero : Λ = 0
  · refine ⟨L, 1, by norm_num, ?_⟩
    refine projectionInfluenceListLocalSoundnessLR_of_productInfluence_unitInterval
      (q := q) (ρ := ρ)
      (σ := σ + η / 2) (Λ := Λ) (θ := 1)
      (τ := σ + η) (L := L) (D := D)
      hprod hρ (by norm_num) hΛ_nonneg ?_
    simp [longCodeProjectionProductThresholdBenchmarkLR, hΛ_zero]
    linarith
  · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ_nonneg (Ne.symm hΛ_zero)
    have hδ_pos : 0 < (η / 2) / Λ := div_pos hη_half hΛ_pos
    rcases exists_pos_threshold_projection_mul_budget_le
        D hB_nonneg hδ_pos with
      ⟨θ, hθ_pos, hθ_budget⟩
    refine ⟨L, θ, hθ_pos, ?_⟩
    refine projectionInfluenceListLocalSoundnessLR_of_productInfluence_unitInterval
      (q := q) (ρ := ρ)
      (σ := σ + η / 2) (Λ := Λ) (θ := θ)
      (τ := σ + η) (L := L) (D := D)
      hprod hρ hθ_pos hΛ_nonneg ?_
    have hpenalty :
        Λ * (θ * longCodeInfluenceScoreBudget q L +
            θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) ≤ η / 2 := by
      have hbudget :
          θ * longCodeInfluenceScoreBudget q L +
              θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)
            ≤ (η / 2) / Λ := by
        simpa [B] using hθ_budget
      calc
        Λ * (θ * longCodeInfluenceScoreBudget q L +
              θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L))
            ≤ Λ * ((η / 2) / Λ) := by
              exact mul_le_mul_of_nonneg_left hbudget hΛ_nonneg
        _ = η / 2 := by
              field_simp [ne_of_gt hΛ_pos]
    simpa [longCodeProjectionProductThresholdBenchmarkLR] using by
      nlinarith

end

end Invariance.Mossel
