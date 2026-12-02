import Invariance.Mossel.LongCode.OverlapQary
import UniqueGames.InfluenceList.Product.Basic
import UniqueGames.InfluenceList.Product.InvarianceMeanError

/-!
# Averaged product-overlap composition

This file formalizes the average form of the product-overlap route.  A local
theorem with a linear compatible product-overlap penalty can be averaged
directly over the outer edges:

`innerValue <= sigma + Lambda * average(productOverlap)`.

Thresholding the endpoint score lists then bounds the average product-overlap
by the deterministic small-list term plus the outer list value.
-/

namespace Invariance
section

open scoped BigOperators
open UniqueGames

noncomputable section

section
open Invariance.Mossel
open Gaussian

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/-- Average compatible low-degree score overlap over the outer edge set. -/
def _root_.UniqueGames.ConstantRegime.PermutationOuter.averageLongCodeInfluenceScoreOverlap
    {q : ℕ} [NeZero q] (Ldeg : ℕ)
    (P : G.VertexPartitionFamily q) : ℝ :=
  Probability.avg fun e : G.E =>
    longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg (G.perm e)
      (P.table (G.source e)) (P.table (G.target e))
open UniqueGames.ConstantRegime.PermutationOuter

/--
The linear product-overlap local theorem averages directly: the inner value is
bounded by the base benchmark plus `Lambda` times the average product overlap.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.innerValue_le_sigma_add_lambda_mul_averageScoreOverlap
    {q : ℕ} [NeZero q] {ρ σ Λ : ℝ} {Ldeg : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (P : G.VertexPartitionFamily q) :
    G.innerValue (q := q) ρ P
      ≤ σ + Λ *
        averageLongCodeInfluenceScoreOverlap (G := G) (q := q) Ldeg P := by
  let overlap : G.E → ℝ := fun e : G.E =>
    longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg (G.perm e)
      (P.table (G.source e)) (P.table (G.target e))
  calc
    G.innerValue (q := q) ρ P
        ≤ Probability.avg (fun e : G.E => σ + Λ * overlap e) := by
          unfold UniqueGames.PermutationOuter.innerValue
          exact influenceListAvg_le_avg_of_mono fun e =>
            hprod (G.perm e) (P.table (G.source e)) (P.table (G.target e))
              (P.nonneg (G.source e)) (P.nonneg (G.target e))
              (P.sumsToOne (G.source e)) (P.sumsToOne (G.target e))
              (P.balanced (G.source e)) (P.balanced (G.target e))
    _ = σ + Λ *
        averageLongCodeInfluenceScoreOverlap (G := G) (q := q) Ldeg P := by
          unfold averageLongCodeInfluenceScoreOverlap overlap
          exact influenceListAvg_const_add_mul σ Λ
            (fun e : G.E =>
              longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg (G.perm e)
                (P.table (G.source e)) (P.table (G.target e)))

/--
The average score overlap is bounded by the small threshold error plus the
decoded outer list value.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.averageScoreOverlap_le_threshold_add_listValue
    {q : ℕ} [NeZero q] {Ldeg : ℕ} {θ : ℝ}
    (hθ : 0 ≤ θ) (P : G.VertexPartitionFamily q) :
    averageLongCodeInfluenceScoreOverlap (G := G) (q := q) Ldeg P
      ≤
    (1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
      (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) *
        G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) := by
  classical
  let B : ℝ := longCodeInfluenceScoreBudget q Ldeg
  let Ls : G.V → Finset (Fin R) :=
    G.decodedScoreLists (q := q) Ldeg θ P
  let I : G.E → ℝ := fun e : G.E =>
    if G.listSatisfied Ls e then 1 else 0
  have hpoint : ∀ e : G.E,
      longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg (G.perm e)
          (P.table (G.source e)) (P.table (G.target e))
        ≤
      (1 + 1) * B * θ + B ^ (2 : ℕ) * I e := by
    intro e
    have hraw :=
      longCodeInfluenceScoreOverlap_le_threshold_add_indicator
        (q := q) (R := R) Ldeg (π := G.perm e)
        (h0 := P.table (G.source e)) (h1 := P.table (G.target e))
        hθ
        (P.nonneg (G.source e)) (P.nonneg (G.target e))
        (P.sumsToOne (G.source e)) (P.sumsToOne (G.target e))
        (P.balanced (G.source e)) (P.balanced (G.target e))
    have hiff :
        HasCompatibleLargePair θ
            (longCodeMosselScore (q := q) (R := R) Ldeg (P.table (G.source e)))
            (longCodeMosselScore (q := q) (R := R) Ldeg (P.table (G.target e)))
            (fun i => G.perm e i)
          ↔
        G.listSatisfied Ls e := by
      rw [longCodeMosselCompatiblePair_iff_scoreListsCompatible
        (q := q) (R := R) Ldeg θ (G.perm e)
        (P.table (G.source e)) (P.table (G.target e))]
      simp [Ls, UniqueGames.PermutationOuter.listSatisfied,
        UniqueGames.PermutationOuter.decodedScoreLists,
        longCodeScoreListsCompatible]
    have hind :
        compatibleLargePairIndicator θ
            (longCodeMosselScore (q := q) (R := R) Ldeg (P.table (G.source e)))
            (longCodeMosselScore (q := q) (R := R) Ldeg (P.table (G.target e)))
            (fun i => G.perm e i)
          =
        I e := by
      unfold compatibleLargePairIndicator I
      by_cases h :
          HasCompatibleLargePair θ
            (longCodeMosselScore (q := q) (R := R) Ldeg (P.table (G.source e)))
            (longCodeMosselScore (q := q) (R := R) Ldeg (P.table (G.target e)))
            (fun i => G.perm e i)
      · have hs : G.listSatisfied Ls e := hiff.mp h
        simp [h, hs]
      · have hs : ¬ G.listSatisfied Ls e := by
          intro hs
          exact h (hiff.mpr hs)
        simp [h, hs]
    simpa [B, I, hind] using hraw
  calc
    averageLongCodeInfluenceScoreOverlap (G := G) (q := q) Ldeg P
        ≤ Probability.avg (fun e : G.E =>
            (1 + 1) * B * θ + B ^ (2 : ℕ) * I e) := by
          unfold averageLongCodeInfluenceScoreOverlap
          exact influenceListAvg_le_avg_of_mono hpoint
    _ =
      (1 + 1) * B * θ + B ^ (2 : ℕ) * G.listValue Ls := by
        unfold UniqueGames.PermutationOuter.listValue
        exact influenceListAvg_const_add_mul ((1 + 1) * B * θ)
          (B ^ (2 : ℕ)) I
    _ =
      (1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
        (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) *
          G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) := by
        rfl

/--
List soundness turns the average product-overlap into an explicit numerical
budget.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.averageScoreOverlap_le_threshold_add_listSound
    {q : ℕ} [NeZero q] {Ldeg N : ℕ} {θ ν : ℝ}
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ)) :
    averageLongCodeInfluenceScoreOverlap (G := G) (q := q) Ldeg P
      ≤
    (1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
      (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν := by
  have havg :=
    averageScoreOverlap_le_threshold_add_listValue (G := G)
      (q := q) (Ldeg := Ldeg) (θ := θ) (le_of_lt hθ) P
  have hlists :
      G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) ≤ ν :=
    hListSound (G.decodedScoreLists (q := q) Ldeg θ P)
      (G.decodedScoreLists_card_le (q := q) Ldeg P hθ
        (by simpa [longCodeInfluenceScoreBudget] using hN))
  have hmul :
      (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) *
          G.listValue (G.decodedScoreLists (q := q) Ldeg θ P)
        ≤
      (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν :=
    mul_le_mul_of_nonneg_left hlists (sq_nonneg _)
  exact havg.trans (by linarith)

/--
Average-form global soundness from a linear product-overlap theorem and outer
list soundness.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.innerValue_le_of_productInfluence_averageListSound
    {q : ℕ} [NeZero q] {ρ σ Λ θ ν : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (hΛ_nonneg : 0 ≤ Λ)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ)) :
    G.innerValue (q := q) ρ P
      ≤
    σ + Λ *
      ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
        (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := by
  have hinner :=
    innerValue_le_sigma_add_lambda_mul_averageScoreOverlap (G := G)
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (Ldeg := Ldeg) hprod P
  have hoverlap :=
    averageScoreOverlap_le_threshold_add_listSound (G := G)
      (q := q) (Ldeg := Ldeg) (N := N) (θ := θ) (ν := ν)
      hListSound P hθ hN
  have hmul :
      Λ * averageLongCodeInfluenceScoreOverlap (G := G) (q := q) Ldeg P
        ≤
      Λ * ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
        (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) :=
    mul_le_mul_of_nonneg_left hoverlap hΛ_nonneg
  linarith

/-- Folded-proof version of the average product-overlap soundness theorem. -/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.foldedInnerValue_le_of_productInfluence_averageListSound
    {q : ℕ} [NeZero q] {ρ σ Λ θ ν : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (hΛ_nonneg : 0 ≤ Λ)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hθ : 0 < θ)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ)) :
    G.foldedInnerValue (q := q) ρ F
      ≤
    σ + Λ *
      ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
        (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := by
  exact innerValue_le_of_productInfluence_averageListSound (G := G)
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (ν := ν) (Ldeg := Ldeg) (N := N)
    hprod hΛ_nonneg hListSound F.toVertexPartitionFamily hθ hN

/--
The existential linear product-invariance theorem with approximate Gaussian
means feeds the averaged product-overlap composition directly.

This keeps the product-overlap penalty averaged over edges, rather than first
converting it into a pointwise compatible-list indicator.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_of_linearProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ epsMean epsReplace ν : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
    (hepsMean_pos : 0 < epsMean)
    (hepsReplace_pos : 0 < epsReplace) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ,
      0 ≤ Λ ∧
        0 ≤ δ ∧
          ∀ {θ : ℝ} {N : ℕ},
            0 < θ →
            G.ListSound N ν →
            (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
            ∀ F : G.FoldedProofFamily q,
              G.foldedInnerValue (q := q) ρ F
                ≤
              longCodeBorellPartitionBenchmark q ρ (epsMean + epsReplace) +
                Λ *
                  ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
                    (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := by
  rcases H hepsMean_pos hepsReplace_pos with
    ⟨Ldeg, Λ, δ, hδ, ⟨Hlin⟩, hΛ⟩
  let σ : ℝ := longCodeBorellPartitionBenchmark q ρ (epsMean + epsReplace)
  have hmod :
      LongCodeProductInfluenceModulusLocalBound q ρ σ (fun t : ℝ => Λ * t) Ldeg :=
    productModulusLocalBound_of_twoEndpointProductInvarianceWithMeanError
      (q := q) (ρ := ρ)
      (epsMean := epsMean) (epsReplace := epsReplace)
      (Phi := fun t : ℝ => Λ * t) (L := Ldeg) (δ := δ) Hlin
  have hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg := by
    intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    exact hmod π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  refine ⟨Ldeg, Λ, δ, hΛ, hδ, ?_⟩
  intro θ N hθ hListSound hN F
  exact foldedInnerValue_le_of_productInfluence_averageListSound (G := G)
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (ν := ν) (Ldeg := Ldeg) (N := N)
    hprod hΛ hListSound F hθ hN

/--
Average-form folded soundness with the decoded-list threshold already chosen.

Compared with the pointwise compatible-list route, this keeps the product
overlap averaged over outer edges.  The theorem spends half of `η` on the
approximate-mean replacement and half on the thresholded score term, leaving
only the averaged list-soundness contribution
`Λ * scoreBudget^2 * ν`.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_absorbed_of_linearProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ η ν : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ,
      0 ≤ Λ ∧
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
            ∀ F : G.FoldedProofFamily q,
              G.foldedInnerValue (q := q) ρ F
                ≤
              (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η +
                Λ * ((longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := by
  let eps : ℝ := η / 4
  have heps : 0 < eps := by
    unfold eps
    positivity
  rcases exists_averageFoldedSoundness_of_linearProductInvarianceWithMeanError
      (G := G) (q := q) (ρ := ρ) (epsMean := eps) (epsReplace := eps)
      (ν := ν) H heps heps with
    ⟨Ldeg, Λ, _δ, hΛ, _hδ, hsound⟩
  let B : ℝ := longCodeInfluenceScoreBudget q Ldeg
  have hB : 0 ≤ B := by
    exact longCodeInfluenceScoreBudget_nonneg q Ldeg
  have hbench :
      longCodeBorellPartitionBenchmark q ρ (eps + eps)
        = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2 := by
    unfold longCodeBorellPartitionBenchmark borelGamma eps
    ring
  by_cases hΛ_zero : Λ = 0
  · refine ⟨Ldeg, Λ, 1, hΛ, by norm_num, ?_⟩
    intro N hListSound hN F
    have hbase :=
      hsound (θ := 1) (N := N) (by norm_num) hListSound hN F
    calc
      G.foldedInnerValue (q := q) ρ F
          ≤ longCodeBorellPartitionBenchmark q ρ (eps + eps) := by
            simpa [hΛ_zero] using hbase
      _ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2 := hbench
      _ ≤ (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η +
            Λ * ((longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := by
          simp [hΛ_zero]
          linarith
  · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ (Ne.symm hΛ_zero)
    have htarget_pos : 0 < (η / 2) / Λ := by
      positivity
    rcases exists_pos_threshold_two_mul_budget_le hB htarget_pos with
      ⟨θ, hθ, hθ_budget⟩
    refine ⟨Ldeg, Λ, θ, hΛ, hθ, ?_⟩
    intro N hListSound hN F
    have hbase :=
      hsound (θ := θ) (N := N) hθ hListSound hN F
    have hsmall :
        Λ * ((1 + 1) * B * θ) ≤ η / 2 := by
      have hrewrite : (1 + 1) * B * θ = θ * B + θ * B := by
        ring
      have hmul :
          Λ * (θ * B + θ * B) ≤ Λ * ((η / 2) / Λ) :=
        mul_le_mul_of_nonneg_left hθ_budget hΛ
      have hright : Λ * ((η / 2) / Λ) = η / 2 := by
        field_simp [ne_of_gt hΛ_pos]
      rw [hrewrite]
      simpa [hright] using hmul
    calc
      G.foldedInnerValue (q := q) ρ F
          ≤ longCodeBorellPartitionBenchmark q ρ (eps + eps) +
              Λ *
                ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
                  (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := hbase
      _ =
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2) +
            (Λ * ((1 + 1) * B * θ) +
              Λ * (B ^ (2 : ℕ) * ν)) := by
            rw [hbench]
            simp [B]
            ring
      _ ≤ (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η +
            Λ * (B ^ (2 : ℕ) * ν) := by
          linarith
      _ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η +
            Λ * ((longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := by
          simp [B]

/--
Final averaged product-overlap soundness with both small terms absorbed.

The theorem chooses a decoded-list threshold `θ` and an outer list-value budget
`ν0`.  For any outer list-soundness value `ν ≤ ν0`, the averaged overlap
composition gives folded soundness at the balanced Borell benchmark with total
error `η`.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_finalError_of_linearProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ, ∃ ν0 : ℝ,
      0 ≤ Λ ∧
        0 < θ ∧
          0 < ν0 ∧
            ∀ {ν : ℝ} {N : ℕ},
              0 ≤ ν →
              ν ≤ ν0 →
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) ρ F
                  ≤
                (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
  let eps : ℝ := η / 8
  have heps : 0 < eps := by
    unfold eps
    positivity
  rcases H (epsMean := eps) (epsReplace := eps) heps heps with
    ⟨Ldeg, Λ, δ, _hδ, ⟨Hlin⟩, hΛ⟩
  let σ : ℝ := longCodeBorellPartitionBenchmark q ρ (eps + eps)
  have hmod :
      LongCodeProductInfluenceModulusLocalBound q ρ σ (fun t : ℝ => Λ * t) Ldeg :=
    productModulusLocalBound_of_twoEndpointProductInvarianceWithMeanError
      (q := q) (ρ := ρ)
      (epsMean := eps) (epsReplace := eps)
      (Phi := fun t : ℝ => Λ * t) (L := Ldeg) (δ := δ) Hlin
  have hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg := by
    intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    exact hmod π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  let B : ℝ := longCodeInfluenceScoreBudget q Ldeg
  have hB : 0 ≤ B := by
    exact longCodeInfluenceScoreBudget_nonneg q Ldeg
  have hΛ_one_pos : 0 < Λ + 1 := by
    linarith
  have htarget_pos : 0 < (η / 4) / (Λ + 1) := by
    positivity
  rcases exists_pos_threshold_two_mul_budget_le hB htarget_pos with
    ⟨θ, hθ, hθ_budget⟩
  let ν0 : ℝ := (η / 2) / ((Λ + 1) * (B ^ (2 : ℕ) + 1))
  have hBsq_nonneg : 0 ≤ B ^ (2 : ℕ) := sq_nonneg B
  have hBsq_one_pos : 0 < B ^ (2 : ℕ) + 1 := by
    nlinarith
  have hν0_den_pos : 0 < (Λ + 1) * (B ^ (2 : ℕ) + 1) :=
    mul_pos hΛ_one_pos hBsq_one_pos
  have hν0_pos : 0 < ν0 := by
    unfold ν0
    positivity
  refine ⟨Ldeg, Λ, θ, ν0, hΛ, hθ, hν0_pos, ?_⟩
  intro ν N hν_nonneg hν_le hListSound hN F
  have hbase :=
    foldedInnerValue_le_of_productInfluence_averageListSound (G := G)
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (ν := ν) (Ldeg := Ldeg) (N := N)
      hprod hΛ hListSound F hθ hN
  have hbench :
      σ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 4 := by
    unfold σ longCodeBorellPartitionBenchmark borelGamma eps
    ring
  have hsmallThreshold :
      Λ * ((1 + 1) * B * θ) ≤ η / 4 := by
    have hrewrite : (1 + 1) * B * θ = θ * B + θ * B := by
      ring
    have hsum_nonneg : 0 ≤ θ * B + θ * B := by
      exact add_nonneg
        (mul_nonneg (le_of_lt hθ) hB)
        (mul_nonneg (le_of_lt hθ) hB)
    have hmul :
        Λ * (θ * B + θ * B) ≤ (Λ + 1) * ((η / 4) / (Λ + 1)) := by
      have hleft :
          Λ * (θ * B + θ * B)
            ≤ (Λ + 1) * (θ * B + θ * B) :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
      have hright :
          (Λ + 1) * (θ * B + θ * B)
            ≤ (Λ + 1) * ((η / 4) / (Λ + 1)) :=
        mul_le_mul_of_nonneg_left hθ_budget (le_of_lt hΛ_one_pos)
      exact hleft.trans hright
    have hcancel :
        (Λ + 1) * ((η / 4) / (Λ + 1)) = η / 4 := by
      field_simp [ne_of_gt hΛ_one_pos]
    rw [hrewrite]
    simpa [hcancel] using hmul
  have hsmallList :
      Λ * (B ^ (2 : ℕ) * ν) ≤ η / 2 := by
    have hν0_cancel :
        ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν0 = η / 2 := by
      unfold ν0
      field_simp [ne_of_gt hν0_den_pos]
    have hν_scaled :
        ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν ≤ η / 2 := by
      have hmul :=
        mul_le_mul_of_nonneg_left hν_le (le_of_lt hν0_den_pos)
      rw [hν0_cancel] at hmul
      exact hmul
    have hleft_le :
        Λ * (B ^ (2 : ℕ) * ν)
          ≤ ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν := by
      nlinarith [hΛ, hν_nonneg, hBsq_nonneg]
    exact hleft_le.trans hν_scaled
  calc
    G.foldedInnerValue (q := q) ρ F
        ≤ σ +
            Λ *
              ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
                (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := hbase
    _ =
        ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 4) +
          (Λ * ((1 + 1) * B * θ) + Λ * (B ^ (2 : ℕ) * ν)) := by
        rw [hbench]
        simp [B]
        ring
    _ ≤ (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
        linarith

end

end

end
end Invariance
