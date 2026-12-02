import Invariance.Mossel.LongCode.Projection.RelaxedMIST
import Invariance.Mossel.LongCode.Projection.SamplerMass

/-!
# Soundness of the folded projection test from a no-common-influence MIST bound

For a many-to-one projection edge the left marginal of the projection sampler is in general not
uniform, but the answer fibers of folded long-code tables still have mass `1/q` under it. This file
therefore states the projection no-common-influence Majority-Is-Stablest (MIST) bound with the means
taken under the sampler marginals (`TwoFunctionProjectionMarginalNoCommonInfluenceInvarianceQary`,
`ProjectionMarginalRelaxedMISTNoCommonBoundQary`) and derives from it:

* a local bound for one edge: small projection score overlap gives cross-acceptance at most
  `σ + η`, so the cross-acceptance is at most `τ + (1 - τ)` times the indicator that the decoded
  lists are compatible (`projectionFoldedInfluenceListLocalSoundnessLR_of_marginalRelaxedMIST`);
* a global bound: averaging over the edges of a projection outer game whose bounded-list value is
  at most `ν`, the folded projection test accepts with probability at most `τ + (1 - τ) ν`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open UniqueGames

noncomputable section

namespace FiniteProbabilityMass

/--
No-common-influence MIST bound for projection edges, with sampler-marginal means: for every
projection `π` with fibers of size at most `D` and all `[0,1]`-valued `f, g` whose means under the
left and right marginals of the projection sampler are `1/q`, if every `i` has
`min(I_i^{≤L}(f), I_{π i}^{≤L}(g)) ≤ θ`, then the projection inner product of `f` and `g` is at most
`fiberBound`.

The left mean is taken under the projection-sampler left marginal, not the uniform measure on the
left cube.
-/
def TwoFunctionProjectionMarginalNoCommonInfluenceInvarianceQary
    (q : ℕ) [NeZero q] (ρ fiberBound : ℝ) (D L : ℕ) (θ : ℝ) : Prop :=
  ∀ {RL RR : ℕ},
    ∀ (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
      (π : Fin RL → Fin RR)
      (_hmult :
        ∀ j : Fin RR,
          (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
      (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR),
      (∀ x : LongCodePoint q RL, 0 ≤ f x) →
      (∀ x : LongCodePoint q RL, f x ≤ 1) →
      (∀ y : LongCodePoint q RR, 0 ≤ g y) →
      (∀ y : LongCodePoint q RR, g y ≤ 1) →
      (marginalLeft
        (projectionLRJointMass q RL RR ρ hρ π)).avg f = 1 / q →
      (marginalRight
        (projectionLRJointMass q RL RR ρ hρ π)).avg g = 1 / q →
      (∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i))
          ≤ θ) →
      longCodeProjectionInnerLR
          (q := q) (RL := RL) (RR := RR) ρ π f g
        ≤ fiberBound

/--
Hypothesis: for every `ε > 0` there are a degree `L` and `θ > 0` for which
`TwoFunctionProjectionMarginalNoCommonInfluenceInvarianceQary` holds with bound `(σ + ε) / q`.
-/
structure ProjectionMarginalRelaxedMISTNoCommonBoundQary
    (q : ℕ) [NeZero q] (ρ σ : ℝ) (D : ℕ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ θ : ℝ, 0 < θ ∧
        TwoFunctionProjectionMarginalNoCommonInfluenceInvarianceQary
          q ρ ((σ + ε) / q) D L θ

/--
If the no-common-influence bound holds at `(σ + η) / q` with threshold `θ > 0`, then for folded
tables `FL`, `FR` on a projection edge with fibers of size at most `D` whose projection score
overlap is at most `θ²`, the cross-acceptance is at most `σ + η`.
-/
theorem foldedProjectionPartitionCrossAcceptanceLR_le_of_marginalNoCommon
    {q : ℕ} [NeZero q] {ρ σ η : ℝ} {D L : ℕ} {θ : ℝ}
    (hθ_pos : 0 < θ)
    (hnoCommon :
      TwoFunctionProjectionMarginalNoCommonInfluenceInvarianceQary
        q ρ ((σ + η) / q) D L θ)
    {RL RR : ℕ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    {FL : LongCodeFunc q RL} {FR : LongCodeFunc q RR}
    (hFL : LongCodeFolded FL) (hFR : LongCodeFolded FR)
    (hoverlap :
      longCodeProjectionInfluenceScoreOverlapLR
          (q := q) (RL := RL) (RR := RR) L π
          (longCodeFiberPartition (q := q) (R := RL) FL)
          (longCodeFiberPartition (q := q) (R := RR) FR)
        ≤ θ ^ (2 : ℕ)) :
    longCodeProjectionPartitionCrossAcceptanceLR
        (q := q) (RL := RL) (RR := RR) ρ π
        (longCodeFiberPartition (q := q) (R := RL) FL)
        (longCodeFiberPartition (q := q) (R := RR) FR)
      ≤ σ + η := by
  classical
  unfold longCodeProjectionPartitionCrossAcceptanceLR
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q RR =>
          longCodeProjectionNoiseLR
              (q := q) (RL := RL) (RR := RR) ρ π
              ((longCodeFiberPartition (q := q) (R := RL) FL) a) y *
            (longCodeFiberPartition (q := q) (R := RR) FR) a y)
        ≤ ∑ _a : LongCodeValue q, (σ + η) / q := by
          refine Finset.sum_le_sum ?_
          intro a _ha
          have hleftMean :
              (marginalLeft
                (projectionLRJointMass q RL RR ρ hρ π)).avg
                  (longCodeFiber FL a)
                =
              1 / q :=
            projectionLRJointMass_marginalLeft_avg_longCodeFiber_eq_inv
              (q := q) (RL := RL) (RR := RR) hρ π hFL a
          have hrightMean :
              (marginalRight
                (projectionLRJointMass q RL RR ρ hρ π)).avg
                  (longCodeFiber FR a)
                =
              1 / q := by
            calc
              (marginalRight
                (projectionLRJointMass q RL RR ρ hρ π)).avg
                  (longCodeFiber FR a)
                  =
                longCodeMean (longCodeFiber FR a) :=
                  projectionLRJointMass_marginalRight_avg_eq_longCodeMean
                    (q := q) (RL := RL) (RR := RR) hρ π
                    (longCodeFiber FR a)
              _ = 1 / q := avg_longCodeFiber_eq_inv
                    (q := q) (R := RR) hFR a
          exact hnoCommon hρ π hmult (longCodeFiber FL a) (longCodeFiber FR a)
            (fun x => by
              by_cases hx : FL x = a <;> simp [longCodeFiber, hx])
            (fun x => by
              by_cases hx : FL x = a <;> simp [longCodeFiber, hx])
            (fun y => by
              by_cases hy : FR y = a <;> simp [longCodeFiber, hy])
            (fun y => by
              by_cases hy : FR y = a <;> simp [longCodeFiber, hy])
            hleftMean hrightMean
            (fun i =>
              projection_fiber_noCommon_of_scoreOverlap_le_sq
                (q := q) (RL := RL) (RR := RR) L
                (le_of_lt hθ_pos) π
                (longCodeFiberPartition (q := q) (R := RL) FL)
                (longCodeFiberPartition (q := q) (R := RR) FR)
                hoverlap a i)
    _ = σ + η := by
          have hq_ne : (q : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne q)
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
          field_simp [hq_ne]

/--
Local list soundness for folded tables on projection edges with fibers of size at most `D`: the
cross-acceptance of folded `FL`, `FR` is at most `τ + (1 - τ) c`, where `c` is `1` if the
degree-`L` score lists at threshold `θ` are compatible along `π` and `0` otherwise.
-/
def LongCodeProjectionFoldedInfluenceListLocalSoundnessLR
    (q : ℕ) [NeZero q] (ρ τ : ℝ) (L : ℕ) (θ : ℝ) (D : ℕ) : Prop :=
  ∀ {RL RR : ℕ},
    ∀ (π : Fin RL → Fin RR)
      (_hmult :
        ∀ j : Fin RR,
          (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
      (FL : LongCodeFunc q RL) (FR : LongCodeFunc q RR),
      LongCodeFolded FL →
      LongCodeFolded FR →
        longCodeProjectionPartitionCrossAcceptanceLR
          (q := q) (RL := RL) (RR := RR) ρ π
          (longCodeFiberPartition (q := q) (R := RL) FL)
          (longCodeFiberPartition (q := q) (R := RR) FR)
          ≤
        τ + (1 - τ) *
          (if longCodeProjectionScoreListsCompatibleLR
              (q := q) (RL := RL) (RR := RR) L θ π
              (longCodeFiberPartition (q := q) (R := RL) FL)
              (longCodeFiberPartition (q := q) (R := RR) FR)
           then 1 else 0)

/--
`ProjectionMarginalRelaxedMISTNoCommonBoundQary q ρ σ D` gives, for every `η > 0`, a degree `L`
and `θ > 0` for which local list soundness holds at `τ = σ + η`.
-/
theorem projectionFoldedInfluenceListLocalSoundnessLR_of_marginalRelaxedMIST
    {q : ℕ} [NeZero q] {ρ σ η : ℝ} {D : ℕ}
    (H : ProjectionMarginalRelaxedMISTNoCommonBoundQary q ρ σ D)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeProjectionFoldedInfluenceListLocalSoundnessLR
          q ρ (σ + η) L θ D := by
  classical
  rcases H.bound hη with ⟨L, θCommon, hθCommon_pos, hnoCommon⟩
  let B : ℝ := longCodeInfluenceScoreBudget q L
  have hB_nonneg : 0 ≤ B := longCodeInfluenceScoreBudget_nonneg q L
  have hδ_pos : 0 < θCommon ^ (2 : ℕ) := pow_pos hθCommon_pos 2
  rcases exists_pos_threshold_projection_mul_budget_le
      D hB_nonneg hδ_pos with
    ⟨θList, hθList_pos, hθList_budget⟩
  refine ⟨L, θList, hθList_pos, ?_⟩
  intro RL RR π hmult FL FR hFL hFR
  by_cases hcompat :
      longCodeProjectionScoreListsCompatibleLR
        (q := q) (RL := RL) (RR := RR) L θList π
        (longCodeFiberPartition (q := q) (R := RL) FL)
        (longCodeFiberPartition (q := q) (R := RR) FR)
  · rw [ite_eq_left hcompat]
    have hle_one :
        longCodeProjectionPartitionCrossAcceptanceLR
          (q := q) (RL := RL) (RR := RR) ρ π
          (longCodeFiberPartition (q := q) (R := RL) FL)
          (longCodeFiberPartition (q := q) (R := RR) FR) ≤ 1 :=
      longCodeProjectionPartitionCrossAcceptanceLR_le_one
        (q := q) (RL := RL) (RR := RR) hρ π
        (longCodeFiberPartition_nonneg (q := q) (R := RL) FL)
        (longCodeFiberPartition_nonneg (q := q) (R := RR) FR)
        (longCodeFiberPartition_sumsToOne (q := q) (R := RL) FL)
        (longCodeFiberPartition_sumsToOne (q := q) (R := RR) FR)
    nlinarith
  · rw [ite_eq_right hcompat]
    have hmassL :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := RL) L
        (longCodeFiberPartition_nonneg (q := q) (R := RL) FL)
        (longCodeFiberPartition_sumsToOne (q := q) (R := RL) FL)
        (longCodeFiberPartition_balanced (q := q) (R := RL) hFL)
    have hmassR :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := RR) L
        (longCodeFiberPartition_nonneg (q := q) (R := RR) FR)
        (longCodeFiberPartition_sumsToOne (q := q) (R := RR) FR)
        (longCodeFiberPartition_balanced (q := q) (R := RR) hFR)
    have hoverlap_budget :
        longCodeProjectionInfluenceScoreOverlapLR
            (q := q) (RL := RL) (RR := RR) L π
            (longCodeFiberPartition (q := q) (R := RL) FL)
            (longCodeFiberPartition (q := q) (R := RR) FR)
          ≤ θList * longCodeInfluenceScoreBudget q L +
            θList * ((D : ℝ) * longCodeInfluenceScoreBudget q L) :=
      longCodeProjectionInfluenceScoreOverlapLR_le_threshold_mul_mass_of_no_compatible
        (q := q) (RL := RL) (RR := RR) (D := D) L hθList_pos π hmult
        (longCodeFiberPartition (q := q) (R := RL) FL)
        (longCodeFiberPartition (q := q) (R := RR) FR)
        (BL := longCodeInfluenceScoreBudget q L)
        (BR := longCodeInfluenceScoreBudget q L)
        (by simpa [longCodeInfluenceScoreBudget] using hmassL)
        (by simpa [longCodeInfluenceScoreBudget] using hmassR)
        hcompat
    have hoverlap :
        longCodeProjectionInfluenceScoreOverlapLR
            (q := q) (RL := RL) (RR := RR) L π
            (longCodeFiberPartition (q := q) (R := RL) FL)
            (longCodeFiberPartition (q := q) (R := RR) FR)
          ≤ θCommon ^ (2 : ℕ) := by
      exact hoverlap_budget.trans (by simpa [B] using hθList_budget)
    have hsmall :=
      foldedProjectionPartitionCrossAcceptanceLR_le_of_marginalNoCommon
        (q := q) (ρ := ρ) (σ := σ) (η := η)
        hθCommon_pos hnoCommon hρ π hmult hFL hFR hoverlap
    simpa using hsmall

end FiniteProbabilityMass

end

end Invariance.Mossel

namespace Invariance.Mossel

open scoped BigOperators
open Mossel
open Mossel.FiniteProbabilityMass

noncomputable section

section
open UniqueGames UniqueGames.ProjectionOuter UniqueGames

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/--
Averaging local list soundness over the edges: the folded projection test value of `F` is at most
`τ + (1 - τ)` times the list value of the decoded left and right score lists.
-/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionInnerValue_le_tau_add_listValue_of_foldedLocal
    {q : ℕ} [NeZero q] {ρ τ θ : ℝ} {Ldeg : ℕ}
    (hlocal :
      LongCodeProjectionFoldedInfluenceListLocalSoundnessLR q ρ τ Ldeg θ D)
    (F : G.FoldedProofFamily q) :
    G.foldedProjectionInnerValue (q := q) ρ F ≤
      τ + (1 - τ) *
        G.listValue
          (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
          (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily) := by
  classical
  calc
    G.foldedProjectionInnerValue (q := q) ρ F
        =
      G.projectionInnerValue (q := q) ρ F.toVertexPartitionFamily := rfl
    _ ≤
      Probability.avg (fun e : G.E =>
        τ + (1 - τ) *
          (if G.listSatisfied
              (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
              (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily) e
            then 1 else 0)) := by
          unfold projectionInnerValue
          apply influenceListAvg_le_avg_of_mono
          intro e
          have hpoint :=
            hlocal (G.proj e) (G.multiplicity e)
              (F.leftTable (G.source e)) (F.rightTable (G.target e))
              (F.leftFolded (G.source e)) (F.rightFolded (G.target e))
          have hiff :=
            G.listSatisfied_decodedScoreLists_iff
              (q := q) Ldeg θ F.toVertexPartitionFamily e
          have hif :
              (if longCodeProjectionScoreListsCompatibleLR
                  (q := q) (RL := RL) (RR := RR) Ldeg θ (G.proj e)
                  (longCodeFiberPartition (q := q) (R := RL)
                    (F.leftTable (G.source e)))
                  (longCodeFiberPartition (q := q) (R := RR)
                    (F.rightTable (G.target e)))
                then (1 : ℝ) else 0)
                =
              (if G.listSatisfied
                  (G.decodedLeftScoreLists
                    (q := q) Ldeg θ F.toVertexPartitionFamily)
                  (G.decodedRightScoreLists
                    (q := q) Ldeg θ F.toVertexPartitionFamily) e
                then (1 : ℝ) else 0) := by
            by_cases hcompat :
                longCodeProjectionScoreListsCompatibleLR
                  (q := q) (RL := RL) (RR := RR) Ldeg θ (G.proj e)
                  (longCodeFiberPartition (q := q) (R := RL)
                    (F.leftTable (G.source e)))
                  (longCodeFiberPartition (q := q) (R := RR)
                    (F.rightTable (G.target e)))
            · have hlist :
                G.listSatisfied
                  (G.decodedLeftScoreLists
                    (q := q) Ldeg θ F.toVertexPartitionFamily)
                  (G.decodedRightScoreLists
                    (q := q) Ldeg θ F.toVertexPartitionFamily) e := by
                exact hiff.mpr (by
                  simpa [FoldedProofFamily.toVertexPartitionFamily] using hcompat)
              simp [hcompat, hlist]
            · have hlist :
                ¬ G.listSatisfied
                  (G.decodedLeftScoreLists
                    (q := q) Ldeg θ F.toVertexPartitionFamily)
                  (G.decodedRightScoreLists
                    (q := q) Ldeg θ F.toVertexPartitionFamily) e := by
                intro hlist
                exact hcompat (by
                  simpa [FoldedProofFamily.toVertexPartitionFamily] using hiff.mp hlist)
              simp [hcompat, hlist]
          rw [hif] at hpoint
          simpa [FoldedProofFamily.toVertexPartitionFamily] using hpoint
    _ =
      τ + (1 - τ) *
        G.listValue
          (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
          (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily) := by
          unfold listValue
          exact influenceListAvg_const_add_mul τ (1 - τ)
            (fun e : G.E =>
              if G.listSatisfied
                (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
                (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily) e
              then 1 else 0)

/--
Global soundness of the folded projection test: if local list soundness holds, the outer game is
list-sound with value `ν` for lists of size `N`, `L (1 - 1/q) / θ ≤ N` and `τ ≤ 1`, then the
folded projection test value is at most `τ + (1 - τ) ν`.
-/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionInnerValue_le_of_foldedLocal_listSound
    {q : ℕ} [NeZero q] {ρ τ θ ν : ℝ} {Ldeg N : ℕ}
    (hlocal :
      LongCodeProjectionFoldedInfluenceListLocalSoundnessLR q ρ τ Ldeg θ D)
    (hListSound : G.ListSound N N ν)
    (F : G.FoldedProofFamily q)
    (hθ : 0 < θ)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedProjectionInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  have hlocal_avg :=
    G.foldedProjectionInnerValue_le_tau_add_listValue_of_foldedLocal
      (q := q) (ρ := ρ) (τ := τ) (θ := θ) (Ldeg := Ldeg)
      hlocal F
  have hlist :
      G.listValue
          (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
          (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
        ≤ ν :=
    hListSound
      (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
      (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
      (G.decodedLeftScoreLists_card_le (q := q) Ldeg F.toVertexPartitionFamily hθ
        (by simpa [longCodeInfluenceScoreBudget] using hN))
      (G.decodedRightScoreLists_card_le (q := q) Ldeg F.toVertexPartitionFamily hθ
        (by simpa [longCodeInfluenceScoreBudget] using hN))
  have hmul :
      (1 - τ) *
          G.listValue
            (G.decodedLeftScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
            (G.decodedRightScoreLists (q := q) Ldeg θ F.toVertexPartitionFamily)
        ≤
      (1 - τ) * ν := by
    exact mul_le_mul_of_nonneg_left hlist (sub_nonneg.mpr hτ_le_one)
  nlinarith

/--
Soundness of the folded projection test from `ProjectionMarginalRelaxedMISTNoCommonBoundQary`: for
every `η > 0` there are a degree and a threshold `θ > 0` such that, whenever the outer game is
list-sound with value `ν` for lists of size `N ≥ L (1 - 1/q) / θ` and `σ + η ≤ 1`, every folded
proof has test value at most `(σ + η) + (1 - (σ + η)) ν`.
-/
theorem _root_.UniqueGames.ProjectionOuter.exists_foldedProjectionInnerValue_le_of_marginalRelaxedMIST_listSound
    {q : ℕ} [NeZero q] {ρ σ η ν : ℝ}
    (H : ProjectionMarginalRelaxedMISTNoCommonBoundQary q ρ σ D)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N N ν →
          (∀ F : G.FoldedProofFamily q,
            (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
            σ + η ≤ 1 →
              G.foldedProjectionInnerValue (q := q) ρ F
                ≤
              (σ + η) + (1 - (σ + η)) * ν) := by
  rcases projectionFoldedInfluenceListLocalSoundnessLR_of_marginalRelaxedMIST
      (q := q) (ρ := ρ) (σ := σ) (η := η) (D := D)
      H hρ hη with
    ⟨Ldeg, θ, hθ, hlocal⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound F hN hτ
  exact G.foldedProjectionInnerValue_le_of_foldedLocal_listSound
    (q := q) (ρ := ρ) (τ := σ + η) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    hlocal hListSound F hθ hN hτ

end

end

end Invariance.Mossel
