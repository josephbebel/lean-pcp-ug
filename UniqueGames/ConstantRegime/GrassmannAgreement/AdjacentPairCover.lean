import UniqueGames.GrassmannAgreement.Concrete.Basic
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives
import UniqueGames.ConstantRegime.CompressedQary.Core.GreedyCover

/-!
# Adjacent-pair cover reduction

This file formalizes the finite reduction from a cover theorem on good adjacent face-pairs to a
cover theorem for patches.  The genuinely Grassmann-specific geometry is isolated in two explicit
hypotheses:

* the map from ordered adjacent face-pairs to their span has uniform patch marginal;
* an adjacent-pair explanation implies explanation of its spanned patch.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/--
Finite adjacent-pair cover model.  `AdjPair` is the lower-dimensional ordered adjacent-pair
space, and `pairPatch` sends a pair to its spanned upper-dimensional patch.
-/
structure AdjacentPairCoverModel where
  Patch : Type u
  AdjPair : Type v
  Label : Type w
  fintypePatch : Fintype Patch
  nonemptyPatch : Nonempty Patch
  fintypeAdjPair : Fintype AdjPair
  nonemptyAdjPair : Nonempty AdjPair
  decEqLabel : DecidableEq Label
  pairPatch : AdjPair → Patch
  patchExplained : Patch → Label → Prop
  pairExplained : AdjPair → Label → Prop

namespace AdjacentPairCoverModel

attribute [instance] fintypePatch nonemptyPatch fintypeAdjPair nonemptyAdjPair decEqLabel

variable (M : AdjacentPairCoverModel)

/-- A patch is explained by some label in the candidate list. -/
def PatchExplainedByList (Λ : Finset M.Label) (W : M.Patch) : Prop :=
  ∃ ell ∈ Λ, M.patchExplained W ell

/-- An adjacent pair is explained by some label in the candidate list. -/
def PairExplainedByList (Λ : Finset M.Label) (a : M.AdjPair) : Prop :=
  ∃ ell ∈ Λ, M.pairExplained a ell

/-- Restricted adjacent-pair explanation inside a good adjacent-pair set `U`. -/
def PairExplainedByListOn (U : M.AdjPair → Prop) (Λ : Finset M.Label)
    (a : M.AdjPair) : Prop :=
  U a ∧ M.PairExplainedByList Λ a

/-- Uniform patch mass explained by a finite label list. -/
def patchExplainedMass (Λ : Finset M.Label) : ℝ := by
  classical
  exact finitePredicateMass (M.PatchExplainedByList Λ)

/-- Uniform adjacent-pair mass explained by a finite label list inside `U`. -/
def adjacentPairExplainedMass (U : M.AdjPair → Prop) (Λ : Finset M.Label) : ℝ := by
  classical
  exact finitePredicateMass (M.PairExplainedByListOn U Λ)

/-- Uniform mass of a good adjacent-pair set. -/
def adjacentPairMass (U : M.AdjPair → Prop) : ℝ := by
  classical
  exact finitePredicateMass U

/-- Labels that explain a fixed adjacent pair. -/
def pairExplainerSet [Fintype M.Label] (a : M.AdjPair)
    [DecidablePred (M.pairExplained a)] : Finset M.Label := by
  classical
  exact Finset.univ.filter (M.pairExplained a)

lemma mem_pairExplainerSet_iff [Fintype M.Label]
    {a : M.AdjPair} [DecidablePred (M.pairExplained a)] {ell : M.Label} :
    ell ∈ M.pairExplainerSet a ↔ M.pairExplained a ell := by
  classical
  simp [pairExplainerSet]

lemma pairExplainerSet_density_eq [Fintype M.Label] [Nonempty M.Label]
    (a : M.AdjPair) [DecidablePred (M.pairExplained a)] :
    ((M.pairExplainerSet a).card : ℝ) / (Fintype.card M.Label : ℝ) =
      finitePredicateMass (M.pairExplained a) := by
  classical
  unfold finitePredicateMass
  rw [Probability.avg_dite_indicator]
  simp [pairExplainerSet]

lemma adjacentPairMass_eq_weight_sum_div
    (U : M.AdjPair → Prop) [DecidablePred U] :
    M.adjacentPairMass U =
      (∑ a : M.AdjPair, if U a then (1 : ℝ) else 0) /
        (Fintype.card M.AdjPair : ℝ) := by
  classical
  unfold adjacentPairMass finitePredicateMass Probability.avg
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : U a <;> simp [h]

lemma adjacentPairExplainedMass_eq_covered_sum_div
    [Fintype M.Label]
    [∀ a : M.AdjPair, DecidablePred (M.pairExplained a)]
    (U : M.AdjPair → Prop) [DecidablePred U] (Λ : Finset M.Label) :
    M.adjacentPairExplainedMass U Λ =
      (∑ a : M.AdjPair,
          if U a ∧ ¬ Disjoint Λ (M.pairExplainerSet a) then (1 : ℝ) else 0) /
        (Fintype.card M.AdjPair : ℝ) := by
  classical
  unfold adjacentPairExplainedMass finitePredicateMass Probability.avg
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hU : U a
  · by_cases hdisj : Disjoint Λ (M.pairExplainerSet a)
    · have hnone : ¬ ∃ ell ∈ Λ, M.pairExplained a ell := by
        intro h
        rcases h with ⟨ell, hellΛ, hell⟩
        rw [Finset.disjoint_left] at hdisj
        exact hdisj hellΛ ((M.mem_pairExplainerSet_iff).2 hell)
      simp [PairExplainedByListOn, PairExplainedByList, hU, hdisj, hnone]
    · have hsome : ∃ ell ∈ Λ, M.pairExplained a ell := by
        rw [Finset.disjoint_left] at hdisj
        push Not at hdisj
        rcases hdisj with ⟨ell, hellΛ, hellC⟩
        exact ⟨ell, hellΛ, (M.mem_pairExplainerSet_iff).1 hellC⟩
      simp [PairExplainedByListOn, PairExplainedByList, hU, hdisj, hsome]
  · simp [PairExplainedByListOn, hU]

lemma adjacentPairExplainedMass_le_goodMass
    (U : M.AdjPair → Prop) (Λ : Finset M.Label) :
    M.adjacentPairExplainedMass U Λ ≤ M.adjacentPairMass U := by
  classical
  unfold adjacentPairExplainedMass adjacentPairMass
  exact finitePredicateMass_mono (fun a h => h.left)

/--
Uniform marginal of the span map from adjacent pairs to patches.

For the concrete Grassmann graph, this is supplied by the counting fact that every `k`-patch has
the same number of ordered distinct hyperplane pairs.
-/
def HasUniformPatchMarginal : Prop :=
  ∀ P : M.Patch → Prop, [DecidablePred P] →
    finitePredicateMass (fun a : M.AdjPair => P (M.pairPatch a)) =
      finitePredicateMass P

/--
If the adjacent-pair sampler has uniform patch marginal, then any adjacent-pair event whose span
always lies in a patch event has no more mass than the patch event.
-/
theorem adjacentPairMass_le_patchMass_of_uniform_marginal
    (huniform : M.HasUniformPatchMarginal)
    (A : M.AdjPair → Prop) [DecidablePred A]
    (B : M.Patch → Prop) [DecidablePred B]
    (hAB : ∀ a, A a → B (M.pairPatch a)) :
    finitePredicateMass A ≤ finitePredicateMass B := by
  calc
    finitePredicateMass A
        ≤ finitePredicateMass (fun a : M.AdjPair => B (M.pairPatch a)) :=
          finitePredicateMass_mono hAB
    _ = finitePredicateMass B := huniform B

/--
Two-face lifting: if every explained good adjacent pair explains its spanned patch, and adjacent
pairs have uniform patch marginal, then adjacent-pair explained mass is bounded by patch explained
mass.
-/
theorem patchExplainedMass_ge_adjacentPairExplainedMass
    (huniform : M.HasUniformPatchMarginal)
    (U : M.AdjPair → Prop)
    (Λ : Finset M.Label)
    (hlift :
      ∀ a, U a → M.PairExplainedByList Λ a →
        M.PatchExplainedByList Λ (M.pairPatch a)) :
    M.adjacentPairExplainedMass U Λ ≤ M.patchExplainedMass Λ := by
  classical
  unfold adjacentPairExplainedMass patchExplainedMass
  exact M.adjacentPairMass_le_patchMass_of_uniform_marginal huniform
    (M.PairExplainedByListOn U Λ)
    (M.PatchExplainedByList Λ)
    (fun a h => hlift a h.1 h.2)

/--
Adjacent-pair list-cover theorem at one dimension.

This is the clean lower-dimensional adjacent-pair cover target.
-/
def AdjacentPairListCoverAt (β L γ : ℝ) : Prop :=
  ∀ U : M.AdjPair → Prop,
    β ≤ M.adjacentPairMass U →
      ∃ Λ : Finset M.Label,
        (Λ.card : ℝ) ≤ L ∧ γ ≤ M.adjacentPairExplainedMass U Λ

/--
Base-case adjacent-pair list-cover target: every positive-density accepted adjacent-pair set has
a bounded list explaining positive adjacent-pair mass.
-/
def AdjacentPairBaseCaseListCover : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ L γ : ℝ, 0 < γ ∧ M.AdjacentPairListCoverAt β L γ

/--
Greedy adjacent-pair list cover from dense pair-explainer sets.

If every adjacent pair has at least `p`-density of labels explaining it, then for every accepted
adjacent-pair set of mass at least `β`, a list of size `ceil (1 / (p * η)) + 1` explains at
least `(1 - η) * β` adjacent-pair mass.
-/
theorem adjacentPairListCoverAt_of_densePairExplainers
    [Fintype M.Label] [Nonempty M.Label]
    [∀ a : M.AdjPair, DecidablePred (M.pairExplained a)]
    {p η β : ℝ}
    (hp0 : 0 < p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hdense :
      ∀ a : M.AdjPair,
        p ≤ finitePredicateMass (M.pairExplained a)) :
    M.AdjacentPairListCoverAt β
      (((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ))
      ((1 - η) * β) := by
  classical
  intro U hUβ
  let w : M.AdjPair → NNReal := fun a => if U a then 1 else 0
  let C : M.AdjPair → Finset M.Label := fun a => M.pairExplainerSet a
  have hdenseC :
      ∀ a : M.AdjPair, p ≤ (C a).card / (Fintype.card M.Label : ℝ) := by
    intro a
    rw [pairExplainerSet_density_eq]
    exact hdense a
  rcases finite_dense_sets_greedy_hitting_relative
      (Ω := M.Label) (I := M.AdjPair)
      w C (p := p) (α := η) hp0 hη0 hdenseC with
    ⟨Λ, hΛcard, huncovered⟩
  refine ⟨Λ, ?_, ?_⟩
  · exact_mod_cast hΛcard
  · let total : ℝ := ∑ a : M.AdjPair, if U a then (1 : ℝ) else 0
    let uncovered : ℝ :=
      ∑ a : M.AdjPair, if U a ∧ Disjoint Λ (C a) then (1 : ℝ) else 0
    let covered : ℝ :=
      ∑ a : M.AdjPair, if U a ∧ ¬ Disjoint Λ (C a) then (1 : ℝ) else 0
    have hNpos_nat : 0 < Fintype.card M.AdjPair :=
      Fintype.card_pos_iff.mpr inferInstance
    have hNpos : 0 < (Fintype.card M.AdjPair : ℝ) := by
      exact_mod_cast hNpos_nat
    have htotal_nonneg : 0 ≤ total := by
      dsimp [total]
      apply Finset.sum_nonneg
      intro a _
      by_cases hU : U a <;> simp [hU]
    have huncovered_eq :
        finiteDenseSetUncoveredMass w C Λ = uncovered := by
      unfold finiteDenseSetUncoveredMass
      dsimp [w, uncovered]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hU : U a <;>
        by_cases hD : Disjoint Λ (C a) <;>
          simp [hU, hD]
    have hsum :
        covered + uncovered = total := by
      dsimp [covered, uncovered, total]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hU : U a <;>
        by_cases hD : Disjoint Λ (C a) <;>
          simp [hU, hD]
    have hweight_total : (∑ i : M.AdjPair, (w i : ℝ)) = total := by
      dsimp [w, total]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hU : U a <;> simp [hU]
    have huncovered_le : uncovered ≤ η * total := by
      rw [← huncovered_eq]
      rw [← hweight_total]
      exact huncovered
    have hcovered_ge : (1 - η) * total ≤ covered := by
      nlinarith
    have hUβ' : β ≤ total / (Fintype.card M.AdjPair : ℝ) := by
      rw [adjacentPairMass_eq_weight_sum_div] at hUβ
      exact hUβ
    have hη_nonneg : 0 ≤ 1 - η := by
      linarith
    have htarget :
        (1 - η) * β ≤ covered / (Fintype.card M.AdjPair : ℝ) := by
      have hβ_mul :
          (1 - η) * β ≤ (1 - η) * (total / (Fintype.card M.AdjPair : ℝ)) :=
        mul_le_mul_of_nonneg_left hUβ' hη_nonneg
      have hcovered_div :
          (1 - η) * (total / (Fintype.card M.AdjPair : ℝ)) ≤
            covered / (Fintype.card M.AdjPair : ℝ) := by
        calc
          (1 - η) * (total / (Fintype.card M.AdjPair : ℝ)) =
              ((1 - η) * total) / (Fintype.card M.AdjPair : ℝ) := by
                ring
          _ ≤ covered / (Fintype.card M.AdjPair : ℝ) :=
              div_le_div_of_nonneg_right hcovered_ge (le_of_lt hNpos)
      exact le_trans hβ_mul hcovered_div
    rw [adjacentPairExplainedMass_eq_covered_sum_div]
    exact htarget

/--
Greedy cover for one fixed accepted adjacent-pair set.

Unlike `adjacentPairListCoverAt_of_densePairExplainers`, this only requires dense explainer sets
on the accepted set `U`.  This is the correct surface for locally consistent/good adjacent pairs:
pairs outside `U` may have no global explainer at all.
-/
theorem adjacentPairCover_of_densePairExplainersOn
    [Fintype M.Label] [Nonempty M.Label]
    [∀ a : M.AdjPair, DecidablePred (M.pairExplained a)]
    (U : M.AdjPair → Prop) [DecidablePred U]
    {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hdense :
      ∀ a : M.AdjPair, U a → p ≤ finitePredicateMass (M.pairExplained a)) :
    ∃ Λ : Finset M.Label,
      (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
        (1 - η) * M.adjacentPairMass U ≤ M.adjacentPairExplainedMass U Λ := by
  classical
  let w : M.AdjPair → NNReal := fun a => if U a then 1 else 0
  let C : M.AdjPair → Finset M.Label :=
    fun a => if U a then M.pairExplainerSet a else Finset.univ
  have hdenseC :
      ∀ a : M.AdjPair, p ≤ (C a).card / (Fintype.card M.Label : ℝ) := by
    intro a
    by_cases hU : U a
    · dsimp [C]
      rw [ite_eq_left hU, pairExplainerSet_density_eq]
      exact hdense a hU
    · dsimp [C]
      rw [ite_eq_right hU]
      have hcard_pos_nat : 0 < Fintype.card M.Label :=
        Fintype.card_pos_iff.mpr inferInstance
      have hcard_pos : 0 < (Fintype.card M.Label : ℝ) := by
        exact_mod_cast hcard_pos_nat
      have huniv :
          ((Finset.univ : Finset M.Label).card : ℝ) /
              (Fintype.card M.Label : ℝ) = 1 := by
        simp [hcard_pos.ne']
      rw [huniv]
      exact hp1
  rcases finite_dense_sets_greedy_hitting_relative
      (Ω := M.Label) (I := M.AdjPair)
      w C (p := p) (α := η) hp0 hη0 hdenseC with
    ⟨Λ, hΛcard, huncovered⟩
  refine ⟨Λ, ?_, ?_⟩
  · exact_mod_cast hΛcard
  · let total : ℝ := ∑ a : M.AdjPair, if U a then (1 : ℝ) else 0
    let uncovered : ℝ :=
      ∑ a : M.AdjPair, if U a ∧ Disjoint Λ (M.pairExplainerSet a) then (1 : ℝ) else 0
    let covered : ℝ :=
      ∑ a : M.AdjPair, if U a ∧ ¬ Disjoint Λ (M.pairExplainerSet a) then (1 : ℝ) else 0
    have hNpos_nat : 0 < Fintype.card M.AdjPair :=
      Fintype.card_pos_iff.mpr inferInstance
    have hNpos : 0 < (Fintype.card M.AdjPair : ℝ) := by
      exact_mod_cast hNpos_nat
    have htotal_nonneg : 0 ≤ total := by
      dsimp [total]
      apply Finset.sum_nonneg
      intro a _
      by_cases hU : U a <;> simp [hU]
    have huncovered_eq :
        finiteDenseSetUncoveredMass w C Λ = uncovered := by
      unfold finiteDenseSetUncoveredMass
      dsimp [w, C, uncovered]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hU : U a <;>
        by_cases hD : Disjoint Λ (M.pairExplainerSet a) <;>
          simp [hU, hD]
    have hsum :
        covered + uncovered = total := by
      dsimp [covered, uncovered, total]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hU : U a <;>
        by_cases hD : Disjoint Λ (M.pairExplainerSet a) <;>
          simp [hU, hD]
    have hweight_total : (∑ i : M.AdjPair, (w i : ℝ)) = total := by
      dsimp [w, total]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hU : U a <;> simp [hU]
    have huncovered_le : uncovered ≤ η * total := by
      rw [← huncovered_eq]
      rw [← hweight_total]
      exact huncovered
    have hcovered_ge : (1 - η) * total ≤ covered := by
      nlinarith
    have hmass_eq : M.adjacentPairMass U = total / (Fintype.card M.AdjPair : ℝ) := by
      rw [adjacentPairMass_eq_weight_sum_div]
    have hη_nonneg : 0 ≤ 1 - η := by
      linarith
    have htarget :
        (1 - η) * M.adjacentPairMass U ≤
          covered / (Fintype.card M.AdjPair : ℝ) := by
      rw [hmass_eq]
      calc
        (1 - η) * (total / (Fintype.card M.AdjPair : ℝ)) =
            ((1 - η) * total) / (Fintype.card M.AdjPair : ℝ) := by
              ring
        _ ≤ covered / (Fintype.card M.AdjPair : ℝ) :=
            div_le_div_of_nonneg_right hcovered_ge (le_of_lt hNpos)
    rw [adjacentPairExplainedMass_eq_covered_sum_div]
    exact htarget

/--
One-step reduction: a lower-dimensional adjacent-pair list-cover theorem plus the two-face lift
gives a patch-cover theorem.
-/
theorem patchListCover_of_adjacentPairListCover
    (hcover : M.AdjacentPairListCoverAt β L γ)
    (huniform : M.HasUniformPatchMarginal)
    (U : M.AdjPair → Prop)
    (hUβ : β ≤ M.adjacentPairMass U)
    (hlift :
      ∀ (Λ : Finset M.Label) a, U a → M.PairExplainedByList Λ a →
        M.PatchExplainedByList Λ (M.pairPatch a)) :
    ∃ Λ : Finset M.Label,
      (Λ.card : ℝ) ≤ L ∧ γ ≤ M.patchExplainedMass Λ := by
  rcases hcover U hUβ with ⟨Λ, hΛcard, hΛmass⟩
  classical
  have hlift_mass :
      M.adjacentPairExplainedMass U Λ ≤ M.patchExplainedMass Λ :=
    M.patchExplainedMass_ge_adjacentPairExplainedMass
      huniform U Λ (hlift Λ)
  exact ⟨Λ, hΛcard, le_trans hΛmass hlift_mass⟩

/--
Base-case version of the one-step cover reduction.  If the adjacent-pair base-case cover theorem
holds at density `β`, then a positive patch-cover list exists for any good adjacent-pair set of
mass at least `β`.
-/
theorem patchListCover_of_adjacentPairBaseCaseListCover
    (hbase : M.AdjacentPairBaseCaseListCover)
    {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (huniform : M.HasUniformPatchMarginal)
    (U : M.AdjPair → Prop)
    (hUβ : β ≤ M.adjacentPairMass U)
    (hlift :
      ∀ (Λ : Finset M.Label) a, U a → M.PairExplainedByList Λ a →
        M.PatchExplainedByList Λ (M.pairPatch a)) :
    ∃ L γ : ℝ, ∃ Λ : Finset M.Label,
      0 < γ ∧ (Λ.card : ℝ) ≤ L ∧ γ ≤ M.patchExplainedMass Λ := by
  rcases hbase β hβ0 hβ1 with ⟨L, γ, hγ0, hcover⟩
  rcases M.patchListCover_of_adjacentPairListCover
      hcover huniform U hUβ hlift with ⟨Λ, hΛcard, hΛmass⟩
  exact ⟨L, γ, Λ, hγ0, hΛcard, hΛmass⟩

end AdjacentPairCoverModel

/-- The concrete adjacent-pair cover model with global linear functionals as labels. -/
@[reducible] def grassmannAdjacentPairCoverModel
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S) :
    AdjacentPairCoverModel where
  Patch := GrassmannSubspace 𝔽 V k
  AdjPair := GrassmannAdjacentPair 𝔽 V r k
  Label := V →ₗ[𝔽] 𝔽
  fintypePatch := inferInstance
  nonemptyPatch := inferInstance
  fintypeAdjPair := inferInstance
  nonemptyAdjPair := inferInstance
  decEqLabel := inferInstance
  pairPatch a := a.span
  patchExplained W ell := f W = GrassmannFunctional.globalRestrict ell W
  pairExplained a ell :=
    g a.left = GrassmannFunctional.globalRestrict ell a.left ∧
      g a.right = GrassmannFunctional.globalRestrict ell a.right

/-- A good adjacent pair is one whose two face labels are inherited from its spanned patch. -/
def grassmannAdjacentPairGood (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (a : GrassmannAdjacentPair 𝔽 V r k) : Prop :=
  g a.left = GrassmannFunctional.restrict a.left_le_span (f a.span) ∧
    g a.right = GrassmannFunctional.restrict a.right_le_span (f a.span)

/--
Concrete two-face lift: if a good adjacent pair is explained by a global linear functional on both
faces, then its spanned patch is explained by the same global functional.
-/
theorem grassmann_patchExplained_of_good_adjacentPairExplained
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (a : GrassmannAdjacentPair 𝔽 V r k) (ell : V →ₗ[𝔽] 𝔽)
    (hgood : grassmannAdjacentPairGood 𝔽 V f g a)
    (hexpl :
      (grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a ell) :
    (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplained a.span ell := by
  rcases hgood with ⟨hgood_left, hgood_right⟩
  rcases hexpl with ⟨hexpl_left, hexpl_right⟩
  exact GrassmannFunctional.eq_globalRestrict_of_eq_on_sup
    a.left_le_span
    a.right_le_span
    a.span_eq_sup
    (f a.span)
    ell
    (hgood_left.symm.trans hexpl_left)
    (hgood_right.symm.trans hexpl_right)

/--
Concrete list-level lift for the Grassmann adjacent-pair cover model.
-/
theorem grassmann_patchExplainedByList_of_good_adjacentPairExplainedByList
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (Λ : Finset (V →ₗ[𝔽] 𝔽)) (a : GrassmannAdjacentPair 𝔽 V r k)
    (hgood : grassmannAdjacentPairGood 𝔽 V f g a)
    (hexpl :
      (grassmannAdjacentPairCoverModel 𝔽 V f g).PairExplainedByList Λ a) :
    (grassmannAdjacentPairCoverModel 𝔽 V f g).PatchExplainedByList Λ a.span := by
  rcases hexpl with ⟨ell, hell_mem, hell_expl⟩
  exact ⟨ell, hell_mem,
    grassmann_patchExplained_of_good_adjacentPairExplained
      𝔽 V f g a ell hgood hell_expl⟩

/--
Concrete mass lift: explained good adjacent pairs are dominated by explained patches, once the
span map from adjacent pairs to patches has uniform patch marginal.
-/
theorem grassmann_patchExplainedMass_ge_good_adjacentPairExplainedMass
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal)
    (Λ : Finset (V →ₗ[𝔽] 𝔽)) :
    (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairExplainedMass
        (grassmannAdjacentPairGood 𝔽 V f g) Λ ≤
      (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  exact
    (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass_ge_adjacentPairExplainedMass
      huniform (grassmannAdjacentPairGood 𝔽 V f g) Λ
      (fun a hgood hexpl =>
        grassmann_patchExplainedByList_of_good_adjacentPairExplainedByList
          𝔽 V f g Λ a hgood hexpl)

/--
Concrete one-step cover reduction.  The only Grassmann counting inputs left exposed are:

* the uniform marginal of the adjacent-pair span map; and
* the lower bound `hUβ` on the mass of good adjacent pairs.

Everything else is algebraic two-face gluing.
-/
theorem grassmann_patchListCover_of_good_adjacentPairListCover
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    {β L γ : ℝ}
    (hcover :
      (grassmannAdjacentPairCoverModel 𝔽 V f g).AdjacentPairListCoverAt β L γ)
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal)
    (hUβ :
      β ≤ (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
        (grassmannAdjacentPairGood 𝔽 V f g)) :
    ∃ Λ : Finset (V →ₗ[𝔽] 𝔽),
      (Λ.card : ℝ) ≤ L ∧
        γ ≤ (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  exact
    (grassmannAdjacentPairCoverModel 𝔽 V f g).patchListCover_of_adjacentPairListCover
      hcover huniform (grassmannAdjacentPairGood 𝔽 V f g) hUβ
      (fun Λ a hgood hexpl =>
        grassmann_patchExplainedByList_of_good_adjacentPairExplainedByList
          𝔽 V f g Λ a hgood hexpl)

/--
Concrete base-case cover reduction.  A base-case adjacent-pair list-cover theorem, plus uniform
span marginal and a lower bound on good adjacent-pair mass, gives a positive patch-cover list.
-/
theorem grassmann_patchListCover_of_good_adjacentPairBaseCaseListCover
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    {β : ℝ}
    (hbase : (grassmannAdjacentPairCoverModel 𝔽 V f g).AdjacentPairBaseCaseListCover)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal)
    (hUβ :
      β ≤ (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
        (grassmannAdjacentPairGood 𝔽 V f g)) :
    ∃ L γ : ℝ, ∃ Λ : Finset (V →ₗ[𝔽] 𝔽),
      0 < γ ∧ (Λ.card : ℝ) ≤ L ∧
        γ ≤ (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  exact
    (grassmannAdjacentPairCoverModel 𝔽 V f g).patchListCover_of_adjacentPairBaseCaseListCover
      hbase hβ0 hβ1 huniform (grassmannAdjacentPairGood 𝔽 V f g) hUβ
      (fun Λ a hgood hexpl =>
        grassmann_patchExplainedByList_of_good_adjacentPairExplainedByList
          𝔽 V f g Λ a hgood hexpl)

/--
Concrete patch-list cover from dense global explainers for every adjacent pair.

This packages the finite greedy hitting theorem with the Grassmann two-face lift.  To specialize
it to an explicit `q^{-(d+1)}` style bound, it remains to prove the linear-algebraic
fiber-density hypothesis `hdense`.
-/
theorem grassmann_patchListCover_of_good_adjacentPairDenseExplainers
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [Fintype (V →ₗ[𝔽] 𝔽)] [Nonempty (V →ₗ[𝔽] 𝔽)] [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [Fintype (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [Nonempty (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidablePred ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)]
    {p η β : ℝ}
    (hp0 : 0 < p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hdense :
      ∀ a : GrassmannAdjacentPair 𝔽 V r k,
        p ≤
          (((Finset.univ : Finset (grassmannAdjacentPairCoverModel 𝔽 V f g).Label).filter
              ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)).card : ℝ) /
            (Fintype.card (grassmannAdjacentPairCoverModel 𝔽 V f g).Label : ℝ))
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal)
    (hUβ :
      β ≤ (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
        (grassmannAdjacentPairGood 𝔽 V f g)) :
    ∃ Λ : Finset (V →ₗ[𝔽] 𝔽),
      (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
        (1 - η) * β ≤
          (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  have hcover :
      (grassmannAdjacentPairCoverModel 𝔽 V f g).AdjacentPairListCoverAt β
        (((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ))
        ((1 - η) * β) :=
    (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairListCoverAt_of_densePairExplainers
      hp0 hη0 hη1 (by
        intro a
        change GrassmannAdjacentPair 𝔽 V r k at a
        unfold finitePredicateMass
        rw [Probability.avg_dite_indicator]
        exact hdense a)
  exact
    grassmann_patchListCover_of_good_adjacentPairListCover
      𝔽 V f g hcover huniform hUβ

/--
Concrete fixed-good-set patch cover from dense explainers on good adjacent pairs only.

This is the corrected version of the all-dimensions adjacent-pair cover step: density is required
only on the good/locally-consistent adjacent pairs whose mass is being covered.
-/
theorem grassmann_patchListCover_of_goodAdjacentPairDenseExplainersOn
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)] [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [Fintype (V →ₗ[𝔽] 𝔽)] [Nonempty (V →ₗ[𝔽] 𝔽)] [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [Fintype (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [Nonempty (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidablePred ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)]
    {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hdense :
      ∀ a : GrassmannAdjacentPair 𝔽 V r k,
        grassmannAdjacentPairGood 𝔽 V f g a →
          p ≤
            (((Finset.univ : Finset (grassmannAdjacentPairCoverModel 𝔽 V f g).Label).filter
                ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)).card : ℝ) /
              (Fintype.card (grassmannAdjacentPairCoverModel 𝔽 V f g).Label : ℝ))
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal) :
    ∃ Λ : Finset (V →ₗ[𝔽] 𝔽),
      (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
        (1 - η) *
            (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
              (grassmannAdjacentPairGood 𝔽 V f g) ≤
          (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  have hcover :
      ∃ Λ : Finset (grassmannAdjacentPairCoverModel 𝔽 V f g).Label,
        (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
          (1 - η) *
              (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
                (grassmannAdjacentPairGood 𝔽 V f g) ≤
            (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairExplainedMass
              (grassmannAdjacentPairGood 𝔽 V f g) Λ :=
    (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairCover_of_densePairExplainersOn
      (grassmannAdjacentPairGood 𝔽 V f g) hp0 hp1 hη0 hη1 (by
        intro a hgood
        change GrassmannAdjacentPair 𝔽 V r k at a
        unfold finitePredicateMass
        rw [Probability.avg_dite_indicator]
        exact hdense a hgood)
  rcases hcover with ⟨Λ, hΛcard, hΛmass⟩
  have hlift :
      (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairExplainedMass
          (grassmannAdjacentPairGood 𝔽 V f g) Λ ≤
        (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ :=
    grassmann_patchExplainedMass_ge_good_adjacentPairExplainedMass
      𝔽 V f g huniform Λ
  exact ⟨Λ, hΛcard, le_trans hΛmass hlift⟩

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
