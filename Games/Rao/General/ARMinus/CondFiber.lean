import Probability.FDist.Information.ConditionalMutualInfo
import Games.Rao.General.Claim30.Final

/-!
# Conditional-fiber form of the general-game `A R_{-i}` Claim 30 estimates

Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
compares the public variable `A R_{-i}` after conditioning on the question pair `(X_i, Y_i)` with
the same variable after conditioning only on `X_i` or only on `Y_i`. For general games these
comparisons are two weighted TV errors (`generalRaoARMinusLeftTrueReferenceTvError` and its Bob
counterpart). This file identifies them as conditional-fiber TV quantities (`FDist.condFiberTv`)
of the conditioned Rao source, the form in which Corollary 27 bounds them, and deduces the Claim 30
conclusion from bounds on those quantities.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty A]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] in
local instance _root_.Games.Game.localARMinusCondFiberSelectedAnswersNonempty
    {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] [Nonempty A] in
local instance _root_.Games.Game.localARMinusCondFiberGeneralRaoRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

/-- The Alice endpoint-to-full-pair `A R_{-i}` error is exactly the conditional-fiber TV of
Rao's paper variable, with the target question pair coarsened to Alice's target question. -/
theorem _root_.Games.Game.generalRaoARMinusLeftTrueReferenceTvError_eq_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j =
      FDist.condFiberTv
        ((G.conditionedQuestionsOnWins n σ S hS).prod (FDist.iid generalRaoFairBool n))
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
        Prod.fst
        (fun rv =>
          generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)) := by
  classical
  let Q : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let M : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := Q.prod M
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y := fun rv => rv.1 j
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)
  let : Nonempty (Fin n → X × Y) := FDist.nonempty_of_fdist Q
  unfold generalRaoARMinusLeftTrueReferenceTvError FDist.condFiberTv FDist.fiberTv
  refine Finset.sum_congr rfl ?_
  intro xy _hxy
  have hbase : (μ.map Fine).p xy = (Q.map fun q => q j).p xy := by
    simpa [μ, Fine, Q, M] using
      congrArg (fun D : FDist (X × Y) => D.p xy)
        (FDist.prod_map_fst_fn Q M (fun q : Fin n → X × Y => q j))
  by_cases hxyzero : (Q.map fun q => q j).p xy = 0
  · calc
      (((Q.map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1).val
            (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val)
          = 0 := by
            rw [hxyzero]
            simp
      _ =
        ((μ.map Fine).p xy : ℝ) *
          FDist.tv
            (FDist.condLawGiven μ Fine Zvar xy)
            (FDist.condLawGivenCoarse μ Fine Prod.fst Zvar xy.1) := by
            rw [hbase, hxyzero]
            simp
  · have hx : (Q.map (fun q : Fin n → X × Y => qx q j)).p xy.1 ≠ 0 := by
      have hmap :=
        FDist.map_point_ne_zero_of_point_ne_zero
          (Q.map (fun q : Fin n → X × Y => q j)) Prod.fst hxyzero
      simpa [Q, FDist.map_map, qx] using hmap
    have hfine :
        FDist.condLawGiven μ Fine Zvar xy =
          G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy := by
      dsimp [μ, Fine, Zvar, Q, M]
      calc
        FDist.condLawGiven (Q.prod M)
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))
            xy =
          (((Q.map fun q => (q j, q)).condFst xy).prod M).map
              (fun qv =>
                generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2)) := by
            exact
              FDist.condLawGiven_prod_fst_event_map
                Q M
                (fun q : Fin n → X × Y => q j)
                (fun qv =>
                  generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2))
                xy hxyzero
        _ = G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy := by
            unfold generalRaoARMinusTrueReferenceLaw generalRaoSampleGivenCoordPair
              conditionedRawQuestionsGivenCoordPair conditionedRawQuestionsWithCoordPair
            dsimp [Q, M]
            rw [FDist.map_map]
    have hcoarse :
        FDist.condLawGivenCoarse μ Fine Prod.fst Zvar xy.1 =
          G.generalRaoARMinusGivenAliceCoord n σ S hS j xy.1 := by
      dsimp [μ, Fine, Zvar, Q, M]
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      change
        FDist.condLawGiven (Q.prod M)
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qx rv.1 j)
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))
            xy.1 =
          G.generalRaoARMinusGivenAliceCoord n σ S hS j xy.1
      calc
        FDist.condLawGiven (Q.prod M)
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qx rv.1 j)
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))
            xy.1 =
          (((Q.map fun q => (qx q j, q)).condFst xy.1).prod M).map
              (fun qv =>
                generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2)) := by
            exact
              FDist.condLawGiven_prod_fst_event_map
                Q M
                (fun q : Fin n → X × Y => qx q j)
                (fun qv =>
                  generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2))
                xy.1 hx
        _ = G.generalRaoARMinusGivenAliceCoord n σ S hS j xy.1 := by
            unfold generalRaoARMinusGivenAliceCoord generalRaoSampleGivenAliceCoord
              conditionedRawQuestionsGivenAliceCoord conditionedRawQuestionsWithAliceCoord
            dsimp [Q, M]
            rw [FDist.map_map]
    calc
      (((Q.map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1).val
            (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val)
        =
        ((Q.map fun q => q j).p xy : ℝ) *
          FDist.tv
            (FDist.condLawGiven μ Fine Zvar xy)
            (FDist.condLawGivenCoarse μ Fine Prod.fst Zvar xy.1) := by
          congr 1
          simp [generalRaoARMinusTripleReferenceDA, generalRaoARMinusTripleReferenceDTrue,
            ← hfine, ← hcoarse, FDist.tv_comm]
      _ =
        ((μ.map Fine).p xy : ℝ) *
          FDist.tv
            (FDist.condLawGiven μ Fine Zvar xy)
            (FDist.condLawGivenCoarse μ Fine Prod.fst Zvar xy.1) := by
          rw [← hbase]

/-- The Bob endpoint-to-full-pair `A R_{-i}` error is exactly the conditional-fiber TV of
Rao's paper variable, with the target question pair coarsened to Bob's target question. -/
theorem _root_.Games.Game.generalRaoARMinusRightTrueReferenceTvError_eq_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j =
      FDist.condFiberTv
        ((G.conditionedQuestionsOnWins n σ S hS).prod (FDist.iid generalRaoFairBool n))
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
        Prod.snd
        (fun rv =>
          generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)) := by
  classical
  let Q : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let M : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := Q.prod M
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y := fun rv => rv.1 j
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)
  let : Nonempty (Fin n → X × Y) := FDist.nonempty_of_fdist Q
  unfold generalRaoARMinusRightTrueReferenceTvError FDist.condFiberTv FDist.fiberTv
  refine Finset.sum_congr rfl ?_
  intro xy _hxy
  have hbase : (μ.map Fine).p xy = (Q.map fun q => q j).p xy := by
    simpa [μ, Fine, Q, M] using
      congrArg (fun D : FDist (X × Y) => D.p xy)
        (FDist.prod_map_fst_fn Q M (fun q : Fin n → X × Y => q j))
  by_cases hxyzero : (Q.map fun q => q j).p xy = 0
  · calc
      (((Q.map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
            (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val)
          = 0 := by
            rw [hxyzero]
            simp
      _ =
        ((μ.map Fine).p xy : ℝ) *
          FDist.tv
            (FDist.condLawGiven μ Fine Zvar xy)
            (FDist.condLawGivenCoarse μ Fine Prod.snd Zvar xy.2) := by
            rw [hbase, hxyzero]
            simp
  · have hy : (Q.map (fun q : Fin n → X × Y => qy q j)).p xy.2 ≠ 0 := by
      have hmap :=
        FDist.map_point_ne_zero_of_point_ne_zero
          (Q.map (fun q : Fin n → X × Y => q j)) Prod.snd hxyzero
      simpa [Q, FDist.map_map, qy] using hmap
    have hfine :
        FDist.condLawGiven μ Fine Zvar xy =
          G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy := by
      dsimp [μ, Fine, Zvar, Q, M]
      calc
        FDist.condLawGiven (Q.prod M)
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))
            xy =
          (((Q.map fun q => (q j, q)).condFst xy).prod M).map
              (fun qv =>
                generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2)) := by
            exact
              FDist.condLawGiven_prod_fst_event_map
                Q M
                (fun q : Fin n → X × Y => q j)
                (fun qv =>
                  generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2))
                xy hxyzero
        _ = G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy := by
            unfold generalRaoARMinusTrueReferenceLaw generalRaoSampleGivenCoordPair
              conditionedRawQuestionsGivenCoordPair conditionedRawQuestionsWithCoordPair
            dsimp [Q, M]
            rw [FDist.map_map]
    have hcoarse :
        FDist.condLawGivenCoarse μ Fine Prod.snd Zvar xy.2 =
          G.generalRaoARMinusGivenBobCoord n σ S hS j xy.2 := by
      dsimp [μ, Fine, Zvar, Q, M]
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      change
        FDist.condLawGiven (Q.prod M)
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qy rv.1 j)
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))
            xy.2 =
          G.generalRaoARMinusGivenBobCoord n σ S hS j xy.2
      calc
        FDist.condLawGiven (Q.prod M)
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qy rv.1 j)
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))
            xy.2 =
          (((Q.map fun q => (qy q j, q)).condFst xy.2).prod M).map
              (fun qv =>
                generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2)) := by
            exact
              FDist.condLawGiven_prod_fst_event_map
                Q M
                (fun q : Fin n → X × Y => qy q j)
                (fun qv =>
                  generalRaoARMinusOfSample (G.generalRaoSample n σ S j qv.1 qv.2))
                xy.2 hy
        _ = G.generalRaoARMinusGivenBobCoord n σ S hS j xy.2 := by
            unfold generalRaoARMinusGivenBobCoord generalRaoSampleGivenBobCoord
              conditionedRawQuestionsGivenBobCoord conditionedRawQuestionsWithBobCoord
            dsimp [Q, M]
            rw [FDist.map_map]
    calc
      (((Q.map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
            (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val)
        =
        ((Q.map fun q => q j).p xy : ℝ) *
          FDist.tv
            (FDist.condLawGiven μ Fine Zvar xy)
            (FDist.condLawGivenCoarse μ Fine Prod.snd Zvar xy.2) := by
          congr 1
          simp [generalRaoARMinusTripleReferenceDB, generalRaoARMinusTripleReferenceDTrue,
            ← hfine, ← hcoarse]
      _ =
        ((μ.map Fine).p xy : ℝ) *
          FDist.tv
            (FDist.condLawGiven μ Fine Zvar xy)
            (FDist.condLawGivenCoarse μ Fine Prod.snd Zvar xy.2) := by
          rw [← hbase]

/-- If the Alice conditional-fiber TV of `A R_{-i}`, averaged over the coordinates outside `S`, is
at most `γ`, then so is the averaged Alice endpoint-to-full-pair error
`generalRaoARMinusLeftTrueReferenceTvError`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ : ℝ}
    (hcond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.fst
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ γ) :
    avgOutside S (fun j =>
      G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ := by
  have heq :
      (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j)
        =
      (fun j =>
        FDist.condFiberTv
          ((G.conditionedQuestionsOnWins n σ S hS).prod
            (FDist.iid generalRaoFairBool n))
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
          Prod.fst
          (fun rv =>
            generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))) := by
    funext j
    exact G.generalRaoARMinusLeftTrueReferenceTvError_eq_condFiberTv n σ S hS j
  rw [heq]
  exact hcond

/-- If the Bob conditional-fiber TV of `A R_{-i}`, averaged over the coordinates outside `S`, is
at most `γ`, then so is the averaged Bob endpoint-to-full-pair error
`generalRaoARMinusRightTrueReferenceTvError`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ : ℝ}
    (hcond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.snd
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ γ) :
    avgOutside S (fun j =>
      G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ := by
  have heq :
      (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j)
        =
      (fun j =>
        FDist.condFiberTv
          ((G.conditionedQuestionsOnWins n σ S hS).prod
            (FDist.iid generalRaoFairBool n))
          (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
          Prod.snd
          (fun rv =>
            generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2))) := by
    funext j
    exact G.generalRaoARMinusRightTrueReferenceTvError_eq_condFiberTv n σ S hS j
  rw [heq]
  exact hcond

/-- Claim 30 (the conclusion used in Lemma 15) from conditional-fiber TV bounds: if `G` has value
at most `1 - ε`, the winning probability on `S` is at least `2^(-γ² (n - |S|))`, the averaged
Alice and Bob conditional-fiber TVs of `A R_{-i}` are at most `γ₁` and `γ₂`, and
`2γ₁ + 2γ₂ + 2η ≤ 24γ` for some `η > 0`, then the average over `j ∉ S` of the conditional
winning probability in coordinate `j` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusCondFiber_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hleftCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.fst
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ γ₁)
    (hrightCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.snd
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density_existsProtocol
      n σ S hval hγ hη hS hdense
      (G.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_condFiberTv
        n σ S hS hleftCond)
      (G.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_condFiberTv
        n σ S hS hrightCond)
      hbudget

end

end

end Games.Rao
