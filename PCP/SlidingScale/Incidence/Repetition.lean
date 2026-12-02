import PCP.SlidingScale.Incidence.Projection
import Games.Rao.Theorem2
import Probability.FDist.Uniform
import Probability.FDist.Pi.Update
import Probability.FDist.Pi.Disintegration

/-!
# Repetition of the incidence projection test

The endpoint coin of `incidenceProjection` is not shown to either player.  Because a self-loop
forces the two coordinates of the pair to agree, the acceptance predicate depends only on the
occurrence, the vertex and the two answers, so the test is a two-player game
(`incidenceGame`) whose questions are the occurrence and the vertex.  Holenstein's parallel
repetition theorem for arbitrary games, in the form of Rao's Theorem 2
(`Games.Game.parallelRepeat_value_theorem2`), then bounds the value of the coordinatewise
repetition `incidenceRepeat` (`incidenceRepeat_soundness`).
-/

namespace PCP.SlidingScale

open PCP.Dinur PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering
open PCP Games
open scoped BigOperators
open Probability Games.Rao

noncomputable section

variable {V S : Type*} [DecidableEq V] [DecidableEq S] [Fintype V] [Fintype S]

/-- The incidence test as a two-player game whose questions are the occurrence and the vertex,
the image of a uniformly random dart: Alice's pair must satisfy the constraint and agree with
Bob's symbol at every endpoint of the occurrence equal to Bob's vertex. -/
def incidenceGame (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    Game (Occ G) V (S × S) S := by
  letI := (incidenceProjection G hE).edge_nonempty
  exact {
    q := (FDist.uniform (Dart G)).map (fun z => (z.1, dartSrc G z))
    accept := fun e v a b => a ∈ (occAt G e).rel ∧
      ((occAt G e).fst = v → a.1 = b) ∧
      ((occAt G e).snd = v → a.2 = b) }

/-- On every dart, the acceptance predicate of `incidenceGame` is the projection check of
`incidenceProjection`. -/
theorem incidenceGame_accept (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (z : Dart G) (a : S × S) (b : S) :
    (incidenceGame G hE).accept z.1 (dartSrc G z) a b ↔
      (incidenceProjection G hE).project z a = some b := by
  rcases z with ⟨e, t⟩
  cases t <;> simp only [incidenceGame, incidenceProjection, dartSrc_true, dartSrc_false,
    ite_true]
  all_goals split_ifs <;> simp_all <;> aesop

/-- A labeling wins `incidenceGame` with probability equal to its satisfied fraction in
`incidenceProjection`, self-loops included. -/
theorem incidenceGame_winProb (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (L : (Occ G → S × S) × (V → S)) :
    (incidenceGame G hE).winProb L = (incidenceProjection G hE).satFrac L := by
  classical
  let := (incidenceProjection G hE).edge_nonempty
  unfold Game.winProb Game.wins
  change ((FDist.uniform (Dart G)).map (fun z => (z.1, dartSrc G z))).prob _ = _
  rw [FDist.prob_map_preimage]
  simp_rw [incidenceGame_accept]
  rw [FDist.uniform_prob_eq_average_indicator]
  change ((∑ z : Dart G, if (incidenceProjection G hE).SatisfiesEdge L z
      then (1 : ℝ) else 0) / (Fintype.card (Dart G) : ℝ)) = _
  unfold ProjectionLabelCoverMultigraph.satFrac
  congr 1
  exact Finset.sum_boole _ _

/-- The `t`-fold repetition of the incidence projection game: edges are `t`-tuples of darts,
and a tuple of pairs projects to the tuple of tested values when every coordinate passes its
check, and rejects otherwise. -/
def incidenceRepeat (G : ConstraintGraph V S) (hE : 0 < G.numEdges) (t : ℕ) :
    ProjectionLabelCoverMultigraph (Fin t → Occ G) (Fin t → V)
      (Fin t → Dart G) (Fin t → S × S) (Fin t → S) where
  left := fun zs i => (zs i).1
  right := fun zs i => dartSrc G (zs i)
  project := fun zs a =>
    if ∀ i, a i ∈ (occAt G (zs i).1).rel ∧
        ((occAt G (zs i).1).fst = (occAt G (zs i).1).snd → (a i).1 = (a i).2)
    then some (fun i => if (zs i).2 then (a i).1 else (a i).2)
    else none
  edge_nonempty := by
    obtain ⟨z⟩ := (incidenceProjection G hE).edge_nonempty
    exact ⟨fun _ => z⟩

omit [Fintype V] [Fintype S] in
/-- The tuple projection equals `b` iff every coordinate projects to its entry of `b`. -/
theorem incidenceRepeat_project (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (t : ℕ) (zs : Fin t → Dart G) (a : Fin t → S × S) (b : Fin t → S) :
    (incidenceRepeat G hE t).project zs a = some b ↔
      ∀ i, (incidenceProjection G hE).project (zs i) (a i) = some (b i) := by
  classical
  simp only [incidenceRepeat, incidenceProjection]
  split_ifs with h
  · simp only [Option.some.injEq, funext_iff]
    apply forall_congr'
    intro i
    rw [ite_eq_left (h i), Option.some.injEq]
  · simp only [false_iff, not_forall]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨i, by simp [hi]⟩

/-- The winning probability of a labeling in the `t`-fold parallel repetition of
`incidenceGame` equals its satisfied fraction in `incidenceRepeat`. -/
theorem incidenceRepeat_winProb (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (t : ℕ)
    (L : ((Fin t → Occ G) → Fin t → S × S) × ((Fin t → V) → Fin t → S)) :
    ((incidenceGame G hE).parallelRepeat t).winProb L =
      (incidenceRepeat G hE t).satFrac L := by
  classical
  let := (incidenceProjection G hE).edge_nonempty
  have huniform : FDist.uniform (Fin t → Dart G) = FDist.iid (FDist.uniform (Dart G)) t := by
    apply FDist.ext
    intro z
    rw [FDist.uniform_apply, FDist.iid_apply_pointwise]
    simp only [FDist.uniform_apply, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Finset.prod_const, Finset.card_univ, inv_pow]
  have hmap : (FDist.uniform (Fin t → Dart G)).map
        (fun zs i => ((zs i).1, dartSrc G (zs i))) =
      FDist.iid (incidenceGame G hE).q t := by
    rw [huniform, FDist.iid_eq_pi]
    apply FDist.ext
    intro qs
    rw [FDist.pi_map_public_apply (fun _ : Fin t => FDist.uniform (Dart G))
      (fun _ z => (z.1, dartSrc G z)), FDist.iid_apply_pointwise]
    rfl
  unfold Game.winProb Game.wins
  rw [Game.parallelRepeat_q_prob_eq_iid_prob, ← hmap, FDist.prob_map_preimage]
  simp only [Game.parallelRepeat_accept_apply, Game.qx, Game.qy]
  simp_rw [incidenceGame_accept, ← incidenceRepeat_project]
  rw [FDist.uniform_prob_eq_average_indicator]
  change ((∑ zs : Fin t → Dart G,
      if (incidenceRepeat G hE t).SatisfiesEdge L zs then (1 : ℝ) else 0) /
        (Fintype.card (Fin t → Dart G) : ℝ)) = _
  unfold ProjectionLabelCoverMultigraph.satFrac
  congr 1
  exact Finset.sum_boole _ _

/-- Soundness of the repetition: if the incidence game of a constraint graph over `Fin 8` has
value at most `1 - δ` with `0 < δ ≤ 1`, its `t`-fold repetition has value at most
`(1 - δ/2) ^ (α δ² t / 6)`, `α = raoTheorem2Alpha`.  This is Holenstein's theorem
(`Games.Game.parallelRepeat_value_theorem2`) with Alice's answer set `Fin 8 × Fin 8` of size
`2 ^ 6`. -/
theorem incidenceRepeat_soundness (G : ConstraintGraph V (Fin 8))
    (hE : 0 < G.numEdges) {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hval : (incidenceProjection G hE).ValueAtMost (1 - delta)) (t : ℕ) :
    (incidenceRepeat G hE t).ValueAtMost
      ((1 - delta / 2) ^ (raoTheorem2Alpha * delta ^ 2 * (t : ℝ) / 6)) := by
  classical
  obtain ⟨z⟩ := (incidenceProjection G hE).edge_nonempty
  let : Nonempty (Occ G) := ⟨z.1⟩
  let : Nonempty V := ⟨dartSrc G z⟩
  have hbase : (incidenceGame G hE).value ≤ 1 - delta := by
    apply Game.value_le_of_forall_strategy
    intro L
    rw [incidenceGame_winProb]
    exact hval L
  have hA : Game.AnswerAlphabetBound (Fin 8 × Fin 8) 6 := by
    norm_num [Game.AnswerAlphabetBound, pow2, Real.rpow_natCast]
  have hrep := (incidenceGame G hE).parallelRepeat_value_theorem2 t
    (by norm_num : (1 : ℝ) ≤ 6) hdelta hdelta1 hbase hA
  intro L
  rw [← incidenceRepeat_winProb]
  exact ((incidenceGame G hE).parallelRepeat t).strategyValue_le_value L |>.trans hrep

omit [Fintype V] [Fintype S] in
/-- If the incidence game is completely satisfiable, so is every repetition of it. -/
theorem incidenceRepeat_completeness (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (h : (incidenceProjection G hE).CompletelySatisfiable) (t : ℕ) :
    (incidenceRepeat G hE t).CompletelySatisfiable := by
  obtain ⟨L, hL⟩ := h
  refine ⟨(fun es i => L.1 (es i), fun vs i => L.2 (vs i)), ?_⟩
  intro zs
  exact (incidenceRepeat_project G hE t zs _ _).mpr (fun i => hL (zs i))

end

end PCP.SlidingScale
