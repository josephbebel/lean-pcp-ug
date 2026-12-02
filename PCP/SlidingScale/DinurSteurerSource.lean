import PCP.SlidingScale.LabelCover
import PCP.SlidingScale.Approaches.ErrorReduction
import Games.DinurSteurer.Edge.Repetition

/-!
# Parallel repetition of projection Label-Cover via Dinur–Steurer

This file applies the parallel repetition theorem of Dinur–Steurer, *Analytical approach to
parallel repetition* (formalized in `Games.DinurSteurer`), to a finite projection Label-Cover
multigraph whose projections may be partial (`project e a = none` rejects).  The multigraph is
presented as an `EdgeGame` in which the verifier samples an edge uniformly and sends only its
endpoints to the players (`projectionEdgeGame`); the two players' roles are swapped in that
presentation so that the projection property has the form the theorem requires.  The main
result, `projectionRepeat_valueAtMost_of_valueAtMost`, bounds the value of the coordinatewise
`k`-fold repetition `projectionRepeat` by `ε ^ (k / 8)` when the game has value at most
`ε ≤ 1/16`.
-/

namespace PCP.SlidingScale

open PCP
open Games
open Games.DinurSteurer.Edge
open scoped BigOperators
open Probability Games.DinurSteurer

noncomputable section

variable {X Y E LA LB : Type*}
variable [Fintype X] [Fintype Y] [Fintype E] [Fintype LA] [Fintype LB]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq LA] [DecidableEq LB]

/-! ## The hidden-edge presentation -/

/-- A projection multigraph as a Dinur–Steurer `EdgeGame`: the edge is uniform, the first
player is asked its right endpoint and the second its left endpoint, and they win when the
projection of the left label is the right label.  The player roles are swapped so that the
projection property reads as `projectionEdgeGame_hproj`. -/
def projectionEdgeGame (I : ProjectionLabelCoverMultigraph X Y E LA LB)
    [Nonempty E] : EdgeGame Y X LB LA E where
  q := FDist.uniform E
  left := I.right
  right := I.left
  accept := fun e b a => I.project e a = some b

omit [DecidableEq X] [DecidableEq Y] [DecidableEq LA] [DecidableEq LB] in
theorem projectionEdgeGame_hproj
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) [Nonempty E] :
    ∀ (e : E) (b : LA) (a a' : LB),
      (projectionEdgeGame I).accept e a b →
        (projectionEdgeGame I).accept e a' b → a = a' := by
  intro e b a a' h h'
  exact Option.some.inj (h.symm.trans h')

omit [DecidableEq X] [DecidableEq Y] [DecidableEq LA] in
/-- The winning probability of a deterministic strategy in `projectionEdgeGame I` is the
satisfied fraction of the corresponding labeling of `I` (with the two components swapped). -/
theorem projectionEdgeGame_winProb
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) [Nonempty E]
    (σ : Strategy Y X LB LA) :
    (projectionEdgeGame I).winProb σ = I.satFrac (σ.2, σ.1) := by
  classical
  unfold EdgeGame.winProb EdgeGame.wins projectionEdgeGame
  rw [FDist.uniform_prob_eq_average_indicator]
  unfold ProjectionLabelCoverMultigraph.satFrac
  congr 1
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro e _he
  by_cases h : I.project e (σ.2 (I.left e)) = some (σ.1 (I.right e)) <;>
    simp [h, ProjectionLabelCoverMultigraph.SatisfiesEdge]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq LA] in
theorem projectionEdgeGame_value_le_of_valueAtMost
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) [Nonempty E]
    [Nonempty LA] [Nonempty LB] {ε : ℝ}
    (hI : I.ValueAtMost ε) :
    (projectionEdgeGame I).value ≤ ε := by
  classical
  apply EdgeGame.value_le_of_forall_strategy
  intro σ
  rw [projectionEdgeGame_winProb]
  exact hI (σ.2, σ.1)

/-! ## Coordinatewise projection repetition -/

/-- The `k`-fold coordinatewise repetition of a projection multigraph: edges, vertices and
labels are `k`-tuples, and a tuple of labels projects to the tuple of projections when every
coordinate projects, and to `none` (rejection) otherwise. -/
def projectionRepeat (I : ProjectionLabelCoverMultigraph X Y E LA LB) (k : ℕ) :
    ProjectionLabelCoverMultigraph (Fin k → X) (Fin k → Y) (Fin k → E)
      (Fin k → LA) (Fin k → LB) where
  left := fun es i => I.left (es i)
  right := fun es i => I.right (es i)
  project := fun es a =>
    if h : ∀ i : Fin k, ∃ b : LB, I.project (es i) (a i) = some b then
      some (fun i => Classical.choose (h i))
    else none
  edge_nonempty := ⟨fun _ => Classical.choice I.edge_nonempty⟩

omit [Fintype X] [Fintype Y] [Fintype E] [Fintype LA]
  [DecidableEq X] [DecidableEq Y] [DecidableEq LA] in
theorem projectionRepeat_project_iff
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) (k : ℕ)
    (es : Fin k → E) (a : Fin k → LA) (b : Fin k → LB) :
    (projectionRepeat I k).project es a = some b ↔
      ∀ i : Fin k, I.project (es i) (a i) = some (b i) := by
  classical
  by_cases h : ∀ i : Fin k, ∃ c : LB, I.project (es i) (a i) = some c
  · simp only [projectionRepeat, dite_eq_left h, Option.some.injEq]
    constructor
    · intro hfun i
      rw [← congrFun hfun i]
      exact Classical.choose_spec (h i)
    · intro hall
      funext i
      exact Option.some.inj ((Classical.choose_spec (h i)).symm.trans (hall i))
  · constructor
    · intro hsome
      simp [projectionRepeat, h] at hsome
    · intro hall
      exfalso
      apply h
      intro i
      exact ⟨b i, hall i⟩

omit [Fintype X] [Fintype Y] [Fintype E] [Fintype LA]
  [DecidableEq X] [DecidableEq Y] [DecidableEq LA] in
theorem projectionRepeat_accept_iff
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) (k : ℕ)
    (es : Fin k → E)
    (L : ((Fin k → X) → Fin k → LA) × ((Fin k → Y) → Fin k → LB)) :
    (projectionRepeat I k).SatisfiesEdge L es ↔
      ∀ i : Fin k,
        I.project (es i) (L.1 (fun j => I.left (es j)) i) =
          some (L.2 (fun j => I.right (es j)) i) := by
  change (projectionRepeat I k).project es
      (L.1 (fun j => I.left (es j))) =
        some (L.2 (fun j => I.right (es j))) ↔ _
  rw [projectionRepeat_project_iff]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq LA] in
theorem projectionRepeat_winProb_eq_iidRepeat
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) [Nonempty E] (k : ℕ)
    (L : ((Fin k → X) → Fin k → LA) × ((Fin k → Y) → Fin k → LB)) :
    (iidRepeat (projectionEdgeGame I) k).winProb (L.2, L.1) =
      (projectionRepeat I k).satFrac L := by
  classical
  have huniform : FDist.uniform (Fin k → E) = FDist.iid (FDist.uniform E) k := by
    apply FDist.ext
    intro es
    rw [FDist.uniform_apply, FDist.iid_apply_pointwise]
    simp only [FDist.uniform_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Finset.prod_const, Finset.card_univ, inv_pow]
  unfold EdgeGame.winProb EdgeGame.wins iidRepeat projectionEdgeGame
  rw [← huniform, FDist.uniform_prob_eq_average_indicator]
  unfold ProjectionLabelCoverMultigraph.satFrac
  congr 1
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro es _hes
  simp only [projectionRepeat_accept_iff]
  by_cases h : ∀ i : Fin k,
      I.project (es i) (L.1 (fun j => I.left (es j)) i) =
        some (L.2 (fun j => I.right (es j)) i) <;>
    simp [h]

/-! ## Value decay under repetition -/

omit [DecidableEq Y] in
/-- Dinur–Steurer parallel repetition for projection games with partial projections: if a
projection game has value at most `ε` with `0 < ε ≤ 1/16`, its `k`-fold coordinatewise
repetition has value at most `ε ^ (k / 8)`. -/
theorem projectionRepeat_valueAtMost_of_valueAtMost
    (I : ProjectionLabelCoverMultigraph X Y E LA LB) [Nonempty E]
    [Nonempty X] [Nonempty Y] [Nonempty LA] [Nonempty LB]
    {ε : ℝ} (hε0 : 0 < ε) (hεsmall : ε ≤ (1 : ℝ) / 16)
    (hI : I.ValueAtMost ε) (k : ℕ) :
    (projectionRepeat I k).ValueAtMost (ε ^ ((k : ℝ) / 8)) := by
  classical
  let G : EdgeGame Y X LB LA E := projectionEdgeGame I
  have hproj : ∀ (e : E) (b : LA) (a a' : LB),
      G.accept e a b → G.accept e a' b → a = a' := by
    exact projectionEdgeGame_hproj I
  have hvalue : G.value ≤ ε := by
    exact projectionEdgeGame_value_le_of_valueAtMost I hI
  have hcollision : Games.DinurSteurer.Edge.collisionValueSq G ≤ ε :=
    (value_collision_comparison G hproj).2.trans hvalue
  have hcollision0 : 0 ≤ Games.DinurSteurer.Edge.collisionValueSq G := by
    exact le_trans (sq_nonneg G.value) (value_collision_comparison G hproj).1
  have hphi0 : 0 ≤ dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) := by
    unfold dinurSteurer_phi
    positivity
  have hphi : dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ≤ dinurSteurer_phi ε := by
    exact dinurSteurer_phi_mono_on_unit_interval hcollision0 hcollision (by linarith)
  have hpow := iidRepeat_collisionValueSq_le_phi_pow G hproj k
  have hprojRepeat : ∀ (es : Fin k → E) (b : Fin k → LA)
      (a a' : Fin k → LB),
      (iidRepeat G k).accept es a b →
        (iidRepeat G k).accept es a' b → a = a' := by
    intro es b a a' ha ha'
    exact iidRepeat_accept_unique G k hproj es a a' b ha ha'
  have hsq : (iidRepeat G k).value ^ 2 ≤
      (Real.sqrt (dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ k)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (value_collision_comparison (iidRepeat G k) hprojRepeat).1.trans hpow
  have hv0 : 0 ≤ (iidRepeat G k).value := EdgeGame.value_nonneg _
  have hv_sqrt : (iidRepeat G k).value ≤
      Real.sqrt (dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ k) :=
    (sq_le_sq₀ hv0 (Real.sqrt_nonneg _)).mp hsq
  have hsqrt : Real.sqrt (dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ k) =
      dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hphi0]
    congr 1
    ring
  have hpowr : dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ ((k : ℝ) / 2) ≤
      dinurSteurer_phi ε ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow hphi0 hphi (by positivity)
  have hnum := dinurSteurer_smallValue_power_le hε0 hεsmall k
  intro L
  rw [← projectionRepeat_winProb_eq_iidRepeat I k L]
  have hstrategy : (iidRepeat G k).winProb (L.2, L.1) ≤
      (iidRepeat G k).value := EdgeGame.strategyValue_le_value _ _
  calc
    (iidRepeat G k).winProb (L.2, L.1) ≤ (iidRepeat G k).value := hstrategy
    _ ≤ Real.sqrt (dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ k) := hv_sqrt
    _ = dinurSteurer_phi (Games.DinurSteurer.Edge.collisionValueSq G) ^ ((k : ℝ) / 2) := hsqrt
    _ ≤ dinurSteurer_phi ε ^ ((k : ℝ) / 2) := hpowr
    _ ≤ ε ^ ((k : ℝ) / 8) := hnum

end

end PCP.SlidingScale
