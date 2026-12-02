import Probability.FDist.Uniform
import Games.Projection.Edge.Basic

/-!
# Split views of edge-sampled projection games

The split view of an edge-sampled projection game pairs each edge with an independent uniform
view index `j ∈ J`, shown only to the first prover, and gives both answers an auxiliary
coordinate in `Z` that must agree.  Forgetting the auxiliary coordinate and fixing the view turns
a split-view strategy into a strategy for the original game, so the value cannot increase
(`splitView_value_le`), and every projection fiber keeps its cardinality
(`splitView_isDToOne`).  In the refined split view the auxiliary coordinate of the constraint is
`refine e j b`, which partitions each base fiber into smaller fibers; its value again does not
increase (`refinedSplitView_value_le`).  For both constructions the win probability of a lifted
base strategy is the base win probability minus an explicit co-orientation defect.
-/

namespace Games

open scoped BigOperators

noncomputable section

section
open Probability Probability.FDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite Fubini formula for an arbitrary event under a product law. -/
theorem _root_.Probability.FDist.prob_prod_eq_sum_snd (μ : FDist α) (ν : FDist β)
    (E : α × β → Prop) [DecidablePred E] :
    (μ.prod ν).prob E =
      ∑ b, (ν.p b : ℝ) * μ.prob (fun a => E (a, b)) := by
  classical
  simp only [prob, probNNReal, NNReal.coe_sum, Probability.FDist.prod_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hE : E (a, b) <;> simp [hE, mul_comm]

/-- An event is the disjoint union of the part satisfying a second predicate
and the part failing it. -/
theorem _root_.Probability.FDist.prob_and_add_prob_and_not (μ : FDist α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob (fun a => P a ∧ Q a) + μ.prob (fun a => P a ∧ ¬Q a) =
      μ.prob P := by
  classical
  simp only [prob, probNNReal, NNReal.coe_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]

end

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The answer fiber of one projection constraint, as a finite set. -/
noncomputable def projectionFiberFinset
    (G : EdgeProjectionGame X Y A B E) (e : E) (a : A) : Finset B := by
  classical
  exact Finset.univ.filter fun b => G.proj e b = a

/-- The game is `d`-to-one: for every edge `e` and left answer `a`, exactly `d` right answers `b`
satisfy `proj e b = a`. -/
def IsDToOne (G : EdgeProjectionGame X Y A B E) (d : ℕ) : Prop :=
  ∀ e a, (G.projectionFiberFinset e a).card = d

/-- The split view of `G`: the edge is paired with an independent uniform view index `j ∈ J`,
which only the first prover sees, and both answers get an auxiliary coordinate in `Z`.  The
constraint applies the original projection to the first answer coordinates and requires the
auxiliary coordinates to agree. -/
def splitView (G : EdgeProjectionGame X Y A B E)
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z] :
    EdgeProjectionGame (X × J) Y (A × Z) (B × Z) (E × J) :=
  { q := G.q.prod (FDist.uniform J)
    left := fun ej => (G.left ej.1, ej.2)
    right := fun ej => G.right ej.1
    proj := fun ej bz => (G.proj ej.1 bz.1, bz.2) }

/-- Forget the auxiliary answers and freeze one left view. -/
def splitViewBaseStrategy
    {J Z : Type*} [Fintype J] [Fintype Z]
    (τ : Strategy (X × J) Y (A × Z) (B × Z)) (j : J) :
    Strategy X Y A B :=
  (fun x => (τ.1 (x, j)).1, fun y => (τ.2 y).1)

/-- A split-view win is an original-game win after forgetting the auxiliary
coordinate. -/
theorem splitView_wins_implies_base
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (τ : Strategy (X × J) Y (A × Z) (B × Z)) (e : E) (j : J)
    (hwin : (G.splitView J Z).wins (e, j)
      (τ.1 ((G.left e, j))) (τ.2 (G.right e))) :
    G.wins e
      ((splitViewBaseStrategy τ j).1 (G.left e))
      ((splitViewBaseStrategy τ j).2 (G.right e)) := by
  exact congrArg Prod.fst hwin

/-- Every split-view strategy wins no more often than the value of the base
game. -/
theorem splitView_winProb_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z]
    (τ : Strategy (X × J) Y (A × Z) (B × Z)) :
    (G.splitView J Z).winProb τ ≤ G.value := by
  classical
  calc
    (G.splitView J Z).winProb τ ≤
        (G.q.prod (FDist.uniform J)).prob (fun ej =>
          G.wins ej.1
            ((splitViewBaseStrategy τ ej.2).1 (G.left ej.1))
            ((splitViewBaseStrategy τ ej.2).2 (G.right ej.1))) := by
      apply (G.q.prod (FDist.uniform J)).prob_mono
      intro ej hwin
      exact G.splitView_wins_implies_base τ ej.1 ej.2 hwin
    _ = ∑ j, (((FDist.uniform J).p j : NNReal) : ℝ) *
          G.winProb (splitViewBaseStrategy τ j) := by
      rw [FDist.prob_prod_eq_sum_snd]
      unfold winProb
      rfl
    _ ≤ ∑ j, (((FDist.uniform J).p j : NNReal) : ℝ) * G.value := by
      refine Finset.sum_le_sum ?_
      intro j _hj
      exact mul_le_mul_of_nonneg_left
        (G.strategyValue_le_value (splitViewBaseStrategy τ j))
        (NNReal.coe_nonneg _)
    _ = G.value := by
      rw [← Finset.sum_mul]
      have hmass : (∑ j, ((((FDist.uniform J).p j : NNReal) : ℝ))) = 1 := by
        exact_mod_cast (FDist.uniform J).mass_one
      rw [hmass, one_mul]

/-- Passing to a split view cannot increase deterministic game value. -/
theorem splitView_value_le
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z] [Nonempty Z] :
    (G.splitView J Z).value ≤ G.value := by
  apply (G.splitView J Z).value_le_of_forall_strategy
  exact G.splitView_winProb_le_value J Z

/-- The split-view strategy that plays a base strategy on the first answer coordinate and the two
auxiliary labelings on the auxiliary coordinate. -/
def splitViewStrategy
    {J Z : Type*} [Fintype J] [Fintype Z]
    (σ : Strategy X Y A B) (leftLabel : X → J → Z) (rightLabel : Y → Z) :
    Strategy (X × J) Y (A × Z) (B × Z) :=
  (fun xj => (σ.1 xj.1, leftLabel xj.1 xj.2),
    fun y => (σ.2 y, rightLabel y))

/-- Probability mass of base-game wins on which the two auxiliary labels
disagree. -/
def splitViewCoorientationDefect
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (σ : Strategy X Y A B) (leftLabel : X → J → Z) (rightLabel : Y → Z) : ℝ := by
  classical
  exact (G.q.prod (FDist.uniform J)).prob fun ej =>
    G.wins ej.1 (σ.1 (G.left ej.1)) (σ.2 (G.right ej.1)) ∧
      leftLabel (G.left ej.1) ej.2 ≠ rightLabel (G.right ej.1)

/-- The split-view win probability of `splitViewStrategy σ leftLabel rightLabel` plus the
co-orientation defect equals the base win probability of `σ`. -/
theorem splitView_winProb_add_defect
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (σ : Strategy X Y A B) (leftLabel : X → J → Z) (rightLabel : Y → Z) :
    (G.splitView J Z).winProb
        (splitViewStrategy σ leftLabel rightLabel) +
      G.splitViewCoorientationDefect σ leftLabel rightLabel =
        G.winProb σ := by
  classical
  let P : E × J → Prop := fun ej =>
    G.wins ej.1 (σ.1 (G.left ej.1)) (σ.2 (G.right ej.1))
  let Q : E × J → Prop := fun ej =>
    leftLabel (G.left ej.1) ej.2 = rightLabel (G.right ej.1)
  calc
    (G.splitView J Z).winProb
          (splitViewStrategy σ leftLabel rightLabel) +
        G.splitViewCoorientationDefect σ leftLabel rightLabel =
          (G.q.prod (FDist.uniform J)).prob (fun ej => P ej ∧ Q ej) +
          (G.q.prod (FDist.uniform J)).prob (fun ej => P ej ∧ ¬Q ej) := by
      congr 1
      · apply FDist.prob_congr
        intro ej
        change
          ((σ.1 (G.left ej.1), leftLabel (G.left ej.1) ej.2) =
              (G.proj ej.1 (σ.2 (G.right ej.1)), rightLabel (G.right ej.1))) ↔
            P ej ∧ Q ej
        rw [Prod.ext_iff]
        rfl
    _ = (G.q.prod (FDist.uniform J)).prob P := by
      exact FDist.prob_and_add_prob_and_not _ P Q
    _ = G.winProb σ := by
      unfold P winProb
      rw [FDist.prob_prod_eq_sum_snd]
      change (∑ j, ((((FDist.uniform J).p j : NNReal) : ℝ)) * G.winProb σ) =
        G.winProb σ
      rw [← Finset.sum_mul]
      have hmass : (∑ j, ((((FDist.uniform J).p j : NNReal) : ℝ))) = 1 := by
        exact_mod_cast (FDist.uniform J).mass_one
      rw [hmass, one_mul]

/-- A split-view projection fiber is the product of the base fiber with the
singleton containing the requested auxiliary answer. -/
theorem splitView_projectionFiberFinset
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (e : E) (j : J) (a : A) (z : Z) :
    (G.splitView J Z).projectionFiberFinset (e, j) (a, z) =
      (G.projectionFiberFinset e a).product {z} := by
  classical
  apply Finset.ext
  intro bz
  simp [projectionFiberFinset, splitView, Prod.ext_iff, eq_comm]

/-- Split views preserve the cardinality of every individual projection fiber. -/
theorem splitView_projectionFiber_card_eq
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (e : E) (j : J) (a : A) (z : Z) :
    ((G.splitView J Z).projectionFiberFinset (e, j) (a, z)).card =
      (G.projectionFiberFinset e a).card := by
  rw [G.splitView_projectionFiberFinset e j a z]
  calc
    ((G.projectionFiberFinset e a).product {z}).card =
        (G.projectionFiberFinset e a).card * ({z} : Finset Z).card :=
      Finset.card_product _ _
    _ = (G.projectionFiberFinset e a).card := by simp

/-- Split views preserve exact `d`-to-one projection fibers. -/
theorem splitView_isDToOne
    (G : EdgeProjectionGame X Y A B E) {d : ℕ}
    (hG : G.IsDToOne d)
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z] :
    (G.splitView J Z).IsDToOne d := by
  intro ej az
  rw [G.splitView_projectionFiber_card_eq ej.1 ej.2 az.1 az.2]
  exact hG ej.1 az.1

/-- The refined split view: as in `splitView` the edge is paired with a uniform view index
`j ∈ J` seen only by the first prover, but the second prover answers only `b`, and the
constraint is `(a, z) = (proj e b, refine e j b)`.  This partitions each base fiber into
smaller projection fibers. -/
def refinedSplitView
    (G : EdgeProjectionGame X Y A B E)
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z]
    (refine : E → J → B → Z) :
    EdgeProjectionGame (X × J) Y (A × Z) B (E × J) :=
  { q := G.q.prod (FDist.uniform J)
    left := fun ej => (G.left ej.1, ej.2)
    right := fun ej => G.right ej.1
    proj := fun ej b => (G.proj ej.1 b, refine ej.1 ej.2 b) }

/-- Freeze one view of a refined split strategy and forget its refinement
answer. -/
def refinedSplitViewBaseStrategy
    {J Z : Type*} [Fintype J] [Fintype Z]
    (τ : Strategy (X × J) Y (A × Z) B) (j : J) : Strategy X Y A B :=
  (fun x => (τ.1 (x, j)).1, τ.2)

/-- Every refined split-view strategy wins no more often than the value of the
base game, independently of the chosen fiber refinements. -/
theorem refinedSplitView_winProb_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z]
    (refine : E → J → B → Z)
    (τ : Strategy (X × J) Y (A × Z) B) :
    (G.refinedSplitView J Z refine).winProb τ ≤ G.value := by
  classical
  calc
    (G.refinedSplitView J Z refine).winProb τ ≤
        (G.q.prod (FDist.uniform J)).prob (fun ej =>
          G.wins ej.1
            ((refinedSplitViewBaseStrategy τ ej.2).1 (G.left ej.1))
            ((refinedSplitViewBaseStrategy τ ej.2).2 (G.right ej.1))) := by
      apply (G.q.prod (FDist.uniform J)).prob_mono
      intro ej hwin
      exact congrArg Prod.fst hwin
    _ = ∑ j, (((FDist.uniform J).p j : NNReal) : ℝ) *
          G.winProb (refinedSplitViewBaseStrategy τ j) := by
      rw [FDist.prob_prod_eq_sum_snd]
      unfold winProb
      rfl
    _ ≤ ∑ j, (((FDist.uniform J).p j : NNReal) : ℝ) * G.value := by
      refine Finset.sum_le_sum ?_
      intro j _hj
      exact mul_le_mul_of_nonneg_left
        (G.strategyValue_le_value (refinedSplitViewBaseStrategy τ j))
        (NNReal.coe_nonneg _)
    _ = G.value := by
      rw [← Finset.sum_mul]
      have hmass : (∑ j, ((((FDist.uniform J).p j : NNReal) : ℝ))) = 1 := by
        exact_mod_cast (FDist.uniform J).mass_one
      rw [hmass, one_mul]

/-- Refined split views cannot increase deterministic value. -/
theorem refinedSplitView_value_le
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z] [Nonempty Z]
    (refine : E → J → B → Z) :
    (G.refinedSplitView J Z refine).value ≤ G.value := by
  apply (G.refinedSplitView J Z refine).value_le_of_forall_strategy
  exact G.refinedSplitView_winProb_le_value J Z refine

/-- The refined split-view strategy that plays a base strategy and labels the refinement
coordinate by `label`. -/
def refinedSplitViewStrategy
    {J Z : Type*} [Fintype J] [Fintype Z]
    (σ : Strategy X Y A B) (label : X → J → Z) :
    Strategy (X × J) Y (A × Z) B :=
  (fun xj => (σ.1 xj.1, label xj.1 xj.2), σ.2)

/-- Co-orientation defect of a base strategy and a labeling relative to an edge-dependent
refinement: the mass of base-game wins on which the left label differs from the refinement of
Bob's answer. -/
def refinedSplitViewDefect
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (refine : E → J → B → Z)
    (σ : Strategy X Y A B) (label : X → J → Z) : ℝ := by
  classical
  exact (G.q.prod (FDist.uniform J)).prob fun ej =>
    G.wins ej.1 (σ.1 (G.left ej.1)) (σ.2 (G.right ej.1)) ∧
      label (G.left ej.1) ej.2 ≠ refine ej.1 ej.2 (σ.2 (G.right ej.1))

/-- The refined split-view win probability of `refinedSplitViewStrategy σ label` plus
`refinedSplitViewDefect refine σ label` equals the base win probability of `σ`. -/
theorem refinedSplitView_winProb_add_defect
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Nonempty J] [Fintype Z]
    (refine : E → J → B → Z)
    (σ : Strategy X Y A B) (label : X → J → Z) :
    (G.refinedSplitView J Z refine).winProb
        (refinedSplitViewStrategy σ label) +
      G.refinedSplitViewDefect refine σ label = G.winProb σ := by
  classical
  let P : E × J → Prop := fun ej =>
    G.wins ej.1 (σ.1 (G.left ej.1)) (σ.2 (G.right ej.1))
  let Q : E × J → Prop := fun ej =>
    label (G.left ej.1) ej.2 = refine ej.1 ej.2 (σ.2 (G.right ej.1))
  calc
    (G.refinedSplitView J Z refine).winProb
          (refinedSplitViewStrategy σ label) +
        G.refinedSplitViewDefect refine σ label =
          (G.q.prod (FDist.uniform J)).prob (fun ej => P ej ∧ Q ej) +
          (G.q.prod (FDist.uniform J)).prob (fun ej => P ej ∧ ¬Q ej) := by
      congr 1
      apply FDist.prob_congr
      intro ej
      change
        ((σ.1 (G.left ej.1), label (G.left ej.1) ej.2) =
            (G.proj ej.1 (σ.2 (G.right ej.1)),
              refine ej.1 ej.2 (σ.2 (G.right ej.1)))) ↔ P ej ∧ Q ej
      rw [Prod.ext_iff]
      rfl
    _ = (G.q.prod (FDist.uniform J)).prob P := by
      exact FDist.prob_and_add_prob_and_not _ P Q
    _ = G.winProb σ := by
      unfold P winProb
      rw [FDist.prob_prod_eq_sum_snd]
      change (∑ j, ((((FDist.uniform J).p j : NNReal) : ℝ)) * G.winProb σ) =
        G.winProb σ
      rw [← Finset.sum_mul]
      have hmass : (∑ j, ((((FDist.uniform J).p j : NNReal) : ℝ))) = 1 := by
        exact_mod_cast (FDist.uniform J).mass_one
      rw [hmass, one_mul]

/-- The joint base/refinement fiber over one edge and view. -/
noncomputable def refinedSplitViewFiberFinset
    (G : EdgeProjectionGame X Y A B E)
    {J Z : Type*} [Fintype J] [Fintype Z]
    (refine : E → J → B → Z) (e : E) (j : J) (a : A) (z : Z) : Finset B := by
  classical
  exact Finset.univ.filter fun b => G.proj e b = a ∧ refine e j b = z

/-- Exact fiber criterion for a refined split view.  A refinement is
`d`-to-one when every joint base/refinement value has `d` sources. -/
theorem refinedSplitView_isDToOne_of_fiber_card
    (G : EdgeProjectionGame X Y A B E) {d : ℕ}
    (J Z : Type*) [Fintype J] [Nonempty J] [Fintype Z]
    (refine : E → J → B → Z)
    (hfiber : ∀ e j a z,
      (G.refinedSplitViewFiberFinset refine e j a z).card = d) :
    (G.refinedSplitView J Z refine).IsDToOne d := by
  classical
  intro ej az
  rw [show (G.refinedSplitView J Z refine).projectionFiberFinset ej az =
      G.refinedSplitViewFiberFinset refine ej.1 ej.2 az.1 az.2 by
    apply Finset.ext
    intro b
    simp [projectionFiberFinset, refinedSplitViewFiberFinset,
      refinedSplitView, Prod.ext_iff]]
  exact hfiber ej.1 ej.2 az.1 az.2

end EdgeProjectionGame

end

end Games
