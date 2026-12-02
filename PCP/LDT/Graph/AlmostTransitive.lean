import PCP.LDT.Graph.Partition

/-!
# Almost-transitivity from a spotting argument

Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
proves almost-transitivity of the hyperplane consistency graph by showing that a common
neighbor of a nonedge can occur only when either:

* the sampled third hyperplane has bad geometry; or
* the disagreement polynomial is not spotted on the sampled intersection.

This file contains that finite probability step, in probability and in counting form. The
geometric incidence bound and the Schwartz–Zippel polynomial bound enter as hypotheses: the two
event estimates that instantiate `Bad` and `Zero`.
-/

namespace PCP.Graph

open Probability

noncomputable section

variable {V : Type*}

/-- The event that a sampled third vertex is a common neighbor of `u` and `v`. -/
def commonNeighborEvent (E : V → V → Prop) (u v w : V) : Prop :=
  E u w ∧ E w v

/-- The finite common-neighbor set of two ordered vertices. -/
def commonNeighborFinset [Fintype V] (E : V → V → Prop) (u v : V) : Finset V := by
  classical
  exact (Finset.univ : Finset V).filter fun w : V => commonNeighborEvent E u v w

/-- The number of vertices satisfying `P`. -/
def vertexEventCard [Fintype V] (P : V → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).filter P).card

/--
The common-neighbor probability is the common-neighbor count divided by the
ambient vertex count.  This converts MR's cardinality form of the
almost-transitivity estimate into the probability form used below.
-/
theorem commonNeighborProb_eq_card_div
    [Fintype V] [DecidableEq V] (E : V → V → Prop) (u v : V) :
    commonNeighborProb E u v =
      ((commonNeighborFinset E u v).card : ℝ) / (Fintype.card V : ℝ) := by
  classical
  unfold commonNeighborProb eventProb
  rw [@Probability.avg_dite_indicator V _ _ (fun w : V => E u w ∧ E w v)
    (Classical.decPred _)]
  simp [commonNeighborFinset, commonNeighborEvent]
  congr 1

/--
A pointwise common-neighbor cardinality bound implies the corresponding
probability bound.
-/
theorem commonNeighborProb_le_of_commonNeighborFinset_card_le
    [Fintype V] [Nonempty V] [DecidableEq V]
    (E : V → V → Prop) (u v : V) {ε : ℝ}
    (hcard :
      ((commonNeighborFinset E u v).card : ℝ) ≤
        ε * (Fintype.card V : ℝ)) :
    commonNeighborProb E u v ≤ ε := by
  rw [commonNeighborProb_eq_card_div]
  have hcard_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card V)
  exact (div_le_iff₀ hcard_pos).2 hcard

/--
If every distinct nonedge `(u, v)` has at most `ε |V|` common neighbors, then `E` is
`ε`-almost transitive. This is the cardinality form in which MR state the conclusion.
-/
theorem almostTransitive_of_commonNeighborFinset_card_le
    [Fintype V] [Nonempty V] [DecidableEq V]
    (E : V → V → Prop) {ε : ℝ}
    (hcard :
      ∀ u v : V, u ≠ v → ¬ E u v →
        ((commonNeighborFinset E u v).card : ℝ) ≤
          ε * (Fintype.card V : ℝ)) :
    AlmostTransitive E ε := by
  intro u v hne huv
  exact commonNeighborProb_le_of_commonNeighborFinset_card_le
    E u v (hcard u v hne huv)

/--
Convert a cardinality bound on a vertex event into its uniform probability
bound.  This is the form used when the MR geometric and polynomial estimates
are first proved as counts over the sampled hyperplane family.
-/
theorem eventProb_vertex_le_of_card_le
    [Fintype V] [Nonempty V] [DecidableEq V]
    (P : V → Prop) {ε : ℝ}
    (hcard :
      (vertexEventCard P : ℝ) ≤
        ε * (Fintype.card V : ℝ)) :
    eventProb P ≤ ε := by
  classical
  unfold vertexEventCard at hcard
  unfold eventProb
  rw [@Probability.avg_dite_indicator V _ _ P (Classical.decPred P)]
  have hcard_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card V)
  exact (div_le_iff₀ hcard_pos).2 hcard

/--
If every common neighbor lies in `Bad ∪ Zero`, then the common-neighbor mass is
bounded by the sum of the two event masses.  This is the finite union-bound
step in MR Lemma 7.1.
-/
theorem commonNeighborProb_le_bad_add_zero
    [Fintype V] (E : V → V → Prop) (u v : V)
    (Bad Zero : V → Prop) {β ζ : ℝ}
    (hcover : ∀ w : V, commonNeighborEvent E u v w → Bad w ∨ Zero w)
    (hBad : eventProb Bad ≤ β)
    (hZero : eventProb Zero ≤ ζ) :
    commonNeighborProb E u v ≤ β + ζ := by
  have hmono :
      eventProb (fun w : V => commonNeighborEvent E u v w) ≤
        eventProb (fun w : V => Bad w ∨ Zero w) :=
    eventProb_mono hcover
  have hor := eventProb_or_le Bad Zero
  dsimp [commonNeighborProb, commonNeighborEvent] at hmono ⊢
  linarith

/--
Cardinality form of the MR Lemma 7.1 union step: if every common neighbor is
covered by one of two exceptional events, and those exceptional events have
cardinalities at most `β |V|` and `ζ |V|`, then the common-neighbor probability
is at most `β + ζ`.
-/
theorem commonNeighborProb_le_bad_add_zero_of_card_bounds
    [Fintype V] [Nonempty V] [DecidableEq V]
    (E : V → V → Prop) (u v : V)
    (Bad Zero : V → Prop) {β ζ : ℝ}
    (hcover : ∀ w : V, commonNeighborEvent E u v w → Bad w ∨ Zero w)
    (hBad :
      (vertexEventCard Bad : ℝ) ≤
        β * (Fintype.card V : ℝ))
    (hZero :
      (vertexEventCard Zero : ℝ) ≤
        ζ * (Fintype.card V : ℝ)) :
    commonNeighborProb E u v ≤ β + ζ := by
  have hBadProb : eventProb Bad ≤ β :=
    eventProb_vertex_le_of_card_le Bad hBad
  have hZeroProb : eventProb Zero ≤ ζ :=
    eventProb_vertex_le_of_card_le Zero hZero
  exact commonNeighborProb_le_bad_add_zero
    E u v Bad Zero hcover hBadProb hZeroProb

/--
Abstract form of MR Lemma 7.1. To prove an ordered relation is `β + ζ` almost transitive, it
suffices to show that for each distinct nonedge the common-neighbor event is covered by a
bad-geometry event of mass at most `β` and a spotting-failure event of mass at most `ζ`.
-/
theorem almostTransitive_of_bad_or_zero
    [Fintype V] (E : V → V → Prop) {β ζ : ℝ}
    (Bad Zero : V → V → V → Prop)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ E u v → commonNeighborEvent E u v w →
        Bad u v w ∨ Zero u v w)
    (hBad : ∀ u v : V, u ≠ v → ¬ E u v → eventProb (Bad u v) ≤ β)
    (hZero : ∀ u v : V, u ≠ v → ¬ E u v → eventProb (Zero u v) ≤ ζ) :
    AlmostTransitive E (β + ζ) := by
  intro u v hne huv
  exact commonNeighborProb_le_bad_add_zero
    E u v (Bad u v) (Zero u v)
    (fun w hw => hcover u v w hne huv hw)
    (hBad u v hne huv) (hZero u v hne huv)

/--
Cardinality form of `almostTransitive_of_bad_or_zero`.  This is the form used
after separately counting bad-geometry samples and
polynomial-zero/spotting-failure samples for each nonedge.
-/
theorem almostTransitive_of_bad_or_zero_card_bounds
    [Fintype V] [Nonempty V] [DecidableEq V]
    (E : V → V → Prop) {β ζ : ℝ}
    (Bad Zero : V → V → V → Prop)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ E u v → commonNeighborEvent E u v w →
        Bad u v w ∨ Zero u v w)
    (hBad :
      ∀ u v : V, u ≠ v → ¬ E u v →
        (vertexEventCard (Bad u v) : ℝ) ≤
          β * (Fintype.card V : ℝ))
    (hZero :
      ∀ u v : V, u ≠ v → ¬ E u v →
        (vertexEventCard (Zero u v) : ℝ) ≤
          ζ * (Fintype.card V : ℝ)) :
    AlmostTransitive E (β + ζ) := by
  intro u v hne huv
  exact commonNeighborProb_le_bad_add_zero_of_card_bounds
    E u v (Bad u v) (Zero u v)
    (fun w hw => hcover u v w hne huv hw)
    (hBad u v hne huv) (hZero u v hne huv)

end

end PCP.Graph
