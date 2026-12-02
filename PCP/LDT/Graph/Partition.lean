import Probability.Events.Product
import Probability.Events.Basic
import Probability.Events.Logic

/-!
# Finite graph-partition counting for the Moshkovitz–Raz low-degree test

In the analysis of the Moshkovitz–Raz (MR) low-degree test (*Sub-constant error low degree test
of almost-linear size*), the Raz–Safra graph-partition lemma partitions an almost-transitive
consistency graph into cliques; what follows is elementary finite counting. This file proves that
counting for an abstract relation `E` and partition map `part`:

* there are at most `1 / α` parts of mass at least `α` (`largePartFinset_card_le_inv`);
* a uniformly random ordered pair falls in the same part of mass below `α` with probability at
  most `α` (`eventProb_sameNonlargePart_le`);
* if the partition separates at most an `η` fraction of ordered pairs that are edges, and every
  large part has a candidate explaining all its vertices, then all but an `η + α` fraction of the
  ordered pairs that are edges are explained by those candidates
  (`eventProb_edge_not_largePart_explained_le`).

The construction of such a partition from the MR almost-transitive hyperplane consistency graph
is the deletion-process argument of the `PCP.LDT.GraphDeletion` modules.
-/

namespace PCP.Graph



open scoped BigOperators
open Probability

noncomputable section

variable {V ι Candidate : Type*}

/-- Probability mass of one fiber of a finite partition map. -/
def partMass [Fintype V] [Fintype ι] (part : V → ι) (i : ι) : ℝ :=
  eventProb fun v : V => part v = i

/-- The parts whose mass is at least `α`. -/
def largePartFinset [Fintype V] [Fintype ι] (part : V → ι) (α : ℝ) : Finset ι :=
  Finset.univ.filter fun i : ι => α ≤ partMass part i

/--
Common-neighbor probability for an ordered finite graph relation.  MR's
almost-transitivity lemma is naturally stated for this quantity.
-/
def commonNeighborProb [Fintype V] (E : V → V → Prop) (u v : V) : ℝ :=
  eventProb fun w : V => E u w ∧ E w v

/--
An ordered relation is `ε`-almost transitive if every distinct nonedge has
common-neighbor mass at most `ε`.

The distinctness condition is essential for the loopless MR consistency graph:
loops are nonedges, but a vertex can have many common neighbors with itself.
-/
def AlmostTransitive [Fintype V] (E : V → V → Prop) (ε : ℝ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ E u v → commonNeighborProb E u v ≤ ε

/--
The partition failed to keep an edge inside one part.  This is the ordered-pair
bad event controlled by the Raz–Safra graph partition lemma.
-/
def partitionFailure (E : V → V → Prop) (part : V → ι) (uv : V × V) : Prop :=
  E uv.1 uv.2 ∧ part uv.1 ≠ part uv.2

/-- An ordered pair lies in the same part, but that part has mass below `α`. -/
def sameNonlargePart [Fintype V] [Fintype ι]
    (part : V → ι) (α : ℝ) (uv : V × V) : Prop :=
  part uv.1 = part uv.2 ∧ partMass part (part uv.1) < α

/--
The ordered pair is handled by the graph partition: it is either a nonedge or
both endpoints lie in the same large part.
-/
def nonedgeOrSameLargePart [Fintype V] [Fintype ι]
    (E : V → V → Prop) (part : V → ι) (α : ℝ) (uv : V × V) : Prop :=
  ¬ E uv.1 uv.2 ∨
    (part uv.1 = part uv.2 ∧ α ≤ partMass part (part uv.1))

section FiberMass

variable [Fintype V] [Nonempty V] [Fintype ι]

/-- The probabilities of all fibers of a finite partition map sum to one. -/
theorem sum_partMass_eq_one [DecidableEq ι] (part : V → ι) :
    (∑ i : ι, partMass part i) = 1 := by
  simpa [partMass] using (sum_eventProb_eq_one_of_unique (Ω := V) (β := ι) part)

/-- There are at most `1 / α` parts of mass at least `α`. -/
theorem largePartFinset_card_le_inv
    [DecidableEq ι]
    (part : V → ι) {α : ℝ} (hα_pos : 0 < α) :
    ((largePartFinset part α).card : ℝ) ≤ 1 / α := by
  classical
  let L : Finset ι := largePartFinset part α
  have hlower :
      (L.card : ℝ) * α ≤ ∑ i ∈ L, partMass part i := by
    calc
      (L.card : ℝ) * α = ∑ _i ∈ L, α := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ L, partMass part i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have hupper : (∑ i ∈ L, partMass part i) ≤ 1 := by
    calc
      (∑ i ∈ L, partMass part i) ≤ ∑ i : ι, partMass part i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp
        · intro i _hi _hnot
          exact eventProb_nonneg (fun v : V => part v = i)
      _ = 1 := sum_partMass_eq_one part
  have hmul : (L.card : ℝ) * α ≤ 1 := hlower.trans hupper
  exact (le_div_iff₀ hα_pos).2 (by simpa [mul_comm] using hmul)

/-- MR's `δ / 4` large-clique threshold gives at most `4 / δ` large parts. -/
theorem largePartFinset_card_le_four_div_delta
    [DecidableEq ι]
    (part : V → ι) {δ : ℝ} (hδ_pos : 0 < δ) :
    ((largePartFinset part (δ / 4)).card : ℝ) ≤ 4 / δ := by
  have hquarter_pos : 0 < δ / 4 := by linarith
  have h := largePartFinset_card_le_inv (V := V) (ι := ι) part hquarter_pos
  calc
    ((largePartFinset part (δ / 4)).card : ℝ) ≤ 1 / (δ / 4) := h
    _ = 4 / δ := by
      field_simp [ne_of_gt hδ_pos]

/--
A uniformly random ordered pair falls in the same non-large part with
probability at most the large-part threshold.
-/
theorem eventProb_sameNonlargePart_le
    (part : V → ι) {α : ℝ} (hα_nonneg : 0 ≤ α) :
    eventProb (sameNonlargePart (V := V) (ι := ι) part α) ≤ α := by
  classical
  apply eventProb_prod_le_of_right_fiber_bound
    (A := V) (B := V)
    (E := sameNonlargePart (V := V) (ι := ι) part α)
  intro u
  by_cases hsmall : partMass part (part u) < α
  · have heq :
        eventProb (fun v : V => sameNonlargePart part α (u, v)) =
          partMass part (part u) := by
      have hpred :
          (fun v : V => sameNonlargePart part α (u, v)) =
            fun v : V => part v = part u := by
        funext v
        simp [sameNonlargePart, hsmall, eq_comm]
      rw [hpred]
      rfl
    rw [heq]
    exact le_of_lt hsmall
  · have heq :
        (fun v : V => sameNonlargePart part α (u, v)) =
          fun _v : V => False := by
      funext v
      simp [sameNonlargePart, hsmall]
    rw [heq, eventProb_false]
    exact hα_nonneg

end FiberMass

section PartitionConsequences

variable [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]

/--
If the partition misses at most `η` edge pairs, then edge pairs not accounted
for by a large common part have probability at most `η + α`.
-/
theorem eventProb_edge_not_sameLargePart_le
    (E : V → V → Prop) (part : V → ι) {η α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ η) :
    eventProb (fun uv : V × V =>
      E uv.1 uv.2 ∧
        ¬ (part uv.1 = part uv.2 ∧ α ≤ partMass part (part uv.1))) ≤
      η + α := by
  classical
  have hsubset :
      eventProb (fun uv : V × V =>
        E uv.1 uv.2 ∧
          ¬ (part uv.1 = part uv.2 ∧ α ≤ partMass part (part uv.1))) ≤
        eventProb (fun uv : V × V =>
          partitionFailure E part uv ∨ sameNonlargePart part α uv) := by
    apply eventProb_mono
    intro uv huv
    rcases huv with ⟨hE, hnot⟩
    by_cases hsame : part uv.1 = part uv.2
    · right
      refine ⟨hsame, ?_⟩
      exact lt_of_not_ge fun hlarge => hnot ⟨hsame, hlarge⟩
    · left
      exact ⟨hE, hsame⟩
  have hor := eventProb_or_le
    (Ω := V × V)
    (A := partitionFailure (V := V) (ι := ι) E part)
    (B := sameNonlargePart (V := V) (ι := ι) part α)
  have hsmall := eventProb_sameNonlargePart_le (V := V) (ι := ι) part hα_nonneg
  linarith

/--
Lower-bound form of `eventProb_edge_not_sameLargePart_le`: most ordered pairs
are nonedges or lie in the same large part.
-/
theorem eventProb_nonedgeOrSameLargePart_ge
    (E : V → V → Prop) (part : V → ι) {η α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ η) :
    1 - (η + α) ≤
      eventProb (nonedgeOrSameLargePart (V := V) (ι := ι) E part α) := by
  classical
  have hbad := eventProb_edge_not_sameLargePart_le
    (V := V) (ι := ι) E part hα_nonneg hpartition
  have hnot :
      eventProb (fun uv : V × V =>
        ¬ nonedgeOrSameLargePart (V := V) (ι := ι) E part α uv) =
        1 - eventProb (nonedgeOrSameLargePart (V := V) (ι := ι) E part α) :=
    eventProb_not_eq_one_sub
      (Ω := V × V)
      (E := nonedgeOrSameLargePart (V := V) (ι := ι) E part α)
  have hbad' :
      eventProb (fun uv : V × V =>
        ¬ nonedgeOrSameLargePart (V := V) (ι := ι) E part α uv) ≤
        η + α := by
    calc
      eventProb (fun uv : V × V =>
          ¬ nonedgeOrSameLargePart (V := V) (ι := ι) E part α uv)
          = eventProb (fun uv : V × V =>
              E uv.1 uv.2 ∧
                ¬ (part uv.1 = part uv.2 ∧ α ≤ partMass part (part uv.1))) := by
            apply congrArg eventProb
            funext uv
            simp [nonedgeOrSameLargePart, not_or]
      _ ≤ η + α := hbad
  rw [hnot] at hbad'
  linarith

/--
Abstract large-clique explanation lemma.  If every large part has a candidate
that explains every vertex in that part, then all but `η + α` of the edge
pairs are explained by large-part candidates.
-/
theorem eventProb_edge_not_largePart_explained_le
    (E : V → V → Prop) (part : V → ι) (explains : Candidate → V → Prop)
    (candidateOfPart : ι → Candidate) {η α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ η)
    (hexplains :
      ∀ (i : ι) (v : V), i ∈ largePartFinset part α → part v = i →
        explains (candidateOfPart i) v) :
    eventProb (fun uv : V × V =>
      E uv.1 uv.2 ∧
        ¬ ∃ i : ι, i ∈ largePartFinset part α ∧
          explains (candidateOfPart i) uv.1 ∧
            explains (candidateOfPart i) uv.2) ≤
      η + α := by
  classical
  have hbad := eventProb_edge_not_sameLargePart_le
    (V := V) (ι := ι) E part hα_nonneg hpartition
  apply (eventProb_mono ?_).trans hbad
  intro uv huv
  rcases huv with ⟨hE, hnot⟩
  refine ⟨hE, ?_⟩
  intro hlargePair
  rcases hlargePair with ⟨hsame, hlarge⟩
  have himem : part uv.1 ∈ largePartFinset part α := by
    simp [largePartFinset, hlarge]
  have hleft := hexplains (part uv.1) uv.1 himem rfl
  have hright := hexplains (part uv.1) uv.2 himem hsame.symm
  exact hnot ⟨part uv.1, himem, hleft, hright⟩

/--
The `δ / 4` specialization used in MR Lemma 7.4: a partition error of
`≤ 3δ/4` plus the small-clique collision loss is at most `δ`.
-/
theorem eventProb_edge_not_largePart_explained_le_delta
    (E : V → V → Prop) (part : V → ι) (explains : Candidate → V → Prop)
    (candidateOfPart : ι → Candidate) {η δ : ℝ}
    (hδ_nonneg : 0 ≤ δ)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ η)
    (hη : η ≤ 3 * δ / 4)
    (hexplains :
      ∀ (i : ι) (v : V), i ∈ largePartFinset part (δ / 4) → part v = i →
        explains (candidateOfPart i) v) :
    eventProb (fun uv : V × V =>
      E uv.1 uv.2 ∧
        ¬ ∃ i : ι, i ∈ largePartFinset part (δ / 4) ∧
          explains (candidateOfPart i) uv.1 ∧
            explains (candidateOfPart i) uv.2) ≤
      δ := by
  have hquarter_nonneg : 0 ≤ δ / 4 := by linarith
  have h := eventProb_edge_not_largePart_explained_le
    (V := V) (ι := ι) E part explains candidateOfPart
    hquarter_nonneg hpartition hexplains
  linarith

end PartitionConsequences

end

end PCP.Graph
