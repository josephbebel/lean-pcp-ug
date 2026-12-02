import PCP.LDT.Graph.Partition

/-!
# Deleted-edge counting for the Raz–Safra graph partition

The graph-partition lemma of Raz and Safra, used in the Moshkovitz–Raz (MR) low-degree test, is
proved by deleting edges of an almost-transitive graph on `n` vertices. This file proves the
counting part of that proof:

* low-degree vertex deletions (Operation 1) delete at most `2 α n²` edges
  (`lowDegreeDeletionSum_le`);
* nontransitivity deletions (Operation 2) delete at most `(α / 2) n²` edges once the charges of
  the deleted pairs to `V × V` are injective (`highDegreeDeletionSum_le`);
* hence at most `(5/2) α n²` edges are deleted, and a bound on the deleted edges gives the bound
  on the ordered-pair probability that the final partition separates an edge
  (`eventProb_partitionFailure_le_of_fiber_card_bounds`).

The graph-theoretic facts (that the Operation 2 charge map is injective and that original edges
between different final parts were deleted) are hypotheses here; they are proved from the
deletion trace in `PCP.LDT.GraphDeletion.TraceStageUniqueness` and `PCP.LDT.Graph.FinalFailure`.
-/

namespace PCP.Graph



open scoped BigOperators
open Probability

noncomputable section

variable {V I ι : Type*}

/-- Cardinality of an event in a finite uniform sample space. -/
noncomputable def eventCard {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset Ω).filter E).card

section FiniteSums

variable [Fintype I]

/-- A finite sum bounded termwise by `M` is bounded by `|I| * M`. -/
theorem sum_le_card_mul_of_forall_le (f : I → ℝ) {M : ℝ}
    (hf : ∀ i : I, f i ≤ M) :
    (∑ i : I, f i) ≤ (Fintype.card I : ℝ) * M := by
  calc
    (∑ i : I, f i) ≤ ∑ _i : I, M := by
      exact Finset.sum_le_sum fun i _hi => hf i
    _ = (Fintype.card I : ℝ) * M := by
      simp [nsmul_eq_mul]

variable [Fintype V]

/--
If each index is charged to a distinct vertex of `V`, then the sum of
weights bounded by `M` is at most `|V| * M`.
-/
theorem sum_le_card_domain_mul_of_injective_choice
    (chosen : I → V) (hchosen : Function.Injective chosen)
    (f : I → ℝ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hf : ∀ i : I, f i ≤ M) :
    (∑ i : I, f i) ≤ (Fintype.card V : ℝ) * M := by
  have hsum := sum_le_card_mul_of_forall_le f hf
  have hcard_nat : Fintype.card I ≤ Fintype.card V :=
    Fintype.card_le_of_injective chosen hchosen
  have hcard : (Fintype.card I : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hcard_nat
  nlinarith [mul_le_mul_of_nonneg_right hcard hM_nonneg]

end FiniteSums

section OperationOne

variable [Fintype V] [Fintype I]

/--
Operation 1 accounting: if each low-degree deletion
step removes at most `2 α n` edges and each chosen vertex is used at most
once, then all operation-1 deletions remove at most `2 α n^2` edges.
-/
theorem lowDegreeDeletionSum_le
    (chosen : I → V) (hchosen : Function.Injective chosen)
    (deletedAt : I → ℝ) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hdeleted : ∀ i : I,
      deletedAt i ≤ 2 * α * (Fintype.card V : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      2 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  let M : ℝ := 2 * α * (Fintype.card V : ℝ)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hsum := sum_le_card_domain_mul_of_injective_choice
    (V := V) chosen hchosen deletedAt hM_nonneg hdeleted
  dsimp [M] at hsum
  nlinarith

end OperationOne

section OperationTwo

variable [Fintype V] [Fintype I]

/-- Directed edge pairs from `D` to `N` satisfying a relation `R`. -/
def directedEdgesBetweenFinset [DecidableEq V]
    (R : V → V → Prop) (D N : Finset V) : Finset (V × V) := by
  classical
  exact (D.product N).filter fun uv : V × V => R uv.1 uv.2

/-- Number of `R`-neighbors of one vertex inside `N`. -/
def directedEdgeFiberCard [DecidableEq V]
    (R : V → V → Prop) (N : Finset V) (u : V) : ℕ := by
  classical
  exact (N.filter fun w : V => R u w).card

omit [Fintype V] in
/--
Count directed `D`-to-`N` edges by summing the fibers over `D`.
This is the finite form of the Operation 2 counting step before applying
almost-transitivity.
-/
theorem directedEdgesBetweenFinset_card_eq_sum_fiber
    [DecidableEq V] (R : V → V → Prop) (D N : Finset V) :
    (directedEdgesBetweenFinset R D N).card =
      ∑ u ∈ D, directedEdgeFiberCard R N u := by
  classical
  unfold directedEdgesBetweenFinset directedEdgeFiberCard
  calc
    ((D.product N).filter fun uv : V × V => R uv.1 uv.2).card
        = ∑ uv ∈ (D.product N).filter (fun uv : V × V => R uv.1 uv.2),
            (1 : ℕ) := by
          rw [Finset.card_eq_sum_ones]
    _ = ∑ uv ∈ D.product N, if R uv.1 uv.2 then (1 : ℕ) else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ u ∈ D, ∑ w ∈ N, if R u w then (1 : ℕ) else 0 := by
          rw [show D.product N = D ×ˢ N by rfl, Finset.sum_product]
    _ = ∑ u ∈ D, (N.filter fun w : V => R u w).card := by
          apply Finset.sum_congr rfl
          intro u _hu
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/--
If every `D`-fiber contains at most `ε |V|` current edges into `N`, then the
total number of directed Operation 2 deleted pairs is at most `|D| ε |V|`.
-/
theorem directedEdgesBetweenFinset_card_le_of_fiber_card_le
    [DecidableEq V] (R : V → V → Prop) (D N : Finset V) {ε : ℝ}
    (hfiber :
      ∀ u : V, u ∈ D →
        ((directedEdgeFiberCard R N u : ℝ) ≤
          ε * (Fintype.card V : ℝ))) :
    ((directedEdgesBetweenFinset R D N).card : ℝ) ≤
      (D.card : ℝ) * ε * (Fintype.card V : ℝ) := by
  classical
  have hcard_eq :
      ((directedEdgesBetweenFinset R D N).card : ℝ) =
        ∑ u ∈ D, (directedEdgeFiberCard R N u : ℝ) := by
    rw [directedEdgesBetweenFinset_card_eq_sum_fiber]
    simp
  calc
    ((directedEdgesBetweenFinset R D N).card : ℝ)
        = ∑ u ∈ D, (directedEdgeFiberCard R N u : ℝ) := hcard_eq
    _ ≤ ∑ _u ∈ D, ε * (Fintype.card V : ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        exact hfiber u hu
    _ = (D.card : ℝ) * ε * (Fintype.card V : ℝ) := by
        simp [nsmul_eq_mul]
        ring

/--
The disjoint-charge statement used for operation 2: if the charged
`D_i × N_i` pairs inject into `V × V`, then
`∑ |D_i||N_i| ≤ |V|^2`.
-/
theorem sum_card_mul_le_card_sq_of_charge_injective
    (D N : I → Finset V)
    (charge : (Sigma fun i : I => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge) :
    (∑ i : I, ((D i).card * (N i).card : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  classical
  have hcard_nat :
      Fintype.card (Sigma fun i : I => (D i) × (N i)) ≤
        Fintype.card (V × V) :=
    Fintype.card_le_of_injective charge hcharge
  have hdomain_nat :
      Fintype.card (Sigma fun i : I => (D i) × (N i)) =
        ∑ i : I, (D i).card * (N i).card := by
    simp [Fintype.card_sigma, Fintype.card_prod]
  have hcodomain_nat :
      Fintype.card (V × V) = Fintype.card V * Fintype.card V := by
    rw [Fintype.card_prod]
  have hnat : (∑ i : I, (D i).card * (N i).card) ≤
      Fintype.card V * Fintype.card V := by
    rw [← hdomain_nat, ← hcodomain_nat]
    exact hcard_nat
  have hreal : ((∑ i : I, (D i).card * (N i).card : ℕ) : ℝ) ≤
      (Fintype.card V * Fintype.card V : ℕ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_sum, Nat.cast_mul, pow_two] using hreal

/--
The per-step estimate of Raz–Safra Operation 2: if a step deletes at most `|D| * ε * n` edges,
`ε ≤ α²`, and the pivot has `|N| > 2αn` neighbors, then that step deletes at most
`(α / 2) |D| |N|` edges.

The raw estimate `|D| * ε * n` comes from the almost-transitivity (common-neighbor) bound.
-/
theorem operationTwoStepDeletion_le
    (D N : Finset V) {deletedAt ε α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : 2 * α * (Fintype.card V : ℝ) < (N.card : ℝ))
    (hdeleted :
      deletedAt ≤ (D.card : ℝ) * ε * (Fintype.card V : ℝ)) :
    deletedAt ≤ (α / 2) * (D.card : ℝ) * (N.card : ℝ) := by
  have hD_nonneg : 0 ≤ (D.card : ℝ) := by positivity
  have hn_nonneg : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have hraw :
      (D.card : ℝ) * ε * (Fintype.card V : ℝ) ≤
        (D.card : ℝ) * (α ^ (2 : ℕ)) * (Fintype.card V : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hε_le hD_nonneg]
  have hneighbor :
      (α ^ (2 : ℕ)) * (Fintype.card V : ℝ) ≤
        (α / 2) * (N.card : ℝ) := by
    nlinarith [hN, hα_nonneg, hn_nonneg]
  have hscaled :
      (D.card : ℝ) * (α ^ (2 : ℕ)) * (Fintype.card V : ℝ) ≤
        (D.card : ℝ) * ((α / 2) * (N.card : ℝ)) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hneighbor hD_nonneg
  calc
    deletedAt ≤ (D.card : ℝ) * ε * (Fintype.card V : ℝ) := hdeleted
    _ ≤ (D.card : ℝ) * (α ^ (2 : ℕ)) * (Fintype.card V : ℝ) := hraw
    _ ≤ (D.card : ℝ) * ((α / 2) * (N.card : ℝ)) := hscaled
    _ = (α / 2) * (D.card : ℝ) * (N.card : ℝ) := by ring

/--
Operation 2 accounting: if every step deletes at most
`(α/2)|D_i||N_i|` edges and the separation charges are injective, then all
operation-2 deletions remove at most `(α/2)n^2` edges.
-/
theorem highDegreeDeletionSum_le
    (D N : I → Finset V)
    (charge : (Sigma fun i : I => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (deletedAt : I → ℝ) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hdeleted : ∀ i : I,
      deletedAt i ≤
        (α / 2) * ((D i).card : ℝ) * ((N i).card : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  have hsum :
      (∑ i : I, deletedAt i) ≤
        ∑ i : I, (α / 2) * ((D i).card : ℝ) * ((N i).card : ℝ) := by
    exact Finset.sum_le_sum fun i _hi => hdeleted i
  have hfactor :
      (∑ i : I, (α / 2) * ((D i).card : ℝ) * ((N i).card : ℝ)) =
        (α / 2) * ∑ i : I, ((D i).card * (N i).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hcharge_sum := sum_card_mul_le_card_sq_of_charge_injective
    (V := V) D N charge hcharge
  have hfactor_nonneg : 0 ≤ α / 2 := by linarith
  calc
    (∑ i : I, deletedAt i)
        ≤ ∑ i : I, (α / 2) * ((D i).card : ℝ) * ((N i).card : ℝ) := hsum
    _ = (α / 2) * ∑ i : I, ((D i).card * (N i).card : ℝ) := hfactor
    _ ≤ (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hcharge_sum hfactor_nonneg

/--
Operation 2 accounting from the almost-transitivity estimate. If step `i` deletes at most
`|D_i| * ε * n` edges, `ε ≤ α²`, the chosen vertex has more than `2αn` current neighbors, and the
charge of the pairs `D_i × N_i` into `V × V` is injective, then all Operation 2 steps together
delete at most `(α/2)n²` edges.
-/
theorem highDegreeDeletionSum_le_of_raw_bound
    (D N : I → Finset V)
    (charge : (Sigma fun i : I => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (deletedAt : I → ℝ) {ε α : ℝ} (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hdeleted : ∀ i : I,
      deletedAt i ≤ (D i).card * ε * (Fintype.card V : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  apply highDegreeDeletionSum_le (V := V) D N charge hcharge deletedAt hα_nonneg
  intro i
  exact operationTwoStepDeletion_le
    (V := V) (D i) (N i) hα_nonneg hε_le (hN i) (hdeleted i)

/--
Operation 2 accounting from the per-fiber common-neighbor estimate. If the edges deleted at step
`i` are bounded by the directed `R i`-pairs from `D_i` to `N_i`, every `D_i`-fiber has at most
`ε |V|` such pairs, `ε ≤ α²`, `|N_i| > 2α|V|`, and the charge is injective, then all Operation 2
steps together delete at most `(α/2)n²` edges.
-/
theorem highDegreeDeletionSum_le_of_fiber_card_bounds
    [DecidableEq V]
    (R : I → V → V → Prop) (D N : I → Finset V)
    (charge : (Sigma fun i : I => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (deletedAt : I → ℝ) {ε α : ℝ} (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hdeleted : ∀ i : I,
      deletedAt i ≤ ((directedEdgesBetweenFinset (R i) (D i) (N i)).card : ℝ))
    (hfiber :
      ∀ (i : I) (u : V), u ∈ D i →
        (directedEdgeFiberCard (R i) (N i) u : ℝ) ≤
          ε * (Fintype.card V : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  apply highDegreeDeletionSum_le_of_raw_bound
    (V := V) D N charge hcharge deletedAt hα_nonneg hε_le hN
  intro i
  have hcard :=
    directedEdgesBetweenFinset_card_le_of_fiber_card_le
      (V := V) (R i) (D i) (N i) (hfiber i)
  exact (hdeleted i).trans hcard

end OperationTwo

section TotalDeletion

variable [Fintype V]

/--
The Operation 1 bound `2 α n²` and the Operation 2 bound `(α/2) n²` add up to the paper's bound
of `(5/2) α n²` deleted undirected edges.
-/
theorem totalDeletedEdges_le
    {operationOne operationTwo α : ℝ}
    (hoperationOne :
      operationOne ≤ 2 * α * (Fintype.card V : ℝ) ^ (2 : ℕ))
    (hoperationTwo :
      operationTwo ≤ (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    operationOne + operationTwo ≤
      (5 / 2) * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  nlinarith

/--
If every deleted undirected edge contributes at most two bad ordered pairs, then at most
`(5/2) α n²` deleted undirected edges give at most `5 α n²` bad ordered pairs.
-/
theorem badOrderedPairs_count_le_of_deletedEdges_le
    {badOrderedPairs deletedEdges α : ℝ}
    (hbad : badOrderedPairs ≤ 2 * deletedEdges)
    (hdeleted :
      deletedEdges ≤ (5 / 2) * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    badOrderedPairs ≤ 5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  nlinarith

/--
The deletion count of the Raz–Safra proof from the raw Operation 1 and Operation 2 estimates:
with an injective choice of Operation 1 vertices each deleting at most `2α n` edges, Operation 2
steps each deleting at most `|D_i| ε n` edges with `ε ≤ α²` and `|N_i| > 2αn`, and an injective
pair charge, the total number of deleted edges is at most `(5/2) α n²`.
-/
theorem totalDeletedEdges_le_of_raw_operation_bounds
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (chosen : I₁ → V) (hchosen : Function.Injective chosen)
    (lowDeleted : I₁ → ℝ)
    (D N : I₂ → Finset V)
    (charge : (Sigma fun i : I₂ => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (highDeleted : I₂ → ℝ) {ε α deletedEdges : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I₂, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hlow : ∀ i : I₁, lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ))
    (hhigh : ∀ i : I₂,
      highDeleted i ≤ (D i).card * ε * (Fintype.card V : ℝ))
    (hdeleted :
      deletedEdges ≤ (∑ i : I₁, lowDeleted i) + ∑ i : I₂, highDeleted i) :
    deletedEdges ≤ (5 / 2) * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  have hlowSum := lowDegreeDeletionSum_le
    (V := V) chosen hchosen lowDeleted hα_nonneg hlow
  have hhighSum := highDegreeDeletionSum_le_of_raw_bound
    (V := V) D N charge hcharge highDeleted hα_nonneg hε_le hN hhigh
  have htotal := totalDeletedEdges_le
    (V := V)
    (operationOne := ∑ i : I₁, lowDeleted i)
    (operationTwo := ∑ i : I₂, highDeleted i)
    (α := α) hlowSum hhighSum
  linarith

/--
The bad ordered-pair count from the raw operation estimates: under the hypotheses of
`totalDeletedEdges_le_of_raw_operation_bounds`, if the bad ordered pairs number at most twice the
deleted edges, they number at most `5 α n²`.
-/
theorem badOrderedPairs_count_le_of_raw_operation_bounds
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (chosen : I₁ → V) (hchosen : Function.Injective chosen)
    (lowDeleted : I₁ → ℝ)
    (D N : I₂ → Finset V)
    (charge : (Sigma fun i : I₂ => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (highDeleted : I₂ → ℝ) {ε α deletedEdges badOrderedPairs : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I₂, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hlow : ∀ i : I₁, lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ))
    (hhigh : ∀ i : I₂,
      highDeleted i ≤ (D i).card * ε * (Fintype.card V : ℝ))
    (hdeleted :
      deletedEdges ≤ (∑ i : I₁, lowDeleted i) + ∑ i : I₂, highDeleted i)
    (hbad : badOrderedPairs ≤ 2 * deletedEdges) :
    badOrderedPairs ≤ 5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  have hdel := totalDeletedEdges_le_of_raw_operation_bounds
    (V := V) chosen hchosen lowDeleted D N charge hcharge highDeleted
    hα_nonneg hε_le hN hlow hhigh hdeleted
  exact badOrderedPairs_count_le_of_deletedEdges_le (V := V) hbad hdel

/--
The deleted-edge count from the per-fiber Operation 2 estimates.

This is the form closest to the use of almost-transitivity in the proof: Operation 2 deletes a
set of directed pairs at each step, bounded fiberwise by `ε |V|`. Together with the Operation 1
bound this gives the paper's bound of `(5/2) α |V|²` deleted undirected edges.
-/
theorem totalDeletedEdges_le_of_fiber_card_bounds
    [DecidableEq V]
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (chosen : I₁ → V) (hchosen : Function.Injective chosen)
    (lowDeleted : I₁ → ℝ)
    (R : I₂ → V → V → Prop) (D N : I₂ → Finset V)
    (charge : (Sigma fun i : I₂ => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (highDeleted : I₂ → ℝ) {ε α deletedEdges : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I₂, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hlow : ∀ i : I₁, lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ))
    (hhigh : ∀ i : I₂,
      highDeleted i ≤ ((directedEdgesBetweenFinset (R i) (D i) (N i)).card : ℝ))
    (hfiber :
      ∀ (i : I₂) (u : V), u ∈ D i →
        (directedEdgeFiberCard (R i) (N i) u : ℝ) ≤
          ε * (Fintype.card V : ℝ))
    (hdeleted :
      deletedEdges ≤ (∑ i : I₁, lowDeleted i) + ∑ i : I₂, highDeleted i) :
    deletedEdges ≤ (5 / 2) * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  have hlowSum := lowDegreeDeletionSum_le
    (V := V) chosen hchosen lowDeleted hα_nonneg hlow
  have hhighSum := highDegreeDeletionSum_le_of_fiber_card_bounds
    (V := V) R D N charge hcharge highDeleted hα_nonneg hε_le hN hhigh hfiber
  have htotal := totalDeletedEdges_le
    (V := V)
    (operationOne := ∑ i : I₁, lowDeleted i)
    (operationTwo := ∑ i : I₂, highDeleted i)
    (α := α) hlowSum hhighSum
  linarith

/--
The bad ordered-pair count from the per-fiber Operation 2 estimates: under the hypotheses of
`totalDeletedEdges_le_of_fiber_card_bounds`, if the bad ordered pairs number at most twice the
deleted edges, they number at most `5 α |V|²`.
-/
theorem badOrderedPairs_count_le_of_fiber_card_bounds
    [DecidableEq V]
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (chosen : I₁ → V) (hchosen : Function.Injective chosen)
    (lowDeleted : I₁ → ℝ)
    (R : I₂ → V → V → Prop) (D N : I₂ → Finset V)
    (charge : (Sigma fun i : I₂ => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (highDeleted : I₂ → ℝ) {ε α deletedEdges badOrderedPairs : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I₂, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hlow : ∀ i : I₁, lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ))
    (hhigh : ∀ i : I₂,
      highDeleted i ≤ ((directedEdgesBetweenFinset (R i) (D i) (N i)).card : ℝ))
    (hfiber :
      ∀ (i : I₂) (u : V), u ∈ D i →
        (directedEdgeFiberCard (R i) (N i) u : ℝ) ≤
          ε * (Fintype.card V : ℝ))
    (hdeleted :
      deletedEdges ≤ (∑ i : I₁, lowDeleted i) + ∑ i : I₂, highDeleted i)
    (hbad : badOrderedPairs ≤ 2 * deletedEdges) :
    badOrderedPairs ≤ 5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  have hdel := totalDeletedEdges_le_of_fiber_card_bounds
    (V := V) chosen hchosen lowDeleted R D N charge hcharge highDeleted
    hα_nonneg hε_le hN hlow hhigh hfiber hdeleted
  exact badOrderedPairs_count_le_of_deletedEdges_le (V := V) hbad hdel

end TotalDeletion

section ProbabilityFromCounts

variable [Fintype V] [Nonempty V] [DecidableEq V]

/--
Convert a cardinality bound on an event in a finite sample space into a uniform
probability bound.
-/
theorem eventProb_le_of_card_event_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (E : Ω → Prop) {β : ℝ}
    (hcount : (eventCard E : ℝ) ≤ β * (Fintype.card Ω : ℝ)) :
    eventProb E ≤ β := by
  classical
  unfold eventCard at hcount
  unfold eventProb
  rw [@Probability.avg_dite_indicator Ω _ _ E (Classical.decPred E)]
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Ω)
  calc
    (((Finset.univ : Finset Ω).filter E).card : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (β * (Fintype.card Ω : ℝ)) / (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right hcount (le_of_lt hcard_pos)
    _ = β := by
      field_simp [ne_of_gt hcard_pos]

/--
If the number of partition-failure ordered pairs is at most
`β * |V × V|`, then the partition-failure probability is at most `β`.
-/
theorem eventProb_partitionFailure_le_of_card_bound
    (E : V → V → Prop) (part : V → ι) {β : ℝ}
    (hcount : (eventCard (partitionFailure (V := V) (ι := ι) E part) : ℝ) ≤
      β * (Fintype.card (V × V) : ℝ)) :
    eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ β :=
  eventProb_le_of_card_event_le
    (Ω := V × V) (partitionFailure (V := V) (ι := ι) E part) hcount

/--
The final probability conversion: a `5 α |V|^2`
ordered bad-pair count gives a `5 α` partition-failure probability.
-/
theorem eventProb_partitionFailure_le_of_badOrderedPairs_le
    (E : V → V → Prop) (part : V → ι) {α : ℝ}
    (hbad : (eventCard (partitionFailure (V := V) (ι := ι) E part) : ℝ) ≤
      5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ 5 * α := by
  have hcard_prod :
      (Fintype.card (V × V) : ℝ) = (Fintype.card V : ℝ) ^ (2 : ℕ) := by
    simp [Fintype.card_prod, pow_two]
  apply eventProb_partitionFailure_le_of_card_bound
    (V := V) (ι := ι) E part (β := 5 * α)
  rw [hcard_prod]
  exact hbad

/--
The partition-failure probability is at most `5α`, from the raw operation estimates of
`badOrderedPairs_count_le_of_raw_operation_bounds` and the hypothesis `hfailure` that the
ordered edges separated by `part` number at most `badOrderedPairs`.
-/
theorem eventProb_partitionFailure_le_of_raw_operation_bounds
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (E : V → V → Prop) (part : V → ι)
    (chosen : I₁ → V) (hchosen : Function.Injective chosen)
    (lowDeleted : I₁ → ℝ)
    (D N : I₂ → Finset V)
    (charge : (Sigma fun i : I₂ => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (highDeleted : I₂ → ℝ) {ε α deletedEdges badOrderedPairs : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I₂, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hlow : ∀ i : I₁, lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ))
    (hhigh : ∀ i : I₂,
      highDeleted i ≤ (D i).card * ε * (Fintype.card V : ℝ))
    (hdeleted :
      deletedEdges ≤ (∑ i : I₁, lowDeleted i) + ∑ i : I₂, highDeleted i)
    (hbadDeleted : badOrderedPairs ≤ 2 * deletedEdges)
    (hfailure :
      (eventCard (partitionFailure (V := V) (ι := ι) E part) : ℝ) ≤
        badOrderedPairs) :
    eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ 5 * α := by
  have hbad := badOrderedPairs_count_le_of_raw_operation_bounds
    (V := V) chosen hchosen lowDeleted D N charge hcharge highDeleted
    hα_nonneg hε_le hN hlow hhigh hdeleted hbadDeleted
  exact eventProb_partitionFailure_le_of_badOrderedPairs_le
    (V := V) (ι := ι) E part (hfailure.trans hbad)

/--
The partition-failure probability is at most `5α`, from the per-fiber Operation 2 estimates.

This is the probability form of the almost-transitivity counting argument; the hypotheses are the
fiberwise common-neighbor estimates for each Operation 2 step and the bound `hfailure` charging
the separated ordered edges to deleted undirected edges.
-/
theorem eventProb_partitionFailure_le_of_fiber_card_bounds
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (E : V → V → Prop) (part : V → ι)
    (chosen : I₁ → V) (hchosen : Function.Injective chosen)
    (lowDeleted : I₁ → ℝ)
    (R : I₂ → V → V → Prop) (D N : I₂ → Finset V)
    (charge : (Sigma fun i : I₂ => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (highDeleted : I₂ → ℝ) {ε α deletedEdges badOrderedPairs : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN : ∀ i : I₂, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hlow : ∀ i : I₁, lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ))
    (hhigh : ∀ i : I₂,
      highDeleted i ≤ ((directedEdgesBetweenFinset (R i) (D i) (N i)).card : ℝ))
    (hfiber :
      ∀ (i : I₂) (u : V), u ∈ D i →
        (directedEdgeFiberCard (R i) (N i) u : ℝ) ≤
          ε * (Fintype.card V : ℝ))
    (hdeleted :
      deletedEdges ≤ (∑ i : I₁, lowDeleted i) + ∑ i : I₂, highDeleted i)
    (hbadDeleted : badOrderedPairs ≤ 2 * deletedEdges)
    (hfailure :
      (eventCard (partitionFailure (V := V) (ι := ι) E part) : ℝ) ≤
        badOrderedPairs) :
    eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ 5 * α := by
  have hbad := badOrderedPairs_count_le_of_fiber_card_bounds
    (V := V) chosen hchosen lowDeleted R D N charge hcharge highDeleted
    hα_nonneg hε_le hN hlow hhigh hfiber hdeleted hbadDeleted
  exact eventProb_partitionFailure_le_of_badOrderedPairs_le
    (V := V) (ι := ι) E part (hfailure.trans hbad)

/--
If final cross-part original edges are all among a deleted ordered-edge set
with the `5 α |V|^2` count bound, then the final partition failure probability
is at most `5 α`.
-/
theorem eventProb_partitionFailure_le_of_deleted_ordered_edges
    (E : V → V → Prop) (part : V → ι) (deleted : V → V → Prop) {α : ℝ}
    (hsubset :
      ∀ uv : V × V,
        partitionFailure (V := V) (ι := ι) E part uv → deleted uv.1 uv.2)
    (hdeleted : (eventCard (fun uv : V × V => deleted uv.1 uv.2) : ℝ) ≤
      5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ 5 * α := by
  classical
  have hcard :
      (eventCard (partitionFailure (V := V) (ι := ι) E part) : ℝ) ≤
        (eventCard (fun uv : V × V => deleted uv.1 uv.2) : ℝ) := by
    unfold eventCard
    exact_mod_cast Finset.card_le_card (by
      intro uv huv
      simp at huv ⊢
      exact hsubset uv huv)
  exact eventProb_partitionFailure_le_of_badOrderedPairs_le
    (V := V) (ι := ι) E part (hcard.trans hdeleted)

end ProbabilityFromCounts

end

end PCP.Graph
