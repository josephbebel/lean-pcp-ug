import PCP.RazSafra.Lemma2
import PCP.LDT.Graph.Partition
import PCP.LDT.Graph.StablePartition
import PCP.LDT.Graph.AlmostTransitive
import PCP.LDT.GraphDeletion.Accounting
import PCP.LDT.GraphDeletion.AlmostTransitiveBounds
import PCP.LDT.GraphDeletion.TraceInvariant
import PCP.LDT.GraphDeletion.Process
import PCP.LDT.GraphDeletion.Separation
import PCP.LDT.GraphDeletion.OperationData
import PCP.LDT.GraphDeletion.SeparationInvariant
import PCP.LDT.GraphDeletion.ConcreteProcess
import PCP.LDT.Graph.FinalFailure
import PCP.LDT.GraphDeletion.TraceCoverage
import PCP.LDT.GraphDeletion.StepCounting
import PCP.LDT.GraphDeletion.OperationTwoCharge
import PCP.LDT.GraphDeletion.TraceStageUniqueness
import PCP.LDT.GraphDeletion.OperationTrace
import PCP.LDT.GraphDeletion.FiniteTrace
import PCP.LDT.Graph.ComponentPartition
import PCP.LDT.Graph.PartitionResult
import PCP.LDT.Graph.ConcretePartitionResult
import PCP.LDT.Graph.FiniteTracePartitionResult
import PCP.LDT.GraphDeletion.FiniteTraceStageAccounting

/-!
# Raz–Safra Lemma 2 from the graph-deletion partition theorem

`PCP.RazSafra.Lemma2` states Lemma 2 of Raz–Safra (RS97), which extracts from a graph with
non-transitivity parameter `β` a transitive subgraph losing at most `3√β` of the edge mass.
The library `PCP.Graph` formalizes the Moshkovitz–Raz / Raz–Safra edge-deletion process and its
final component partition
(`PCP.Graph.FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive`).

This file derives from that partition theorem the form of Lemma 2 used by Theorem 10, with the
looser constant `5√β`, for a symmetric loopless graph: the transitive subrelation is "same final
component". It then proves the `d = 3` assembly of Theorem 10 with the Lemma 2 hypothesis of
`rs97_theorem10_assembly_skeleton` supplied this way
(`rs97_theorem10_of_betaBound_and_interpolation` and its variants).

Definition correspondence (proved below):
* `PCP.RazSafra.edgeProb E = Probability.eventProb (fun p => E p.1 p.2)`;
* `PCP.RazSafra.commonNeighborProb = PCP.Graph.commonNeighborProb`;
* `BetaBoundLe E β → PCP.Graph.AlmostTransitive E β`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-! ### Probability-form identities -/

/-- `edgeProb` (ordered-pair count over `|V|²`) agrees with `eventProb` of the
relation viewed as an event on `V × V`. -/
lemma edgeProb_eq_eventProb (E : V → V → Prop) :
    edgeProb E = Probability.eventProb (fun p : V × V => E p.1 p.2) := by
  unfold edgeProb Probability.eventProb Probability.avg
  congr 1
  · -- numerators
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl
      (fun p _ => by by_cases h : E p.1 p.2 <;> simp [h])
  · -- denominators: (|V|)² = |V × V|
    rw [Fintype.card_prod]; push_cast; ring

/-- The Raz–Safra `commonNeighborProb` (card form) agrees with the `PCP.Graph`
`commonNeighborProb` (`eventProb` form). -/
lemma commonNeighborProb_eq (E : V → V → Prop) (u v : V) :
    commonNeighborProb E u v = PCP.Graph.commonNeighborProb E u v := by
  unfold commonNeighborProb PCP.Graph.commonNeighborProb Probability.eventProb Probability.avg
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl
    (fun w _ => by by_cases h : E u w ∧ E w v <;> simp [h])

/-- A `BetaBoundLe E β` bound implies `PCP.Graph.AlmostTransitive E β`, whose condition is
the same bound restricted to pairs `u ≠ v`. -/
lemma betaBoundLe_imp_almostTransitive {E : V → V → Prop} {β : ℝ}
    (h : BetaBoundLe E β) : PCP.Graph.AlmostTransitive E β := by
  intro u v _huv hnotedge
  rw [← commonNeighborProb_eq]
  exact h u v hnotedge

/--
If `E` has the RS97 `BetaBoundLe` bound, then its off-diagonal loopless version
is almost transitive in the graph-deletion sense. Diagonal nonedges are ignored, and
off-diagonal common neighbours only become scarcer after adding the `u ≠ v` guards to both edges.
-/
lemma almostTransitive_offDiag_of_betaBoundLe {E : V → V → Prop} {β : ℝ}
    (h : BetaBoundLe E β) :
    PCP.Graph.AlmostTransitive (fun u v : V => u ≠ v ∧ E u v) β := by
  intro u v huv hnotedge
  have hnotE : ¬ E u v := by
    intro hE
    exact hnotedge ⟨huv, hE⟩
  have hmono :
      PCP.Graph.commonNeighborProb (fun u v : V => u ≠ v ∧ E u v) u v ≤
        PCP.Graph.commonNeighborProb E u v := by
    refine Probability.eventProb_mono ?_
    intro w hw
    exact ⟨hw.1.2, hw.2.2⟩
  have hmain : PCP.Graph.commonNeighborProb E u v ≤ β := by
    rw [← commonNeighborProb_eq E u v]
    exact h u v hnotE
  exact hmono.trans hmain

/-! ### Lemma 2 from the shared component partition -/

/--
**RS97 Lemma 2 (component-partition form).**

For a finite, symmetric, loopless graph `E` with non-transitivity bound
`BetaBoundLe E β` (`0 ≤ β`), there is a relation `E'` that is transitive, contained in `E` off
the diagonal, and has edge loss `edgeProb (relDiff E E') ≤ 5·√β`. The relation is "same final
component" for the Moshkovitz–Raz / Raz–Safra deletion process.

The constant is `5` instead of RS97's `3`, which does not matter for the application: any
`O(√β)` suffices. The proof applies
`PCP.Graph.FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive`
with `α = √β` and `ε = β`.
-/
theorem rs97_lemma2_componentPartition
    [Nonempty V] [DecidableEq V]
    (E : V → V → Prop)
    (hsymm : PCP.Graph.GraphSymmetric E) (hloop : PCP.Graph.GraphAdjLoopless E)
    {β : ℝ} (hβ : BetaBoundLe E β) (hβ_nonneg : 0 ≤ β) :
    ∃ E' : V → V → Prop,
      (∀ u v, u ≠ v → E' u v → E u v) ∧
      IsTransitive E' ∧
      edgeProb (relDiff E E') ≤ 5 * Real.sqrt β := by
  -- Set α = √β, ε = β; almost-transitivity from the β-bound.
  have hAT : PCP.Graph.AlmostTransitive E β := betaBoundLe_imp_almostTransitive hβ
  have hα_nonneg : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hε_le : β ≤ Real.sqrt β ^ (2 : ℕ) := by
    rw [sq, Real.mul_self_sqrt hβ_nonneg]
  -- The deletion process and its final component partition.
  obtain ⟨Efinal, _hdesc, hpart⟩ :=
    PCP.Graph.FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := V) E (ε := β) (α := Real.sqrt β) hAT hsymm hloop hα_nonneg hε_le
  -- The transitive subrelation: "same final component".
  refine ⟨fun u v => PCP.Graph.graphComponentPart Efinal u =
      PCP.Graph.graphComponentPart Efinal v, ?_, ?_, ?_⟩
  · -- off-diagonal subrelation, from the clique field + symmetry of E
    intro u v huv hsame
    have hadj : PCP.Graph.graphAdj E u v := hpart.clique u v hsame (Ne.symm huv)
    -- graphAdj E u v = E u v ∨ E v u; symmetry collapses to E u v.
    rcases hadj with h | h
    · exact h
    · exact hsymm v u h
  · -- "same component" is transitive in the RS97 (non-transitive-triplet) sense
    intro v₁ v₂ v₃ htri
    obtain ⟨hne, h13, h32⟩ := htri
    exact hne (h13.trans h32)
  · -- edge loss = partition failure ≤ 5√β, from good_pair_bound
    rw [edgeProb_eq_eventProb]
    -- `relDiff E E'` on pairs is the complement of `nonedgeOrSameComponent`.
    have hcompl : (fun p : V × V => relDiff E
        (fun u v => PCP.Graph.graphComponentPart Efinal u =
          PCP.Graph.graphComponentPart Efinal v) p.1 p.2) =
        (fun p : V × V => ¬ PCP.Graph.nonedgeOrSameComponent E Efinal p) := by
      funext p
      apply propext
      unfold relDiff PCP.Graph.nonedgeOrSameComponent
      constructor
      · rintro ⟨hE, hne⟩
        push Not
        exact ⟨hE, hne⟩
      · intro h
        push Not at h
        exact ⟨h.1, h.2⟩
    rw [hcompl, Probability.eventProb_not_eq_one_sub]
    have hgood := hpart.good_pair_bound
    linarith

/--
**Lemma 2, partition form.**

Under the hypotheses of `rs97_lemma2_componentPartition`, there is a partition function
`part : V → Finset V` (the final component map `graphComponentPart Efinal`) such that

* `part u = part v` with `u ≠ v` implies `E u v`;
* the edge loss `ψ(E ∖ same-part)` is at most `5·√β`.

This is the shape of the Lemma 2 hypothesis `hLem2` of `rs97_theorem10_assembly_skeleton`.
-/
theorem rs97_lemma2_componentPartition_parts
    [Nonempty V] [DecidableEq V]
    (E : V → V → Prop)
    (hsymm : PCP.Graph.GraphSymmetric E) (hloop : PCP.Graph.GraphAdjLoopless E)
    {β : ℝ} (hβ : BetaBoundLe E β) (hβ_nonneg : 0 ≤ β) :
    ∃ (part : V → Finset V),
      (∀ u v, u ≠ v → part u = part v → E u v) ∧
      edgeProb (fun u v => E u v ∧ ¬ part u = part v) ≤ 5 * Real.sqrt β := by
  have hAT : PCP.Graph.AlmostTransitive E β := betaBoundLe_imp_almostTransitive hβ
  have hα_nonneg : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hε_le : β ≤ Real.sqrt β ^ (2 : ℕ) := by
    rw [sq, Real.mul_self_sqrt hβ_nonneg]
  obtain ⟨Efinal, _hdesc, hpart⟩ :=
    PCP.Graph.FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := V) E (ε := β) (α := Real.sqrt β) hAT hsymm hloop hα_nonneg hε_le
  refine ⟨PCP.Graph.graphComponentPart Efinal, ?_, ?_⟩
  · intro u v huv hsame
    have hadj : PCP.Graph.graphAdj E u v := hpart.clique u v hsame (Ne.symm huv)
    rcases hadj with h | h
    · exact h
    · exact hsymm v u h
  · rw [edgeProb_eq_eventProb]
    have hcompl : (fun p : V × V => E p.1 p.2 ∧
        ¬ PCP.Graph.graphComponentPart Efinal p.1 =
          PCP.Graph.graphComponentPart Efinal p.2) =
        (fun p : V × V => ¬ PCP.Graph.nonedgeOrSameComponent E Efinal p) := by
      funext p
      apply propext
      unfold PCP.Graph.nonedgeOrSameComponent
      constructor
      · rintro ⟨hE, hne⟩
        push Not
        exact ⟨hE, hne⟩
      · intro h
        push Not at h
        exact ⟨h.1, h.2⟩
    rw [hcompl, Probability.eventProb_not_eq_one_sub]
    have hgood := hpart.good_pair_bound
    linarith

/--
Partition form of Lemma 2 from the graph-deletion hypothesis
`PCP.Graph.AlmostTransitive E β`, which only constrains pairs `u ≠ v`. For a loopless graph,
`BetaBoundLe` would also constrain the diagonal nonedges `(v, v)` and so is a stronger hypothesis.
-/
theorem rs97_lemma2_componentPartition_parts_of_almostTransitive
    [Nonempty V] [DecidableEq V]
    (E : V → V → Prop)
    (hsymm : PCP.Graph.GraphSymmetric E) (hloop : PCP.Graph.GraphAdjLoopless E)
    {β : ℝ} (hAT : PCP.Graph.AlmostTransitive E β) (hβ_nonneg : 0 ≤ β) :
    ∃ (part : V → Finset V),
      (∀ u v, u ≠ v → part u = part v → E u v) ∧
      edgeProb (fun u v => E u v ∧ ¬ part u = part v) ≤ 5 * Real.sqrt β := by
  have hα_nonneg : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hε_le : β ≤ Real.sqrt β ^ (2 : ℕ) := by
    rw [sq, Real.mul_self_sqrt hβ_nonneg]
  obtain ⟨Efinal, _hdesc, hpart⟩ :=
    PCP.Graph.FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := V) E (ε := β) (α := Real.sqrt β) hAT hsymm hloop hα_nonneg hε_le
  refine ⟨PCP.Graph.graphComponentPart Efinal, ?_, ?_⟩
  · intro u v huv hsame
    have hadj : PCP.Graph.graphAdj E u v := hpart.clique u v hsame (Ne.symm huv)
    rcases hadj with h | h
    · exact h
    · exact hsymm v u h
  · rw [edgeProb_eq_eventProb]
    have hcompl : (fun p : V × V => E p.1 p.2 ∧
        ¬ PCP.Graph.graphComponentPart Efinal p.1 =
          PCP.Graph.graphComponentPart Efinal p.2) =
        (fun p : V × V => ¬ PCP.Graph.nonedgeOrSameComponent E Efinal p) := by
      funext p
      apply propext
      unfold PCP.Graph.nonedgeOrSameComponent
      constructor
      · rintro ⟨hE, hne⟩
        push Not
        exact ⟨hE, hne⟩
      · intro h
        push Not at h
        exact ⟨h.1, h.2⟩
    rw [hcompl, Probability.eventProb_not_eq_one_sub]
    have hgood := hpart.good_pair_bound
    linarith

/--
**RS97 Theorem 10 assembly, with the graph partition from Lemma 2.**

The Lemma 2 hypothesis of `rs97_theorem10_assembly_skeleton` is supplied by
`rs97_lemma2_componentPartition_parts`, applied to the
off-diagonal consistency graph `Eoff u v := u ≠ v ∧ G_T u v` (symmetric by `Pairwise.symm`,
and loopless by construction). The remaining hypotheses are the RS97 inputs:

* `hpw`: `T` is γ-pairwise-consistent;
* `hβoff`: the non-transitivity bound `β` of the off-diagonal consistency graph;
* `interp`: the Lemma 4 interpolation step (every clique of density `> √β` is explained by one
  global polynomial);
* `default`: every plane carries some matching global polynomial.

Conclusion: `T` is `(γ − 6·√β)`-globally-consistent.
-/
theorem rs97_theorem10_of_graphPartition_and_interpolation
    {Line Plane Poly : Type*} [Fintype Plane] [DecidableEq Plane] [Nonempty Plane]
    (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (hAgreeSymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (T : ConsistencyTable Plane Poly)
    (GlobalPoly : Type*) [Fintype GlobalPoly] [DecidableEq GlobalPoly]
    (restrictsTo : Plane → GlobalPoly → Prop)
    {γ β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hpw : IsPairwiseConsistentAtLeast S agreeLine T γ)
    (hβoff : BetaBoundLe
      (fun u v => u ≠ v ∧ consistencyGraph S agreeLine T u v) β)
    (interp :
      ∀ (Y : Finset Plane), (Real.sqrt β : ℝ) < (Y.card : ℝ) / (Fintype.card Plane : ℝ) →
        (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine T p₁ p₂) →
        ∃ g : GlobalPoly, ∀ p ∈ Y, restrictsTo p g)
    (default : ∀ p : Plane, ∃ g : GlobalPoly, restrictsTo p g) :
    IsGloballyConsistentAtLeast T GlobalPoly restrictsTo (γ - 6 * Real.sqrt β) := by
  classical
  set Eoff : Plane → Plane → Prop :=
    fun u v => u ≠ v ∧ consistencyGraph S agreeLine T u v with hEoff
  -- `Eoff` is symmetric (consistency-graph symmetry from `Pairwise.symm`).
  have hsymm : PCP.Graph.GraphSymmetric Eoff := by
    intro a b hab
    exact ⟨(Ne.symm hab.1), Pairwise.symm S agreeLine hAgreeSymm T hab.2⟩
  -- `Eoff` is loopless: `Eoff v v` has the false conjunct `v ≠ v`.
  have hloop : PCP.Graph.GraphAdjLoopless Eoff := by
    intro v hv
    rcases hv with h | h <;> exact h.1 rfl
  -- Lemma 2 (partition form) on the off-diagonal graph.
  obtain ⟨part, hsub, hloss⟩ :=
    rs97_lemma2_componentPartition_parts Eoff hsymm hloop hβoff hβ_nonneg
  refine rs97_theorem10_assembly_skeleton S agreeLine T GlobalPoly restrictsTo hpw
    ⟨Finset Plane, part, ?_, ?_⟩ interp default
  · -- Off-diagonal subrelation: `part p = part q` (with `p ≠ q`) ⇒ `G_T p q`.
    intro p q hpq hsame
    exact (hsub p q hpq hsame).2
  · -- Edge loss: the consistency-graph loss equals the `Eoff` loss (they differ
    -- only on the diagonal, where `¬ part p = part q` is false).
    have heqrel :
        (fun p q => consistencyGraph S agreeLine T p q ∧ ¬ part p = part q) =
        (fun p q => Eoff p q ∧ ¬ part p = part q) := by
      funext p q
      apply propext
      constructor
      · rintro ⟨hG, hne⟩
        have hpq : p ≠ q := fun h => hne (by rw [h])
        exact ⟨⟨hpq, hG⟩, hne⟩
      · rintro ⟨hE, hne⟩
        exact ⟨hE.2, hne⟩
    rw [heqrel]
    exact hloss

/--
The Theorem 10 assembly of `rs97_theorem10_of_graphPartition_and_interpolation`, with the
hypothesis on the off-diagonal consistency graph weakened to `PCP.Graph.AlmostTransitive`
(the `β` bound on common neighbours of distinct nonadjacent planes). Conclusion: `T` is
`(γ − 6·√β)`-globally-consistent.
-/
theorem rs97_theorem10_of_almostTransitive_and_interpolation
    {Line Plane Poly : Type*} [Fintype Plane] [DecidableEq Plane] [Nonempty Plane]
    (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (hAgreeSymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (T : ConsistencyTable Plane Poly)
    (GlobalPoly : Type*) [Fintype GlobalPoly] [DecidableEq GlobalPoly]
    (restrictsTo : Plane → GlobalPoly → Prop)
    {γ β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hpw : IsPairwiseConsistentAtLeast S agreeLine T γ)
    (hAToff : PCP.Graph.AlmostTransitive
      (fun u v => u ≠ v ∧ consistencyGraph S agreeLine T u v) β)
    (interp :
      ∀ (Y : Finset Plane), (Real.sqrt β : ℝ) < (Y.card : ℝ) / (Fintype.card Plane : ℝ) →
        (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine T p₁ p₂) →
        ∃ g : GlobalPoly, ∀ p ∈ Y, restrictsTo p g)
    (default : ∀ p : Plane, ∃ g : GlobalPoly, restrictsTo p g) :
    IsGloballyConsistentAtLeast T GlobalPoly restrictsTo (γ - 6 * Real.sqrt β) := by
  classical
  set Eoff : Plane → Plane → Prop :=
    fun u v => u ≠ v ∧ consistencyGraph S agreeLine T u v with hEoff
  have hsymm : PCP.Graph.GraphSymmetric Eoff := by
    intro a b hab
    exact ⟨(Ne.symm hab.1), Pairwise.symm S agreeLine hAgreeSymm T hab.2⟩
  have hloop : PCP.Graph.GraphAdjLoopless Eoff := by
    intro v hv
    rcases hv with h | h <;> exact h.1 rfl
  obtain ⟨part, hsub, hloss⟩ :=
    rs97_lemma2_componentPartition_parts_of_almostTransitive
      Eoff hsymm hloop hAToff hβ_nonneg
  refine rs97_theorem10_assembly_skeleton S agreeLine T GlobalPoly restrictsTo hpw
    ⟨Finset Plane, part, ?_, ?_⟩ interp default
  · intro p q hpq hsame
    exact (hsub p q hpq hsame).2
  · have heqrel :
        (fun p q => consistencyGraph S agreeLine T p q ∧ ¬ part p = part q) =
        (fun p q => Eoff p q ∧ ¬ part p = part q) := by
      funext p q
      apply propext
      constructor
      · rintro ⟨hG, hne⟩
        have hpq : p ≠ q := fun h => hne (by rw [h])
        exact ⟨⟨hpq, hG⟩, hne⟩
      · rintro ⟨hE, hne⟩
        exact ⟨hE.2, hne⟩
    rw [heqrel]
    exact hloss

/--
The Theorem 10 assembly from the RS97 bound `BetaBoundLe` on the consistency graph itself:
`T` is `(γ − 6·√β)`-globally-consistent. The proof passes to the loopless off-diagonal graph,
which is almost transitive by `almostTransitive_offDiag_of_betaBoundLe`.
-/
theorem rs97_theorem10_of_betaBound_and_interpolation
    {Line Plane Poly : Type*} [Fintype Plane] [DecidableEq Plane] [Nonempty Plane]
    (S : IncidenceStructure Line Plane)
    (agreeLine : AgreeOnLine Line Poly)
    (hAgreeSymm : ∀ ℓ q₁ q₂, agreeLine ℓ q₁ q₂ → agreeLine ℓ q₂ q₁)
    (T : ConsistencyTable Plane Poly)
    (GlobalPoly : Type*) [Fintype GlobalPoly] [DecidableEq GlobalPoly]
    (restrictsTo : Plane → GlobalPoly → Prop)
    {γ β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hpw : IsPairwiseConsistentAtLeast S agreeLine T γ)
    (hβ : BetaBoundLe (consistencyGraph S agreeLine T) β)
    (interp :
      ∀ (Y : Finset Plane), (Real.sqrt β : ℝ) < (Y.card : ℝ) / (Fintype.card Plane : ℝ) →
        (∀ p₁ ∈ Y, ∀ p₂ ∈ Y, consistencyGraph S agreeLine T p₁ p₂) →
        ∃ g : GlobalPoly, ∀ p ∈ Y, restrictsTo p g)
    (default : ∀ p : Plane, ∃ g : GlobalPoly, restrictsTo p g) :
    IsGloballyConsistentAtLeast T GlobalPoly restrictsTo (γ - 6 * Real.sqrt β) :=
  rs97_theorem10_of_almostTransitive_and_interpolation S agreeLine hAgreeSymm T
    GlobalPoly restrictsTo hβ_nonneg hpw (almostTransitive_offDiag_of_betaBoundLe hβ)
    interp default

end

end
end PCP.RazSafra
