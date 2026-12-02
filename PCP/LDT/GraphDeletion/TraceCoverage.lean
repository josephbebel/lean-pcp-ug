import PCP.LDT.GraphDeletion.TraceInvariant
import PCP.LDT.Graph.FinalFailure

/-!
# Missing final edges are deleted at some step

The counting proof of the Raz–Safra graph-partition lemma charges each original edge missing from
the final graph to a step at which it disappeared. This file proves this for any finite sequence
`Eseq 0 ⊇ Eseq 1 ⊇ … ⊇ Eseq n` of edge relations: the ordered edges of `Eseq 0` missing from
`Eseq n` number at most the sum over `i < n` of the ordered edges deleted at step `i`. The
per-step counts for Operation 1 and Operation 2 are in `PCP.LDT.GraphDeletion.StepCounting`.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- The ordered edge `uv` is present at step `i` and absent at step `i + 1`. -/
def orderedDeletedAtStage
    (Eseq : ℕ → V → V → Prop) (i : ℕ) (uv : V × V) : Prop :=
  Eseq i uv.1 uv.2 ∧ ¬ Eseq (i + 1) uv.1 uv.2

/-- An ordered edge present in `E` but absent in the next relation `E'`. -/
def orderedDeletedBetween
    (E E' : V → V → Prop) (uv : V × V) : Prop :=
  E uv.1 uv.2 ∧ ¬ E' uv.1 uv.2

theorem orderedDeletedAtStage_eq_between
    (Eseq : ℕ → V → V → Prop) (i : ℕ) :
    orderedDeletedAtStage Eseq i =
      orderedDeletedBetween (Eseq i) (Eseq (i + 1)) := by
  rfl

section FirstDeletion

variable {Eseq : ℕ → V → V → Prop} {n : ℕ} {a b : V}

/--
In a decreasing sequence of relations, an ordered edge present at step `0` and absent at step `n`
is deleted at some step `i < n`.
-/
theorem exists_orderedDeletedAtStage_of_start_end
    (hstart : Eseq 0 a b) (hend : ¬ Eseq n a b)
    (hmono : ∀ i : ℕ, i < n → GraphSubrelation (Eseq (i + 1)) (Eseq i)) :
    ∃ i : ℕ, i < n ∧ orderedDeletedAtStage Eseq i (a, b) := by
  induction n with
  | zero =>
      exact False.elim (hend hstart)
  | succ n ih =>
      by_cases hn : Eseq n a b
      · exact ⟨n, Nat.lt_succ_self n, hn, hend⟩
      · rcases ih hn (fun i hi =>
            hmono i (Nat.lt_trans hi (Nat.lt_succ_self n))) with
          ⟨i, hi, hdel⟩
        exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hdel⟩

end FirstDeletion

section Counting

variable [Fintype V] [DecidableEq V]

/--
In a decreasing sequence of relations, the ordered edges of `Eseq 0` missing from `Eseq n` number
at most `∑ i < n, #(edges deleted at step i)`.
-/
theorem eventCard_missingCurrentOrderedEdge_le_sum_orderedDeletedAtStage
    (Eseq : ℕ → V → V → Prop) (n : ℕ)
    (hmono : ∀ i : ℕ, i < n → GraphSubrelation (Eseq (i + 1)) (Eseq i)) :
    (eventCard (missingCurrentOrderedEdge (Eseq 0) (Eseq n)) : ℝ) ≤
      ∑ i ∈ Finset.range n,
        (eventCard (orderedDeletedAtStage Eseq i) : ℝ) := by
  classical
  let missingSet : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter
      (missingCurrentOrderedEdge (Eseq 0) (Eseq n))
  let deletedSet : ℕ → Finset (V × V) := fun i =>
    (Finset.univ : Finset (V × V)).filter (orderedDeletedAtStage Eseq i)
  have hsub :
      missingSet ⊆ (Finset.range n).biUnion deletedSet := by
    intro uv huv
    have huvMissing :
        missingCurrentOrderedEdge (Eseq 0) (Eseq n) uv := by
      simpa [missingSet] using huv
    rcases huvMissing with ⟨hstart, hend⟩
    rcases exists_orderedDeletedAtStage_of_start_end
        (Eseq := Eseq) (n := n) (a := uv.1) (b := uv.2)
        hstart hend hmono with
      ⟨i, hi, hdel⟩
    simp [deletedSet]
    refine ⟨i, hi, ?_⟩
    cases uv
    exact hdel
  have hcard_missing :
      missingSet.card ≤ ((Finset.range n).biUnion deletedSet).card :=
    Finset.card_le_card hsub
  have hcard_union :
      ((Finset.range n).biUnion deletedSet).card ≤
        ∑ i ∈ Finset.range n, (deletedSet i).card :=
    Finset.card_biUnion_le
  have hnat :
      missingSet.card ≤ ∑ i ∈ Finset.range n, (deletedSet i).card :=
    hcard_missing.trans hcard_union
  have hcast :
      (missingSet.card : ℝ) ≤
        (∑ i ∈ Finset.range n, (deletedSet i).card : ℕ) := by
    exact_mod_cast hnat
  have hright :
      ((∑ i ∈ Finset.range n, (deletedSet i).card : ℕ) : ℝ) =
        ∑ i ∈ Finset.range n,
          (eventCard (orderedDeletedAtStage Eseq i) : ℝ) := by
    simp [deletedSet, eventCard]
  have hleft :
      (eventCard (missingCurrentOrderedEdge (Eseq 0) (Eseq n)) : ℝ) =
        (missingSet.card : ℝ) := by
    simp [missingSet, eventCard]
  rw [hleft]
  rw [← hright]
  exact hcast

end Counting

end

end PCP.Graph
