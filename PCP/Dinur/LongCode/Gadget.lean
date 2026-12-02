import PCP.Dinur.LongCode.Lemma72
import PCP.Dinur.ConstraintGraph

/-!
# The §7 assignment-tester gadget: binary constraints from a three-query test

Step 2 ("Creating the Constraints") of §7 of Dinur, *The PCP theorem by gap amplification*,
turns the 3-query modified test `T′` into a system of binary constraints over alphabet
`Σ₀ = {0,1}³`.  For every coin outcome `r` of `T′` one introduces an *answer variable*
`z_r ∈ {0,1}³` (the claimed values of the three queried variables) and, for each of the three
queried variables `y_j`, a binary constraint `(z_r, y_j)` checking that `z_r` satisfies the
test predicate and is consistent with the value of `y_j`.

The construction rests on the local violation lemma (`exists_violated_of_reject`):
if `T′` rejects coin `r` (the queried values violate the predicate `w`), then no answer
`z_r` can satisfy all three of its binary constraints.  Indeed either `z_r` fails the
predicate (all three constraints reject), or it satisfies the predicate but then differs
from the true queried triple (which fails `w`) in some coordinate `j`, so the `j`-th
consistency constraint rejects.  Hence each rejecting coin contributes at least one violated
binary edge, giving the count bound `unsatCount ≥ rejectCount`
(`baseTestGadget_unsatCount_ge`; with 3 edges per coin,
`unsatCount / gadgetEdges ≥ rejectProb / 3`).

This module proves the local violation lemma, builds the gadget graph for an abstract
`LongCodeTest` over the long-code positions and answer variables (the `L ∪ Z` part of
Dinur's `X ∪ L ∪ Z` construction), and proves the count bound.  The full gadget, with the
source-encoding block `X`, is in `PCP.Dinur.LongCode.AssignmentTester`.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

/-! ### The per-coin gadget predicate and the local violation lemma -/

/-- The `j`-th binary consistency-and-validity check of the `z_r` gadget: the answer triple
`z` **satisfies the test predicate** `w` and **agrees** with the true queried value `v j` in
coordinate `j`.  (Here `v j` is the value `A` gives the `j`-th queried variable, and `z` is
the claimed answer stored at `z_r`.) -/
def gadgetCheck (w : Bool → Bool → Bool → Bool) (z v : Fin 3 → Bool) (j : Fin 3) : Prop :=
  w (z 0) (z 1) (z 2) = true ∧ z j = v j

instance (w : Bool → Bool → Bool → Bool) (z v : Fin 3 → Bool) (j : Fin 3) :
    Decidable (gadgetCheck w z v j) := by unfold gadgetCheck; infer_instance

/-- **The local violation lemma**, the main step of the count bound.  If the
test rejects (`w` is false on the true queried values `v`), then for every claimed answer
`z`, at least one of the three gadget checks fails.  This is what forces each rejecting coin
to contribute a violated binary edge regardless of how the prover sets `z_r`. -/
theorem exists_violated_of_reject (w : Bool → Bool → Bool → Bool) (v z : Fin 3 → Bool)
    (hrej : w (v 0) (v 1) (v 2) = false) :
    ∃ j : Fin 3, ¬ gadgetCheck w z v j := by
  unfold gadgetCheck
  by_cases hz : w (z 0) (z 1) (z 2) = true
  · -- `z` satisfies `w`, but `v` does not, so `z ≠ v` in some coordinate `j`.
    have hzv : z ≠ v := by
      intro h; rw [h, hrej] at hz; exact absurd hz (by decide)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hzv
    exact ⟨j, fun h => hj h.2⟩
  · -- `z` fails `w`: every check's first conjunct is false.
    exact ⟨0, fun h => hz h.1⟩

/-- Symmetric restatement: if some answer `z` passes **all three** gadget checks, the test
must accept (`w` holds on the true queried values).  This is the contrapositive used to show
that a consistent, valid `z_r` certifies acceptance. -/
theorem accept_of_all_gadgetCheck (w : Bool → Bool → Bool → Bool) (v z : Fin 3 → Bool)
    (hall : ∀ j : Fin 3, gadgetCheck w z v j) :
    w (v 0) (v 1) (v 2) = true := by
  by_contra hrej
  rw [Bool.not_eq_true] at hrej
  obtain ⟨j, hj⟩ := exists_violated_of_reject w v z hrej
  exact hj (hall j)

/-! ### §7 step 2 — the binary gadget graph and the count bound

We now assemble the binary constraint system of Dinur §7.  The alphabet is
`Σ₀ = {0,1}³ ≅ Fin 8`.  The vertices are `LongCodeInput s ⊕ T.R`: a left vertex
`Sum.inl f` is the long-code position `f ∈ L`, and a right vertex `Sum.inr r` is
the answer variable `z_r` storing the claimed values of the three queried
positions for coin `r`.

For each coin `r` and queried index `j ∈ Fin 3` we add one binary edge between
`z_r` and the queried position `y_j = T.loc r j`, whose constraint says:
* the answer triple stored in `z_r` **satisfies the predicate** `T.pred r`, and
* the L-value at `y_j` is a **valid bit** (`∈ {000, 111}`), and
* the answer triple's `j`-th bit **agrees** with that L-value.

The proof-to-word map reads each L-position's value as a bit (`bitOfVal`).  The
count bound then says each rejecting coin forces at least one violated edge. -/

/-- The three bits of an answer value `z ∈ Fin 8 ≅ {0,1}³`. -/
def triple (z : Fin 8) (j : Fin 3) : Bool := z.val.testBit j.val

/-- Decode an L-position's value to a bit: `111 = 7 ↦ true`, everything else ↦
`false`.  (Only `0` and `7` are *valid*; see `isBit`.) -/
def bitOfVal (y : Fin 8) : Bool := decide (y = 7)

/-- Validity of an L-position's value: it must be `000 = 0` or `111 = 7`.  A
constraint reading an invalid L-value rejects (Dinur: a value `∉ {000,111}` is
rejected). -/
def isBit (y : Fin 8) : Bool := decide (y = 0 ∨ y = 7)

/-- The per-`(r,j)` gadget edge of the §7 binary system: an edge between the answer
variable `z_r = Sum.inr r` and the queried position `y_j = Sum.inl (T.loc r j)`,
whose constraint checks predicate-satisfaction of `z_r`, validity of the L-value,
and `j`-th coordinate consistency. -/
noncomputable def gadgetEdge {s : ℕ} (T : LongCodeTest s) (r : T.R) (j : Fin 3) :
    ConstraintEdge (LongCodeInput s ⊕ T.R) (Fin 8) where
  fst := Sum.inr r
  snd := Sum.inl (T.loc r j)
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    T.pred r (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    isBit p.2 = true ∧ triple p.1 j = bitOfVal p.2)

/-- The §7 binary gadget graph for an abstract `LongCodeTest`: vertices
`L ⊕ R`, alphabet `Fin 8`, one edge per `(r, j) ∈ R × Fin 3`. -/
noncomputable def baseTestGadget {s : ℕ} (T : LongCodeTest s) :
    ConstraintGraph (LongCodeInput s ⊕ T.R) (Fin 8) where
  edges := (Finset.univ : Finset (T.R × Fin 3)).val.map (fun rj => gadgetEdge T rj.1 rj.2)

/-- The proof-to-word map: read each long-code position's value as a bit. -/
noncomputable def wordOf {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8)) :
    LongCodeWord s := fun f => bitOfVal (τ (Sum.inl f))

/-- **Edge count.**  The gadget graph has exactly `3 · |R|` edges. -/
theorem baseTestGadget_numEdges {s : ℕ} (T : LongCodeTest s) :
    (baseTestGadget T).numEdges = 3 * Fintype.card T.R := by
  unfold ConstraintGraph.numEdges baseTestGadget
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The local violation, transported to edges.**  If the `j`-th gadget check
fails for the decoded word `A = wordOf T τ` (with `z` the answer triple stored at
`z_r` and `v k = A (loc r k)`), then the corresponding gadget edge is unsatisfied
by `τ`.  Both the "predicate fails" and "inconsistent/invalid value" cases are
covered. -/
theorem gadgetCheck_violated_imp_edge_violated {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8))
    (r : T.R) (j : Fin 3)
    (hviol : ¬ gadgetCheck (T.pred r) (triple (τ (Sum.inr r)))
      (fun k => wordOf T τ (T.loc r k)) j) :
    ¬ ConstraintGraph.SatisfiesEdge τ (gadgetEdge T r j) := by
  intro hsat
  simp only [ConstraintGraph.SatisfiesEdge, gadgetEdge, Finset.mem_filter,
    Finset.mem_univ, true_and] at hsat
  obtain ⟨hpred, hvalid, hcons⟩ := hsat
  apply hviol
  refine ⟨hpred, ?_⟩
  show triple (τ (Sum.inr r)) j = wordOf T τ (T.loc r j)
  rw [hcons]
  rfl

/-! #### The injection from rejecting coins to violated edges -/

/-- The coins `r` on which the test rejects the decoded word `wordOf T τ`. -/
noncomputable def rejectFinset {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8)) :
    Finset T.R := by
  classical
  exact Finset.univ.filter (fun r => T.acceptsOn (wordOf T τ) r = false)

/-- For a rejecting coin `r`, an index `j` whose gadget check fails (chosen via
`exists_violated_of_reject`); `0` on accepting coins. -/
noncomputable def violIndex {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8))
    (r : T.R) : Fin 3 := by
  classical
  by_cases h : T.acceptsOn (wordOf T τ) r = false
  · exact (exists_violated_of_reject (T.pred r)
      (fun k => wordOf T τ (T.loc r k)) (triple (τ (Sum.inr r)))
      (by simpa [LongCodeTest.acceptsOn] using h)).choose
  · exact 0

/-- For a rejecting coin `r`, the chosen edge `gadgetEdge T r (violIndex …)` is
unsatisfied by `τ`. -/
theorem chosenEdge_unsat {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8))
    {r : T.R} (hr : r ∈ rejectFinset T τ) :
    ¬ ConstraintGraph.SatisfiesEdge τ (gadgetEdge T r (violIndex T τ r)) := by
  classical
  have hrej : T.acceptsOn (wordOf T τ) r = false := by
    simpa [rejectFinset, Finset.mem_filter] using hr
  have hviol : ¬ gadgetCheck (T.pred r) (triple (τ (Sum.inr r)))
      (fun k => wordOf T τ (T.loc r k)) (violIndex T τ r) := by
    unfold violIndex
    rw [dite_eq_left hrej]
    exact (exists_violated_of_reject (T.pred r)
      (fun k => wordOf T τ (T.loc r k)) (triple (τ (Sum.inr r)))
      (by simpa [LongCodeTest.acceptsOn] using hrej)).choose_spec
  exact gadgetCheck_violated_imp_edge_violated T τ r (violIndex T τ r) hviol

/-- The map sending a coin `r` to the gadget edge `gadgetEdge T r (violIndex T τ r)`. -/
noncomputable def chosenEdgeMap {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8))
    (r : T.R) : ConstraintEdge (LongCodeInput s ⊕ T.R) (Fin 8) :=
  gadgetEdge T r (violIndex T τ r)

/-- The chosen-edge map is injective in `r` (recoverable from `.fst = Sum.inr r`). -/
theorem chosenEdgeMap_injective {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8)) :
    Function.Injective (chosenEdgeMap T τ) := by
  intro r₁ r₂ h
  have : (chosenEdgeMap T τ r₁).fst = (chosenEdgeMap T τ r₂).fst := by rw [h]
  simpa [chosenEdgeMap, gadgetEdge] using this

/-- **The count bound** (Dinur §7 step 2).  The number of
unsatisfied gadget edges is at least the number of rejecting coins for the decoded
word.  Each rejecting coin injects a distinct violated edge. -/
theorem baseTestGadget_unsatCount_ge {s : ℕ} (T : LongCodeTest s)
    (τ : ConstraintGraph.Assignment (LongCodeInput s ⊕ T.R) (Fin 8)) :
    T.rejectCount (wordOf T τ) ≤ (baseTestGadget T).unsatCount τ := by
  classical
  -- The image multiset of the rejecting coins under the chosen-edge map.
  set img : Multiset (ConstraintEdge (LongCodeInput s ⊕ T.R) (Fin 8)) :=
    (rejectFinset T τ).val.map (chosenEdgeMap T τ) with himg
  -- `img` is a sub-multiset of `unsatEdges`.  Two ingredients:
  --  (1) `img` has no duplicates (chosenEdgeMap is injective on a nodup support);
  --  (2) every element of `img` lies in `unsatEdges`.
  have hnodup : img.Nodup := by
    rw [himg]
    exact (rejectFinset T τ).nodup.map (chosenEdgeMap_injective T τ)
  have hmem : ∀ e ∈ img, e ∈ (baseTestGadget T).unsatEdges τ := by
    intro e he
    rw [himg, Multiset.mem_map] at he
    obtain ⟨r, hrmem, hre⟩ := he
    have hrmem' : r ∈ rejectFinset T τ := Finset.mem_val.mp hrmem
    subst hre
    rw [ConstraintGraph.unsatEdges, Multiset.mem_filter]
    refine ⟨?_, chosenEdge_unsat T τ hrmem'⟩
    -- the edge is in the gadget graph's edge multiset
    rw [baseTestGadget, Multiset.mem_map]
    exact ⟨(r, violIndex T τ r), Finset.mem_univ _, rfl⟩
  have hle : img ≤ (baseTestGadget T).unsatEdges τ :=
    (Multiset.le_iff_count.mpr (fun e => by
      by_cases he : e ∈ img
      · have h1 : Multiset.count e img = 1 := by
          rw [Multiset.count_eq_one_of_mem hnodup he]
        have h2 : 1 ≤ Multiset.count e ((baseTestGadget T).unsatEdges τ) :=
          Multiset.count_pos.mpr (hmem e he)
        omega
      · rw [Multiset.count_eq_zero.mpr he]
        exact Nat.zero_le _))
  have hcard : Multiset.card img ≤ Multiset.card ((baseTestGadget T).unsatEdges τ) :=
    Multiset.card_le_card hle
  have himgcard : Multiset.card img = T.rejectCount (wordOf T τ) := by
    rw [himg, Multiset.card_map, ← Finset.card_def]
    rfl
  rw [← himgcard]
  exact hcard

end LongCode
end
end PCP.Dinur
