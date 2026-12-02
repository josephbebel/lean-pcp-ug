import PCP.MRTwoQuery.Theorem10.Theorem15LabelCover
import PCP.MRTwoQuery.Theorem10.Statement

/-!
# The whole-proof projection game for band P of Theorem 5

Band P is the part `ε ≤ n ^ (-c)` of the low regime of Theorem 5 of Moshkovitz–Raz ("Two Query
PCP with Sub-Constant Error"). Below such a polynomial error floor the low-regime bounds allow
`log |Σ_A|` as large as `leftAlphabet_C · (1/ε) ^ leftAlphabet_p ≥ n ^ (c · leftAlphabet_p)`,
enough to hold an entire PCP proof table, while `log |Σ_B| ≤ rightAlphabet_C · log(1/ε + 2)`
still allows only `O(log 1/ε)` bits.

That is what the following degenerate projection game needs. It is built from any
query-bounded verifier `V` for `φ`:

* one `A` vertex, whose label is a whole proof table for `V`;
* one `B` vertex per random string, whose label is `V`'s local view at that string
  (`queryCount · answerBits` bits, the `O(log 1/ε)` side);
* one edge per random string, projecting a proof table to its local view, and returning `none`
  unless `V` accepts.

Since there is a single left vertex, a left labelling is one proof table: the fraction of
satisfied edges is at most `V`'s acceptance probability on that table, so the game inherits
`V`'s soundness. The projection is
defined from `V.accepts`, which reads `φ` through the verifier; it does not test
`sizedThreeSATSatisfiable` (unlike `Theorem10FinalFallback.graph`).

This file builds the game and proves regularity, completeness and soundness. The size and
alphabet arithmetic placing it in `Theorem5LowRegimeProjectionPCPFamily` is in
`PCP.MRTwoQuery.LowRegime.BandPFamily`; that band P's size bound has polynomial room is
`theorem5lr_bandP_pow_le_envelope` (`PCP.MRTwoQuery.LowRegime.BandP`).
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

variable {Stmt : Type} {proofSize answerBits queryCount : ℕ} {Rand : Type} [Fintype Rand]

open Classical in
/--
**The whole-proof projection game of band P.** One left vertex, labelled by entire proof tables;
right vertices and edges are both `V`'s random strings, and a right label is a local view. The
projection of an edge is defined only when `V` accepts the offered proof table at that random
string.
-/
def theorem5lrBandPGame
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt)
    [Nonempty Rand] :
    PCP.ProjectionLabelCoverMultigraph PUnit.{1} Rand Rand
      (PCP.QueryProof proofSize answerBits) (Fin queryCount → Fin (2 ^ answerBits)) where
  left := fun _ => PUnit.unit
  right := fun e => e
  project := fun e π => if V.accepts φ π e then some (V.localView φ π e) else none
  edge_nonempty := inferInstance

variable (V : PCP.QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt)
  [Nonempty Rand]

/-- Every edge lands on the unique left vertex, so the left degree is the full randomness count. -/
theorem theorem5lrBandPGame_leftRegular [DecidableEq PUnit.{1}] :
    (theorem5lrBandPGame V φ).LeftRegular (Fintype.card Rand) := by
  intro a
  have : {e : Rand // (theorem5lrBandPGame V φ).left e = a} ≃ Rand :=
    { toFun := fun e => e.1
      invFun := fun e => ⟨e, Subsingleton.elim _ _⟩
      left_inv := fun e => Subtype.ext rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr this

/-- `right` is the identity, so every right vertex carries exactly one edge. -/
theorem theorem5lrBandPGame_rightRegular [DecidableEq Rand] :
    (theorem5lrBandPGame V φ).RightRegular 1 := by
  intro b
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨b, rfl⟩, fun e => Subtype.ext ?_⟩
  exact e.2

/--
**Completeness.**  Any proof table that `V` accepts on *every* random string satisfies every edge:
label the left vertex with that table and each right vertex with the induced local view.
-/
theorem theorem5lrBandPGame_completelySatisfiable
    (hcomp : ∃ π : PCP.QueryProof proofSize answerBits, ∀ R : Rand, V.accepts φ π R) :
    (theorem5lrBandPGame V φ).CompletelySatisfiable := by
  classical
  obtain ⟨π, hπ⟩ := hcomp
  refine ⟨(fun _ => π, fun R => V.localView φ π R), fun e => ?_⟩
  show (theorem5lrBandPGame V φ).project e π = some (V.localView φ π e)
  simp [theorem5lrBandPGame, hπ e]

/--
If a labelling satisfies the edge `e`, then `V` accepts the left vertex's proof table at the
random string `e`: otherwise the projection is `none`.
-/
theorem theorem5lrBandPGame_accepts_of_satisfiesEdge
    (L : PCP.ProjectionLabelCoverMultigraph.Labeling PUnit.{1} Rand
      (PCP.QueryProof proofSize answerBits) (Fin queryCount → Fin (2 ^ answerBits)))
    (e : Rand) (he : (theorem5lrBandPGame V φ).SatisfiesEdge L e) :
    V.accepts φ (L.1 PUnit.unit) e := by
  classical
  by_contra hacc
  have hnone : (theorem5lrBandPGame V φ).project e (L.1 PUnit.unit) = none := by
    simp [theorem5lrBandPGame, hacc]
  have he' : (theorem5lrBandPGame V φ).project e (L.1 ((theorem5lrBandPGame V φ).left e)) =
      some (L.2 ((theorem5lrBandPGame V φ).right e)) := he
  rw [show (theorem5lrBandPGame V φ).left e = PUnit.unit from rfl, hnone] at he'
  simp at he'

/--
**Soundness.**  The game's value is bounded by `V`'s acceptance probability on the left prover's
own table, hence by `V`'s soundness error.  There is no list-decoding step and no loss: the single
left vertex means the left labelling *is* a proof table.
-/
theorem theorem5lrBandPGame_valueAtMost [DecidableEq (Fin queryCount → Fin (2 ^ answerBits))]
    {ε : ℝ} (hunsat : ¬ V.HasValidProof φ) (hsound : V.Soundness ε) :
    (theorem5lrBandPGame V φ).ValueAtMost ε := by
  classical
  intro L
  rw [satFrac_eq_eventProb]
  refine le_trans (Probability.eventProb_mono (F := fun e : Rand => V.accepts φ (L.1 PUnit.unit) e)
    (fun e he => theorem5lrBandPGame_accepts_of_satisfiesEdge V φ L e he)) ?_
  exact hsound φ hunsat (L.1 PUnit.unit)

end

end
end PCP.MRTwoQuery
