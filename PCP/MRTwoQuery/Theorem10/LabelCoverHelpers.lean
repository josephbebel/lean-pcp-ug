import PCP.MRTwoQuery.Theorem10.Theorem15LabelCover

/-!
# Degree positivity, value monotonicity and a trivial Label-Cover instance

Small facts used in the Theorem 10 constructions of Moshkovitz–Raz: a binary bipartite LDRC
(locally decode/reject code) with at least one tuple has positive left and right degrees,
`ValueAtMost` is monotone in the error bound, and the trivial one-edge projection Label-Cover
instance `theorem10TrivialFallback` is satisfiable and has value at most `1`.
-/

namespace PCP.MRTwoQuery
section



/-- A binary bipartite LDRC with at least one tuple (`0 < N`) has positive left degree. -/
theorem binaryBipartiteLDRC_leftDegree_pos {n k N : ℕ} {tuple : Fin N → Fin k → Fin n}
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) : 0 < C.leftDegree := by
  let := C.fintypeEdge
  let := C.decEqA
  obtain ⟨e⟩ := C.edge_nonempty_of_tupleCount_pos hN
  rw [← C.leftDegree_eq (C.left e)]
  exact Fintype.card_pos_iff.mpr ⟨⟨e, rfl⟩⟩

/-- A binary bipartite LDRC with at least one tuple (`0 < N`) has positive right degree. -/
theorem binaryBipartiteLDRC_rightDegree_pos {n k N : ℕ} {tuple : Fin N → Fin k → Fin n}
    (C : BinaryBipartiteLDRC n k N tuple) (hN : 0 < N) : 0 < C.rightDegree := by
  let := C.fintypeEdge
  let := C.decEqB
  obtain ⟨e⟩ := C.edge_nonempty_of_tupleCount_pos hN
  rw [← C.rightDegree_eq (C.right e)]
  exact Fintype.card_pos_iff.mpr ⟨⟨e, rfl⟩⟩

/-- `ValueAtMost` is monotone in the error bound. -/
theorem valueAtMost_mono {A B Edge LabelA LabelB : Type*} [Fintype Edge]
    [DecidableEq LabelB]
    {I : PCP.ProjectionLabelCoverMultigraph A B Edge LabelA LabelB} {ε₁ ε₂ : ℝ}
    (h : I.ValueAtMost ε₁) (hle : ε₁ ≤ ε₂) : I.ValueAtMost ε₂ :=
  fun L => (h L).trans hle

/-- The trivial projection Label-Cover instance with one vertex on each side, one edge and one
label, used for the input sizes below the threshold of a Theorem 10 construction. -/
def theorem10TrivialFallback :
    PCP.ProjectionLabelCoverMultigraph PUnit PUnit PUnit PUnit PUnit where
  left := fun _ => PUnit.unit
  right := fun _ => PUnit.unit
  project := fun _ _ => some PUnit.unit
  edge_nonempty := ⟨PUnit.unit⟩

theorem theorem10TrivialFallback_satisfiesEdge
    (L : PCP.ProjectionLabelCoverMultigraph.Labeling PUnit PUnit PUnit PUnit) (e : PUnit) :
    theorem10TrivialFallback.SatisfiesEdge L e := by
  unfold PCP.ProjectionLabelCoverMultigraph.SatisfiesEdge theorem10TrivialFallback
  congr 1

theorem theorem10TrivialFallback_valueAtMost : theorem10TrivialFallback.ValueAtMost 1 := by
  intro L
  have : theorem10TrivialFallback.satFrac L = 1 := by
    unfold PCP.ProjectionLabelCoverMultigraph.satFrac
    rw [Finset.filter_true_of_mem (fun e _ => theorem10TrivialFallback_satisfiesEdge L e)]
    simp
  exact this.le

end
end PCP.MRTwoQuery
