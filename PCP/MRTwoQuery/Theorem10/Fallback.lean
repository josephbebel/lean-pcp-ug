import PCP.MRTwoQuery.Statements.Core

/-!
# A finite fallback for Theorem 10's Label-Cover instance

`Theorem10LabelCoverInstanceData φ (ε n)` can be built for every `n`, `φ : SizedThreeSAT n`, and
`0 < ε n` (no polylog floor, no regime restriction), from a one-edge graph with all vertex, edge
and label types `PUnit`, whose `project` function reads off `sizedThreeSATSatisfiable φ`.

This construction does not use Theorem 14, Theorem 7, or the Theorem 5 low-regime family.
`theorem10_labelCover_reduction_of_lowRegimeFamily` combines it with the high- and low-regime
constructions to cover the finitely many input sizes below the asymptotic threshold those
constructions need.
-/

namespace PCP.MRTwoQuery
section

namespace Theorem10FinalFallback

noncomputable section

open Classical in
/-- The one-edge Label-Cover multigraph with all types `PUnit` underlying the finite fallback: its
single edge's projection reads off `sizedThreeSATSatisfiable φ`. -/
def graph {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    PCP.ProjectionLabelCoverMultigraph PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1} where
  left := fun _ => PUnit.unit
  right := fun _ => PUnit.unit
  project := fun _ _ => if PCP.sizedThreeSATSatisfiable φ then some PUnit.unit else none
  edge_nonempty := ⟨PUnit.unit⟩

/-- The single edge's `SatisfiesEdge` predicate reduces to the raw `if`, since `PUnit` is a
subsingleton (so `L.1 (graph.left e)` and `L.2 (graph.right e)` play no role). -/
theorem satisfiesEdge_iff {n : ℕ} (φ : PCP.SizedThreeSAT n)
    (L : PCP.ProjectionLabelCoverMultigraph.Labeling PUnit PUnit PUnit PUnit) (e : PUnit) :
    (graph φ).SatisfiesEdge L e ↔ PCP.sizedThreeSATSatisfiable φ := by
  classical
  unfold PCP.ProjectionLabelCoverMultigraph.SatisfiesEdge graph
  simp only
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `graph` is left-regular with degree `1`: `PUnit` has a unique element, and every edge lands on
it. -/
theorem graph_leftRegular {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    (graph φ).LeftRegular 1 := by
  intro a
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨PUnit.unit, Subsingleton.elim _ _⟩, fun e => ?_⟩
  exact Subtype.ext (Subsingleton.elim _ _)

/-- `graph` is right-regular with degree `1`, symmetric to `graph_leftRegular`. -/
theorem graph_rightRegular {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    (graph φ).RightRegular 1 := by
  intro a
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨PUnit.unit, Subsingleton.elim _ _⟩, fun e => ?_⟩
  exact Subtype.ext (Subsingleton.elim _ _)

/-- If `φ` is satisfiable, the trivial all-`PUnit` labeling satisfies the single edge, so `graph`
is completely satisfiable. -/
theorem graph_completeness {n : ℕ} (φ : PCP.SizedThreeSAT n)
    (hsat : PCP.sizedThreeSATSatisfiable φ) : (graph φ).CompletelySatisfiable :=
  ⟨(fun _ => PUnit.unit, fun _ => PUnit.unit), fun e => (satisfiesEdge_iff φ _ e).mpr hsat⟩

/-- If `φ` is unsatisfiable, no labeling satisfies the single edge, so every labeling's satisfied
fraction is exactly `0`. -/
theorem graph_satFrac_eq_zero {n : ℕ} (φ : PCP.SizedThreeSAT n)
    (hunsat : ¬ PCP.sizedThreeSATSatisfiable φ)
    (L : PCP.ProjectionLabelCoverMultigraph.Labeling PUnit PUnit PUnit PUnit) :
    (graph φ).satFrac L = 0 := by
  have hempty : (Finset.univ.filter ((graph φ).SatisfiesEdge L)) = (∅ : Finset PUnit) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hs
    exact hunsat ((satisfiesEdge_iff φ L e).mp hs)
  unfold PCP.ProjectionLabelCoverMultigraph.satFrac
  rw [hempty]
  simp

/-- If `φ` is unsatisfiable, `graph` has `ValueAtMost ε` for every `ε ≥ 0`, since every labeling's
satisfied fraction is exactly `0`. -/
theorem graph_soundness {n : ℕ} (φ : PCP.SizedThreeSAT n)
    (hunsat : ¬ PCP.sizedThreeSATSatisfiable φ) {ε : ℝ} (hε : 0 ≤ ε) :
    (graph φ).ValueAtMost ε := fun L => by
  rw [graph_satFrac_eq_zero φ hunsat L]; exact hε

/-- The finite fallback instance data, valid for every `n`, `φ`, and `0 < ε n`: no polylog
floor, no regime restriction. -/
def instanceData {n : ℕ} (φ : PCP.SizedThreeSAT n) {ε : ℝ} (hε : 0 < ε) :
    Theorem10LabelCoverInstanceData.{0} φ ε where
  A := PUnit
  B := PUnit
  Edge := PUnit
  SigmaA := PUnit
  SigmaB := PUnit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeEdge := inferInstance
  fintypeSigmaA := inferInstance
  fintypeSigmaB := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  decEqSigmaB := inferInstance
  leftDegree := 1
  rightDegree := 1
  leftDegree_pos := one_pos
  rightDegree_pos := one_pos
  graph := graph φ
  left_regular := graph_leftRegular φ
  right_regular := graph_rightRegular φ
  completeness := graph_completeness φ
  soundness := fun hunsat => graph_soundness φ hunsat hε.le

/-- The fallback instance's `vertexSize` is exactly `2` (`PUnit`'s two copies, one per side). -/
theorem instanceData_vertexSize {n : ℕ} (φ : PCP.SizedThreeSAT n) {ε : ℝ} (hε : 0 < ε) :
    (@PCP.ProjectionLabelCoverMultigraph.vertexSize
        (instanceData φ hε).A (instanceData φ hε).B (instanceData φ hε).Edge
        (instanceData φ hε).SigmaA (instanceData φ hε).SigmaB (instanceData φ hε).fintypeA
        (instanceData φ hε).fintypeB (instanceData φ hε).graph : ℕ) = 2 := by
  unfold PCP.ProjectionLabelCoverMultigraph.vertexSize instanceData
  simp

/-- Both alphabet cardinalities of the fallback instance are exactly `1` (`Fintype.card PUnit`). -/
theorem instanceData_alphabetCard {n : ℕ} (φ : PCP.SizedThreeSAT n) {ε : ℝ} (hε : 0 < ε) :
    (@Fintype.card (instanceData φ hε).SigmaA (instanceData φ hε).fintypeSigmaA) = 1 ∧
    (@Fintype.card (instanceData φ hε).SigmaB (instanceData φ hε).fintypeSigmaB) = 1 :=
  ⟨Fintype.card_punit, Fintype.card_punit⟩

/-- `logNatSize 1 = Real.log 2` (`Nat.max 1 2 = 2`), the fixed constant bounding both alphabet
sizes of the fallback instance. -/
theorem logNatSize_one : PCP.logNatSize 1 = Real.log 2 := by
  unfold PCP.logNatSize
  norm_num

end

end Theorem10FinalFallback

end
end PCP.MRTwoQuery
