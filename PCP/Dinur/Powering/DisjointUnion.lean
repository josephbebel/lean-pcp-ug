import ForMathlib.Combinatorics.SimpleGraph.DisjointDarts
import PCP.Dinur.Amplification.BaseGraphBridge
import PCP.Dinur.Spectral.GraphSum

/-! # Combining regular powering data on edge-disjoint graphs -/

namespace PCP.Dinur.PoweringData

open ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-- Combine edge-disjoint regular powering graphs, using each graph's own constraints on
its edges. The degree is the sum of the two input degrees. -/
def disjointUnion (P Q : PoweringData V S) (h : Disjoint P.toGraph Q.toGraph) : PoweringData V S where
  toGraph := P.toGraph ⊔ Q.toGraph
  decAdj := inferInstance
  d := P.d + Q.d
  regular v := (SimpleGraph.degree_sup_of_disjoint v h).trans (by rw [P.regular v, Q.regular v])
  rel v w := if P.toGraph.Adj v w then P.rel v w else Q.rel v w

/-- The dart-labelled constraint graph of the union is the multiset sum of the labelled
graphs of the two inputs. -/
theorem baseGraph_disjointUnion (P Q : PoweringData V S) (h : Disjoint P.toGraph Q.toGraph) :
    (P.disjointUnion Q h).baseGraph = P.baseGraph + Q.baseGraph := by
  change ConstraintGraph.mk _ = ConstraintGraph.mk (_ + _)
  congr 1
  apply SimpleGraph.map_darts_sup_of_disjoint h
  · intro d
    change (⟨d.fst, d.snd, if P.toGraph.Adj d.fst d.snd then P.rel d.fst d.snd
      else Q.rel d.fst d.snd⟩ : ConstraintEdge V S) = ⟨d.fst, d.snd, P.rel d.fst d.snd⟩
    rw [ite_eq_left d.adj]
  · intro d
    change (⟨d.fst, d.snd, if P.toGraph.Adj d.fst d.snd then P.rel d.fst d.snd
      else Q.rel d.fst d.snd⟩ : ConstraintEdge V S) = ⟨d.fst, d.snd, Q.rel d.fst d.snd⟩
    rw [ite_eq_right (fun hadj => (SimpleGraph.disjoint_left.mp h _ _ hadj) d.adj)]

end PCP.Dinur.PoweringData
