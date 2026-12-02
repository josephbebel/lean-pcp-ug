import CslibFrontier.Computability.PCP.Encoded.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Row tables for encoded constraint graphs

Convert the constraint descriptors of an encoded graph one row at a time.
The vertex count, edge order, and endpoint numbers are retained.
-/

namespace ForMathlib

open Cslib.PCP.Encoded Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Store each edge as its two endpoint numbers and a converted descriptor. -/
def graphRows {C D : Type} (convert : C → D) (G : Graph C) : ℕ × List (ℕ × ℕ × D) :=
  (G.vertices, G.edges.map fun e => (e.src, e.dst, convert e.constraint))

/-- The row conversion is polynomial-time whenever the descriptor conversion is. -/
theorem graphRows_computableInPolyTime {C D : Type} {encC : C ↪ List Bool}
    {encD : D ↪ List Bool} {convert : C → D}
    (hconvert : ComputableInPolyTime convert encC encD) :
    ComputableInPolyTime (graphRows convert) (Graph.encoding encC)
      (encPair encUnary (encList (encPair encUnary (encPair encUnary encD)))) := by
  have hedge := id' (encIn := Edge.encoding encC)
  have hrow := (Edge.isPolyTime_src hedge).prod
    ((Edge.isPolyTime_dst hedge).prod (hconvert.comp (Edge.isPolyTime_constraint hedge)))
  have hgraph := id' (encIn := Graph.encoding encC)
  exact (Graph.isPolyTime_vertices hgraph).prod (map hrow |>.comp (Graph.isPolyTime_edges hgraph))

end ForMathlib
