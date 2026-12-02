import ForMathlib.Complexity.GraphRows
import Hardness.ThreeLin.FoldedEnumeration.FrontierWriter
import CslibFrontier.Computability.PCP.Encoded.Encoding

/-!
# Folded 3LIN from Frontier's encoded graphs

The graph table uses the upstream edge order, including loops and repeated
edges. Malformed endpoint indices give an empty output. Every well-formed
encoded graph produces the exact folded equation list.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

noncomputable section

theorem graphRows_eq_graphTable (G : Graph RelationTable) (hG : G.WellFormed) :
    ForMathlib.graphRows id G = graphTable (G.toFiniteGraph id hG) := by
  refine Prod.ext rfl ?_
  apply List.ext_getElem
  · simp [ForMathlib.graphRows, graphTable]
  · intro i hi hj
    simp only [ForMathlib.graphRows, graphTable, List.getElem_map, List.getElem_ofFn]
    congr 2
    funext a b
    simp [Graph.toFiniteGraph]
    have hBool (x : Bool) (d : Decidable (x = true)) : x = @decide _ d := by
      cases x <;> cases d <;> simp_all
    exact hBool _ _

/-- Interpret a well-formed encoded graph and emit its folded 3LIN system. -/
def rawOfEncodedGraph (n R : ℕ) (G : Graph RelationTable) : RawThreeLin :=
  if hG : G.isWellFormed = true then rawJ (G.toFiniteGraph id ((G.isWellFormed_eq_true).mp hG)) n R
  else []

theorem rawOfEncodedGraph_eq (n R : ℕ) (G : Graph RelationTable) (hG : G.WellFormed) :
    rawOfEncodedGraph n R G = rawJ (G.toFiniteGraph id hG) n R := by
  rw [rawOfEncodedGraph, dite_eq_left ((G.isWellFormed_eq_true).mpr hG)]

theorem rawOfEncodedGraph_computableInPolyTime (n R : ℕ) :
    ComputableInPolyTime (rawOfEncodedGraph n R)
      (Graph.encoding encConstraintTable) rawEncoding.embedding := by
  have htable : ComputableInPolyTime (ForMathlib.graphRows id)
      (Graph.encoding encConstraintTable) encGraphTable :=
    ForMathlib.graphRows_computableInPolyTime
      (of_finite id (encIn := encConstraintTable) (encOut := encFinite RelationTable))
  have hw := (Graph.isPolyTime_isWellFormed (C := RelationTable) encConstraintTable).ite
    ((writeGraphTable_computableInPolyTime n R).comp htable) (const [])
  refine hw.of_enc_eq fun G => ?_
  by_cases hG : G.isWellFormed = true
  · have hgood := (G.isWellFormed_eq_true).mp hG
    rw [ite_eq_left hG, rawOfEncodedGraph_eq n R G hgood, Function.comp_apply,
      graphRows_eq_graphTable G hgood,
      writeGraphTable_eq_rawJ]
    rfl
  · rw [ite_eq_right hG]
    simp only [rawOfEncodedGraph, dite_eq_right hG]
    rfl

end

end Hardness.ThreeLin.FoldedEnumeration
