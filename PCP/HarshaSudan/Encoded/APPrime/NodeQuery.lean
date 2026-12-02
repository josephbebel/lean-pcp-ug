import PCP.HarshaSudan.Encoded.APPrime.SelectedMatrixQuery
import PCP.HarshaSudan.Encoded.MIP.PointVector

/-!
# The encoded node question

`selectedNodeQueryProgram` emits the node query `(f_i, x)` of the constraint `C_x` at the point
selected by its numeric rank.  It is in `FP`, and `selectedNodeQueryProgram_reflect` identifies
each output row with the paper's node query.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS PCP.HarshaSudan

/-- The node query `(f_j, x)`: the block `β^(j+1)` (with `j` given in unary as `nodeIndex`)
followed by the point `x ∈ 𝔽^m` of rank `pointRank`.  The input is
`wirePair outer (wirePair beta (wirePair unaryQ (wirePair unaryDimension (wirePair pointRank nodeIndex))))`. -/
def selectedNodeQueryProgram (z : List Bool) : List Bool :=
  let outer := wirePairPrefix z
  let beta := wirePairPrefix (wirePairSuffix z)
  let rest := wirePairSuffix (wirePairSuffix z)
  let q := wirePairPrefix rest
  let dim := wirePairPrefix (wirePairSuffix rest)
  let ranks := wirePairSuffix (wirePairSuffix rest)
  let pointRank := wirePairPrefix ranks
  let nodeIndex := wirePairSuffix ranks
  padCoefficientWord outer.length ((frontierGraphModularMul outer beta)^[nodeIndex.length + 1] [true]) ++
    selectedPointVectorProgram (wirePair (wirePair outer (wirePair q pointRank)) dim)

attribute [local irreducible] frontierGraphModularMul selectedPointVectorProgram
  selectedPointEquiv

theorem selectedNodeQueryProgram_length (outer beta q pointRank nodeIndex : List Bool)
    (m : ℕ) :
    (selectedNodeQueryProgram (wirePair outer (wirePair beta (wirePair q
      (wirePair (List.replicate m false) (wirePair pointRank nodeIndex)))))).length =
        (m + 1) * outer.length := by
  simp only [selectedNodeQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_append, padCoefficientWord_length]
  rw [selectedPointVectorProgram_length_wire]
  ring

/-- Row `row` of `selectedNodeQueryProgram` decodes to row `row` of the node query
`queryPoint … (Sum.inl j)` at the point of rank `c` (given in unary). -/
theorem selectedNodeQueryProgram_reflect (outer beta q : List Bool)
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus outer))]
    (hcard : Fintype.card (AdjoinRoot (modulus outer)) = 2 ^ outer.length)
    (hq : q.length = 2 ^ outer.length) (houter : 0 < outer.length)
    (m h : ℕ) (hs : Fin h → AdjoinRoot (modulus outer))
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) (AdjoinRoot (modulus outer)))
    (c : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ m))
    (j : Fin (m + 2)) (row : Fin (m + 1)) :
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (selectedNodeQueryProgram (wirePair outer (wirePair beta (wirePair q
        (wirePair (List.replicate m false)
          (wirePair (List.replicate c.val true) (List.replicate j.val true))))))) row.val)) =
      queryPoint m h
        (fun i => (AdjoinRoot.mk (modulus outer) (decode beta)) ^ (i.val + 1))
        hs rhoHat
        ((selectedPointEquiv
          (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
            (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
          hcard).symm c) (Sum.inl j) row := by
  refine Fin.cases ?_ (fun i => ?_) row
  · simp only [selectedNodeQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      Fin.val_zero, queryPoint, Fin.cons_zero, List.length_replicate]
    have hp : (((frontierGraphModularMul outer beta)^[j.val + 1]) [true]).length ≤
        outer.length := by
      rw [Function.iterate_succ_apply']
      exact frontierGraphModularMul_length_le _ _ _
    rw [frontierFieldSlot_zero_append _ _ _ (padCoefficientWord_length outer.length _),
      decode_padCoefficientWord outer.length _ hp, frontierLagrangePower_reflect]
  · simp only [selectedNodeQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      Fin.val_succ, queryPoint, Fin.cons_succ]
    rw [frontierFieldSlot_succ_append _ _ _ (padCoefficientWord_length outer.length _)]
    rw [selectedPointVectorProgram_reflect_wire
        (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
        hcard outer q rfl hq c i]
    change (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
      ((quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer))).symm _) = _
    exact Equiv.apply_symm_apply _ _

end BinaryPolynomial
end
end PCP.HarshaSudan
