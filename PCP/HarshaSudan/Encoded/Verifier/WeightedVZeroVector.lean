import PCP.HarshaSudan.Encoded.Verifier.WeightedVZero
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.Verifier.FrontierWeights

/-!
# The vector of weighted sums

`hsWeightedV0VectorProgram` computes the weighted interpolation sum `hsWeightedV0Program` for each
of the `M` columns of the input matrix and concatenates the results, one field block per column.
It is in `FP`, and `hsWeightedV0VectorProgram_row_decode` decodes each block.
-/

namespace PCP.HarshaSudan
section
namespace HSArbitraryGridProduct


open PCP.HarshaSudan.BinaryPolynomial Polynomial UniqueGames.DKKMS

/-- The weighted sum `hsWeightedV0Program` for the column with unary index `cursor`, padded to
width `lower.length`. The control word is
`wirePair lower (wirePair N (wirePair k (wirePair M (wirePair zFlat matrix))))`. -/
def hsWeightedV0VectorCoordinate (r : Nat) (ctrl cursor : List Bool) : List Bool :=
  let lower := wirePairPrefix ctrl
  let N := wirePairPrefix (wirePairSuffix ctrl)
  let k := wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl))
  let M := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl)))
  let zFlat := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))))
  let matrix := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))))
  padCoefficientWord lower.length (hsWeightedV0Program r
    (wirePair lower (wirePair N (wirePair k (wirePair M (wirePair cursor (wirePair zFlat matrix)))))))

/-- One step of the column loop: the state is `wirePair ctrl (wirePair cursor output)`; the step appends
the weighted sum for column `cursor` to `output` and advances `cursor`. -/
def hsWeightedV0VectorStep (r : Nat) (state : List Bool) : List Bool :=
  let ctrl := wirePairPrefix state
  let cursor := wirePairPrefix (wirePairSuffix state)
  let output := wirePairSuffix (wirePairSuffix state)
  wirePair ctrl (wirePair (cursor ++ [false])
    (output ++ hsWeightedV0VectorCoordinate r ctrl cursor))

/-- The concatenation of the weighted sums for columns `0, …, M.length - 1`. -/
def hsWeightedV0VectorProgram (r : Nat) (ctrl : List Bool) : List Bool :=
  let M := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl)))
  wirePairSuffix (wirePairSuffix ((hsWeightedV0VectorStep r)^[M.length]
    (wirePair ctrl (wirePair [] []))))

attribute [local irreducible] hsWeightedV0Program

theorem hsWeightedV0VectorCoordinate_length (r : Nat) (ctrl cursor : List Bool) :
    (hsWeightedV0VectorCoordinate r ctrl cursor).length = (wirePairPrefix ctrl).length := by
  simp [hsWeightedV0VectorCoordinate]

theorem hsWeightedV0VectorIter_value (r n : Nat) (ctrl : List Bool) :
    (hsWeightedV0VectorStep r)^[n] (wirePair ctrl (wirePair [] [])) =
      wirePair ctrl (wirePair (List.replicate n false)
        ((List.range n).map (fun i =>
          hsWeightedV0VectorCoordinate r ctrl (List.replicate i false))).flatten) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [hsWeightedV0VectorStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.range_succ, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, List.replicate_succ']

theorem hsWeightedV0VectorProgram_length (r : Nat) (ctrl : List Bool) :
    (hsWeightedV0VectorProgram r ctrl).length =
      (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl)))).length * (wirePairPrefix ctrl).length := by
  simp only [hsWeightedV0VectorProgram, hsWeightedV0VectorIter_value, wirePairSuffix_wirePair,
    List.length_flatten, List.map_map]
  simp [Function.comp_def, hsWeightedV0VectorCoordinate_length]

theorem frontierHSWeightedVector_eq_legacy (r : ℕ) (lower tape matrix N : List Bool)
    (rows m : ℕ) (hsize : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    frontierHSWeightedVector r lower tape matrix N.length rows m =
      hsWeightedV0VectorProgram r (wirePair lower (wirePair N
        (wirePair (List.replicate rows false) (wirePair (List.replicate m false) (wirePair tape matrix))))) := by
  simp only [frontierHSWeightedVector, hsWeightedV0VectorProgram, hsWeightedV0VectorIter_value,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [hsWeightedV0VectorCoordinate, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  let lhs := frontierHSWeightedColumn r lower tape matrix N.length rows m i
  let input := wirePair lower (wirePair N (wirePair (List.replicate rows false)
    (wirePair (List.replicate m false) (wirePair (List.replicate i false) (wirePair tape matrix)))))
  let rhs := hsWeightedV0Program r input
  rw [← padCoefficientWord_eq_take_append]
  change padCoefficientWord lower.length lhs = padCoefficientWord lower.length rhs
  have hl : lhs.length ≤ lower.length := by
    unfold lhs frontierHSWeightedColumn
    cases rows with
    | zero => simp
    | succ n =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact frontierRemainder_length_le lower _
  have hr : rhs.length ≤ lower.length := by
    simpa only [rhs, hsWeightedV0Program, input,
      wirePairSuffix_wirePair, wirePairPrefix_wirePair, List.length_replicate] using
      hsWeightedV0Iter_length r input rows
  have hd : decode (padCoefficientWord lower.length lhs) = decode (padCoefficientWord lower.length rhs) := by
    rw [decode_padCoefficientWord lower.length lhs hl, decode_padCoefficientWord lower.length rhs hr]
    exact decode_eq_of_mk_eq_of_length hl hr
      (frontierHSWeightedColumn_eq_legacy r lower tape matrix N rows m i hsize hcap)
  apply List.ext_getElem (by simp)
  intro j hj hj'
  have h := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hd
  rw [decode_coeff, decode_coeff, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  cases hleft : (padCoefficientWord lower.length lhs)[j] <;> cases hright : (padCoefficientWord lower.length rhs)[j] <;> simp_all [bit]

theorem hsWeightedV0VectorProgram_row (r : Nat) (ctrl : List Bool)
    (i : Fin (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl)))).length) :
    frontierFieldSlot (wirePairPrefix ctrl).length
      (hsWeightedV0VectorProgram r ctrl) i.val =
        hsWeightedV0VectorCoordinate r ctrl (List.replicate i.val false) := by
  simp only [hsWeightedV0VectorProgram, hsWeightedV0VectorIter_value, wirePairSuffix_wirePair]
  let row := fun j : Nat => hsWeightedV0VectorCoordinate r ctrl (List.replicate j false)
  let bs := (List.range (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl)))).length).map row
  have hw : ∀ b ∈ bs, b.length = (wirePairPrefix ctrl).length := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hsWeightedV0VectorCoordinate_length _ _ _
  have hi : i.val < bs.length := by simp [bs]
  have hb := take_drop_flatten_of_length (wirePairPrefix ctrl).length bs hw i.val hi
  simp only [bs, List.getElem_map, List.getElem_range] at hb
  simpa only [frontierFieldSlot, Nat.mul_comm] using hb

/-- Block `i` of `hsWeightedV0VectorProgram` decodes to the weighted sum `hsWeightedV0Program`
for column `i`. -/
theorem hsWeightedV0VectorProgram_row_decode (r : Nat)
    (lower N k M zFlat matrix : List Bool) (i : Fin M.length) :
    decode (frontierFieldSlot lower.length
      (hsWeightedV0VectorProgram r
        (wirePair lower (wirePair N (wirePair k (wirePair M (wirePair zFlat matrix)))))) i.val) =
      decode (hsWeightedV0Program r
        (wirePair lower (wirePair N (wirePair k
          (wirePair M (wirePair (List.replicate i.val false) (wirePair zFlat matrix))))))) := by
  let ctrl := wirePair lower (wirePair N (wirePair k (wirePair M (wirePair zFlat matrix))))
  have hr := hsWeightedV0VectorProgram_row r ctrl
    (show Fin (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl)))).length from
      ⟨i.val, by simp only [ctrl, wirePairPrefix_wirePair, wirePairSuffix_wirePair]; exact i.isLt⟩)
  simp only [ctrl, wirePairPrefix_wirePair] at hr
  rw [hr]
  simp only [hsWeightedV0VectorCoordinate, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  apply decode_padCoefficientWord
  let input := wirePair lower (wirePair N (wirePair k
    (wirePair M (wirePair (List.replicate i.val false) (wirePair zFlat matrix)))))
  have hlen := hsWeightedV0Iter_length r input k.length
  change (hsWeightedV0Program r input).length ≤ lower.length
  simp only [hsWeightedV0Program, input,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hlen ⊢
  exact hlen

end HSArbitraryGridProduct
end
end PCP.HarshaSudan
