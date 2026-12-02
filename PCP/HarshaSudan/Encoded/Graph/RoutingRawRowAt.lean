import PCP.BenSassonSudan.Routing.FrontierWire

/-!
# Selecting a row of an encoded row chain

`routingRawRowAt` returns row `j` of a list of rows encoded by
`PCP.BenSassonSudan.routingWireWords`, for `j` in unary, in polynomial time. Out of range it returns the
empty row (`routingRawRowAt_getD`).
-/

namespace PCP.HarshaSudan
section

open PCP.BenSassonSudan UniqueGames.DKKMS

/-- Row `j` of an encoded row chain; the input is `pair rowsCode j` with `j` in unary. -/
def routingRawRowAt (z : List Bool) : List Bool :=
  wirePairPrefix ((wirePairSuffix^[(wirePairSuffix z).length]) (wirePairPrefix z))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem routingRawRowAt_computableInPolyTime :
    ComputableInPolyTime routingRawRowAt encBits encBits := by
  have hcount := length_bits.comp wirePairSuffix_computableInPolyTime
  have hiter := iterate_of_bounded_growth hcount wirePairPrefix_computableInPolyTime
    wirePairSuffix_computableInPolyTime (growth := 0) (fun state => by
      simpa only [encBits_apply, Nat.add_zero] using wirePairSuffix_length_le state)
  exact wirePairPrefix_computableInPolyTime.comp hiter

theorem routingWireWords_cons (row : List Bool) (rows : List (List Bool)) :
    routingWireWords (row :: rows) = wirePair row (routingWireWords rows) := by
  simp [routingWireWords, wirePair, List.append_assoc]

theorem routingWireWords_tail_iter (rows : List (List Bool)) (j : ℕ) :
    (wirePairSuffix^[j]) (routingWireWords rows) = routingWireWords (rows.drop j) := by
  induction j generalizing rows with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases rows with
    | nil =>
      change (wirePairSuffix^[j]) [] = []
      simpa only [List.drop_nil, routingWireWords, List.flatMap_nil] using ih []
    | cons row rows =>
      rw [routingWireWords_cons, wirePairSuffix_wirePair, List.drop_succ_cons]
      exact ih rows

/-- Row `j` of the encoded rows, or the empty row if the index is out of range. -/
theorem routingRawRowAt_getD (rows : List (List Bool)) (time : List Bool) :
    routingRawRowAt (wirePair (routingWireWords rows) time) =
      rows.getD time.length [] := by
  let j := time.length
  simp only [routingRawRowAt, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    routingWireWords_tail_iter]
  change wirePairPrefix (routingWireWords (rows.drop j)) = rows.getD j []
  by_cases hj : j < rows.length
  · rw [List.drop_eq_getElem_cons hj, routingWireWords_cons, wirePairPrefix_wirePair]
    simp [List.getD, hj]
  · rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hj)]
    simp [routingWireWords, wirePairPrefix, List.getD, hj]

/-- Row `j` of the encoded rows is `rows[j]` for an in-range index. -/
theorem routingRawRowAt_reflect (rows : List (List Bool)) (j : ℕ)
    (hj : j < rows.length) :
    routingRawRowAt (wirePair (routingWireWords rows) (List.replicate j true)) =
      rows[j] := by
  simpa only [List.length_replicate, List.getD_eq_getElem _ _ hj] using
    routingRawRowAt_getD rows (List.replicate j true)

end
end PCP.HarshaSudan
