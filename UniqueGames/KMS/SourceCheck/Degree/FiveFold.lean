import UniqueGames.KMS.Encoding.Source

/-!
# Khot–Minzer–Safra (KMS): the degree-five check as a fold

The regular source promise requires every variable to occur in exactly five equations. This file
shows that counting a variable's occurrences by a left-to-right fold over the equations gives its
degree (`rawSourceDegreeFold_filter_length`), so the fold-based check that every count equals five
agrees with the Boolean degree predicate `ExecutableSourceEncoding.Raw.sourceDegreeFive?`
(`rawSourceDegreeFiveIndex_all_accept_iff`). No running-time bound is stated here.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding

noncomputable section

/-- A fold that adds one for each element satisfying `predicate` returns the initial value plus the
length of the filtered list. -/
theorem rawSourceDegreeFold_filter_length
    {α : Type*} (values : List α) (predicate : α → Bool) (initial : ℕ) :
    values.foldl (fun count value => if predicate value then count + 1 else count) initial =
      initial + (values.filter predicate).length := by
  induction values generalizing initial with
  | nil => simp
  | cons value values ih =>
      simp only [List.foldl]
      by_cases h : predicate value
      · simp [h, ih, Nat.add_comm, Nat.add_left_comm]
      · simp [h, ih]

/-- Checking, by a counting fold over the equations, that every variable occurs in exactly five
equations is the same as the degree predicate `sourceDegreeFive?`. -/
theorem rawSourceDegreeFiveIndex_all_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (ExecutableSourceEncoding.Raw.finList n).all (fun i =>
      Nat.beq
        ((ExecutableSourceEncoding.Raw.finList m).foldl
          (fun count e => if ExecutableSourceEncoding.Raw.sourceVarBit bits e i
            then count + 1 else count) 0)
        5) =
      ExecutableSourceEncoding.Raw.sourceDegreeFive? bits := by
  simp only [ExecutableSourceEncoding.Raw.sourceDegreeFive?]
  have hfold (i : Fin n) :
      (ExecutableSourceEncoding.Raw.finList m).foldl
          (fun count e => if ExecutableSourceEncoding.Raw.sourceVarBit bits e i
            then count + 1 else count) 0 =
        ExecutableSourceEncoding.Raw.sourceVariableDegree bits i := by
    rw [rawSourceDegreeFold_filter_length]
    simp [ExecutableSourceEncoding.Raw.sourceVariableDegree]
  simp_rw [hfold]

end
end ComputationalEncoding
end UniqueGames.KMS
