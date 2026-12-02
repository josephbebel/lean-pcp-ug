import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn

/-!
# Two word tables in one certificate

`wordTables_reads`: concatenating a table of `A` words of length `W` with a table of `B` words of
length `E` gives a word of length `A·W + B·E` from which each entry is read back at a fixed
offset. The succinct-game verifier and the reader of `PCP.MRTwoQuery` both use it.
-/

namespace PCP.Succinct

/-- Read a fixed-width row from a flattened list. -/
theorem take_drop_flatten_row {α : Type*} (width : ℕ) (rows : List (List α))
    (hwidth : ∀ row ∈ rows, row.length = width) (i : ℕ) (hi : i < rows.length) :
    (rows.flatten.drop (i * width)).take width = rows[i] := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    have hrow := hwidth row List.mem_cons_self
    cases i with
    | zero => simp [← hrow]
    | succ i =>
      have hi' : i < rows.length := Nat.lt_of_succ_lt_succ hi
      have htail : ∀ r ∈ rows, r.length = width := fun r hr => hwidth r (List.mem_cons_of_mem _ hr)
      simp only [List.flatten_cons, Nat.succ_mul, List.drop_append, hrow,
        List.getElem_cons_succ]
      rw [List.drop_eq_nil_of_le (by rw [hrow]; omega), List.nil_append, Nat.add_sub_cancel]
      exact ih htail i hi'

/-- Reading the concatenated tables `proof = left₀ ⋯ left_{A-1} right₀ ⋯ right_{B-1}`: the
length is `A·W + B·E`, the `W` bits at offset `i·W` are `left i`, and the `E` bits at offset
`A·W + i·E` are `right i`. -/
theorem wordTables_reads (A B W E : ℕ) (left : Fin A → List Bool) (right : Fin B → List Bool)
    (hleft : ∀ i, (left i).length=W) (hright : ∀ i, (right i).length=E) :
    let proof := (List.ofFn left).flatten++(List.ofFn right).flatten
    proof.length=A*W+B*E ∧
      (∀ i : Fin A, (proof.drop (i.val*W)).take W=left i) ∧
      (∀ i : Fin B, (proof.drop (A*W+i.val*E)).take E=right i) := by
  let leftTable := (List.ofFn left).flatten
  let rightTable := (List.ofFn right).flatten
  have hp : leftTable.length=A*W := by
    simp only [leftTable,List.length_flatten,List.map_ofFn,Function.comp_def,hleft,
      List.ofFn_const,List.sum_replicate_nat]
  have hs : rightTable.length=B*E := by
    simp only [rightTable,List.length_flatten,List.map_ofFn,Function.comp_def,hright,
      List.ofFn_const,List.sum_replicate_nat]
  change (leftTable++rightTable).length=A*W+B*E ∧
    (∀ i : Fin A, ((leftTable++rightTable).drop (i.val*W)).take W=left i) ∧
    (∀ i : Fin B, ((leftTable++rightTable).drop (A*W+i.val*E)).take E=right i)
  refine ⟨by simp only [List.length_append,hp,hs],?_,?_⟩
  · intro i
    have hb := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hb
    rw [List.drop_append_of_le_length (by rw [hp]; omega),
      List.take_append_of_le_length (by rw [List.length_drop,hp]; omega)]
    have h := take_drop_flatten_row W (List.ofFn left)
      (by intro word hw; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw; exact hleft j)
      i.val (by simp only [List.length_ofFn]; exact i.isLt)
    simpa only [List.getElem_ofFn,Fin.eta] using h
  · intro i
    rw [List.drop_append]
    have hdrop : leftTable.drop (A*W+i.val*E)=[] := List.drop_eq_nil_of_le (by rw [hp]; omega)
    rw [hdrop,List.nil_append,hp,Nat.add_sub_cancel_left]
    have h := take_drop_flatten_row E (List.ofFn right)
      (by intro word hw; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw; exact hright j)
      i.val (by simp only [List.length_ofFn]; exact i.isLt)
    simpa only [List.getElem_ofFn,Fin.eta] using h

end PCP.Succinct
