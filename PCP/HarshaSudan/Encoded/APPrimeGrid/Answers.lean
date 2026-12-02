import PCP.HarshaSudan.Encoded.APPrime.Amplification
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.GapPCS.Circuit

/-!
# Grid answer rows

`gridAnswerSliceProgram` selects the contiguous row of coordinate-update answers for one rule
index `j` from the full answer stream, and `queryAmplificationProgram` evaluates the amplification
sum `∑_l p_{j+1}(x[j ↦ h_l]) · x_j^{l+1}` (the right-hand side of rule `R_{j+2}`) on that row.
Both are in `FP`; `gridAnswerSliceProgram_slot` shows that each selected slot is the
corresponding query slot, and `queryAmplificationProgram_reflect` identifies the program's value
with `ampSumCircuit`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS
open scoped BigOperators

/-- The answers to the `h` update questions for coordinate `j`, a contiguous block of the full
answer stream starting at slot `n + 8 + j·h`.  The input is
`wirePair lower (wirePair unaryN (wirePair unaryH (wirePair unaryJ allAnswers)))`. -/
def gridAnswerSliceProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let n := wirePairPrefix (wirePairSuffix z)
  let h := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let j := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let flat := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  (flat.drop ((n.length + 8 + j.length * h.length) * lower.length)).take
    (h.length * lower.length)

theorem gridAnswerRow_fits (n h : ℕ) (j : Fin n) (E : ℕ) :
    (n + 8 + j.val * h) * E + h * E ≤ gapPCSQueryCount n h * E := by
  have hj : j.val * h + h ≤ n * h := by
    calc
      j.val * h + h = (j.val + 1) * h := by ring
      _ ≤ n * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt j.isLt)
  have hcount : n + 8 + j.val * h + h ≤ gapPCSQueryCount n h := by
    simp only [gapPCSQueryCount]
    omega
  have hmul := Nat.mul_le_mul_right E hcount
  simp only [Nat.add_mul] at hmul
  simp only [Nat.add_mul]
  exact hmul

theorem gridAnswerSliceProgram_length (lower : List Bool) (n h : ℕ) (j : Fin n)
    (answers : RandTape (lower.length * gapPCSQueryCount n h)) :
    (gridAnswerSliceProgram (wirePair lower (wirePair (List.replicate n false)
      (wirePair (List.replicate h false) (wirePair (List.replicate j.val false)
        (List.ofFn answers)))))).length = h * lower.length := by
  have hb := gridAnswerRow_fits n h j lower.length
  simp only [gridAnswerSliceProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    List.length_take, List.length_drop, List.length_ofFn]
  rw [Nat.mul_comm lower.length]
  omega

/-- Slot `l` of the selected row is the answer to the update question `(j, l)`. -/
theorem gridAnswerSliceProgram_slot (lower : List Bool) (n h : ℕ) (j : Fin n)
    (answers : RandTape (lower.length * gapPCSQueryCount n h)) (l : Fin h) :
    amplificationAnswer lower
      (gridAnswerSliceProgram (wirePair lower (wirePair (List.replicate n false)
        (wirePair (List.replicate h false) (wirePair (List.replicate j.val false)
          (List.ofFn answers)))))) l.val =
      List.ofFn (mipTapeSlots lower.length (gapPCSQueryCount n h) answers
        (queryIdxEquiv n h (Sum.inr (Sum.inr (Sum.inl (j, l)))))) := by
  have hlen := gridAnswerSliceProgram_length lower n h j answers
  have hl : l.val * lower.length + lower.length ≤ h * lower.length := by
    calc
      l.val * lower.length + lower.length = (l.val + 1) * lower.length := by ring
      _ ≤ h * lower.length := Nat.mul_le_mul_right lower.length
        (Nat.succ_le_of_lt l.isLt)
  apply List.ext_getElem
  · simp only [amplificationAnswer, tapeFieldSlotProgram_eq_wire,
      UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      List.length_replicate, List.length_take, List.length_drop, List.length_ofFn, hlen]
    omega
  · intro i hi hi'
    simp only [amplificationAnswer, tapeFieldSlotProgram_eq_wire,
      UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.length_replicate, gridAnswerSliceProgram, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn]
    rw [mipTapeSlots_apply]
    congr 1
    apply Fin.ext
    simp only [queryIdxEquiv_update]
    ring

/-- The amplification sum for coordinate `j` at the point coordinate `baseWord`, computed from the
row of update answers for `j`.  The input is
`wirePair (wirePair lower (wirePair unaryN (wirePair unaryH unaryJ))) (wirePair baseWord allAnswers)`. -/
def queryAmplificationProgram (z : List Bool) : List Bool :=
  let params := wirePairPrefix z
  let lower := wirePairPrefix params
  let n := wirePairPrefix (wirePairSuffix params)
  let h := wirePairPrefix (wirePairSuffix (wirePairSuffix params))
  let j := wirePairSuffix (wirePairSuffix (wirePairSuffix params))
  let base := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  let row := gridAnswerSliceProgram (wirePair lower (wirePair n (wirePair h (wirePair j answers))))
  frontierAmplification lower base row h.length

attribute [local irreducible] gridAnswerSliceProgram frontierAmplification

/-- On arbitrary answers, `queryAmplificationProgram` decodes to the value of the amplification
circuit `ampSumCircuit n h x j` evaluated at the decoded answers. -/
theorem queryAmplificationProgram_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (n h : ℕ) (j : Fin n) (point : Fin n → List Bool)
    (answers : RandTape (lower.length * gapPCSQueryCount n h)) :
    AdjoinRoot.mk (modulus lower) (decode (queryAmplificationProgram
      (wirePair (wirePair lower (wirePair (List.replicate n false)
        (wirePair (List.replicate h false) (List.replicate j.val false))))
        (wirePair (point j) (List.ofFn answers))))) =
      (ampSumCircuit n h (fun i => AdjoinRoot.mk (modulus lower) (decode (point i)))
        j (List.finRange h)).eval (fun i => AdjoinRoot.mk (modulus lower)
          (decode (List.ofFn (mipTapeSlots lower.length (gapPCSQueryCount n h) answers i)))) := by
  let w : QueryIdx n h → AdjoinRoot (modulus lower) := fun q =>
    AdjoinRoot.mk (modulus lower) (decode (List.ofFn
      (mipTapeSlots lower.length (gapPCSQueryCount n h) answers (queryIdxEquiv n h q))))
  have heval := eval_ampSumCircuit n h
    (fun i => AdjoinRoot.mk (modulus lower) (decode (point i))) j (List.finRange h) w
  simp only [w, Equiv.apply_symm_apply] at heval
  rw [heval]
  simp only [queryAmplificationProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  rw [frontierAmplification_reflect, Finset.sum_range]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  apply Finset.sum_congr rfl
  intro l hl
  rw [gridAnswerSliceProgram_slot lower n h j answers l]

end BinaryPolynomial
end
end PCP.HarshaSudan
