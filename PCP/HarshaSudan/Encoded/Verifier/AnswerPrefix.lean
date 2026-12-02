import PCP.HarshaSudan.Encoded.Verifier.Consistency

/-!
# Unpadding the three answers of the Harsha–Sudan verifier

The three answers of the Harsha–Sudan MIP verifier are read as blocks of a common padded width.
`hsAnswerPrefixProgram` cuts each block to the true answer width; `hsAnswerPrefixProgram_reflect`
identifies the result with `answerPrefix` applied to each answer.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS BinaryPolynomial

/-- On input `wirePair width (wirePair paddedWidth answers)` (widths in unary), the concatenation of the
first `width` bits of each of the first three blocks of width `paddedWidth` of `answers`. -/
def hsAnswerPrefixProgram (z : List Bool) : List Bool :=
  let width := wirePairPrefix z
  let paddedWidth := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  (frontierFieldSlot paddedWidth.length answers 0).take width.length ++
    (frontierFieldSlot paddedWidth.length answers 1).take width.length ++
    (frontierFieldSlot paddedWidth.length answers 2).take width.length

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem hsAnswerPrefixProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width padded answers : α → List Bool}
    (hw : ComputableInPolyTime width enc encBits)
    (hp : ComputableInPolyTime padded enc encBits)
    (ha : ComputableInPolyTime answers enc encBits) :
    ComputableInPolyTime (fun a => hsAnswerPrefixProgram
      (wirePair (width a) (wirePair (padded a) (answers a)))) enc encBits := by
  have hwidth := length_bits.comp hw
  have hpad := length_bits.comp hp
  have block (i : ℕ) := bitsTakeWithInput
    (bitsTakeWithInput (bitsDropWithInput ha (unary_mul' (const i) hpad)) hpad) hwidth
  simpa only [hsAnswerPrefixProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierFieldSlot,
    Function.comp_def, Nat.mul_comm] using bitsAppend (bitsAppend (block 0) (block 1)) (block 2)

theorem hsAnswerPrefixProgram_reflect {n a : ℕ} (h : n ≤ a)
    (answers : Fin 3 → Answer a) :
    hsAnswerPrefixProgram
      (wirePair (List.replicate n false)
        (wirePair (List.replicate a false)
          (List.ofFn (fun j : Fin 3 => List.ofFn (answers j))).flatten)) =
      (List.ofFn (fun j : Fin 3 => List.ofFn (answerPrefix h (answers j)))).flatten := by
  let words := List.ofFn (fun j : Fin 3 => List.ofFn (answers j))
  have hwords : ∀ b ∈ words, b.length = a := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
    simp
  have hchunk (j : Fin 3) :
      frontierFieldSlot a words.flatten j.val = List.ofFn (answers j) := by
    have hj : j.val < words.length := by simp [words]
    have hj' := take_drop_flatten_of_length a words hwords j.val hj
    simp only [words, List.getElem_ofFn] at hj'
    simpa only [frontierFieldSlot, Nat.mul_comm a j.val] using hj'
  have hprefix (j : Fin 3) :
      (List.ofFn (answers j)).take n = List.ofFn (answerPrefix h (answers j)) := by
    apply List.ext_getElem
    · simp [h]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_ofFn, answerPrefix]
      congr 1
  have hc0 := hchunk (0 : Fin 3)
  have hc1 := hchunk (1 : Fin 3)
  have hc2 := hchunk (2 : Fin 3)
  simp only [Fin.val_zero, Fin.val_one] at hc0 hc1 hc2
  have ht : (2 : Fin 3).val = 2 := by decide
  rw [ht] at hc2
  simp only [hsAnswerPrefixProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  change _ ++ _ ++ _ = _
  rw [hc0, hc1, hc2, hprefix, hprefix, hprefix]
  simp [List.ofFn_succ, List.flatten_cons]

end
end PCP.HarshaSudan

