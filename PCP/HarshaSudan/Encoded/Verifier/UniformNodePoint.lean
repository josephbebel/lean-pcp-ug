import PCP.HarshaSudan.Encoded.Verifier.NodeBatchEval
import PCP.HarshaSudan.Encoded.MIP.UniformPointDigit

/-!
# Canonical nodes with the dimension as input

`uniformHSNodePointProgram` writes the coordinates of one canonical Harsha–Sudan node, one field
block per coordinate, with the dimension `r` read from the input in unary rather than fixed in
the program. It is in `FP`, and `uniformHSNodePointProgram_canonical` identifies its blocks with
the coordinates of the node given by `canonicalGridTupleEmbedding`.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS BinaryPolynomial

/-- One step of the node-point loop. The state is `wirePair input (wirePair cursor output)`; the step
appends the field word of the base-`N` digit number `cursor.length` of `rank.length`
(`uniformPointDigitProgram`) to `output` and advances `cursor`. -/
def uniformHSNodePointStep (state : List Bool) : List Bool :=
  let input := wirePairPrefix state
  let lower := wirePairPrefix input
  let N := wirePairPrefix (wirePairSuffix input)
  let rank := wirePairSuffix (wirePairSuffix (wirePairSuffix input))
  let cursor := wirePairPrefix (wirePairSuffix state)
  let output := wirePairSuffix (wirePairSuffix state)
  let digit := uniformPointDigitProgram
    (wirePair lower (wirePair N (wirePair cursor rank)))
  wirePair input (wirePair (cursor ++ [true]) (output ++ digit))

/-- The node with index `rank.length`: on input `wirePair lower (wirePair N (wirePair r rank))`, the
concatenation of the field words of the first `r.length` base-`N.length` digits of
`rank.length`. -/
def uniformHSNodePointProgram (z : List Bool) : List Bool :=
  let r := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let final := uniformHSNodePointStep^[r.length]
    (wirePair z (wirePair [] []))
  wirePairSuffix (wirePairSuffix final)

theorem uniformHSNodePointIter_state (input : List Bool) (n : ℕ) :
    let state := uniformHSNodePointStep^[n] (wirePair input (wirePair [] []))
    state = wirePair input (wirePair (List.replicate n true)
      (wirePairSuffix (wirePairSuffix state))) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [uniformHSNodePointStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [← List.replicate_one (a := true),
        List.replicate_append_replicate]

theorem uniformHSNodePointIter_length (input : List Bool) (n : ℕ) :
    (wirePairSuffix (wirePairSuffix (uniformHSNodePointStep^[n]
      (wirePair input (wirePair [] []))))).length = n * (wirePairPrefix input).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', uniformHSNodePointIter_state input n]
      simp only [uniformHSNodePointStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
        List.length_append]
      have hdigit :
          (uniformPointDigitProgram (wirePair (wirePairPrefix input)
            (wirePair (wirePairPrefix (wirePairSuffix input))
              (wirePair (List.replicate n true)
                (wirePairSuffix (wirePairSuffix (wirePairSuffix input))))))).length =
              (wirePairPrefix input).length := by
        simp only [uniformPointDigitProgram_wirePair,
          List.length_reverse, Cslib.BitString.length_lowBits]
      rw [hdigit, ih]
      simp [Nat.add_mul]

theorem uniformHSNodePointIter_output (input : List Bool) (n : ℕ) :
    let lower := wirePairPrefix input
    let N := wirePairPrefix (wirePairSuffix input)
    let rank := wirePairSuffix (wirePairSuffix (wirePairSuffix input))
    wirePairSuffix (wirePairSuffix (uniformHSNodePointStep^[n]
      (wirePair input (wirePair [] [])))) =
      (List.ofFn (fun i : Fin n =>
        uniformPointDigitProgram
          (wirePair lower (wirePair N (wirePair (List.replicate i.val true) rank))))).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', uniformHSNodePointIter_state input n]
      simp only [uniformHSNodePointStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [ih]
      simp only [List.ofFn_succ', List.concat_eq_append,
        List.flatten_append, List.flatten_singleton,
        Fin.val_castSucc, Fin.val_last]

theorem uniformHSNodePointProgram_length (lower N r rank : List Bool) :
    (uniformHSNodePointProgram
      (wirePair lower (wirePair N (wirePair r rank)))).length =
        r.length * lower.length := by
  simp only [uniformHSNodePointProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have h := uniformHSNodePointIter_length
    (wirePair lower (wirePair N (wirePair r rank))) r.length
  rw [wirePairPrefix_wirePair] at h
  exact h

theorem uniformHSNodePointProgram_block
    (lower N r rank : List Bool) (i : Fin r.length) :
    frontierFieldSlot lower.length (uniformHSNodePointProgram
      (wirePair lower (wirePair N (wirePair r rank)))) i.val =
      uniformPointDigitProgram
        (wirePair lower (wirePair N (wirePair (List.replicate i.val true) rank))) := by
  rw [uniformHSNodePointProgram]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [uniformHSNodePointIter_output]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  let bs := List.ofFn (fun a : Fin r.length =>
    uniformPointDigitProgram
      (wirePair lower (wirePair N (wirePair (List.replicate a.val true) rank))))
  have hw : ∀ b ∈ bs, b.length = lower.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨a, rfl⟩
    simp only [uniformPointDigitProgram_wirePair,
      List.length_reverse, Cslib.BitString.length_lowBits]
  have hi : i.val < bs.length := by simp [bs]
  have hblock := take_drop_flatten_of_length lower.length bs hw i.val hi
  simp only [bs, List.getElem_ofFn] at hblock
  simpa only [frontierFieldSlot, Nat.mul_comm lower.length i.val] using hblock

/-- Block `i` of `uniformHSNodePointProgram` at index `j` is the bit word of coordinate `i` of
the `j`-th node of `canonicalGridTupleEmbedding`, for `0 < N ≤ 2 ^ lower.length` and
`k ≤ N ^ r`. -/
theorem uniformHSNodePointProgram_canonical {F : Type*} [DecidableEq F]
    (lower : List Bool) {N k r : ℕ}
    (fieldBits : (Fin lower.length → Bool) ≃ F)
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    (hk : k ≤ N ^ r) (j : Fin k) (i : Fin r) :
    frontierFieldSlot lower.length (uniformHSNodePointProgram
      (wirePair lower (wirePair (List.replicate N true)
        (wirePair (List.replicate r true) (List.replicate j.val true)))))
      i.val =
      List.ofFn (fieldBits.symm
        (node (canonicalGridTupleEmbedding fieldBits hcap hk) j i)) := by
  have hi : i.val < (List.replicate r true).length := by simp
  have hb := uniformHSNodePointProgram_block lower
    (List.replicate N true) (List.replicate r true)
    (List.replicate j.val true) ⟨i.val, hi⟩
  simp only at hb
  rw [hb]
  erw [uniformPointDigitProgram_reflect lower
    (List.replicate N true) (List.replicate i.val true)
    (List.replicate j.val true) (by simpa using hN)
    (by simpa using hcap)]
  have hg := gridDigitProgram_canonicalGridTupleEmbedding
    lower fieldBits hN hcap hk j i
  erw [gridDigitProgram_reflect lower (List.replicate N true)
    (List.replicate j.val true) i.val
    (by simpa using hN) (by simpa using hcap)] at hg
  simpa only [List.length_replicate] using hg

end
end PCP.HarshaSudan
