import PCP.HarshaSudan.Encoded.MIP.OffGrid

/-!
# The first MIP question on every random tape

`firstQuestionProgram` computes, from a Boolean random tape, the first question of the MIP verifier
`hsFullQuestions` of §3.4 of Harsha–Sudan, *Small PCPs with low query complexity*: the sampled
point of `𝔽^m` when every coordinate `z_j` lies off the canonical grid (`offGridProgram`), and the
zero point otherwise, as `m` concatenated coefficient words. It is in `FP`, and its output always
has length `m · |lower|` (`firstQuestionProgram_length`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

open UniqueGames.DKKMS in
/-- The first question as `m` concatenated coefficient words of width `|lower|`, on input
`pair lower (pair m (pair N (pair r tape)))` with `m`, `N`, `r` in unary: the plane point
`planePointVectorProgram` sampled from the tape when `offGridProgram` accepts, and the all-zero word
otherwise. -/
def firstQuestionProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let rest := wirePairSuffix z
  let m := wirePairPrefix rest
  let parameters := wirePairSuffix rest
  let N := wirePairPrefix parameters
  let random := wirePairSuffix parameters
  let r := wirePairPrefix random
  let tape := wirePairSuffix random
  let offGrid := offGridProgram (wirePair (wirePair lower (wirePair m (wirePair N tape))) r)
  match offGrid.head? with
  | some true => frontierPlanePointVector lower tape m.length
  | some false => List.replicate (lower.length * m.length) false
  | none => []

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem firstQuestionProgram_computableInPolyTime :
    ComputableInPolyTime firstQuestionProgram encBits encBits := by
  have readPrefix := wirePairPrefix_computableInPolyTime
  have readSuffix := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have parameters := readSuffix.comp readSuffix
  have random := readSuffix.comp parameters
  have lower := readPrefix
  have dimension := readPrefix.comp readSuffix
  have grid := readPrefix.comp parameters
  have count := readPrefix.comp random
  have tape := readSuffix.comp random
  have control := pack.comp (lower.prod (pack.comp (dimension.prod (pack.comp (grid.prod tape)))))
  have flag := offGridProgram_computableInPolyTime.comp (pack.comp (control.prod count))
  have width := length_bits.comp lower
  have size := length_bits.comp dimension
  have point := frontierPlanePointVector_computableInPolyTime.comp
    (lower.prod (tape.prod size))
  have zeroWord := (bitsReplicate false).comp (unary_mul' width size)
  have h := ComputableInPolyTime.ite (bitsIsEmpty.comp flag) (const [])
    (ComputableInPolyTime.ite (bitsGetDWithInput flag (const 0) false) point zeroWord)
  refine h.of_enc_eq fun z => ?_
  simp only [firstQuestionProgram, Function.comp_def]
  generalize offGridProgram _ = result
  cases result with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem firstQuestionProgram_true (lower m N r tape : List Bool)
    (hflag : offGridProgram
      (wirePair (wirePair lower (wirePair m (wirePair N tape))) r) = [true]) :
    firstQuestionProgram (wirePair lower (wirePair m (wirePair N (wirePair r tape)))) =
      planePointVectorProgram (wirePair lower
        (wirePair m tape)) := by
  simp only [firstQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hflag]
  exact frontierPlanePointVector_eq_packed lower tape m

theorem firstQuestionProgram_false (lower m N r tape : List Bool)
    (hflag : offGridProgram
      (wirePair (wirePair lower (wirePair m (wirePair N tape))) r) = [false]) :
    firstQuestionProgram (wirePair lower (wirePair m (wirePair N (wirePair r tape)))) =
      List.replicate (lower.length * m.length) false := by
  simp only [firstQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hflag]
  rfl

/-- In both cases the first question has length `m · |lower|`. -/
theorem firstQuestionProgram_length (lower : List Bool) (m N r : ℕ)
    (tape : List Bool) :
    (firstQuestionProgram (wirePair lower (wirePair (List.replicate m false)
      (wirePair (List.replicate N false)
        (wirePair (List.replicate r false) tape))))).length =
      m * lower.length := by
  let control := wirePair lower (wirePair (List.replicate m false)
    (wirePair (List.replicate N false) tape))
  have hflag := offGridFoldFlags_flag control r
  rw [← offGridProgram_eq] at hflag
  rcases hflag with hflag | hflag
  · rw [firstQuestionProgram_true _ _ _ _ _ hflag]
    exact planePointVectorProgram_length lower m tape
  · rw [firstQuestionProgram_false _ _ _ _ _ hflag]
    simp [Nat.mul_comm]

theorem decode_zeroReplicate (n : ℕ) :
    decode (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
      rw [List.replicate_succ, decode, ih]
      simp [bit]

end BinaryPolynomial
end
end PCP.HarshaSudan
