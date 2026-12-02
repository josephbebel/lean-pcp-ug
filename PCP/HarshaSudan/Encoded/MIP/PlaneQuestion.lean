import PCP.HarshaSudan.Encoded.MIP.FirstQuestion
import PCP.HarshaSudan.Encoded.Verifier.SampleCoordinates

/-!
# The second MIP question on every random tape

`planeQuestionProgram` computes, from a Boolean random tape, the second question of the MIP verifier
`hsFullQuestions` of §3.4 of Harsha–Sudan, *Small PCPs with low query complexity*: when every
coordinate `z_j` lies off the canonical grid, the plane given by the three sampled vectors `a, b, c`
of `𝔽^m`, and otherwise the point zero. It is in `FP`. The remaining lemmas show that the first
`3m` coefficient words of the tape decode to the sampled triple `(a, b, c)`
(`planeQuestionProgram_plane_reflect`), and that two tapes have the same triple exactly when they
agree on these `3m` words (`planeQuestionPrefix_eq_of_slots`, `planeQuestionSlots_eq_of_plane_eq`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS Polynomial


open UniqueGames.DKKMS in
/-- The second question on input `pair lower (pair m (pair N (pair r tape)))`, as
`pair flag payload`: `flag` is the output of `offGridProgram`; the payload is the first
`3m · |lower|` bits of the tape (the vectors `a, b, c`) when `flag = [true]`, and the all-zero word
of `m` coefficient words (the point zero) otherwise. -/
def planeQuestionProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let rest := wirePairSuffix z
  let m := wirePairPrefix rest
  let parameters := wirePairSuffix rest
  let N := wirePairPrefix parameters
  let random := wirePairSuffix parameters
  let r := wirePairPrefix random
  let tape := wirePairSuffix random
  let offGrid := offGridProgram (wirePair (wirePair lower (wirePair m (wirePair N tape))) r)
  wirePair offGrid (match offGrid.head? with
    | some true => tape.take (3 * m.length * lower.length)
    | some false => List.replicate (m.length * lower.length) false
    | none => [])

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem planeQuestionProgram_computableInPolyTime :
    ComputableInPolyTime planeQuestionProgram encBits encBits := by
  have readPrefix := wirePairPrefix_computableInPolyTime
  have readSuffix := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have parameters := readSuffix.comp readSuffix
  have random := readSuffix.comp parameters
  have dimension := readPrefix.comp readSuffix
  have grid := readPrefix.comp parameters
  have count := readPrefix.comp random
  have tape := readSuffix.comp random
  have control := pack.comp (readPrefix.prod (pack.comp (dimension.prod (pack.comp (grid.prod tape)))))
  have flag := offGridProgram_computableInPolyTime.comp (pack.comp (control.prod count))
  have width := length_bits.comp readPrefix
  have size := length_bits.comp dimension
  have plane := bitsTakeWithInput tape (unary_mul' (unary_mul' (const 3) size) width)
  have zeroWord := (bitsReplicate false).comp (unary_mul' size width)
  have payload := ComputableInPolyTime.ite (bitsIsEmpty.comp flag) (const [])
    (ComputableInPolyTime.ite (bitsGetDWithInput flag (const 0) false) plane zeroWord)
  refine (pack.comp (flag.prod payload)).of_enc_eq fun z => ?_
  simp only [planeQuestionProgram, Function.comp_def]
  generalize offGridProgram _ = result
  cases result with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem planeQuestionProgram_true (lower m N r tape : List Bool)
    (hflag : offGridProgram
      (wirePair (wirePair lower (wirePair m (wirePair N tape))) r) = [true]) :
    planeQuestionProgram (wirePair lower (wirePair m (wirePair N (wirePair r tape)))) =
      wirePair [true] (tape.take (3 * m.length * lower.length)) := by
  simp only [planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hflag,
    List.head?_cons]

theorem planeQuestionProgram_false (lower m N r tape : List Bool)
    (hflag : offGridProgram
      (wirePair (wirePair lower (wirePair m (wirePair N tape))) r) = [false]) :
    planeQuestionProgram (wirePair lower (wirePair m (wirePair N (wirePair r tape)))) =
      wirePair [false] (List.replicate (m.length * lower.length) false) := by
  simp only [planeQuestionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hflag,
    List.head?_cons]

/-- Block `j < 3m` of the plane payload is the `j`-th coefficient word of the tape. -/
theorem planeQuestionProgram_block (lower : List Bool) (m r : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r)))
    (j : Fin (3 * m)) :
    frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length)) j.val =
      List.ofFn (mipTapeSlots lower.length (3 * m + 2 + r) R
        ⟨j.val, by omega⟩) := by
  have h := frontierSampleRange_slot lower.length (List.ofFn R) 0 (3 * m) j.val j.isLt
  simp only [zero_mul, List.drop_zero, zero_add] at h
  rw [h]
  simpa only [frontierFieldSlot, Nat.mul_comm lower.length j.val] using
    frontierFieldSlot_reflect R ⟨j.val, by omega⟩

/-- The three groups of `m` blocks of the plane payload decode in `GF(2)[X]/(lower)` to the vectors
`a`, `b`, `c` of the sampled plane in `fullMIPCoeffTapeEquiv`. -/
theorem planeQuestionProgram_plane_reflect (lower : List Bool) (m r : ℕ)
    [Fact (Irreducible (modulus lower))]
    (R : RandTape (lower.length * (3 * m + 2 + r))) :
    ((fun i : Fin m => AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length)) i.val))),
      ((fun i : Fin m => AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length))
          (m + i.val)))),
      (fun i : Fin m => AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length))
          (2 * m + i.val)))))) =
      (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).1.1 := by
  let v : Fin (3 * m + 2 + r) → AdjoinRoot (modulus lower) := fun j =>
    quotientCoeffEquiv (modulus lower) lower.length (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
      (mipTapeSlots lower.length (3 * m + 2 + r) R j)
  change _ = (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.1
  apply Prod.ext
  · funext i
    change AdjoinRoot.mk (modulus lower)
      (decode (frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length)) i.val)) =
      (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.1.1 i
    rw [fullMIPCoordinateEquiv_a]
    rw [planeQuestionProgram_block lower m r R ⟨i.val, by omega⟩]
    rfl
  · apply Prod.ext
    · funext i
      change AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length))
          (m + i.val))) =
        (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.1.2.1 i
      rw [fullMIPCoordinateEquiv_b]
      rw [planeQuestionProgram_block lower m r R ⟨m + i.val, by omega⟩]
      rfl
    · funext i
      change AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length ((List.ofFn R).take (3 * m * lower.length))
          (2 * m + i.val))) =
        (fullMIPCoordinateEquiv (AdjoinRoot (modulus lower)) m r v).1.1.2.2 i
      rw [fullMIPCoordinateEquiv_c]
      rw [planeQuestionProgram_block lower m r R ⟨2 * m + i.val, by omega⟩]
      rfl

/-- Two tapes that agree on their first `3m` coefficient words have the same plane payload. -/
theorem planeQuestionPrefix_eq_of_slots (lower : List Bool) (m r : ℕ)
    (R T : RandTape (lower.length * (3 * m + 2 + r)))
    (h : ∀ j : Fin (3 * m),
      mipTapeSlots lower.length (3 * m + 2 + r) R ⟨j.val, by omega⟩ =
      mipTapeSlots lower.length (3 * m + 2 + r) T ⟨j.val, by omega⟩) :
    (List.ofFn R).take (3 * m * lower.length) =
      (List.ofFn T).take (3 * m * lower.length) := by
  let pR := (List.ofFn R).take (3 * m * lower.length)
  let pT := (List.ofFn T).take (3 * m * lower.length)
  have hbound : 3 * m * lower.length ≤
      lower.length * (3 * m + 2 + r) := by
    have h := Nat.mul_le_mul_left lower.length
      (show 3 * m ≤ 3 * m + 2 + r by omega)
    simpa [Nat.mul_comm] using h
  have hRlen : pR.length = (3 * m) * lower.length := by
    simp [pR, hbound]
  have hTlen : pT.length = (3 * m) * lower.length := by
    simp [pT, hbound]
  change pR = pT
  rw [← frontierSampleSlots_flatten lower.length pR (3 * m) hRlen,
    ← frontierSampleSlots_flatten lower.length pT (3 * m) hTlen]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  rw [planeQuestionProgram_block lower m r R j,
    planeQuestionProgram_block lower m r T j]
  exact congrArg List.ofFn (h j)

/-- If two tapes give the same sampled triple `(a, b, c)`, they agree on their first `3m`
coefficient words. -/
theorem planeQuestionSlots_eq_of_plane_eq
    {F : Type*} [Field F] (f m r : ℕ) (bits : (Fin f → Bool) ≃ F)
    (R T : RandTape (f * (3 * m + 2 + r)))
    (hplane :
      (fullMIPCoordinateEquiv F m r
        (fun j => bits (mipTapeSlots f (3 * m + 2 + r) R j))).1.1 =
      (fullMIPCoordinateEquiv F m r
        (fun j => bits (mipTapeSlots f (3 * m + 2 + r) T j))).1.1) :
    ∀ j : Fin (3 * m),
      mipTapeSlots f (3 * m + 2 + r) R ⟨j.val, by omega⟩ =
      mipTapeSlots f (3 * m + 2 + r) T ⟨j.val, by omega⟩ := by
  let vR : Fin (3 * m + 2 + r) → F :=
    fun j => bits (mipTapeSlots f (3 * m + 2 + r) R j)
  let vT : Fin (3 * m + 2 + r) → F :=
    fun j => bits (mipTapeSlots f (3 * m + 2 + r) T j)
  have ha (i : Fin m) :
      bits (mipTapeSlots f (3 * m + 2 + r) R ⟨i.val, by omega⟩) =
      bits (mipTapeSlots f (3 * m + 2 + r) T ⟨i.val, by omega⟩) := by
    have h := congrFun (congrArg Prod.fst hplane) i
    change (fullMIPCoordinateEquiv F m r vR).1.1.1 i =
      (fullMIPCoordinateEquiv F m r vT).1.1.1 i at h
    rw [fullMIPCoordinateEquiv_a, fullMIPCoordinateEquiv_a] at h
    exact h
  have hb (i : Fin m) :
      bits (mipTapeSlots f (3 * m + 2 + r) R ⟨m + i.val, by omega⟩) =
      bits (mipTapeSlots f (3 * m + 2 + r) T ⟨m + i.val, by omega⟩) := by
    have h := congrFun (congrArg Prod.fst (congrArg Prod.snd hplane)) i
    change (fullMIPCoordinateEquiv F m r vR).1.1.2.1 i =
      (fullMIPCoordinateEquiv F m r vT).1.1.2.1 i at h
    rw [fullMIPCoordinateEquiv_b, fullMIPCoordinateEquiv_b] at h
    exact h
  have hc (i : Fin m) :
      bits (mipTapeSlots f (3 * m + 2 + r) R ⟨2 * m + i.val, by omega⟩) =
      bits (mipTapeSlots f (3 * m + 2 + r) T ⟨2 * m + i.val, by omega⟩) := by
    have h := congrFun (congrArg Prod.snd (congrArg Prod.snd hplane)) i
    change (fullMIPCoordinateEquiv F m r vR).1.1.2.2 i =
      (fullMIPCoordinateEquiv F m r vT).1.1.2.2 i at h
    rw [fullMIPCoordinateEquiv_c, fullMIPCoordinateEquiv_c] at h
    exact h
  intro j
  by_cases hj0 : j.val < m
  · exact bits.injective (ha ⟨j.val, hj0⟩)
  · by_cases hj1 : j.val < 2 * m
    · let i : Fin m := ⟨j.val - m, by omega⟩
      have h := bits.injective (hb i)
      have hji : j.val = m + i.val := by dsimp [i]; omega
      have hidx : (⟨j.val, by omega⟩ : Fin (3 * m + 2 + r)) =
          ⟨m + i.val, by omega⟩ := Fin.ext hji
      simpa only [hidx] using h
    · let i : Fin m := ⟨j.val - 2 * m, by omega⟩
      have h := bits.injective (hc i)
      have hji : j.val = 2 * m + i.val := by dsimp [i]; omega
      have hidx : (⟨j.val, by omega⟩ : Fin (3 * m + 2 + r)) =
          ⟨2 * m + i.val, by omega⟩ := Fin.ext hji
      simpa only [hidx] using h

end BinaryPolynomial
end
end PCP.HarshaSudan
