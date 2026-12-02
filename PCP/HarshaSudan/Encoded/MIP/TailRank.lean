import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.BinaryField.OuterModulusSearch
import PCP.HarshaSudan.AroraSudan.Lemma31
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.MIP.PointIndex
import PCP.HarshaSudan.BitIndex
import PCP.HarshaSudan.Encoded.CNF.BoundedIndex
import PCP.HarshaSudan.Encoded.APPrime.Amplification
import Mathlib.Tactic

/-!
# The rank of the plane-vector tail

`sourceMIPTailRankProgram` reads the tail of the sampled plane vector from the full random tape,
in coordinate order, and computes its numeric rank.  It is in `FP`, and
`sourceMIPTailRankProgram_reflect` identifies the result with the rank of the semantic tail.
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial Polynomial UniqueGames.DKKMS



theorem coefficientTupleRank_word {m f : ℕ}
    (words : Fin m → Fin f → Bool) :
    Cslib.BitString.lsbValue ((List.ofFn fun i : Fin m =>
      (List.ofFn (words i)).reverse).flatten) =
      (finFunctionFinEquiv
        (fun i => boolFunIndex f (words i))).val := by
  induction m with
  | zero =>
      simp [Cslib.BitString.lsbValue]
  | succ m ih =>
      rw [List.ofFn_succ']
      simp only [List.concat_eq_append, List.flatten_append,
        List.flatten_cons, List.flatten_nil]
      rw [Cslib.BitString.lsbValue_append]
      simp only [ih]
      rw [finFunctionFinEquiv_apply (fun i : Fin (m + 1) =>
        boolFunIndex f (words i)), Fin.sum_univ_castSucc]
      have hindex (word : Fin f → Bool) :
          (boolFunIndex f word).val = Cslib.BitString.lsbValue (List.ofFn word).reverse := by
        rw [boolFunIndex_val_eq_binaryValue, Cslib.BitString.lsbValue_eq_binaryValue_reverse,
          List.reverse_reverse]
      simp only [Fin.val_castSucc, Fin.val_last,
        hindex]
      have hlen : (List.ofFn fun i : Fin m =>
          (List.ofFn (words i.castSucc)).reverse).flatten.length = m * f := by
        simp [List.length_flatten, List.sum_ofFn]
      rw [hlen, pow_mul]
      simp only [List.append_nil, finFunctionFinEquiv_apply,
        hindex]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm m f]
      ring



/-- Reads one field slot: from the state `pair cursor acc`, appends the reversed word in tape slot
`|cursor|` to `acc` and advances the cursor. The control is `pair width tape`. -/
def tailReverseAdvance (control state : List Bool) : List Bool :=
  let width := wirePairPrefix control
  let tape := wirePairSuffix control
  let cursor := wirePairPrefix state
  let acc := wirePairSuffix state
  wirePair (cursor ++ [false])
    (acc ++ (tapeFieldSlotProgram (wirePair width (wirePair cursor tape))).reverse)

/-- The fold step of `tailReverseProgram`: `tailReverseAdvance` with the control taken from the
fold input. -/
def tailReverseStep (z : List Bool) : List Bool :=
  tailReverseAdvance (wirePairPrefix (wirePairPrefix (wirePairPrefix z)))
    (wirePairSuffix (wirePairPrefix z))

/-- `n` steps of `tailReverseAdvance` from the cursor `start` and an empty accumulator. -/
def tailReverseFold (control start : List Bool) : ℕ → List Bool
  | 0 => wirePair start []
  | n + 1 => tailReverseAdvance control (tailReverseFold control start n)

theorem tailReverseFold_cursor (control start : List Bool) (n : ℕ) :
    wirePairPrefix (tailReverseFold control start n) =
      start ++ List.replicate n false := by
  induction n with
  | zero => simp [tailReverseFold]
  | succ n ih =>
      simp only [tailReverseFold, tailReverseAdvance, wirePairPrefix_wirePair,
        ih, List.replicate_succ]
      simp only [List.append_assoc]
      rw [← List.replicate_one (a := false),
        List.replicate_append_replicate]
      simp [List.replicate_succ]

theorem tailReverseFold_acc_length_le (control start : List Bool) (n : ℕ) :
    (wirePairSuffix (tailReverseFold control start n)).length ≤
      n * (wirePairPrefix control).length := by
  induction n with
  | zero => simp [tailReverseFold]
  | succ n ih =>
      simp only [tailReverseFold, tailReverseAdvance, wirePairSuffix_wirePair,
        List.length_append, List.length_reverse]
      have hword : (tapeFieldSlotProgram
        (wirePair (wirePairPrefix control)
          (wirePair (wirePairPrefix (tailReverseFold control start n))
            (wirePairSuffix control)))).length ≤ (wirePairPrefix control).length := by
        simp [tapeFieldSlotProgram_eq_wire]
      rw [Nat.succ_mul]
      omega

theorem tailReverseFold_acc (control start : List Bool) (n : ℕ) :
    wirePairSuffix (tailReverseFold control start n) =
      (List.ofFn fun i : Fin n =>
        (tapeFieldSlotProgram
          (wirePair (wirePairPrefix control)
            (wirePair (start ++ List.replicate i.val false)
              (wirePairSuffix control)))).reverse).flatten := by
  induction n with
  | zero => simp [tailReverseFold]
  | succ n ih =>
      simp only [tailReverseFold, tailReverseAdvance, wirePairSuffix_wirePair,
        ih, tailReverseFold_cursor, List.ofFn_succ',
        List.concat_eq_append, List.flatten_append, List.flatten_cons,
        List.flatten_nil, Fin.val_last]
      simp only [List.append_nil, Fin.val_castSucc]

theorem tailReverseFold_pair (control start : List Bool) (n : ℕ) :
    tailReverseFold control start n =
      wirePair (wirePairPrefix (tailReverseFold control start n))
        (wirePairSuffix (tailReverseFold control start n)) := by
  cases n with
  | zero => simp [tailReverseFold]
  | succ n => simp [tailReverseFold, tailReverseAdvance]

theorem tailReverseFold_length_le (control start : List Bool) (n : ℕ) :
    (tailReverseFold control start n).length ≤
      2 * (start.length + n) + 2 + n * (wirePairPrefix control).length := by
  rw [tailReverseFold_pair, wirePair_length, tailReverseFold_cursor,
    List.length_append, List.length_replicate]
  exact Nat.add_le_add_left (tailReverseFold_acc_length_le control start n) _

/-- On `wirePair (wirePair (wirePair width tape) start) count`, concatenate the reversed field words from
tape slots `|start|, |start| + 1, …`. -/
def tailReverseProgram (input : List Bool) : List Bool :=
  let control := wirePairPrefix input
  wirePairSuffix (tailReverseFold (wirePairPrefix control) (wirePairSuffix control) (wirePairSuffix input).length)

theorem tailReverseProgram_eq (control start count : List Bool) :
    tailReverseProgram (wirePair (wirePair control start) count) =
      wirePairSuffix (tailReverseFold control start count.length) := by
  simp only [tailReverseProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem tailReverseProgram_tape (f mm r : ℕ)
    (R : RandTape (f * (3 * (mm + 3) + 2 + r))) :
    tailReverseProgram
      (wirePair
        (wirePair (wirePair (List.replicate f false) (List.ofFn R))
          (List.replicate (mm + 4) false))
        (List.replicate (mm + 2) false)) =
      (List.ofFn fun i : Fin (mm + 2) =>
        (List.ofFn (mipTapeSlots f (3 * (mm + 3) + 2 + r) R
          ⟨mm + 4 + i.val, by omega⟩)).reverse).flatten := by
  rw [tailReverseProgram_eq, tailReverseFold_acc]
  simp only [List.length_replicate]
  congr 1
  · congr 1
    funext i
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, Fin.val_cast]
    have hcursor : List.replicate (mm + 4) false ++
        List.replicate i.val false =
        List.replicate (mm + 4 + i.val) false := by
      rw [List.replicate_append_replicate]
    rw [hcursor, tapeFieldSlotProgram_reflect_wire R
      ⟨mm + 4 + i.val, by omega⟩]



theorem sourceTailRankCap_covers (C scale u mm e : ℕ) (source : List Bool)
    (hscale : 2 ≤ scale) (hCn : 2 ≤ C * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source))
    (hmm : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (heUpper : e ≤ scale * Nat.clog 2
      (Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1) :
    2 ^ (e * u * (mm + 2)) ≤ (sourceTailRankCap C scale u source).length := by
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let L := Nat.clog 2 (C * n)
  let B := C * (2 * source.length + 3)
  change 2 ≤ C * n at hCn
  change mm ≤ L at hmm
  change mm * e < L + mm at hpad
  change e ≤ scale * Nat.clog 2 L + 1 at heUpper
  have hB : C * n ≤ B := Nat.mul_le_mul_left C
    (PCP.DHK.EncodedThreeSAT.decode_size_le source)
  have hB1 : 1 ≤ B := by omega
  have hclog : 2 ^ L ≤ 2 * (C * n) :=
    PCP.HarshaSudan.AroraSudan.two_pow_clog_le (C * n) (by omega)
  have hpow : B ≤ B ^ scale := by
    calc
      B = B ^ 1 := by simp
      _ ≤ B ^ scale := Nat.pow_le_pow_right hB1 (by omega)
  have h2 : 2 ≤ 2 ^ (scale + 1) := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (scale + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcap : 2 ^ L ≤ (sourceCapProgram C scale source).length := by
    calc
      2 ^ L ≤ 2 * (C * n) := hclog
      _ ≤ 2 * B := Nat.mul_le_mul_left 2 hB
      _ ≤ 2 ^ (scale + 1) * B ^ scale := Nat.mul_le_mul h2 hpow
      _ = (sourceCapProgram C scale source).length := by
        simp [sourceCapProgram, B]
  have hclogSelf : Nat.clog 2 L ≤ L := nat_clog_le_self L
  have heLinear : e ≤ (scale + 1) * L := by
    calc
      e ≤ scale * Nat.clog 2 L + 1 := heUpper
      _ ≤ scale * L + L := by
        have hL : 1 ≤ L := by
          have hh := Nat.clog_pos (by norm_num : 1 < 2) hCn
          omega
        exact Nat.add_le_add (Nat.mul_le_mul_left scale hclogSelf) hL
      _ = (scale + 1) * L := by ring
  have hcount : e * (mm + 2) ≤ (2 * scale + 4) * L := by
    calc
      e * (mm + 2) = mm * e + 2 * e := by ring
      _ ≤ (L + mm) + 2 * e := by omega
      _ ≤ (2 * scale + 4) * L := by
        have h2e := Nat.mul_le_mul_left 2 heLinear
        calc
          L + mm + 2 * e ≤ L + L + 2 * ((scale + 1) * L) := by omega
          _ = (2 * scale + 4) * L := by ring
  have hexp : e * u * (mm + 2) ≤ L * ((2 * scale + 4) * u) := by
    calc
      e * u * (mm + 2) = (e * (mm + 2)) * u := by ring
      _ ≤ ((2 * scale + 4) * L) * u := Nat.mul_le_mul_right u hcount
      _ = L * ((2 * scale + 4) * u) := by ring
  calc
    2 ^ (e * u * (mm + 2)) ≤ 2 ^ (L * ((2 * scale + 4) * u)) :=
      Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 ^ L) ^ ((2 * scale + 4) * u) := by rw [pow_mul]
    _ ≤ (sourceCapProgram C scale source).length ^ ((2 * scale + 4) * u) :=
      Nat.pow_le_pow_left hcap _
    _ = (sourceTailRankCap C scale u source).length := by
      simp [sourceTailRankCap]

/-- The rank of the tail of the sampled plane vector, in unary: on `pair source tape` it reads the
`mm + 2` field slots starting at slot `mm + 4`, and returns the numeric value of their
concatenation, saturated at `sourceTailRankCap`. -/
def sourceMIPTailRankProgram (C scale u : ℕ) (input : List Bool) : List Bool :=
  let source := wirePairPrefix input
  let tape := wirePairSuffix input
  let mm := sourceMMProgram C scale (sourceSizeRuler source)
  let width := sourceOuterDegreeProgram C scale u source
  let start := List.replicate (mm.length + 4) false
  let count := List.replicate (mm.length + 2) false
  let code := tailReverseProgram
    (wirePair (wirePair (wirePair width tape) start) count)
  boundedIndexProgram (UniqueGames.DKKMS.wirePair (sourceTailRankCap C scale u source) code)

theorem frontierSourceOuterDegree_eq_length (C scale u : ℕ) (source : List Bool) :
    u * frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceOuterDegreeProgram C scale u source).length := by
  simp [sourceOuterDegreeProgram, frontierTotalSourceSize_eq_decode, frontierSourceE,
    frontierSourceMM, sourceEProgram_length]

theorem frontierSourceMIPTailRank_lt (C scale u : ℕ) (source tape : List Bool) :
    frontierSourceMIPTailRank C scale u source tape <
      (2 ^ (sourceOuterDegreeProgram C scale u source).length) ^
        (frontierSourceMM C scale (frontierTotalSourceSize source) + 2) := by
  let width := (sourceOuterDegreeProgram C scale u source).length
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let read (j : ℕ) := (frontierFieldSlot width tape (m + 4 + j)).reverse
  have hsize (slots : List ℕ) : (slots.flatMap read).length ≤ width * slots.length := by
    induction slots with
    | nil => simp
    | cons j slots ih =>
      have hj : (read j).length ≤ width := by simp [read, frontierFieldSlot]
      simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ,
        Nat.add_comm] using Nat.add_le_add hj ih
  have hlen : (frontierTailReversedSlots tape width (m + 4) (m + 2)).reverse.length ≤
      width * (m + 2) := by
    simpa only [frontierTailReversedSlots, List.length_reverse, List.length_range, read] using
      hsize (List.range (m + 2))
  unfold frontierSourceMIPTailRank
  rw [frontierSourceOuterDegree_eq_length]
  rw [← Nat.pow_mul]
  exact (min_le_right _ _).trans_lt
    ((Cslib.BitString.binaryValue_lt_two_pow _).trans_le
      (Nat.pow_le_pow_right (by decide) hlen))

theorem frontierSourceMIPTailRank_eq_program (C scale u : ℕ) (source tape : List Bool) :
    List.replicate (frontierSourceMIPTailRank C scale u source tape) true =
      sourceMIPTailRankProgram C scale u (wirePair source tape) := by
  let mm := (sourceMMProgram C scale (sourceSizeRuler source)).length
  let width := sourceOuterDegreeProgram C scale u source
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) = mm := by
    simp [mm, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  have hcode : frontierTailReversedSlots tape width.length (mm + 4) (mm + 2) =
      tailReverseProgram
        (wirePair (wirePair (wirePair width tape) (List.replicate (mm + 4) false))
          (List.replicate (mm + 2) false)) := by
    rw [tailReverseProgram_eq, tailReverseFold_acc]
    unfold frontierTailReversedSlots
    rw [List.flatMap_def]
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, frontierFieldSlot,
        tapeFieldSlotProgram_eq_wire, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
        List.length_append, List.length_replicate,
        Fin.val_cast]
      rw [Nat.mul_comm]
  simp only [sourceMIPTailRankProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    boundedIndexProgram_wirePair]
  unfold frontierSourceMIPTailRank
  dsimp only
  rw [frontierSourceOuterDegree_eq_length, hm, hcode, Cslib.BitString.lsbValue_eq_binaryValue_reverse]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceMIPTailRankProgram_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      sourceMIPTailRankProgram C scale u (wirePair p.1 p.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have h := (bitsReplicate true).comp (frontierSourceMIPTailRank_computableInPolyTime C scale u)
  apply h.of_enc_eq
  intro p
  rw [Function.comp_apply, frontierSourceMIPTailRank_eq_program]

/-- `sourceMIPTailRankProgram` returns, in unary, the index under `selectedPointEquiv` of the tail
`(slot (mm + 4 + i))_{i < mm + 2}` of the random tape `R`. -/
theorem sourceMIPTailRankProgram_reflect
    (C scale u mm e : ℕ) (source : List Bool)
    (hscale : 2 ≤ scale)
    (hCn : 2 ≤ C * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source))
    (hmm : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm)
    (he : (sourceEProgram C scale (sourceSizeRuler source)).length = e)
    (hmmL : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (heUpper : e ≤ scale * Nat.clog 2
      (Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1)
    (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)))
    {F : Type*} [Fintype F]
    (fieldBits : (Fin (e * u) → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ (e * u)) :
    sourceMIPTailRankProgram C scale u
      (wirePair source (List.ofFn R)) =
      List.replicate
        ((selectedPointEquiv fieldBits hcard
          (fun i : Fin (mm + 2) =>
            fieldBits (mipTapeSlots (e * u)
              (3 * (mm + 3) + 2 + scale) R
              ⟨mm + 4 + i.val, by omega⟩))).val) true := by
  have hcap := sourceTailRankCap_covers C scale u mm e source
    hscale hCn hmmL hpad heUpper
  have hwidth : sourceOuterDegreeProgram C scale u source =
      List.replicate (e * u) false := by
    simp [sourceOuterDegreeProgram, he, Nat.mul_comm]
  have hcode := tailReverseProgram_tape (e * u) mm scale R
  simp only [sourceMIPTailRankProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hmm, hwidth,
    boundedIndexProgram_wirePair]
  rw [hcode]
  let words : Fin (mm + 2) → Fin (e * u) → Bool :=
    fun i => mipTapeSlots (e * u) (3 * (mm + 3) + 2 + scale) R
      ⟨mm + 4 + i.val, by omega⟩
  have hword :
      Cslib.BitString.lsbValue ((List.ofFn fun i : Fin (mm + 2) =>
        (List.ofFn (words i)).reverse).flatten) =
      (finFunctionFinEquiv
        (fun i => boolFunIndex (e * u) (words i))).val :=
    coefficientTupleRank_word words
  rw [hword]
  have hrank :
      (finFunctionFinEquiv
        (fun i => boolFunIndex (e * u) (words i))).val =
        (selectedPointEquiv fieldBits hcard
          (fun i => fieldBits (words i))).val := by
    simp [selectedPointEquiv, coefficientPointEquiv]
  rw [hrank]
  have hj : (selectedPointEquiv fieldBits hcard
      (fun i => fieldBits (words i))).val ≤
      (sourceTailRankCap C scale u source).length := by
    have hlt := (selectedPointEquiv fieldBits hcard
      (fun i => fieldBits (words i))).isLt
    have hlt' :
        (selectedPointEquiv fieldBits hcard
          (fun i => fieldBits (words i))).val <
          2 ^ (e * u * (mm + 2)) := by
      simpa only [hcard, ← pow_mul] using hlt
    exact hlt'.le.trans hcap
  rw [Nat.min_eq_right hj]

/-- The selected tail of the sampled plane vector is read from the same
full tape slots as the executable rank program, in coordinate order. -/
theorem fullMIPCoordinateEquiv_bTail
    (F : Type*) [Field F] (f mm scale : ℕ)
    (bits : (Fin f → Bool) ≃ F)
    (R : RandTape (f * (3 * (mm + 3) + 2 + scale)))
    (i : Fin (mm + 2)) :
    (fullMIPCoordinateEquiv F (mm + 3) scale
      ((Equiv.arrowCongr (Equiv.refl (Fin (3 * (mm + 3) + 2 + scale))) bits)
        (mipTapeSlots f (3 * (mm + 3) + 2 + scale) R))).1.1.2.1 i.succ =
      bits (mipTapeSlots f (3 * (mm + 3) + 2 + scale) R
        ⟨mm + 4 + i.val, by omega⟩) := by
  rw [fullMIPCoordinateEquiv_b]
  simp only [Equiv.arrowCongr_apply]
  congr 1
  apply Fin.ext
  simp
  omega


end
end PCP.HarshaSudan
