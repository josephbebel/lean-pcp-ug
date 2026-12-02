import PCP.BGHSV05.Machine.EccStage.FrontierAssembly
import PCP.BGHSV05.Machine.LayeredEval.FrontierLoopBudget
import PCP.BGHSV05.EccStar.Program.FrontierSweepSpec
import PCP.BGHSV05.EccStar.LayeredSize

/-! The ECC request generator always emits a canonical layered-evaluator request. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength

/-- The typed request underlying the generator's emitted word. Rejected ECC inputs select
the empty program with empty values. -/
noncomputable def eccStarRequestData (D : StrongRecursiveData) (bits : List Bool) :
    LayeredProgram × List Bool :=
  match bghsv2DecodeUnary bits with
  | none => ([], [])
  | some (t, u) =>
      if eccStarLength D u.length ≤ t then
        (eccStarProgram D t u.length,
          List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get))
      else ([], [])

theorem frontierRawRequestEncoding_eccStarRequestData (D : StrongRecursiveData)
    (bits : List Bool) :
    frontierRawRequestEncoding (eccStarRequestData D bits) = eccStarRequest D bits := by
  change encodeRequest (eccStarRequestData D bits).1 (eccStarRequestData D bits).2 =
    eccStarRequest D bits
  cases hdec : bghsv2DecodeUnary bits with
  | none => simp [eccStarRequestData, eccStarRequest, hdec]
  | some p =>
    obtain ⟨t, u⟩ := p
    by_cases h : eccStarLength D u.length ≤ t <;>
      simp [eccStarRequestData, eccStarRequest, hdec, h]

theorem eval_eccStarRequestData (D : StrongRecursiveData) (bits : List Bool) :
    (eccStarRequestData D bits).1.eval (eccStarRequestData D bits).2 =
      eccStarEncodeList D bits := by
  rw [← layeredEvalList_eccStarRequest, ← frontierRawRequestEncoding_eccStarRequestData]
  exact (layeredEvalList_encodeRequest _ _).symm

def frontierEccEncodeBudget (degree : ℕ) (generate : List Bool → ℕ) (bits : List Bool) : ℕ :=
  generate bits + (bits.length + 1) * (Nat.log 2 (bits.length + 1) + 1) ^ degree

/-- The native evaluator adds only quasi-linear work in the encoder input size.
This uses the size of the live-node request emitted by the producer. -/
theorem frontierEvaluatorBudget_eccStarRequestData_le (D : StrongRecursiveData) (degree : ℕ) :
    ∃ c : ℕ, ∀ bits : List Bool,
      frontierEvaluatorBudget degree (eccStarRequestData D bits) ≤
        c * ((bits.length + 1) * (Nat.log 2 (bits.length + 1) + 1) ^ (degree + 2)) := by
  obtain ⟨a, ha⟩ := exists_eccStarRequest_length_le D
  refine ⟨(a + 1) * (a + 8) ^ degree, fun bits => ?_⟩
  let n := bits.length + 1
  let L := Nat.log 2 n + 1
  let m := (eccStarRequest D bits).length
  have hn : n ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hpositive : 1 ≤ n * L ^ 2 := Nat.one_le_iff_ne_zero.mpr (by unfold n L; positivity)
  have hm : m + 1 ≤ (a + 1) * n * L ^ 2 := by
    have hb := ha bits
    change m ≤ a * n * L ^ 2 at hb
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega
  have hpow : m + 1 ≤ 2 ^ (a + 1 + 3 * L) := by
    calc
      _ ≤ (a + 1) * n * L ^ 2 := hm
      _ ≤ 2 ^ (a + 1) * 2 ^ L * (2 ^ L) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le hn) (Nat.pow_le_pow_left hL _)
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hlog : Nat.log 2 (m + 1) ≤ a + 1 + 3 * L := by
    simpa only [Nat.log_pow (by decide : 1 < (2 : ℕ))] using Nat.log_mono_right (b := 2) hpow
  have hwidth : bodyWidth m + 1 ≤ (a + 8) * L := by
    have hL' : 1 ≤ L := by unfold L; omega
    have hc := Nat.mul_le_mul_left (a + 5) hL'
    have hfactor : (a + 8) * L = (a + 5) * L + 3 * L := by ring
    rw [hfactor]
    unfold bodyWidth
    omega
  unfold frontierEvaluatorBudget
  rw [frontierRawRequestEncoding_eccStarRequestData]
  change (m + 1) * (bodyWidth m + 1) ^ degree ≤ (a + 1) * (a + 8) ^ degree * (n * L ^ (degree + 2))
  calc
    _ ≤ ((a + 1) * n * L ^ 2) * ((a + 8) * L) ^ degree :=
      Nat.mul_le_mul hm (Nat.pow_le_pow_left hwidth _)
    _ = _ := by rw [Nat.mul_pow, pow_add]; ring

/-- Compose any native generator for the unchanged request word with the native raw evaluator.
Only the generator's emitted word is needed by the evaluator. -/
theorem computableInO_eccStarEncodeList_of_frontierRaw
    {D : StrongRecursiveData} {T S : List Bool → ℕ}
    (hgenerate : ComputableInO (eccStarRequest D) encBits encBits T S) :
    ∃ degree : ℕ,
      ComputableInO (eccStarEncodeList D) encBits encBits
        (frontierEccEncodeBudget degree T)
        (frontierEccEncodeBudget degree S) := by
  obtain ⟨degree, heval⟩ := computableInO_frontierEvalRawRequest_quasilinear
  obtain ⟨c, hc⟩ := frontierEvaluatorBudget_eccStarRequestData_le D degree
  have hdata : ComputableInO (eccStarRequestData D) encBits frontierRawRequestEncoding T S :=
    hgenerate.of_enc_eq fun bits => frontierRawRequestEncoding_eccStarRequestData D bits
  have h := (heval.comp' hdata).of_enc_eq (g := eccStarEncodeList D) (encC := encBits) fun bits =>
    congrArg encBits (eval_eccStarRequestData D bits).symm
  refine ⟨degree + 2, h.mono (c + 1) (fun bits => ?_) (fun bits => ?_)⟩
  all_goals
    have hb := hc bits
    let Q := (bits.length + 1) * (Nat.log 2 (bits.length + 1) + 1) ^ (degree + 2)
    change _ + frontierEvaluatorBudget degree (eccStarRequestData D bits) ≤ (c + 1) * (_ + Q + 1)
    change _ ≤ c * Q at hb
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

def frontierEccExtractBudget (encode : List Bool → ℕ) (bits : List Bool) : ℕ :=
  bits.length + encode (bghsv2EccRequestWord bits) + bits.length

/-- The ECC extraction machine uses the native evaluator on every request emitted by the
generator, including its empty program on rejected ECC inputs. -/
theorem computableInO_eccExtract_of_frontierRaw
    {T S : List Bool → ℕ}
    (hgenerate : ComputableInO (eccStarRequest bghsv2EccData) encBits encBits T S) :
    ∃ degree : ℕ,
      ComputableInO bghsv2EccExtractExplicit encBits encBits
        (frontierEccExtractBudget (frontierEccEncodeBudget degree T))
        (frontierEccExtractBudget (frontierEccEncodeBudget degree S)) := by
  obtain ⟨degree, h⟩ :=
    computableInO_eccStarEncodeList_of_frontierRaw (D := bghsv2EccData) (T := T) (S := S) hgenerate
  refine ⟨degree, ?_⟩
  exact computableInO_eccExtract_of_encoder
    (T := frontierEccEncodeBudget degree T)
    (S := frontierEccEncodeBudget degree S) h

/-- The live-program writer takes time linear in the framed record stream, even for
records of unequal width. -/
theorem computableInO_emitLiveProgram_linear :
    ComputableInO emitLiveProgram (encList liveProgramRecordEncoding) encBits
      (fun rs => (encList liveProgramRecordEncoding rs).length)
      (fun rs => (encList liveProgramRecordEncoding rs).length) := by
  apply computableInO_emitRecords_linear computableInO_emitLiveProgramRecord
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change emitLiveProgramRecord r ++ emitLiveProgram rs =
      emitLiveProgramRecord r ++ rs.flatMap (encBits ∘ emitLiveProgramRecord)
    exact congrArg (emitLiveProgramRecord r ++ ·) ih

noncomputable def frontierEccRecordBudget (D : StrongRecursiveData) (emit : List Bool → ℕ)
    (bits : List Bool) : ℕ :=
  emit bits + (encList liveProgramRecordEncoding (eccStarProgramRecords D bits)).length

/-- The producer emits records. The program-word emission is linear in
their framed encoding. -/
theorem computableInO_eccStarProgramSegment_of_records_linear
    {D : StrongRecursiveData} {T S : List Bool → ℕ}
    (hrecords : ComputableInO (eccStarProgramRecords D) encBits
      (encList liveProgramRecordEncoding) T S) :
    ComputableInO (eccStarProgramSegment D) encBits encBits
      (frontierEccRecordBudget D T) (frontierEccRecordBudget D S) := by
  exact (computableInO_emitLiveProgram_linear.comp' hrecords).of_enc_eq
    (g := eccStarProgramSegment D) (encC := encBits) fun bits =>
      congrArg encBits (eccStarProgramSegment_eq_emitLiveProgram D bits)

def frontierEccSegmentBudget (d : ℕ) (program : List Bool → ℕ) (bits : List Bool) : ℕ :=
  program bits + (bits.length + 1) * (bits.length.log2 + 1) ^ d + bits.length

/-- ECC extraction using the native program writer, adapter, tail, evaluator and comparison.
The sole machine premise is the live-program record producer. -/
theorem computableInO_eccExtract_of_frontierProgramRecords
    {T S : List Bool → ℕ}
    (hrecords : ComputableInO (eccStarProgramRecords bghsv2EccData) encBits
      (encList liveProgramRecordEncoding) T S) :
    ∃ dc degree : ℕ,
      ComputableInO bghsv2EccExtractExplicit encBits encBits
        (frontierEccExtractBudget (frontierEccEncodeBudget degree
          (frontierEccSegmentBudget dc (frontierEccRecordBudget bghsv2EccData T))))
        (frontierEccExtractBudget (frontierEccEncodeBudget degree
          (frontierEccSegmentBudget dc (frontierEccRecordBudget bghsv2EccData S)))) := by
  have hsegment := computableInO_eccStarProgramSegment_of_records_linear
    (D := bghsv2EccData) (T := T) (S := S) hrecords
  obtain ⟨dc, hgen⟩ := computableInO_eccStarRequest_of_segments
    (D := bghsv2EccData) (Tp := frontierEccRecordBudget bghsv2EccData T)
    (Sp := frontierEccRecordBudget bghsv2EccData S) hsegment
  obtain ⟨degree, h⟩ := computableInO_eccExtract_of_frontierRaw
    (T := frontierEccSegmentBudget dc (frontierEccRecordBudget bghsv2EccData T))
    (S := frontierEccSegmentBudget dc (frontierEccRecordBudget bghsv2EccData S)) hgen
  exact ⟨dc, degree, h⟩

theorem computableInO_eccExtract_frontier :
    ∃ T S, ComputableInO bghsv2EccExtractExplicit encBits encBits T S := by
  obtain ⟨_, _, h⟩ := computableInO_explicitFrontierProgramRecords
  have hrecords := h.of_enc_eq (g := eccStarProgramRecords bghsv2EccData) fun bits =>
    congrArg (encList liveProgramRecordEncoding) (explicitFrontierProgramRecords_eq bits).symm
  obtain ⟨_, _, hextract⟩ := computableInO_eccExtract_of_frontierProgramRecords hrecords
  exact ⟨_, _, hextract⟩

end PCP.BGHSV05
