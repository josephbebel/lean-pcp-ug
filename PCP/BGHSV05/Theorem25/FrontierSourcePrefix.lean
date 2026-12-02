import PCP.BGHSV05.Theorem25.FrontierUnpack
import PCP.BGHSV05.Theorem25.FrontierSourceVerify
import PCP.BGHSV05.Machine.EccStage.FrontierEvaluation

/-! # Frontier source normalization from the original ECC input word -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman.VariableLength

/-- Extract and check the ECC message, unpack the geometric padding, and emit the
source verifier's framed input and choice tape. -/
noncomputable def frontierSourcePrefix : List Bool → List Bool :=
  frontierSourceHatEmit ∘ bghsv2EccExtractExplicit

noncomputable def frontierSourcePrefixBudget (ecc : List Bool → ℕ) (w : List Bool) : ℕ :=
  ecc w + (bghsv2EccExtractExplicit w).length

theorem bghsv2EccExtractExplicit_length_bound (w : List Bool) :
    (bghsv2EccExtractExplicit w).length ≤ w.length + w.length / 4 := by
  unfold bghsv2EccExtractExplicit
  split
  · rename_i hlen
    unfold bghsv2EccExtractAt
    split
    · simp
    · rename_i p _
      split
      · have hfits := p.fits
        simp only [List.length_append, bghsv2Frame, bghsv2UnaryNat, List.length_replicate,
          List.length_ofFn, List.length_cons, List.length_nil]
        omega
      · simp
  · simp

theorem bghsv2EccRequestWord_length_bound (w : List Bool) :
    (bghsv2EccRequestWord w).length ≤ w.length := by
  unfold bghsv2EccRequestWord
  split
  · rename_i hlen
    unfold bghsv2EccRequestAt
    split
    · simp
    · rename_i p _
      have hfits := p.fits
      simp only [List.length_append, bghsv2UnaryNat, List.length_replicate, List.length_nil,
        List.length_cons, List.length_ofFn]
      omega
  · simp

theorem frontierSourcePrefixBudget_le (ecc : List Bool → ℕ) (w : List Bool) :
    frontierSourcePrefixBudget ecc w ≤ ecc w + w.length + w.length / 4 := by
  have h := bghsv2EccExtractExplicit_length_bound w
  unfold frontierSourcePrefixBudget
  omega

theorem frontierSourcePrefixBudget_quasilinear (ecc : List Bool → ℕ) (c d : ℕ)
    (h : ∀ w, ecc w ≤ c * ((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ d))
    (w : List Bool) :
    frontierSourcePrefixBudget ecc w ≤ (c + 2) *
      ((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ d) := by
  let Q := (w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ d
  have hQ : w.length + 1 ≤ Q := by
    have hpos : 1 ≤ (Nat.log 2 (w.length + 1) + 1) ^ d := Nat.pow_pos (by omega)
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (w.length + 1) hpos
  have hpost : w.length + w.length / 4 ≤ 2 * Q := by
    have hdiv := Nat.div_le_self w.length 4
    omega
  have hb := frontierSourcePrefixBudget_le ecc w
  have hq : ecc w ≤ c * Q := h w
  change frontierSourcePrefixBudget ecc w ≤ (c + 2) * Q
  rw [Nat.add_mul]
  omega

theorem bghsv2EccExtractExplicit_ofFn (t : ℕ) (w : Fin (4 * t) → Bool) :
    bghsv2EccExtractExplicit (List.ofFn w) = bghsv2EccExtractAt t w := by
  have hw : (fun i : Fin (4 * t) => (List.ofFn w).getD i.val false) = w := by
    funext i
    have hi : i.val < (List.ofFn w).length := by simp
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hdiv : (List.ofFn w).length / 4 = t := by simp
  have hh : (List.ofFn w).length = 4 * ((List.ofFn w).length / 4) := by
    rw [hdiv, List.length_ofFn]
  unfold bghsv2EccExtractExplicit
  rw [ite_eq_left hh, hdiv, hw]

theorem bghsv2EccExtractExplicit_hatInput (msg : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
    bghsv2EccExtractExplicit (List.ofFn (bghsv2HatInput msg T K t hL hK hKt y)) =
      bghsv2Frame (bghsv2EncodeMessage msg T K) ++
        List.ofFn (bghsv2HatInput msg T K t hL hK hKt y) := by
  rw [bghsv2EccExtractExplicit_ofFn, bghsv2EccExtractAt, bghsv2HatInput_firstHalf]
  simp [eccStarParse_valid, eccStarRecognize_valid]

theorem frontierSourcePrefix_hatInput (msg : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T K).length ≤ t)
    (hT : T ≤ t) (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
    frontierSourcePrefix (List.ofFn (bghsv2HatInput msg T K t hL hK hKt y)) =
      sourceEmitExplicit (bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y)) := by
  simp only [frontierSourcePrefix, frontierSourceHatEmit, Function.comp_apply]
  rw [bghsv2EccExtractExplicit_hatInput, bghsv2HatUnpackExplicit_hatInput_frame msg T K t hL hT hK hKt y]

theorem frontierSourcePrefix_repeatedHatInput (x w z : List Bool) (T Kh t : ℕ)
    (hw : 0 < w.length) (hr : 0 < hatRepeatCount T w.length) (hz : z.length = T)
    (hL : eccStarLength bghsv2EccData
      (bghsv2EncodeMessage (bghsv2UnaryNat w.length ++ x) T Kh).length ≤ t)
    (hT : T ≤ t) (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Bool)
    (hy : List.ofFn y = sourceRepeatWord (w, hatRepeatCount T w.length) ++ z) :
    frontierSourcePrefix (List.ofFn
      (bghsv2HatInput (bghsv2UnaryNat w.length ++ x) T Kh t hL hKh hKht y)) =
      bghsv2Frame (x ++ w) ++ z := by
  rw [frontierSourcePrefix_hatInput _ _ _ _ hL hT hKh hKht y, bghsv2SimEncode, hy]
  exact sourceEmitExplicit_of_repeat T x w z hw hr hz

theorem geometry_eq_of_halves {t : ℕ} {x y : Fin (4 * t) → Bool}
    (h₁ : bghsv2FirstHalf t x = bghsv2FirstHalf t y)
    (h₂ : bghsv2SecondHalf t x = bghsv2SecondHalf t y) : x = y := by
  funext i
  by_cases hi : i.val < 2 * t
  · exact congrFun h₁ ⟨i.val, hi⟩
  · have hj : i.val - 2 * t < 2 * t := by have := i.isLt; omega
    have he := congrFun h₂ ⟨i.val - 2 * t, hj⟩
    have hidx : (⟨2 * t + (i.val - 2 * t), by have := i.isLt; omega⟩ : Fin (4 * t)) = i :=
      Fin.ext (by change 2 * t + (i.val - 2 * t) = i.val; omega)
    simpa only [bghsv2SecondHalf, hidx] using he

theorem eccStarPadded_eq_message_encoding {t n T K : ℕ} {msg : List Bool}
    (u : Fin n → Bool) (hL : eccStarLength bghsv2EccData n ≤ t)
    (hm : bghsv2DecodeMessage (List.ofFn u) = some (msg, T, K)) :
    ∃ hL' : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T K).length ≤ t,
      eccStarPadded bghsv2EccData t n hL u =
        eccStarPadded bghsv2EccData t (bghsv2EncodeMessage msg T K).length hL'
          (bghsv2EncodeMessage msg T K).get := by
  have hmsg := bghsv2DecodeMessage_eq_some_iff.mp hm
  have hn : n = (bghsv2EncodeMessage msg T K).length := by
    rw [← hmsg, List.length_ofFn]
  have hL' : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T K).length ≤ t := by
    rwa [← hn]
  refine ⟨hL', ?_⟩
  let enc := fun m : Σ n : ℕ, Fin n → Bool =>
    if hh : eccStarLength bghsv2EccData m.1 ≤ t
    then eccStarPadded bghsv2EccData t m.1 hh m.2 else fun _ => false
  have htuple : List.equivSigmaTuple (List.ofFn u) = ⟨n, u⟩ :=
    (List.equivSigmaTuple (α := Bool)).apply_symm_apply ⟨n, u⟩
  calc
    _ = enc (List.equivSigmaTuple (List.ofFn u)) := by
      rw [htuple]
      simp [enc, hL]
    _ = enc (List.equivSigmaTuple (bghsv2EncodeMessage msg T K)) :=
      congrArg (enc ∘ List.equivSigmaTuple) hmsg
    _ = _ := by simp [enc, hL', List.equivSigmaTuple]

theorem frontierSourcePrefix_accept_iff_hatInput {V : List Bool → Bool} (hEmpty : V [] = false)
    (t : ℕ) (w : Fin (4 * t) → Bool) :
    V (frontierSourcePrefix (List.ofFn w)) = true ↔
      ∃ (msg : List Bool) (T K : ℕ)
        (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T K).length ≤ t)
        (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool),
        w = bghsv2HatInput msg T K t hL hK hKt y ∧ T ≤ t ∧
          V (sourceEmitExplicit (bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y))) = true := by
  constructor
  · intro h
    simp only [frontierSourcePrefix, frontierSourceHatEmit, Function.comp_apply,
      bghsv2EccExtractExplicit_ofFn, bghsv2EccExtractAt] at h
    have hreject : V (sourceEmitExplicit (bghsv2HatUnpackExplicit [])) = false := hEmpty
    cases hp : eccStarParse (bghsv2FirstHalf t w) with
    | none => simp [hp, hreject] at h
    | some p =>
      by_cases hr : eccStarRecognize bghsv2EccData (bghsv2FirstHalf t w) = true
      · simp only [hp, hr, ite_true, bghsv2HatUnpackExplicit, bghsv2DecodeFrame_append] at h
        cases hm : bghsv2DecodeMessage (List.ofFn p.message) with
        | none =>
          simp only [hm] at h
          change V [] = true at h
          simp [hEmpty] at h
        | some m =>
          obtain ⟨msg, T, K⟩ := m
          simp only [hm, List.length_ofFn, Nat.mul_div_cancel_left t (by decide : 0 < 4),
            geometricUnpack_drop_secondHalf, true_and] at h
          split at h
          · rename_i hguard
            obtain ⟨hT, hK, hKt, hrep⟩ := hguard
            let y : Fin K → Bool := fun i => bghsv2SecondHalf t w ⟨i.val, by have := i.isLt; omega⟩
            have hy : (List.ofFn (bghsv2SecondHalf t w)).take K = List.ofFn y := by
              apply List.ext_getElem
              · simp [List.length_take]; omega
              · intro n h₁ h₂
                simp [y]
            have hL₀ : eccStarLength bghsv2EccData p.scale.val ≤ t := by
              unfold eccStarRecognize at hr
              rw [hp] at hr
              by_contra hn
              simp [hn] at hr
            have hfirst : bghsv2FirstHalf t w =
                eccStarPadded bghsv2EccData t p.scale.val hL₀ p.message := by
              unfold eccStarRecognize at hr
              rw [hp] at hr
              simpa only [dite_eq_left hL₀, eccStarWordEqual_eq_true_iff] using hr
            obtain ⟨hL, hencode⟩ := eccStarPadded_eq_message_encoding p.message hL₀ hm
            have hpadded := hfirst.trans hencode
            have hsecond : bghsv2SecondHalf t w = bghsv2RepeatedInput t K hK hKt y := by
              apply List.ofFn_injective
              rw [← bghsv2RepeatedList_ofFn hK hKt, hrep, hy]
            refine ⟨msg, T, K, hL, hK, hKt, y, geometry_eq_of_halves ?_ ?_, hT, ?_⟩
            · rw [bghsv2HatInput_firstHalf]; exact hpadded
            · rw [bghsv2HatInput_secondHalf]; exact hsecond
            · simpa only [hy] using h
          · change V [] = true at h
            simp [hEmpty] at h
      · simp [hp, hr, hreject] at h
  · rintro ⟨msg, T, K, hL, hK, hKt, y, rfl, hT, hV⟩
    simpa only [frontierSourcePrefix_hatInput msg T K t hL hT hK hKt y] using hV

theorem frontierSourcePrefix_accept_iff_hatMachine {V : List Bool → Bool} (hEmpty : V [] = false)
    (t : ℕ) (w : Fin (4 * t) → Bool) :
    V (frontierSourcePrefix (List.ofFn w)) = true ↔
      bghsv2HatMachine
        (fun msg T _ y => T ≤ t ∧
          V (sourceEmitExplicit (bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y))) = true)
        [] (400 * t) (4 * t) w := by
  rw [frontierSourcePrefix_accept_iff_hatInput hEmpty]
  constructor
  · rintro ⟨msg, T, K, hL, hK, hKt, y, rfl, hT, hV⟩
    let m : Fin t := ⟨(bghsv2EncodeMessage msg T K).length,
      (bghsv2Message_lt_eccStarLength _).trans_le hL⟩
    refine ⟨t, rfl, rfl, m, hL, (bghsv2EncodeMessage msg T K).get,
      bghsv2HatInput_firstHalf msg T K t hL hK hKt y, msg, T, K, ?_, hK, hKt, y,
      bghsv2HatInput_secondHalf msg T K t hL hK hKt y, hT, hV⟩
    simp [m, bghsv2DecodeMessage_encode]
  · rintro ⟨t', ht, _, n, hL, u, hfirst, msg, T, K, hm, hK, hKt, y, hsecond, hT, hV⟩
    have he : t' = t := by omega
    subst t'
    obtain ⟨hL', hencode⟩ := eccStarPadded_eq_message_encoding u hL hm
    refine ⟨msg, T, K, hL', hK, hKt, y, geometry_eq_of_halves ?_ ?_, hT, hV⟩
    · rw [bghsv2HatInput_firstHalf, ← hencode]
      simpa only [Fin.cast_refl, id_eq] using hfirst
    · rw [bghsv2HatInput_secondHalf]
      simpa only [Fin.cast_refl, id_eq] using hsecond

/-- The linear post-ECC stage is charged at the length of the extractor's
actual output word. -/
theorem computableInO_frontierSourcePrefix_of_ecc {T S : List Bool → ℕ}
    (h : ComputableInO bghsv2EccExtractExplicit encBits encBits T S) :
    ComputableInO frontierSourcePrefix encBits encBits
      (frontierSourcePrefixBudget T) (frontierSourcePrefixBudget S) :=
  computableInO_frontierSourceHatEmit.comp h

/-- Keep the original record producer, emission, evaluator, and extraction
charges visible for the end-to-end runtime bound. -/
theorem computableInO_frontierSourcePrefix_of_records {T S : List Bool → ℕ}
    (h : ComputableInO (eccStarProgramRecords bghsv2EccData) encBits
      (encList liveProgramRecordEncoding) T S) :
    ∃ dc degree : ℕ,
      let budget := fun p => frontierSourcePrefixBudget
        (frontierEccExtractBudget (frontierEccEncodeBudget degree
          (frontierEccSegmentBudget dc (frontierEccRecordBudget bghsv2EccData p))))
      ComputableInO frontierSourcePrefix encBits encBits (budget T) (budget S) := by
  obtain ⟨dc, degree, h⟩ := computableInO_eccExtract_of_frontierProgramRecords h
  exact ⟨dc, degree, computableInO_frontierSourcePrefix_of_ecc h⟩

/-- All source normalization passes have concrete Frontier machine witnesses. -/
theorem computableInO_frontierSourcePrefix :
    ∃ T S, ComputableInO frontierSourcePrefix encBits encBits
      (frontierSourcePrefixBudget T) (frontierSourcePrefixBudget S) := by
  obtain ⟨T, S, h⟩ := computableInO_eccExtract_frontier
  exact ⟨T, S, computableInO_frontierSourcePrefix_of_ecc h⟩

def frontierSourceQuasilinearBudget (d : ℕ) (w : List Bool) : ℕ :=
  (w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ d

theorem frontierSourceQuasilinearBudget_mono {d e : ℕ} {w v : List Bool}
    (hde : d ≤ e) (hwv : w.length ≤ v.length) :
    frontierSourceQuasilinearBudget d w ≤ frontierSourceQuasilinearBudget e v := by
  unfold frontierSourceQuasilinearBudget
  apply Nat.mul_le_mul (Nat.succ_le_succ hwv)
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ hwv))) d).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hde)

theorem frontierSourceQuasilinearBudget_length (d : ℕ) (w : List Bool) :
    w.length + 1 ≤ frontierSourceQuasilinearBudget d w := by
  simpa only [frontierSourceQuasilinearBudget, pow_zero, Nat.mul_one] using
    frontierSourceQuasilinearBudget_mono (w := w) (v := w) (Nat.zero_le d) le_rfl

/-- The record stream, request assembly, evaluator, ECC comparison, and source
unpack stay quasi-linear when the native record producer has that bound. -/
theorem computableInO_frontierSourcePrefix_of_quasilinear_records {d : ℕ}
    (hrecords : ComputableInO (eccStarProgramRecords bghsv2EccData) encBits
      (encList liveProgramRecordEncoding) (frontierSourceQuasilinearBudget d)
      (frontierSourceQuasilinearBudget d)) :
    ∃ e, ComputableInO frontierSourcePrefix encBits encBits
      (frontierSourceQuasilinearBudget e) (frontierSourceQuasilinearBudget e) := by
  obtain ⟨dc, degree, h⟩ := computableInO_frontierSourcePrefix_of_records hrecords
  obtain ⟨k, houtput⟩ := hrecords.length_le
  let e := d + dc + degree
  refine ⟨e, h.mono (k * 2 + 8) ?_ ?_⟩
  all_goals
    intro w
    let v := bghsv2EccRequestWord w
    let Q := frontierSourceQuasilinearBudget e w
    have hv : v.length ≤ w.length := bghsv2EccRequestWord_length_bound w
    have hbase : w.length + 1 ≤ Q := frontierSourceQuasilinearBudget_length _ _
    have hd : frontierSourceQuasilinearBudget d v ≤ Q :=
      frontierSourceQuasilinearBudget_mono (by dsimp [e]; omega) hv
    have hdc : (v.length + 1) * (v.length.log2 + 1) ^ dc ≤ Q := by
      have hlog : v.length.log2 ≤ Nat.log 2 (v.length + 1) := by
        rw [Nat.log2_eq_log_two]
        exact Nat.log_mono_right (Nat.le_succ _)
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hlog) dc)).trans
        (frontierSourceQuasilinearBudget_mono (by dsimp [e]; omega) hv)
    have hdegree : frontierSourceQuasilinearBudget degree v ≤ Q :=
      frontierSourceQuasilinearBudget_mono (by dsimp [e]; omega) hv
    have hsize := (houtput v).trans (Nat.mul_le_mul_left k
      (show frontierSourceQuasilinearBudget d v + 1 ≤ 2 * Q by omega))
    rw [← Nat.mul_assoc] at hsize
    have hlength := bghsv2EccExtractExplicit_length_bound w
    have hdiv := Nat.div_le_self w.length 4
    change w.length + (frontierSourceQuasilinearBudget d v +
      (encList liveProgramRecordEncoding (eccStarProgramRecords bghsv2EccData v)).length +
      (v.length + 1) * (v.length.log2 + 1) ^ dc + v.length +
      frontierSourceQuasilinearBudget degree v) + w.length +
      (bghsv2EccExtractExplicit w).length ≤ (k * 2 + 8) * (Q + 1)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul (k * 2) 8 Q]
    omega

theorem computableInO_frontierSourcePrefix_quasilinear :
    ∃ d, ComputableInO frontierSourcePrefix encBits encBits
      (frontierSourceQuasilinearBudget d) (frontierSourceQuasilinearBudget d) := by
  obtain ⟨d, h⟩ := computableInO_explicitFrontierProgramRecords_quasilinear
  have hrecords := h.of_enc_eq (g := eccStarProgramRecords bghsv2EccData) fun bits =>
    congrArg (encList liveProgramRecordEncoding) (explicitFrontierProgramRecords_eq bits).symm
  apply computableInO_frontierSourcePrefix_of_quasilinear_records (d := d)
  exact hrecords.mono_le (fun bits => by rw [frontierSourceQuasilinearBudget, Nat.log2_eq_log_two])
    (fun bits => by rw [frontierSourceQuasilinearBudget, Nat.log2_eq_log_two])

theorem frontierSourcePrefix_accept_iff_repeated_payload {V : List Bool → Bool}
    (hEmpty : V [] = false) (x : List Bool) (K T t : ℕ) (hK : 0 < K)
    (hr : 0 < hatRepeatCount T K) (hT : T ≤ t)
    (hGeom : 0 < hatCompleteLength T K) (hFit : hatCompleteLength T K ≤ t)
    (hECC : eccStarLength bghsv2EccData
      (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ t)
    (payload : Fin (hatCompleteLength T K) → Bool) :
    let word := List.ofFn payload
    let count := hatRepeatCount T K
    V (frontierSourcePrefix (List.ofFn
      (bghsv2HatInput (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K) t hECC hGeom hFit payload))) = true ↔
      word.take (count * K) = sourceRepeatWord (word.take K, count) ∧
        V (bghsv2Frame (x ++ word.take K) ++ word.drop (count * K)) = true := by
  intro word count
  rw [frontierSourcePrefix_hatInput _ _ _ _ hECC hT hGeom hFit payload]
  have hlen : word.length = hatCompleteLength T K := List.length_ofFn
  have hmul : count * K ≤ word.length := by rw [hlen]; exact Nat.le_add_right _ _
  rw [← sourceBlocksConsistent_iff_repeat count K word hK hmul]
  by_cases hcons : sourceBlocksConsistent count K word
  · rw [bghsv2SimEncode, sourceEmitExplicit_of_consistent T K x word hK hr hlen.symm hcons]
    simp only [hcons, true_and, count]
  · have hclock : bghsv2DecodeUnary (bghsv2UnaryNat T ++ (bghsv2Frame (bghsv2UnaryNat K ++ x) ++ word)) =
        some (T, bghsv2Frame (bghsv2UnaryNat K ++ x) ++ word) := bghsv2DecodeUnary_eq_some_iff.mpr rfl
    have hframe : bghsv2DecodeFrame (bghsv2Frame (bghsv2UnaryNat K ++ x) ++ word) =
        some (bghsv2UnaryNat K ++ x, word) := bghsv2DecodeFrame_eq_some_iff.mpr rfl
    have hwidth : bghsv2DecodeUnary (bghsv2UnaryNat K ++ x) = some (K, x) :=
      bghsv2DecodeUnary_eq_some_iff.mpr rfl
    change V (sourceEmitExplicit (bghsv2UnaryNat T ++
      (bghsv2Frame (bghsv2UnaryNat K ++ x) ++ word))) = true ↔ _
    simp [sourceEmitExplicit, hclock, hframe, hwidth, hK, hr, hlen, count, hcons, hEmpty]

end PCP.BGHSV05
