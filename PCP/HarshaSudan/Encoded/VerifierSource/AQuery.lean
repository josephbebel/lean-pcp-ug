import PCP.HarshaSudan.Encoded.ComposedARows
import PCP.HarshaSudan.Encoded.Inner.FrontierAQuery
import PCP.HarshaSudan.Encoded.VerifierSource.QuestionKey
import UniqueGames.DKKMS.WirePair

/-!
# The A queries of the composed verifier and its ten query keys

For each prover `i < 3`, an A query of the composed verifier is the key made of the prover index,
the outer question to that prover, and the folded table `canonQuery fᵢ` read from the inner random
tape, paired with the folding bit `canonFlip fᵢ` (`sourceHSAQueryProgram`). `sourceHSQueryProgram`
combines the three A queries and the seven B queries into one program, tagging each key with its
kind. The file shows these programs are in `FP` and computes the A query on a random tape
(`sourceHSAQueryProgram_reflect`). Two A keys agree exactly when prover, outer question and
folded table agree (`sourceHSAQueryProgram_key_eq_iff`); an A key never equals a B key; equal A
keys have the same prover.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS in
/-- Two A keys `wirePair i (wirePair q row)` are equal if and only if their prover indices, outer
questions and folded tables agree. -/
theorem composedAKey_table_eq_iff {p a : ℕ} (i j : Fin p)
    (q q' : List Bool) (f g : Answer a → Bool) :
    wirePair (List.replicate i.val false)
        (wirePair q ((Encodable.sortedUniv (Answer a)).map (canonQuery f))) =
      wirePair (List.replicate j.val false)
        (wirePair q' ((Encodable.sortedUniv (Answer a)).map (canonQuery g))) ↔
      (i, q, canonOf f) = (j, q', canonOf g) := by
  constructor
  · intro h
    have hi := congrArg (fun key => (wirePairPrefix key).length) h
    simp only [wirePairPrefix_wirePair, List.length_replicate] at hi
    have hq := congrArg (fun key => wirePairPrefix (wirePairSuffix key)) h
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hq
    have ht := congrArg (fun key => wirePairSuffix (wirePairSuffix key)) h
    simp only [wirePairSuffix_wirePair] at ht
    have hfg : canonOf f = canonOf g := by
      apply Subtype.ext
      funext x
      exact List.map_inj_left.mp ht x (Encodable.mem_sortedUniv x)
    exact Prod.ext (Fin.ext hi) (Prod.ext hq hfg)
  · intro h
    have hi := congrArg Prod.fst h
    have hq := congrArg (fun x => x.2.1) h
    have hf := congrArg (fun x => (x.2.2).val) h
    change i = j at hi
    change q = q' at hq
    change canonQuery f = canonQuery g at hf
    rw [hi, hq, hf]

attribute [local irreducible] composedACanonicalRowProgram composedAFoldBitProgram
/-- The `i`-th A query on input `pair source tape`: the key
`pair i (pair q row)`, with `i` in unary, `q` the `i`-th outer question computed from the first
`(ruler source).length` bits of the tape, and `row` the row of the folded table `canonQuery fᵢ`;
paired with the folding bit `canonFlip fᵢ`. -/
def composedSourceAQueryProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (i : Fin p) (bits : List Bool) : List Bool :=
  frontierComposedAQuery width ruler question i bits

open UniqueGames.DKKMS in
theorem composedSourceAQueryProgram_eq_wire {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (i : Fin p) (bits : List Bool) :
  let source := wirePairPrefix bits
  let tape := wirePairSuffix bits
  let control := wirePair tape (wirePair (List.replicate (ruler source).length false)
    (wirePair (List.replicate (width source) false) (List.replicate i.val false)))
  let q := question i (wirePair source (tape.take (ruler source).length))
  composedSourceAQueryProgram width ruler question i bits =
    wirePair (wirePair (List.replicate i.val false) (wirePair q (composedACanonicalRowProgram control)))
      (composedAFoldBitProgram control) := by
  simp only [frontierComposedAQuery, composedSourceAQueryProgram, frontierComposedARow_eq_program,
    frontierFoldARow_eq_legacy]
  congr 1
  simp only [composedAFoldBitProgram, List.headD_cons]


theorem frontierComposedAQuery_eq_source {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (i : Fin p) (bits : List Bool) :
    frontierComposedAQuery width ruler question i bits =
      composedSourceAQueryProgram width ruler question i bits := rfl

attribute [local irreducible] composedSourceAQueryProgram

open Turing.MultiTapeTM in
theorem composedSourceAQueryProgram_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits) (i : Fin p) :
    ComputableInPolyTime (composedSourceAQueryProgram width ruler question i) encBits encBits :=
  (frontierComposedAQuery_computableInPolyTime hw hr hq i).of_enc_eq
    (fun bits => congrArg encBits (frontierComposedAQuery_eq_source width ruler question i bits).symm)

open UniqueGames.DKKMS in
theorem composedSourceAQueryProgram_reflect (p : ℕ) (hp : 1≤p) (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool) (source : List Bool) :
    let a := width source
    let r := (ruler source).length
    ∀ (R : RandTape (r+innerBits p a)) (i : Fin p),
      composedSourceAQueryProgram width ruler question i (wirePair source (List.ofFn R)) =
        wirePair (wirePair (List.replicate i.val false)
          (wirePair (question i (wirePair source (List.ofFn ((splitTape r (innerBits p a) R).1))))
            ((Encodable.sortedUniv (Answer a)).map (canonQuery (fun x =>
              (innerTapeEquiv p a ((splitTape r (innerBits p a) R).2)).1 (i,x))))))
          [canonFlip (fun x => (innerTapeEquiv p a ((splitTape r (innerBits p a) R).2)).1 (i,x))] := by
  dsimp only
  intro R i
  have htape : (List.ofFn R).take (ruler source).length =
      List.ofFn ((splitTape (ruler source).length (innerBits p (width source)) R).1) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_take,List.getElem_ofFn]
      rfl
  simp only [composedSourceAQueryProgram_eq_wire, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    htape, composedACanonicalRowProgram_reflect hp R i, composedAFoldBitProgram_reflect hp R i]

namespace BinaryPolynomial

attribute [local irreducible] sourceHSQuestionKeyProgram sourceHSOuterRandomRuler
  sourceHSAnswerWidthProgram
  sourceHSBKeyProgram sourceHSBFoldBitProgram

/-- Assemble one A-query key and its folding bit from the outer question and inner tape table. -/
def frontierHSAQuery (C scale u : ℕ) (i : Fin 3)
    (question : List Bool → List Bool → List Bool) (source tape : List Bool) :
    (List Bool × List Bool) × Bool :=
  let r := frontierHSOuterRandomWidth C scale u source
  let a := frontierHSPaddedAnswerWidth C scale u source
  let folded := frontierFoldARow (frontierComposedARow i.val tape r a)
  ((question source (tape.take r), folded.1), folded.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSAQuery_computableInPolyTime (C scale u : ℕ) (i : Fin 3)
    {question : List Bool → List Bool → List Bool}
    (hq : ComputableInPolyTime (fun x : List Bool × List Bool => question x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSAQuery C scale u i question x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool) := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hr := (frontierHSOuterRandomWidth_computableInPolyTime C scale u).comp hs
  have ha := (frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp hs
  have hf := frontierFoldARow_computableInPolyTime.comp
    ((frontierComposedARow_computableInPolyTime i.val).comp (ht.prod (hr.prod ha)))
  have hquestion := hq.comp (hs.prod (bitsTakeWithInput ht hr))
  simpa only [frontierHSAQuery, Function.comp_def] using (hquestion.prod hf.fst').prod hf.snd'

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSFirstAQuery_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSAQuery C scale u 0 (frontierHSPointQuestion C scale u) x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool) :=
  frontierHSAQuery_computableInPolyTime C scale u 0
    (frontierHSPointQuestion_computableInPolyTime C scale u)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSSecondAQuery_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSAQuery C scale u 1 (frontierHSPlaneQuestion C scale u) x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool) :=
  frontierHSAQuery_computableInPolyTime C scale u 1
    (frontierHSPlaneQuestion_computableInPolyTime C scale u)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSThirdAQuery_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSAQuery C scale u 2 (frontierHSVarietyQuestion C scale u) x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool) :=
  frontierHSAQuery_computableInPolyTime C scale u 2
    (frontierHSVarietyQuestion_computableInPolyTime C scale u)

/-- Compute the key and folding bit for any slot of the Frontier composed verifier. -/
def frontierHSQuery (C scale u : ℕ) (slot : Fin 3 ⊕ Fin 7) (source tape : List Bool) :
    (List Bool × List Bool) × Bool :=
  match slot with
  | .inl i =>
    let question := ![frontierHSPointQuestion C scale u, frontierHSPlaneQuestion C scale u,
      frontierHSVarietyQuestion C scale u] i
    let query := frontierHSAQuery C scale u i question source tape
    (([false, i == 1, i == 2] ++ query.1.1, query.1.2), query.2)
  | .inr k =>
    let key := frontierHSBKey C scale u k source tape
    ((true :: key.1, key.2), frontierHSBFoldBit C scale u k source tape)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSQuery_computableInPolyTime (C scale u : ℕ) (slot : Fin 3 ⊕ Fin 7) :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierHSQuery C scale u slot x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool) := by
  have tag {f : List Bool × List Bool → (List Bool × List Bool) × Bool}
      (tagBits : List Bool)
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits encBits)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool)) :
      ComputableInPolyTime (fun x => ((tagBits ++ (f x).1.1, (f x).1.2), (f x).2))
        (Turing.MultiTapeTM.encPair encBits encBits)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBool) :=
    ((bitsAppend (const tagBits) hf.fst'.fst').prod hf.fst'.snd').prod hf.snd'
  cases slot with
  | inl i =>
    fin_cases i
    · exact tag [false, false, false] (frontierHSFirstAQuery_computableInPolyTime C scale u)
    · exact tag [false, true, false] (frontierHSSecondAQuery_computableInPolyTime C scale u)
    · exact tag [false, false, true] (frontierHSThirdAQuery_computableInPolyTime C scale u)
  | inr k =>
    unfold frontierHSQuery
    simpa only [List.cons_append, List.nil_append] using
      tag [true] ((frontierHSBKey_computableInPolyTime C scale u k).prod
        (frontierHSBFoldBit_computableInPolyTime C scale u k))

theorem frontierHSQuery_AKey_slot_eq (C scale u : ℕ) (i j : Fin 3) (source tape tape' : List Bool)
    (h : (frontierHSQuery C scale u (.inl i) source tape).1 =
      (frontierHSQuery C scale u (.inl j) source tape').1) : i = j := by
  have hp := congrArg (fun key : List Bool × List Bool => key.1.take 3) h
  simp only [frontierHSQuery, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero] at hp
  fin_cases i <;> fin_cases j <;> simp_all

theorem frontierHSQuery_AKey_ne_BKey (C scale u : ℕ) (i : Fin 3) (k : Fin 7)
    (source tape tape' : List Bool) :
    (frontierHSQuery C scale u (.inl i) source tape).1 ≠
      (frontierHSQuery C scale u (.inr k) source tape').1 := by
  intro h
  have hp := congrArg (fun key : List Bool × List Bool => key.1.headD false) h
  simp [frontierHSQuery] at hp

/-- `composedSourceAQueryProgram` at the Harsha–Sudan parameters, with answer width
`sourceHSAnswerWidthProgram`, outer randomness length `sourceHSOuterRandomRuler` and outer
questions `sourceHSQuestionKeyProgram`. The input is `pair source tape`; the output pairs the A key
with its folding bit. -/
noncomputable def sourceHSAQueryProgram (C scale u : ℕ) (i : Fin 3) : List Bool → List Bool :=
  composedSourceAQueryProgram (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSQuestionKeyProgram C scale u) i

open UniqueGames.DKKMS in
theorem frontierHSAQuery_fold_eq_wire (C scale u : ℕ) (i : Fin 3)
    (question : List Bool → List Bool → List Bool) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let query := frontierHSAQuery C scale u i question source tape
    let packet := sourceHSAQueryProgram C scale u i (wirePair source tape)
    query.1.2 = wirePairSuffix (wirePairSuffix (wirePairPrefix packet)) ∧ query.2 = (wirePairSuffix packet).headD false := by
  simp only [frontierHSAQuery, sourceHSAQueryProgram, composedSourceAQueryProgram_eq_wire,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierHSPaddedAnswerWidth_eq_legacy C scale u source he hu hc,
    frontierHSOuterRandomWidth_eq_legacy, frontierComposedARow_eq_program,
    frontierFoldARow_eq_legacy, and_self]

attribute [local irreducible] sourceHSAQueryProgram

open UniqueGames.DKKMS in
theorem sourceHSAQueryProgram_reflect (C scale u : ℕ) (source : List Bool) :
    let a := (sourceHSAnswerWidthProgram C scale u true source).length
    let r := (sourceHSOuterRandomRuler C scale u source).length
    ∀ R : RandTape (r + innerBits 3 a), ∀ i : Fin 3,
      sourceHSAQueryProgram C scale u i (wirePair source (List.ofFn R)) =
        wirePair (wirePair (List.replicate i.val false)
          (wirePair (sourceHSQuestionKeyProgram C scale u i
            (wirePair source (List.ofFn ((splitTape r (innerBits 3 a) R).1))))
            ((Encodable.sortedUniv (Answer a)).map (canonQuery (fun x =>
              (innerTapeEquiv 3 a ((splitTape r (innerBits 3 a) R).2)).1 (i,x))))))
          [canonFlip (fun x =>
            (innerTapeEquiv 3 a ((splitTape r (innerBits 3 a) R).2)).1 (i,x))] := by
  unfold sourceHSAQueryProgram
  exact composedSourceAQueryProgram_reflect 3 (by norm_num) (fun source => (sourceHSAnswerWidthProgram C scale u true source).length)
    (sourceHSOuterRandomRuler C scale u) (sourceHSQuestionKeyProgram C scale u) source

open UniqueGames.DKKMS in
/-- The query of each of the ten slots of the composed verifier: the three A queries (`.inl i`)
and the seven B queries (`.inr k`). The key is tagged `[false]` for A and `[true]` for B and is
paired with the query's folding bit. -/
noncomputable def sourceHSQueryProgram (C scale u : ℕ) (slot : Fin 3 ⊕ Fin 7)
    (z : List Bool) : List Bool :=
  match slot with
  | .inl i =>
    let packet := sourceHSAQueryProgram C scale u i z
    wirePair (wirePair [false] (wirePairPrefix packet)) (wirePairSuffix packet)
  | .inr k =>
    wirePair (wirePair [true] (sourceHSBKeyProgram C scale u k z))
      (sourceHSBFoldBitProgram C scale u k z)


open UniqueGames.DKKMS in
theorem frontierHSQuery_flip_eq_wire (C scale u : ℕ) (slot : Fin 3 ⊕ Fin 7)
    (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hB : ∀ k : Fin 7, [frontierHSBFoldBit C scale u k source tape] =
      sourceHSBFoldBitProgram C scale u k (wirePair source tape)) :
    (frontierHSQuery C scale u slot source tape).2 =
      (wirePairSuffix (sourceHSQueryProgram C scale u slot (wirePair source tape))).headD false := by
  cases slot with
  | inl i =>
    simp only [frontierHSQuery, sourceHSQueryProgram, wirePairSuffix_wirePair]
    exact (frontierHSAQuery_fold_eq_wire C scale u i _ source tape he hu hc).2
  | inr k =>
    simp only [frontierHSQuery, sourceHSQueryProgram, wirePairSuffix_wirePair, ← hB k,
      List.headD_cons]

open UniqueGames.DKKMS in
/-- The A keys for provers `i`, `j` on random tapes `R`, `T` are equal if and only if the prover
indices, the outer questions and the folded tables `canonOf fᵢ` agree. -/
theorem sourceHSAQueryProgram_key_eq_iff (C scale u : ℕ) (source : List Bool) :
    let a := (sourceHSAnswerWidthProgram C scale u true source).length
    let r := (sourceHSOuterRandomRuler C scale u source).length
    ∀ R T : RandTape (r + innerBits 3 a), ∀ i j : Fin 3,
      wirePairPrefix (sourceHSAQueryProgram C scale u i (wirePair source (List.ofFn R))) =
        wirePairPrefix (sourceHSAQueryProgram C scale u j (wirePair source (List.ofFn T))) ↔
        (i, sourceHSQuestionKeyProgram C scale u i
            (wirePair source (List.ofFn ((splitTape r (innerBits 3 a) R).1))),
          canonOf (fun x =>
            (innerTapeEquiv 3 a ((splitTape r (innerBits 3 a) R).2)).1 (i,x))) =
        (j, sourceHSQuestionKeyProgram C scale u j
            (wirePair source (List.ofFn ((splitTape r (innerBits 3 a) T).1))),
          canonOf (fun x =>
            (innerTapeEquiv 3 a ((splitTape r (innerBits 3 a) T).2)).1 (j,x))) := by
  dsimp only
  intro R T i j
  rw [sourceHSAQueryProgram_reflect, sourceHSAQueryProgram_reflect]
  simp only [wirePairPrefix_wirePair]
  exact composedAKey_table_eq_iff _ _ _ _ _ _

open UniqueGames.DKKMS in
theorem sourceHSQueryProgram_A_B_key_ne (C scale u : ℕ)
    (z w : List Bool) (i : Fin 3) (k : Fin 7) :
    wirePairPrefix (sourceHSQueryProgram C scale u (.inl i) z) ≠
      wirePairPrefix (sourceHSQueryProgram C scale u (.inr k) w) := by
  intro h
  have hh := congrArg wirePairPrefix h
  simp only [sourceHSQueryProgram, wirePairPrefix_wirePair] at hh
  contradiction

open UniqueGames.DKKMS in
theorem sourceHSQueryProgram_A_prover_eq (C scale u : ℕ)
    (z w : List Bool) (i j : Fin 3)
    (h : wirePairPrefix (sourceHSQueryProgram C scale u (.inl i) z) =
      wirePairPrefix (sourceHSQueryProgram C scale u (.inl j) w)) : i = j := by
  have hh := congrArg (fun key => (wirePairPrefix (wirePairSuffix key)).length) h
  simp only [sourceHSQueryProgram, sourceHSAQueryProgram, composedSourceAQueryProgram_eq_wire, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate] at hh
  exact Fin.ext hh

end BinaryPolynomial
end
end PCP.HarshaSudan
