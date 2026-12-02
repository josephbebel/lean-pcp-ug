import PCP.HarshaSudan.Encoded.Proof.CellKey
import PCP.HarshaSudan.Encoded.Proof.Compaction
import PCP.HarshaSudan.Encoded.Recompression.FrontierDecision
import PCP.HarshaSudan.Encoded.Recompression.FrontierQuestions

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

noncomputable def frontierRecompressedOccurrence (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let i := (wirePairSuffix bits).length
  let r := (frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
  let tape := Cslib.BitString.lowBits r (i/9)
  let slot := i%9
  let question :=
    if slot=0 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 0 source tape
    else if slot=1 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 1 source tape
    else if slot=2 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 2 source tape
    else if slot=3 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 3 source tape
    else if slot=4 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 4 source tape
    else if slot=5 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 5 source tape
    else if slot=6 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 6 source tape
    else if slot=7 then frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 7 source tape
    else frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 8 source tape
  proofCellKey slot question

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedOccurrence_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hr : ComputableInPolyTime (fun source =>
      (frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)) encBits Turing.MultiTapeTM.encUnary)
    :
    ComputableInPolyTime (fun x : List Bool × ℕ =>
      frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair x.1 (List.replicate x.2 true)))
      (Turing.MultiTapeTM.encPair encBits Turing.MultiTapeTM.encUnary) encBits := by
  have hs := fst encBits Turing.MultiTapeTM.encUnary
  have hi := snd encBits Turing.MultiTapeTM.encUnary
  have htape := frontierLowBits_computableInPolyTime (hr.comp hs)
    (unary_to_binary.comp (unary_div' hi (const 9)))
  have hquery (slot : Fin 9) :=
    (frontierSourceRecompressedQuestion_computableInPolyTime
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot).comp (hs.prod htape)
  have hslot := unary_mod' hi (const 9)
  have ht (i : ℕ) := unary_eq' hslot (const i)
  have h := proofCellKey_computableInPolyTime hslot
    (ComputableInPolyTime.ite (ht 0) (hquery 0)
      (ComputableInPolyTime.ite (ht 1) (hquery 1)
        (ComputableInPolyTime.ite (ht 2) (hquery 2)
          (ComputableInPolyTime.ite (ht 3) (hquery 3)
            (ComputableInPolyTime.ite (ht 4) (hquery 4)
              (ComputableInPolyTime.ite (ht 5) (hquery 5)
                (ComputableInPolyTime.ite (ht 6) (hquery 6)
                  (ComputableInPolyTime.ite (ht 7) (hquery 7) (hquery 8)))))))))
  simpa only [frontierRecompressedOccurrence, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, Function.comp_def, decide_eq_true_eq] using h

/-- Count distinct proof cells using the Frontier question schedule. -/
noncomputable def frontierRecompressedProofCount (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : ℕ :=
  let r := (frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
  (proofKeyRepresentatives (9 * 2 ^ r) (fun i => frontierRecompressedOccurrence
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (wirePair source (List.replicate i true)))).card

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedProofCount_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime
      (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
      encBits Turing.MultiTapeTM.encUnary := by
  have hn := unary_mul' (const 9) (frontierRecompressedTapeCount_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  have hr := frontierRecompressedRandomness_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  exact proofKeyCount_computableInPolyTime hn
    (frontierRecompressedOccurrence_computableInPolyTime
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hr)

noncomputable def frontierRecompressedAddress (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 9) (bits : List Bool) : ℕ :=
  let source := wirePairPrefix bits
  let r := (frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
  proofKeyAddress (9*2^r) (fun i => frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source (List.replicate i true)))
    (proofCellKey slot.val (frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source (wirePairSuffix bits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedAddress_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 9)
    :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) Turing.MultiTapeTM.encUnary := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hq := frontierSourceRecompressedQuestion_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have htapes := frontierRecompressedTapeCount_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hn := unary_mul' (const 9) (htapes.comp (fst encBits encBits))
  have hr := frontierRecompressedRandomness_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hocc := frontierRecompressedOccurrence_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hr
  have hk := hocc.comp ((fst input Turing.MultiTapeTM.encUnary).fst'.prod
    (snd input Turing.MultiTapeTM.encUnary))
  have h := proofKeyAddress_computableInPolyTime
    (key := fun x : List Bool × List Bool => fun i =>
      frontierRecompressedOccurrence C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair x.1 (List.replicate i true)))
    hn hk (proofCellKey_computableInPolyTime (const slot.val) (hq slot))
  simpa only [frontierRecompressedAddress, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def] using h


noncomputable def frontierRecompressedProofAnswers (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (input : List Bool × (List Bool × List Bool)) : List Bool :=
  let w := sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ input.1
  (List.ofFn fun slot : Fin 9 => proofReadBlock w
    (frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair input.1 input.2.1)) input.2.2).flatten

attribute [local irreducible] sourceRecompressedProofWidthValue frontierRecompressedAddress

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRecompressedProofAnswers_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime
      (frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits))
      encBits := by
  let tapeProof := Turing.MultiTapeTM.encPair encBits encBits
  let input := Turing.MultiTapeTM.encPair encBits tapeProof
  have hsource := fst encBits tapeProof
  have htape := (fst encBits encBits).comp (snd encBits tapeProof)
  have hproof := (snd encBits encBits).comp (snd encBits tapeProof)
  have hw := (sourceRecompressedProofWidthValue_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp hsource
  have hread (slot : Fin 9) : ComputableInPolyTime (fun x => proofReadBlock
      (sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ x.1)
      (frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair x.1 x.2.1)) x.2.2) input encBits := by
    have ha := (frontierRecompressedAddress_computableInPolyTime
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot).comp (hsource.prod htape)
    exact (bitsTakeWithInput
      (bitsAppend (bitsDropWithInput hproof (unary_mul' ha hw)) ((bitsReplicate false).comp hw)) hw).of_enc_eq
        fun _ => by simp only [proofReadBlock, Function.comp_def]
  have hcat (n : ℕ) : ∀ f : Fin n → _ → List Bool,
      (∀ i, ComputableInPolyTime (f i) input encBits) →
      ComputableInPolyTime (fun x => (List.ofFn fun i => f i x).flatten) input encBits := by
    induction n with
    | zero =>
      intro f _
      simpa only [List.ofFn_zero, List.flatten_nil] using (const (encIn := input) (encOut := encBits) [])
    | succ n ih =>
      intro f hf
      simpa only [List.ofFn_succ, List.flatten_cons] using
        bitsAppend (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
  exact (hcat 9 _ hread).of_enc_eq fun _ => by simp only [frontierRecompressedProofAnswers]

attribute [local irreducible] frontierRecompressedProofAnswers

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierRecompressedProofDecision_apply_computableInPolyTime
    (decision : List Bool → List Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (fun input : List Bool × (List Bool × List Bool) =>
      decision (wirePair input.1 (wirePair input.2.1
        (frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ input))))
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits))
      encBits := by
  let tapeProof := Turing.MultiTapeTM.encPair encBits encBits
  have ha := frontierRecompressedProofAnswers_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have ht := (fst encBits encBits).comp (snd encBits tapeProof)
  have hinput := wirePair_computableInPolyTime.comp ((fst encBits tapeProof).prod
    (wirePair_computableInPolyTime.comp (ht.prod ha)))
  exact (hd.comp hinput).of_enc_eq fun _ => rfl

open Cslib.Circuits.Boolean in
/-- Apply the native recompressed decision to the nine answers read from one proof. -/
noncomputable def frontierNativeRecompressedProofDecision
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (input : List Bool × (List Bool × List Bool)) : List Bool :=
  frontierNativeRecompressedDecision sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (wirePair input.1 (wirePair input.2.1
      (frontierRecompressedProofAnswers C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ input)))

open Cslib.Circuits.Boolean Turing.MultiTapeTM in
theorem frontierNativeRecompressedProofDecision_computableInPolyTime
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hs : ComputableInPolyTime (fun n => (sourceCircuits n).code) encUnary encCode)
    (hd : ComputableInPolyTime (fun n => (decisionCircuits n).code) encUnary encCode) :
    ComputableInPolyTime (frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
      (encPair encBits (encPair encBits encBits)) encBits :=
  frontierRecompressedProofDecision_apply_computableInPolyTime _
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (frontierNativeRecompressedDecision_computableInPolyTime sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hs hd)

end PCP.HarshaSudan.BinaryPolynomial
