import PCP.HarshaSudan.Encoded.Graph.FrontierAdvance
import PCP.HarshaSudan.Encoded.Graph.FrontierVector
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-! Frontier graph scan and packet encoding. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Test a graph candidate by comparing its embedded vector with the requested target word. -/
def frontierGraphCandidatePass (outer beta inner : List Bool) (m layer : ℕ)
    (word target : List Bool) : Bool :=
  decide (frontierEmbeddedVector outer beta inner m layer word = target)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphCandidatePass_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool × ℕ × ℕ × List Bool) × List Bool =>
        frontierGraphCandidatePass p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (Turing.MultiTapeTM.encPair frontierEmbeddedVectorEncoding encBits) encBool := by
  have hv := frontierEmbeddedVector_computableInPolyTime.comp (fst frontierEmbeddedVectorEncoding encBits)
  have ht := snd frontierEmbeddedVectorEncoding encBits
  have hi := idxOfWithInput (cons' hv (const [])) ht
  refine (unary_eq' hi (const 0)).of_enc_eq fun ⟨p, target⟩ => ?_
  change encBool (decide (frontierEmbeddedVector p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
    target)) = encBool (decide (@List.idxOf (List Bool) instBEqOfDecidableEq target
      [frontierEmbeddedVector p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2] = 0))
  generalize frontierEmbeddedVector p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = word
  by_cases h : target = word
  · subst target
    simp
  · simp [h, Ne.symm h, List.idxOf_cons]

abbrev FrontierGraphScanState := Bool × Bool × List Bool × ℕ

open Turing.MultiTapeTM in
abbrev frontierGraphScanStateEncoding : FrontierGraphScanState ↪ List Bool :=
  Turing.MultiTapeTM.encPair encBool (Turing.MultiTapeTM.encPair encBool
    (Turing.MultiTapeTM.encPair encBits encUnary))

abbrev FrontierGraphScanControl := (List Bool × List Bool) × List Bool × ℕ × List Bool × ℕ

open Turing.MultiTapeTM in
abbrev frontierGraphScanControlEncoding : FrontierGraphScanControl ↪ List Bool :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
      (Turing.MultiTapeTM.encPair encBits encUnary)))

/-- One bounded graph-search step. A hit or the terminal miss keeps the candidate fixed. -/
def frontierGraphScanStep (control : FrontierGraphScanControl)
    (state : FrontierGraphScanState) : FrontierGraphScanState :=
  let (found, done, word, layer) := state
  let ((outer, beta), inner, m, target, limit) := control
  if found || done then state
  else if limit = 0 then (false, true, word, layer)
  else if frontierGraphCandidatePass outer beta inner m layer word target then (true, true, word, layer)
  else if limit ≤ layer + 1 && !((frontierCandidateNextWord word).foldl Bool.or false) then
    (false, true, word, layer)
  else (false, false, frontierGraphCandidateAdvance word layer limit)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphScanStep_computableInPolyTime :
    ComputableInPolyTime (fun p : FrontierGraphScanControl × FrontierGraphScanState =>
      frontierGraphScanStep p.1 p.2)
      (Turing.MultiTapeTM.encPair frontierGraphScanControlEncoding frontierGraphScanStateEncoding)
      frontierGraphScanStateEncoding := by
  have hc := fst frontierGraphScanControlEncoding frontierGraphScanStateEncoding
  have hs := snd frontierGraphScanControlEncoding frontierGraphScanStateEncoding
  have hw := hs.snd'.snd'.fst'
  have hl := hs.snd'.snd'.snd'
  have hn := hc.snd'.snd'.snd'.snd'
  have htarget := hc.snd'.snd'.snd'.fst'
  have hv := hc.fst'.prod (hc.snd'.fst'.prod (hc.snd'.snd'.fst'.prod (hl.prod hw)))
  have hpass := frontierGraphCandidatePass_computableInPolyTime.comp (hv.prod htarget)
  have hadv := frontierGraphCandidateAdvance_computableInPolyTime.comp (hw.prod (hl.prod hn))
  have hnext := frontierCandidateNextWord_computableInPolyTime.comp hw
  have hterminal := bool_and' (unary_le' hn (unary_add' hl (const 1)))
    (bool_not.comp (bitsFoldlWithInput Bool.or hnext (const false)))
  have hkeep := hw.prod hl
  have hmiss := (const (encOut := encBool) false).prod ((const (encOut := encBool) true).prod hkeep)
  have hhit := (const (encOut := encBool) true).prod ((const (encOut := encBool) true).prod hkeep)
  have hgo := (const (encOut := encBool) false).prod ((const (encOut := encBool) false).prod hadv)
  have h := ComputableInPolyTime.ite (bool_or.comp (hs.fst'.prod hs.snd'.fst')) hs
    (ComputableInPolyTime.ite (unary_eq' hn (const 0)) hmiss
      (ComputableInPolyTime.ite hpass hhit (ComputableInPolyTime.ite hterminal hmiss hgo)))
  exact h.of_enc_eq fun ⟨⟨⟨o, b⟩, d, m, y, n⟩, f, s, w, j⟩ => by
    simp [frontierGraphScanStep]

open Turing.MultiTapeTM in
theorem frontierGraphScanStep_growth (control : FrontierGraphScanControl)
    (state : FrontierGraphScanState) :
    (frontierGraphScanStateEncoding (frontierGraphScanStep control state)).length ≤
      (frontierGraphScanStateEncoding state).length + 1 := by
  rcases control with ⟨⟨outer, beta⟩, inner, m, target, limit⟩
  rcases state with ⟨found, done, word, layer⟩
  simp only [frontierGraphScanStep]
  split <;> try simp [frontierGraphScanStateEncoding, encUnary_apply]
  split <;> try simp [frontierGraphScanStateEncoding, encUnary_apply, encBool_apply]
  split <;> try simp [frontierGraphScanStateEncoding, encUnary_apply, encBool_apply]
  split <;> try simp [frontierGraphScanStateEncoding, encUnary_apply, encBool_apply]
  unfold frontierGraphCandidateAdvance
  split <;> simp [frontierGraphScanStateEncoding, encUnary_apply, encBool_apply] <;> omega

/-- Start at the zero vertex and layer and return the final state after the allotted scan steps. -/
def frontierGraphSearch (control : FrontierGraphScanControl) (fuel : ℕ) : FrontierGraphScanState :=
  let width := control.2.1.length * control.2.2.1
  (frontierGraphScanStep control)^[fuel] (false, false, List.replicate width false, 0)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphSearch_computableInPolyTime :
    ComputableInPolyTime (fun p : FrontierGraphScanControl × ℕ => frontierGraphSearch p.1 p.2)
      (Turing.MultiTapeTM.encPair frontierGraphScanControlEncoding encUnary) frontierGraphScanStateEncoding := by
  have hc := fst frontierGraphScanControlEncoding encUnary
  have hf := snd frontierGraphScanControlEncoding encUnary
  have hwidth := unary_mul' (length_bits.comp hc.snd'.fst') hc.snd'.snd'.fst'
  have hword := (bitsReplicate false).comp hwidth
  have hinit := (const (encOut := encBool) false).prod
    ((const (encOut := encBool) false).prod (hword.prod (const (encOut := encUnary) 0)))
  exact iterateWith_of_bounded_growth hc hf hinit frontierGraphScanStep_computableInPolyTime
    (.const 1) (fun p s => frontierGraphScanStep_growth p.1 s)

open UniqueGames.DKKMS in
/-- Serialize the two scan flags, candidate word, and unary layer for the color program. -/
def frontierGraphScanPacket (state : FrontierGraphScanState) : List Bool :=
  wirePair (wirePair [state.1] [state.2.1])
    (wirePair state.2.2.1 (List.replicate state.2.2.2 false))

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphScanPacket_computableInPolyTime :
    ComputableInPolyTime frontierGraphScanPacket frontierGraphScanStateEncoding encBits := by
  have hs : ComputableInPolyTime (fun s => s) frontierGraphScanStateEncoding
      frontierGraphScanStateEncoding := id'
  have hfound := bitsCons hs.fst' (const [])
  have hdone := bitsCons hs.snd'.fst' (const [])
  have hflags := wirePair_computableInPolyTime.comp (hfound.prod hdone)
  have hword := hs.snd'.snd'.fst'
  have hlayer := (bitsReplicate false).comp hs.snd'.snd'.snd'
  have haddr := wirePair_computableInPolyTime.comp (hword.prod hlayer)
  exact (wirePair_computableInPolyTime.comp (hflags.prod haddr)).of_enc_eq fun _ => rfl

open Turing.MultiTapeTM in
theorem frontierGraphSearchPacket_computableInPolyTime :
    ComputableInPolyTime
      (fun p : FrontierGraphScanControl × ℕ => frontierGraphScanPacket (frontierGraphSearch p.1 p.2))
      (Turing.MultiTapeTM.encPair frontierGraphScanControlEncoding encUnary) encBits :=
  frontierGraphScanPacket_computableInPolyTime.comp frontierGraphSearch_computableInPolyTime

open UniqueGames.DKKMS in
/-- Read the framed geometry, target, layer limit, and fuel before running the graph scan. -/
def frontierGraphSearchProgram (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let geometry := wirePairPrefix control
  let fields := wirePairSuffix geometry
  let inner := wirePairSuffix fields
  let query := wirePairSuffix control
  frontierGraphScanPacket (frontierGraphSearch
    ((wirePairPrefix geometry, wirePairPrefix fields), wirePairPrefix inner,
      (wirePairSuffix inner).length, wirePairPrefix query, (wirePairSuffix query).length)
    (wirePairSuffix z).length)

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphSearchProgram_computableInPolyTime :
    ComputableInPolyTime frontierGraphSearchProgram encBits encBits := by
  let left := wirePairPrefix_computableInPolyTime
  let right := wirePairSuffix_computableInPolyTime
  have hg := left.comp left
  have hf := right.comp hg
  have hi := right.comp hf
  have hq := right.comp left
  have hc : ComputableInPolyTime _ encBits frontierGraphScanControlEncoding :=
    ((left.comp hg).prod (left.comp hf)).prod
      ((left.comp hi).prod ((length_bits.comp (right.comp hi)).prod
        ((left.comp hq).prod (length_bits.comp (right.comp hq)))))
  exact (frontierGraphSearchPacket_computableInPolyTime.comp
    (hc.prod (length_bits.comp right))).of_enc_eq fun _ => rfl

end PCP.HarshaSudan.BinaryPolynomial
