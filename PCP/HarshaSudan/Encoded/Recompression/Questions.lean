import PCP.HarshaSudan.Encoded.Recompression.Curve
import PCP.HarshaSudan.Encoded.Recompression.FrontierQuestions
import PCP.HarshaSudan.Encoded.Composition.SourceQuestions

/-!
# The nine questions of the second compression

`sourceRecompressedQuestionProgram slot` computes, in polynomial time, the question asked to prover
`slot`. For a block prover (`slot < 6`) it is the first compression's question for that block
together with the block's anchor point, without projection. The point, plane and curve questions
contain the outer tape and the point, the plane, or the curve coefficients. All nine are computed
from the same source configuration and the same sample. `sourceRecompressedQuestionProgram_correct`
identifies them with the encodings of `composedQuestionAt`.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The question to prover `slot` of the second compression, tagged with the field modulus and a
short tag word distinguishing block, point, plane and curve questions. -/
noncomputable def sourceRecompressedQuestionProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 9) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let config := sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let qword := wirePairPrefix config
  let mword := wirePairPrefix (wirePairSuffix config)
  let sample := wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ bits)
  let outer := wirePairPrefix sample
  if hs : slot.val < 6 then
    let width := mword.length*Nat.clog 2 (max 2 qword.length)
    let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
    let anchor := (anchors.drop (slot.val*width)).take width
    let key := sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ ⟨slot.val,hs⟩ (wirePair source outer)
    wirePair qword (wirePair [] (wirePair key anchor))
  else if slot.val = 6 then
    let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
    let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
    wirePair qword (wirePair [false] (wirePair outer
      (primePlanePointProgram (wirePair qword (wirePair mword (wirePair plane coords))))))
  else if slot.val = 7 then
    let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
    wirePair qword (wirePair [true] (wirePair outer plane))
  else
    wirePair qword (wirePair [false,false]
      (wirePairSuffix (sourceRecompressedCurveProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ bits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedPlaneQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 7 (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hcfg := (sourceRecompressedConfigProgram_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp (fst encBits encBits)
  have sample := wirePairSuffix_computableInPolyTime.comp
    (sourceRecompressedSamplerProgram_computableInPolyTime
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  have out := wirePairPrefix_computableInPolyTime.comp sample
  have tail := wirePairSuffix_computableInPolyTime
  have plane := wirePairPrefix_computableInPolyTime.comp (tail.comp (tail.comp (tail.comp sample)))
  have pack {f g : List Bool × List Bool → List Bool}
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits encBits) encBits)
      (hg : ComputableInPolyTime g (Turing.MultiTapeTM.encPair encBits encBits) encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  simpa [sourceRecompressedQuestionProgram, Function.comp_def] using
    pack (wirePairPrefix_computableInPolyTime.comp hcfg) (pack (const [true]) (pack out plane))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedPointQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 6 (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hc := (sourceRecompressedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp
    (fst encBits encBits)
  have tail := wirePairSuffix_computableInPolyTime
  have head := wirePairPrefix_computableInPolyTime
  have hq := head.comp hc
  have hm := head.comp (tail.comp hc)
  have sample := tail.comp (sourceRecompressedSamplerProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  have hout := head.comp sample
  have hrest := tail.comp (tail.comp (tail.comp sample))
  have hpt := primePlanePointProgram_computableInPolyTime hq hm (head.comp hrest)
    (head.comp (tail.comp hrest))
  have pack {f g : List Bool × List Bool → List Bool}
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits encBits) encBits)
      (hg : ComputableInPolyTime g (Turing.MultiTapeTM.encPair encBits encBits) encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  simpa [sourceRecompressedQuestionProgram, Function.comp_def] using pack hq (pack (const [false]) (pack hout hpt))

noncomputable def sourceRecompressedAnchorWith
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 6)
    (key : List Bool → List Bool → List Bool) (source tape : List Bool) : List Bool :=
  let config := sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  let qword := wirePairPrefix config
  let width := (wirePairPrefix (wirePairSuffix config)).length * Nat.clog 2 (max 2 qword.length)
  let sample := wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape))
  let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
  let anchor := (anchors.drop (slot.val * width)).take width
  wirePair qword (wirePair [] (wirePair (key source (wirePairPrefix sample)) anchor))

open UniqueGames.DKKMS in
theorem frontierRecompressedAnchorWith_eq_source
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 6)
    (key : List Bool → List Bool → List Bool) (source tape : List Bool) :
    frontierRecompressedAnchorWith C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot key source tape =
      sourceRecompressedAnchorWith C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot key source tape := by
  simp only [frontierRecompressedAnchorWith, frontierSampleAnchorQuestion, sourceRecompressedAnchorWith,
    sourceRecompressedSamplerProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierRecompressedConfig_eq_source]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedAnchorWith_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 6)
    {key : List Bool → List Bool → List Bool}
    (hkey : ComputableInPolyTime (fun x : List Bool × List Bool => key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedAnchorWith C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits :=
  (frontierRecompressedAnchorWith_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot hkey).of_enc_eq fun x =>
      congrArg encBits (frontierRecompressedAnchorWith_eq_source C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot key x.1 x.2).symm

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedAnchorQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 6)
    (hkey : ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (Fin.castLE (by decide : 6 ≤ 9) slot) (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  simpa only [sourceRecompressedQuestionProgram, sourceRecompressedAnchorWith, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, Fin.val_castLE, dite_eq_left slot.isLt, Fin.eta] using
    sourceRecompressedAnchorWith_computableInPolyTime C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot
      (key := fun source tape => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot
        (wirePair source tape)) hkey

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceRecompressedCurveQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 8 (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hq := wirePairPrefix_computableInPolyTime.comp
    ((sourceRecompressedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).comp
      (fst encBits encBits))
  have hr := wirePairSuffix_computableInPolyTime.comp
    (sourceRecompressedCurveProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  simpa [sourceRecompressedQuestionProgram, Function.comp_def] using wirePair_computableInPolyTime.comp
    (hq.prod (wirePair_computableInPolyTime.comp ((const [false, false]).prod hr)))

open Turing.MultiTapeTM in
theorem sourceRecompressedQuestionProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hkey : ∀ slot : Fin 3, ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceHSQuestionKeyProgram C scale u slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) (slot : Fin 9) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have ha (i : Fin 6) := sourceRecompressedAnchorQuestion_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ i
    (sourceComposedQuestionProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ hkey i)
  fin_cases slot
  · exact ha 0
  · exact ha 1
  · exact ha 2
  · exact ha 3
  · exact ha 4
  · exact ha 5
  · exact sourceRecompressedPointQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  · exact sourceRecompressedPlaneQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  · exact sourceRecompressedCurveQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂

open UniqueGames.DKKMS in
theorem frontierRecompressedPlaneQuestion_eq_source (point : Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (source tape : List Bool) :
    frontierRecompressedPlaneQuestion point C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape =
    sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (if point then 6 else 7) (wirePair source tape) := by
  cases point <;> simp [frontierRecompressedPlaneQuestion, frontierSamplePlaneQuestion, sourceRecompressedQuestionProgram,
    sourceRecompressedSamplerProgram, frontierRecompressedConfig_eq_source, frontierPlanePoint_eq_program]

open UniqueGames.DKKMS in
theorem frontierRecompressedCurveQuestion_eq_source (C scale u z floor c₀ c₁ t : ℕ)
    (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool) :
    frontierRecompressedCurveQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape =
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ 8 (wirePair source tape) := by
  simp [frontierRecompressedCurveQuestion, frontierTagCurve, frontierRecompressedCurve_eq_program,
    sourceRecompressedCurveProgram, sourceRecompressedQuestionProgram]

theorem frontierSourceRecompressedQuestion_eq_legacy
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (slot : Fin 9) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
    frontierSourceRecompressedQuestion C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot source tape =
      sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair source tape) := by
  by_cases h : slot.val < 6
  · let sample := wirePairSuffix (sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape))
    have hk := frontierSourceComposedQuestion_eq_legacy C scale u z floor c₀ c₁ t ρ
      ⟨slot.val, h⟩ source (wirePairPrefix sample) he hu hc hgrid hn
    dsimp only [sample] at hk
    simp only [frontierSourceRecompressedQuestion, frontierRecompressedAnchorWith_eq_source,
      sourceRecompressedAnchorWith, sourceRecompressedQuestionProgram,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, dite_eq_left h, hk]
  · simp only [frontierSourceRecompressedQuestion, dite_eq_right h]
    split_ifs with hp hplane
    · have heq : slot = 6 := Fin.ext hp
      simpa only [heq, ↓reduceIte] using frontierRecompressedPlaneQuestion_eq_source true C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
    · have heq : slot = 7 := Fin.ext hplane
      simpa only [heq, Bool.false_eq_true, ↓reduceIte] using frontierRecompressedPlaneQuestion_eq_source false C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
    · have heq : slot = 8 := Fin.ext (by have := slot.isLt; omega)
      simpa only [heq] using frontierRecompressedCurveQuestion_eq_source C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape

attribute [local irreducible] sourceRecompressedConfigProgram sourceRecompressedSamplerProgram
  sourceRecompressedCurveProgram sourceComposedQuestionProgram primePlanePointProgram

attribute [local irreducible] sourceRecompressedQuestionProgram

theorem sourceRecompressedQuestionProgram_correct (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape qword : List Bool)
    [Fact qword.length.Prime] {m r r₂ : ℕ} {Stmt : Type*}
    (V : CircuitVerifier (ZMod qword.length) Stmt m 5 r₂)
    (rho : BlockProjection (ZMod qword.length) m 6) (circuit : RandTape r → Stmt)
    (s : ComposedSample (ZMod qword.length) m r r₂ 6 5)
    (hq : wirePairPrefix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)=qword)
    (hm : (wirePairPrefix (wirePairSuffix (sourceRecompressedConfigProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source))).length=m)
    (hsample : sourceRecompressedSamplerProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)=
      wirePair qword (primeComposedSampleBits s))
    (hcurve : sourceRecompressedCurveProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (wirePair source tape)=
      wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs 11 (composedCurve V rho circuit s)))) (slot : Fin 9) :
    sourceRecompressedQuestionProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair source tape)=
      wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho
        (fun R i => sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ i (wirePair source (List.ofFn R))) circuit s slot)) := by
  by_cases hb : slot.val < 6
  · let i : Fin 6 := ⟨slot.val,hb⟩
    have hslot : slot = blockIdx 6 i := Fin.ext rfl
    have hanchor := BinaryPolynomial.take_drop_flatten_of_length (m*Nat.clog 2 qword.length)
      (List.ofFn (fun j : Fin 6 => primeVectorBits (s.anchors j)))
      (by intro b hb; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
          simp only [primeVectorBits_length,List.length_replicate]) i.val
      (by simpa only [List.length_ofFn] using i.isLt)
    simp only [List.getElem_ofFn] at hanchor
    rw [hslot,composedQuestionAt_block]
    simp only [sourceRecompressedQuestionProgram,wirePairPrefix_wirePair,hq,hsample,primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,blockIdx_val,hm,max_eq_right (Fact.out : qword.length.Prime).two_le,
      i.isLt,↓reduceDIte,primeComposedQuestionBits,id_eq]
    rw [hanchor]
  · by_cases hp : slot.val = 6
    · have hslot : slot = pointIdx 6 := Fin.ext hp
      rw [hslot,composedQuestionAt_point]
      simp only [sourceRecompressedQuestionProgram,wirePairPrefix_wirePair,hq,hsample,primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,pointIdx_val,show ¬ (6 : ℕ)<6 by omega,↓reduceDIte,↓reduceIte,
        primeComposedQuestionBits,primePointQuestionBits]
      have hpoint := primePlanePointProgram_eq qword _ rfl hm s.plane s.coords
      rw [hpoint]
      rfl
    · by_cases hplane : slot.val = 7
      · have hslot : slot = planeIdx 6 := Fin.ext hplane
        rw [hslot,composedQuestionAt_plane]
        simp only [sourceRecompressedQuestionProgram,wirePairPrefix_wirePair,hq,hsample,primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,planeIdx_val,show ¬ (7 : ℕ)<6 by omega,show ¬ (7 : ℕ)=6 by omega,
          ↓reduceDIte,↓reduceIte,primeComposedQuestionBits,primePlaneQuestionBits]
      · have hslot : slot = curveIdx 6 := by apply Fin.ext; have := slot.isLt; simp only [curveIdx_val]; omega
        rw [hslot,composedQuestionAt_curve]
        simp only [sourceRecompressedQuestionProgram,wirePairPrefix_wirePair,hq,hcurve,wirePairSuffix_wirePair,curveIdx_val,
          show ¬ (8 : ℕ)<6 by omega,show ¬ (8 : ℕ)=6 by omega,show ¬ (8 : ℕ)=7 by omega,
          ↓reduceDIte,↓reduceIte,primeComposedQuestionBits]

end PCP.HarshaSudan.BinaryPolynomial
