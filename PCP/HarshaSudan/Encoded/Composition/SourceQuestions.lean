import PCP.HarshaSudan.Encoded.Composition.Questions
import PCP.HarshaSudan.Encoded.Composition.FrontierQuestions
import PCP.HarshaSudan.Encoded.Composition.SourceCurve
import PCP.HarshaSudan.Encoded.VerifierSource.QuestionKey

/-!
# The six questions computed from the source

`sourceComposedQuestionProgram` computes, from the source and the composed random tape, the six
questions of the first composed verifier. Block questions `0, 1, 2` consist of the source's
outer-question key and the unprojected anchor point; question `3` is the low-degree-test point,
question `4` the plane and question `5` the curve, each with the outer random string. The program
is in `FP`. `sourceComposedQuestionProgram_correct` identifies its output with the code of
`composedQuestionAt` whenever the sample and the curve are decoded correctly, and
`exists_sourceComposedQuestionProgram` chooses one `floor` for which this holds for every source
and tape.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open AroraSudan AroraSafra UniqueGames.DKKMS

/-- Question `slot` of the composed verifier on `wirePair source tape`, paired with the field ruler and
coded as in `primeComposedQuestionBits`: for `slot < 3` the outer-question key
`sourceHSQuestionKeyProgram` and anchor `slot`; for `slot = 3` the point `plane.pointAt coords`;
for `slot = 4` the plane; for `slot = 5` the curve question of `sourceComposedCurveProgram`. -/
noncomputable def sourceComposedQuestionProgram (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (slot : Fin 6) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let config := sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source
  let qword := wirePairPrefix config
  let mword := wirePairPrefix (wirePairSuffix config)
  let sample := wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ bits)
  let outer := wirePairPrefix sample
  if hs : slot.val < 3 then
    let width := mword.length*Nat.clog 2 (max 2 qword.length)
    let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
    let anchor := (anchors.drop (slot.val*width)).take width
    let key := sourceHSQuestionKeyProgram C scale u ⟨slot.val,hs⟩ (wirePair source outer)
    wirePair qword (wirePair [] (wirePair key anchor))
  else if slot.val = 3 then
    let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
    let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
    wirePair qword (wirePair [false] (wirePair outer
      (primePlanePointProgram (wirePair qword (wirePair mword (wirePair plane coords))))))
  else if slot.val = 4 then
    let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
    wirePair qword (wirePair [true] (wirePair outer plane))
  else
    wirePair qword (wirePair [false,false]
      (wirePairSuffix (sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ bits)))

theorem sourceComposedQuestionProgram_eq_pair (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (slot : Fin 6) (bits : List Bool) :
    sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot bits =
      let source := wirePairPrefix bits
      let config := sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source
      let qword := wirePairPrefix config
      let mword := wirePairPrefix (wirePairSuffix config)
      let sample := wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ bits)
      let outer := wirePairPrefix sample
      if hs : slot.val < 3 then
        let width := mword.length*Nat.clog 2 (max 2 qword.length)
        let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
        let anchor := (anchors.drop (slot.val*width)).take width
        let key := sourceHSQuestionKeyProgram C scale u ⟨slot.val,hs⟩ (wirePair source outer)
        wirePair qword (wirePair [] (wirePair key anchor))
      else if slot.val = 3 then
        let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
        let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
        wirePair qword (wirePair [false] (wirePair outer
          (primePlanePointProgram (wirePair qword (wirePair mword (wirePair plane coords))))))
      else if slot.val = 4 then
        let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
        wirePair qword (wirePair [true] (wirePair outer plane))
      else
        wirePair qword (wirePair [false,false]
          (wirePairSuffix (sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ bits))) := by
  simp only [sourceComposedQuestionProgram]


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedPlaneQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ 4 (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hcfg := (sourceComposedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp
    (fst encBits encBits)
  have tail := wirePairSuffix_computableInPolyTime
  have sample := tail.comp (sourceComposedSamplerProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ)
  have out := wirePairPrefix_computableInPolyTime.comp sample
  have plane := wirePairPrefix_computableInPolyTime.comp (tail.comp (tail.comp (tail.comp sample)))
  have pack {f g : List Bool × List Bool → List Bool}
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits encBits) encBits)
      (hg : ComputableInPolyTime g (Turing.MultiTapeTM.encPair encBits encBits) encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  simpa [sourceComposedQuestionProgram_eq_pair, Function.comp_def] using
    pack (wirePairPrefix_computableInPolyTime.comp hcfg) (pack (const [true]) (pack out plane))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedPointQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ 3 (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hc := (sourceComposedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp
    (fst encBits encBits)
  have tail := wirePairSuffix_computableInPolyTime
  have head := wirePairPrefix_computableInPolyTime
  have hq := head.comp hc
  have hm := head.comp (tail.comp hc)
  have sample := tail.comp (sourceComposedSamplerProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ)
  have hout := head.comp sample
  have hrest := tail.comp (tail.comp (tail.comp sample))
  have hpt := primePlanePointProgram_computableInPolyTime hq hm (head.comp hrest)
    (head.comp (tail.comp hrest))
  have pack {f g : List Bool × List Bool → List Bool}
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits encBits) encBits)
      (hg : ComputableInPolyTime g (Turing.MultiTapeTM.encPair encBits encBits) encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  simpa [sourceComposedQuestionProgram_eq_pair, Function.comp_def] using pack hq (pack (const [false]) (pack hout hpt))

noncomputable def sourceComposedAnchorWith (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 3)
    (key : List Bool → List Bool → List Bool) (source tape : List Bool) : List Bool :=
  let config := sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source
  let qword := wirePairPrefix config
  let width := (wirePairPrefix (wirePairSuffix config)).length * Nat.clog 2 (max 2 qword.length)
  let sample := wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape))
  let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
  let anchor := (anchors.drop (slot.val * width)).take width
  wirePair qword (wirePair [] (wirePair (key source (wirePairPrefix sample)) anchor))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedAnchorWith_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 3)
    {key : List Bool → List Bool → List Bool}
    (hkey : ComputableInPolyTime (fun x : List Bool × List Bool => key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedAnchorWith C scale u z floor c₀ c₁ t ρ slot key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hsource := fst encBits encBits
  have hc := (sourceComposedConfigProgram_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ).comp hsource
  have tail := wirePairSuffix_computableInPolyTime
  have head := wirePairPrefix_computableInPolyTime
  have hq := head.comp hc
  have hm := head.comp (tail.comp hc)
  have sample := tail.comp (sourceComposedSamplerProgram_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ)
  have hwidth := unary_mul' (length_bits.comp hm)
    (binary_clog_two.comp (unary_to_binary.comp (unary_max' (const 2) (length_bits.comp hq))))
  have hanchor := bitsTakeWithInput (bitsDropWithInput (head.comp (tail.comp (tail.comp sample)))
    (unary_mul' (const slot.val) hwidth)) hwidth
  have hquestion := hkey.comp (hsource.prod (head.comp sample))
  have pack {f g : List Bool × List Bool → List Bool}
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits encBits) encBits)
      (hg : ComputableInPolyTime g (Turing.MultiTapeTM.encPair encBits encBits) encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  simpa only [sourceComposedAnchorWith, Function.comp_def] using
    pack hq (pack (const []) (pack hquestion hanchor))

open Turing.MultiTapeTM in
theorem sourceComposedAnchorQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 3)
    (hkey : ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceHSQuestionKeyProgram C scale u slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ
        (Fin.castLE (by decide : 3 ≤ 6) slot) (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  simpa only [sourceComposedQuestionProgram_eq_pair, sourceComposedAnchorWith, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Fin.val_castLE, dite_eq_left slot.isLt, Fin.eta] using
    sourceComposedAnchorWith_computableInPolyTime C scale u z floor c₀ c₁ t ρ slot
      (key := fun source tape => sourceHSQuestionKeyProgram C scale u slot (wirePair source tape)) hkey

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem sourceComposedCurveQuestion_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ 5 (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hq := wirePairPrefix_computableInPolyTime.comp
    ((sourceComposedConfigProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ).comp
      (fst encBits encBits))
  have hr := wirePairSuffix_computableInPolyTime.comp
    (sourceComposedCurveProgram_computableInPolyTime C scale u z floor c₀ c₁ t ρ)
  simpa [sourceComposedQuestionProgram_eq_pair, Function.comp_def] using wirePair_computableInPolyTime.comp
    (hq.prod (wirePair_computableInPolyTime.comp ((const [false, false]).prod hr)))

open Turing.MultiTapeTM in
theorem sourceComposedQuestionProgram_computableInPolyTime
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hkey : ∀ slot : Fin 3, ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceHSQuestionKeyProgram C scale u slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits) (slot : Fin 6) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  fin_cases slot
  · exact sourceComposedAnchorQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ 0 (hkey 0)
  · exact sourceComposedAnchorQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ 1 (hkey 1)
  · exact sourceComposedAnchorQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ 2 (hkey 2)
  · exact sourceComposedPointQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ
  · exact sourceComposedPlaneQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ
  · exact sourceComposedCurveQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ

theorem sourceComposedSample_outerQuestionKey_eq
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 3) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
    let outer := wirePairPrefix (wirePairSuffix (sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ
      (wirePair source tape)))
    frontierHSOuterQuestionKey C scale u slot source outer =
      sourceHSQuestionKeyProgram C scale u slot (wirePair source outer) := by
  dsimp only
  apply frontierHSOuterQuestionKey_eq_legacy C scale u slot source _ he hu hc hgrid _ hn
  have hlength := sourceComposedSamplerProgram_outer_length C scale u z floor c₀ c₁ t ρ source tape
  rw [hlength, ← frontierHSOuterRandomWidth_eq_legacy]
  simp only [frontierHSOuterRandomWidth, frontierSourceModuli, frontierPrimitiveModulusSearch_length,
    Nat.mul_comm]
  exact le_rfl

open UniqueGames.DKKMS in
theorem frontierComposedPlaneQuestion_eq_source (point : Bool)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool) :
    frontierComposedPlaneQuestion point C scale u z floor c₀ c₁ t ρ source tape =
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ (if point then 3 else 4)
        (wirePair source tape) := by
  cases point <;> simp [frontierComposedPlaneQuestion, frontierSamplePlaneQuestion,
    sourceComposedQuestionProgram_eq_pair, sourceComposedSamplerProgram, frontierComposedConfig_eq_source,
    frontierPlanePoint_eq_program]


theorem frontierSourceComposedQuestion_eq_legacy
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (slot : Fin 6) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hgrid : (frontierHSControl C scale source).2.1 <
      2 ^ (frontierSourceModuli C scale u source).1.length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
    frontierSourceComposedQuestion C scale u z floor c₀ c₁ t ρ slot source tape =
      sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot (wirePair source tape) := by
  by_cases h : slot.val < 3
  · have hk := sourceComposedSample_outerQuestionKey_eq C scale u z floor c₀ c₁ t ρ
      ⟨slot.val, h⟩ source tape he hu hc hgrid hn
    dsimp only at hk
    simp only [frontierSourceComposedQuestion, frontierSampleAnchorQuestion, sourceComposedQuestionProgram_eq_pair,
      sourceComposedSamplerProgram, frontierComposedConfig_eq_source, dite_eq_left h,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hk ⊢
    rw [hk]
  · simp only [frontierSourceComposedQuestion, dite_eq_right h]
    split_ifs with hp hplane
    · have heq : slot = 3 := Fin.ext hp
      simpa only [heq, ↓reduceIte] using
        frontierComposedPlaneQuestion_eq_source true C scale u z floor c₀ c₁ t ρ source tape
    · have heq : slot = 4 := Fin.ext hplane
      simpa only [heq, Bool.false_eq_true, ↓reduceIte] using
        frontierComposedPlaneQuestion_eq_source false C scale u z floor c₀ c₁ t ρ source tape
    · have heq : slot = 5 := Fin.ext (by have := slot.isLt; omega)
      simp [heq, frontierTagCurve, frontierComposedCurve_eq_program, sourceComposedCurveProgram,
        sourceComposedQuestionProgram_eq_pair]

attribute [local irreducible] sourceComposedConfigProgram sourceComposedSamplerProgram
  sourceComposedCurveProgram sourceHSQuestionKeyProgram primePlanePointProgram


attribute [local irreducible] sourceComposedQuestionProgram

theorem sourceComposedQuestionProgram_correct (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (source tape qword : List Bool) [Fact qword.length.Prime] {m r r₂ : ℕ} {Stmt : Type*}
    (V : CircuitVerifier (ZMod qword.length) Stmt m 5 r₂)
    (rho : BlockProjection (ZMod qword.length) m 3) (circuit : RandTape r → Stmt)
    (s : ComposedSample (ZMod qword.length) m r r₂ 3 5)
    (hq : wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source) = qword)
    (hm : (wirePairPrefix (wirePairSuffix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source))).length = m)
    (hsample : sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) =
      wirePair qword (primeComposedSampleBits s))
    (hcurve : sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source tape) =
      wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs 8 (composedCurve V rho circuit s))))
    (slot : Fin 6) :
    sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot (wirePair source tape) =
      wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho
        (fun R i => sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))) circuit s slot)) := by
  by_cases hb : slot.val < 3
  · let i : Fin 3 := ⟨slot.val,hb⟩
    have hslot : slot = blockIdx 3 i := Fin.ext rfl
    have hanchor := BinaryPolynomial.take_drop_flatten_of_length (m*Nat.clog 2 qword.length)
      (List.ofFn (fun j : Fin 3 => primeVectorBits (s.anchors j)))
      (by intro b hb; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
          simp only [primeVectorBits_length,List.length_replicate]) i.val
      (by simpa only [List.length_ofFn] using i.isLt)
    simp only [List.getElem_ofFn] at hanchor
    rw [hslot,composedQuestionAt_block]
    simp only [sourceComposedQuestionProgram_eq_pair,wirePairPrefix_wirePair,hq,hsample,primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,blockIdx_val,hm,max_eq_right (Fact.out : qword.length.Prime).two_le,
      i.isLt,↓reduceDIte,primeComposedQuestionBits,id_eq]
    rw [hanchor]
  · by_cases hp : slot.val = 3
    · have hslot : slot = pointIdx 3 := Fin.ext hp
      rw [hslot,composedQuestionAt_point]
      simp only [sourceComposedQuestionProgram_eq_pair,wirePairPrefix_wirePair,hq,hsample,primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,pointIdx_val,show ¬ (3 : ℕ)<3 by omega,↓reduceDIte,↓reduceIte,
        primeComposedQuestionBits,primePointQuestionBits]
      have hpoint := primePlanePointProgram_eq qword _ rfl hm s.plane s.coords
      rw [hpoint]
      rfl
    · by_cases hplane : slot.val = 4
      · have hslot : slot = planeIdx 3 := Fin.ext hplane
        rw [hslot,composedQuestionAt_plane]
        simp only [sourceComposedQuestionProgram_eq_pair,wirePairPrefix_wirePair,hq,hsample,primeComposedSampleBits_eq_wirePair, wirePairSuffix_wirePair,planeIdx_val,show ¬ (4 : ℕ)<3 by omega,show ¬ (4 : ℕ)=3 by omega,
          ↓reduceDIte,↓reduceIte,primeComposedQuestionBits,primePlaneQuestionBits]
      · have hslot : slot = curveIdx 3 := by apply Fin.ext; have := slot.isLt; simp only [curveIdx_val]; omega
        rw [hslot,composedQuestionAt_curve]
        simp only [sourceComposedQuestionProgram_eq_pair,wirePairPrefix_wirePair,hq,hcurve,wirePairSuffix_wirePair,curveIdx_val,
          show ¬ (5 : ℕ)<3 by omega,show ¬ (5 : ℕ)=3 by omega,show ¬ (5 : ℕ)=4 by omega,
          ↓reduceDIte,↓reduceIte,primeComposedQuestionBits]

attribute [local irreducible] sourceHSAnswerWidthProgram compressionCubeFieldProgram
  compressionGeometryProgram sourceComposedCapProgram

open Turing.MultiTapeTM in
/-- For fixed parameters with `0 < ρ ≤ 1` and `1/2^t ≤ ρ²/2` there is one `floor ≥ 4` such that,
for every source, the field, grid and side conditions hold and on every tape the sampler, the
curve program and all six question programs output the codes of the sample, the curve question and
`composedQuestionAt`, for every cube circuit. -/
theorem exists_sourceComposedQuestionProgram (C scale u z c₀ c₁ t : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : (1 : ℝ)/2^t ≤ ρ^2/2) :
    ∃ floor : ℕ, 4 ≤ floor ∧
      (∀ slot, ComputableInPolyTime (fun x : List Bool × List Bool =>
        frontierSourceComposedQuestion C scale u z floor c₀ c₁ t ρ slot x.1 x.2)
        (Turing.MultiTapeTM.encPair encBits encBits) encBits) ∧
      ComputableInPolyTime (fun x : List Bool × List Bool =>
        sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair x.1 x.2))
        (Turing.MultiTapeTM.encPair encBits encBits) encBits ∧
      ComputableInPolyTime (fun x : List Bool × List Bool =>
        sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair x.1 x.2))
        (Turing.MultiTapeTM.encPair encBits encBits) encBits ∧
      ComputableInPolyTime (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ)
        encBits encBits ∧
      ∀ source : List Bool,
        let width := (sourceHSAnswerWidthProgram C scale u true source).length
        let M := max floor (Nat.clog 2 (width+2))
        let b := Nat.clog 2 M
        let d₀ := (z+6)*(M/b)
        let mv := d₀+1
        let N := 4*mv
        let m := 4*mv+4*mv+1
        let k := 2^(b+1)
        let h := 4*mv*(k-1)
        let d := 6*h+1
        let E := errorDegree h d k
        let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate width false)
        let rr := (sourceHSOuterRandomRuler C scale u source).length
        let r₂ := Nat.clog 2 (qword.length^N)+t
        let count := primeComposedSampleCount qword.length m rr r₂ 3 5
        ∃ hq : qword.length.Prime,
          letI : Fact qword.length.Prime := ⟨hq⟩
          ∃ (hcap : k ≤ qword.length) (hH : (primeCubeGrid qword.length k hcap).Nonempty) (hp : 3 < k),
            SideConditions (ZMod qword.length) 3 5 m d c₀ c₁ E t ρ ∧
            width ≤ k^d₀ ∧ tseitinBound (3*width) ((width+2)^z) ≤ k^d₀ ∧
            mv*(k-1) < qword.length ∧
            count ≤ (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source).length ∧
            (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length =
              Nat.clog 2 count+(t+1) ∧
            ∃ hnodes : 5+3 < qword.length,
              (∀ R : RandTape (Nat.clog 2 count+(t+1)),
                sourceComposedSamplerProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
                  wirePair qword (primeComposedSampleBits
                    (primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R))) ∧
              ∀ (R : RandTape (Nat.clog 2 count+(t+1)))
                (lit : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv →
                  Cube.Addr (primeCubeGrid qword.length k hcap) mv)
                (pol : Fin 3 → Cube.Addr (primeCubeGrid qword.length k hcap) mv → ZMod qword.length),
                let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j =>
                  primeCubeGridEquiv qword.length k hcap ⟨j.val,j.isLt.trans hp⟩
                let s := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R
                let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
                  (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
                let circuit := fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
                sourceComposedCurveProgram C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)) =
                  wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs 8 (composedCurve V (cubeBlockProjection tag) circuit s))) ∧
                ∀ slot : Fin 6,
                  sourceComposedQuestionProgram C scale u z floor c₀ c₁ t ρ slot (wirePair source (List.ofFn R)) =
                    wirePair qword (primeComposedQuestionBits id (composedQuestionAt V (cubeBlockProjection tag)
                      (fun R i => sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))) circuit s slot)) := by
  obtain ⟨floor,hfloor,hcurveFP,hsampler,hruler,hfields⟩ :=
    exists_sourceComposedCurveProgram C scale u z c₀ c₁ t hρ hρ1 ht
  refine ⟨floor,hfloor,frontierSourceComposedQuestion_computableInPolyTime C scale u z floor c₀ c₁ t ρ,
    hcurveFP,hsampler,hruler,fun source => ?_⟩
  obtain ⟨hq,hcap,hH,hp,hsc,haa,hgrid,hseed,hcount,hrandom,hnodes,hsample,hcurve⟩ := hfields source
  let width := (sourceHSAnswerWidthProgram C scale u true source).length
  let M := max floor (Nat.clog 2 (width+2))
  let b := Nat.clog 2 M
  let d₀ := (z+6)*(M/b)
  let mv := d₀+1
  let N := 4*mv
  let m := 4*mv+4*mv+1
  let k := 2^(b+1)
  let qword := compressionCubeFieldProgram 3 z floor c₀ c₁ ρ (List.replicate width false)
  let : Fact qword.length.Prime := ⟨hq⟩
  let rr := (sourceHSOuterRandomRuler C scale u source).length
  let r₂ := Nat.clog 2 (qword.length^N)+t
  let tag : Fin 3 → primeCubeGrid qword.length k hcap := fun j =>
    primeCubeGridEquiv qword.length k hcap ⟨j.val,j.isLt.trans hp⟩
  have hqconfig : wirePairPrefix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source) = qword := by
    simp only [sourceComposedConfigProgram, wirePairPrefix_wirePair]
    rfl
  have hmword : (wirePairPrefix (wirePairSuffix (sourceComposedConfigProgram C scale u z floor c₀ c₁ t ρ source))).length = m := by
    simp only [sourceComposedConfigProgram, compressionGeometryProgram_reflect,
      wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate]
    change 8*mv+1 = m
    dsimp only [m]
    omega
  refine ⟨hq,hcap,hH,hp,hsc,haa,hgrid,hseed,hcount,hrandom,hnodes,hsample,fun R lit pol => ?_⟩
  let s := primeComposedSampler qword.length m rr r₂ 3 5 (t+1) hnodes R
  let V := tapeCircuitVerifier (m := m) (h := N*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length N t)
  let circuit := fun _ : RandTape rr => cubeCircuit (primeCubeGrid qword.length k hcap) hH mv lit pol
  exact ⟨hcurve R lit pol,fun slot => sourceComposedQuestionProgram_correct C scale u z floor c₀ c₁ t ρ
    source (List.ofFn R) qword V (cubeBlockProjection tag) circuit s hqconfig hmword (hsample R) (hcurve R lit pol) slot⟩

end PCP.HarshaSudan.BinaryPolynomial
