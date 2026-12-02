import PCP.MRTwoQuery.Encoded.Blocks

/-! # Frontier projection alphabets and word graphs -/

namespace PCP.MRTwoQuery
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- The Frontier projection emits a success tag and the predicted right word. -/
def frontierReaderProjection (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let source := p.1.1
  let c := readerConstrainedLabelCount (scale source) k
  let label := frontierReaderLabelWord scale k (source,p.1.2%c)
  let tape := (frontierReaderLeftWord scale count (source,p.1.2/c)).1
  if W.verdict ((source,Cslib.BitString.lowBits (R source.length) tape),
      frontierReaderLabelTupleBits scale degree k (source,p.2)) then
    true :: frontierReaderLabelEval scale degree (source,label,p.2)
  else [false]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderProjection_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) (k : ℕ) :
    ComputableInPolyTime (frontierReaderProjection W scale count degree R k)
      (encPair (encPair encBits encUnary) encBits) encBits := by
  let edge := encPair encBits encUnary
  have he := fst edge encBits
  have hl := snd edge encBits
  have hx := (fst encBits encUnary).comp he
  have hi := (snd encBits encUnary).comp he
  have hn := readerConstrainedLabelCount_computableInPolyTime (hs.comp hx) k
  have hlabel := (frontierReaderLabelWord_computableInPolyTime hs k).comp (hx.prod (unary_mod' hi hn))
  have ht := ((frontierReaderLeftWord_computableInPolyTime hs hc).comp
    (hx.prod (unary_div' hi hn))).fst'
  have hv := (frontierReaderLabelEval_computableInPolyTime hs hd).comp (hx.prod (hlabel.prod hl))
  have hcoins := bitsLow
    (hR.comp (length_bits.comp hx)) (unary_to_binary.comp ht)
  have htuple := (frontierReaderLabelTupleBits_computableInPolyTime hs hd k).comp (hx.prod hl)
  have htest := hW.verdict.comp ((hx.prod hcoins).prod htuple)
  apply (ite' htest (bitsAppend (const [true]) hv) (const [false])).of_enc_eq
  intro p
  rfl

theorem frontierReaderProjection_spec (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source left right : List Bool) (index : ℕ)
    (hr : right.length = readerFieldDegree (scale source)) :
    frontierReaderProjection W scale count degree R k ((source,index),left) = true :: right ↔
      frontierReaderBlockVerdict W scale count degree R k ((source,index),left,right) = true := by
  have hpad : (right ++ List.replicate (readerFieldDegree (scale source)) false).take
      (readerFieldDegree (scale source)) = right := by rw [← hr,List.take_append_length]
  simp only [frontierReaderProjection,frontierReaderBlockVerdict,hpad,Bool.and_eq_true,
    decide_eq_true_eq]
  split <;> simp_all


theorem frontierReaderEdgeRightAddress_lt (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool) (index : ℕ) :
    frontierReaderEdgeRightAddress scale count R W k (source,index) <
      readerPointCount (scale source) (count source) := by
  unfold frontierReaderEdgeRightAddress frontierReaderManifoldAddress
  exact frontierReaderPointAddress_lt scale count source _

/-- Interpret a tagged projection as a partial map on fixed-width labels. -/
def frontierReaderWordProjection (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source : List Bool) (index : ℕ)
    (left : Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool) :
    Option (Fin (readerFieldDegree (scale source)) → Bool) :=
  let output := frontierReaderProjection W scale count degree R k ((source,index),List.ofFn left)
  if output.headD false = true ∧ output.tail.length = readerFieldDegree (scale source) then
    some (Cslib.BitString.ofList (readerFieldDegree (scale source)) output.tail)
  else none

theorem frontierReaderWordProjection_iff (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source : List Bool) (index : ℕ)
    (left : Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
    (right : Fin (readerFieldDegree (scale source)) → Bool) :
    frontierReaderWordProjection W scale count degree R k source index left = some right ↔
      frontierReaderBlockVerdict W scale count degree R k
        ((source,index),List.ofFn left,List.ofFn right) = true := by
  rw [← frontierReaderProjection_spec _ _ _ _ _ _ _ _ _ _ List.length_ofFn]
  suffices ∀ word : List Bool,
      (if word.headD false = true ∧ word.tail.length = readerFieldDegree (scale source) then
        some (Cslib.BitString.ofList (readerFieldDegree (scale source)) word.tail) else none) = some right ↔
      word = true :: List.ofFn right by
    exact this _
  intro word
  constructor
  · intro h
    split at h
    · rename_i hw
      have hh := congrArg List.ofFn (Option.some.inj h)
      rw [Cslib.BitString.ofFn_ofList hw.2] at hh
      cases word with
      | nil => simp at hw
      | cons hd tl =>
        have hh' : hd = true := hw.1
        exact congrArg₂ List.cons hh' hh
    · contradiction
  · intro h
    subst word
    rw [if_pos (show (true :: List.ofFn right).headD false = true ∧
      (true :: List.ofFn right).tail.length = readerFieldDegree (scale source) from
        ⟨rfl,List.length_ofFn⟩)]
    apply congrArg some
    apply List.ofFn_injective
    exact Cslib.BitString.ofFn_ofList List.length_ofFn

/-- The Frontier word graph samples edges using the same context as the reader. -/
def frontierReaderWordGraph (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k) (coins : ℕ) :
    PCP.ProjectionLabelCoverMultigraph
      (Fin (readerLeftCount (2^(R source.length)) (scale source) (count source)))
      (Fin (readerPointCount (scale source) (count source))) (Fin coins → Bool)
      (Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
      (Fin (readerFieldDegree (scale source)) → Bool) where
  left tape := by
    let index := (frontierReaderFairContext (fun s => 2^(R s.length)) scale count k
      (source,List.ofFn tape)).2
    let c := readerConstrainedLabelCount (scale source) k
    have hi := frontierReaderFairContext_index_lt (fun s => 2^(R s.length)) scale count k
      source (List.ofFn tape) hpos
    have hc : 0 < c := Nat.pos_of_mul_pos_left hpos
    exact ⟨index/c,(Nat.div_lt_iff_lt_mul hc).mpr (by
      exact hi)⟩
  right tape := ⟨frontierReaderEdgeRightAddress scale count R W k
    (frontierReaderFairContext (fun s => 2^(R s.length)) scale count k (source,List.ofFn tape)),
    frontierReaderEdgeRightAddress_lt scale count R W k source _⟩
  project tape label := frontierReaderWordProjection W scale count degree R k source
    (frontierReaderFairContext (fun s => 2^(R s.length)) scale count k (source,List.ofFn tape)).2 label
  edge_nonempty := inferInstance

theorem frontierReaderWordGraph_satisfies_iff
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (scale count degree : List Bool → ℕ)
    (R : ℕ → ℕ) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (coins : ℕ)
    (left : Fin (readerLeftCount (2^(R source.length)) (scale source) (count source)) →
      Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
    (right : Fin (readerPointCount (scale source) (count source)) →
      Fin (readerFieldDegree (scale source)) → Bool) (tape : Fin coins → Bool) :
    let G := frontierReaderWordGraph W scale count degree R k source hpos coins
    G.SatisfiesEdge (left,right) tape ↔
      frontierReaderBlockVerdict W scale count degree R k
        (frontierReaderFairContext (fun s => 2^(R s.length)) scale count k (source,List.ofFn tape),
          List.ofFn (left (G.left tape)),List.ofFn (right (G.right tape))) = true := by
  exact frontierReaderWordProjection_iff W scale count degree R k source _ _ _


theorem frontierReaderWordTables_represent (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (coins : ℕ)
    (left : Fin (readerLeftCount (2^(R source.length)) (scale source) (count source)) →
      Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
    (right : Fin (readerPointCount (scale source) (count source)) →
      Fin (readerFieldDegree (scale source)) → Bool) :
    let G := frontierReaderWordGraph W scale count degree R k source hpos coins
    ∃ proof : List Bool, proof.length = readerProofLength scale count (fun s => 2^(R s.length)) degree source ∧
      ∀ tape : Fin coins → Bool,
        let ctx := frontierReaderFairContext (fun s => 2^(R s.length)) scale count k (source,List.ofFn tape)
        frontierReaderBlockAnswers (frontierReaderBlockQueries scale count degree R W k ctx) proof =
          (List.ofFn (left (G.left tape)),List.ofFn (right (G.right tape))) := by
  intro G
  let A := readerLeftCount (2^(R source.length)) (scale source) (count source)
  let B := readerPointCount (scale source) (count source)
  let width := readerFieldDegree (scale source)
  let leftWidth := (degree source+1)^4*width
  let leftWords := fun i => List.ofFn (left i)
  let rightWords := fun i => List.ofFn (right i)
  let proof := (List.ofFn leftWords).flatten ++ (List.ofFn rightWords).flatten
  obtain ⟨hlen,hl,hr⟩ := PCP.Succinct.wordTables_reads A B leftWidth width leftWords rightWords
    (fun _ => List.length_ofFn) (fun _ => List.length_ofFn)
  refine ⟨proof,hlen,?_⟩
  intro tape ctx
  change ((proof.drop ((G.left tape).val*leftWidth)).take leftWidth,
    (proof.drop (A*leftWidth+(G.right tape).val*width)).take width) = _
  rw [hl (G.left tape),hr (G.right tape)]

theorem frontierReaderWordTables_decode (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (coins : ℕ) (proof : List Bool)
    (hlen : proof.length = readerProofLength scale count (fun s => 2^(R s.length)) degree source) :
    let G := frontierReaderWordGraph W scale count degree R k source hpos coins
    ∃ (left : Fin (readerLeftCount (2^(R source.length)) (scale source) (count source)) →
        Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
      (right : Fin (readerPointCount (scale source) (count source)) →
        Fin (readerFieldDegree (scale source)) → Bool),
      ∀ tape : Fin coins → Bool,
        let ctx := frontierReaderFairContext (fun s => 2^(R s.length)) scale count k (source,List.ofFn tape)
        frontierReaderBlockAnswers (frontierReaderBlockQueries scale count degree R W k ctx) proof =
          (List.ofFn (left (G.left tape)),List.ofFn (right (G.right tape))) := by
  intro G
  let A := readerLeftCount (2^(R source.length)) (scale source) (count source)
  let B := readerPointCount (scale source) (count source)
  let width := readerFieldDegree (scale source)
  let leftWidth := (degree source+1)^4*width
  change proof.length = A*leftWidth+B*width at hlen
  have hread {offset w : ℕ} (h : offset+w ≤ proof.length) :
      ((proof.drop offset).take w).length = w := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  let left := fun i : Fin A =>
    Cslib.BitString.ofList leftWidth ((proof.drop (i.val*leftWidth)).take leftWidth)
  let right := fun i : Fin B =>
    Cslib.BitString.ofList width ((proof.drop (A*leftWidth+i.val*width)).take width)
  refine ⟨left,right,?_⟩
  intro tape ctx
  change ((proof.drop ((G.left tape).val*leftWidth)).take leftWidth,
    (proof.drop (A*leftWidth+(G.right tape).val*width)).take width) = _
  have hleft (i : Fin A) : ((proof.drop (i.val*leftWidth)).take leftWidth).length = leftWidth := by
    apply hread
    have hi := Nat.mul_le_mul_right leftWidth (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    omega
  have hright (i : Fin B) :
      ((proof.drop (A*leftWidth+i.val*width)).take width).length = width := by
    apply hread
    have hi := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    omega
  exact congrArg₂ Prod.mk
    (Cslib.BitString.ofFn_ofList (hleft (G.left tape))).symm
    (Cslib.BitString.ofFn_ofList (hright (G.right tape))).symm

theorem frontierReaderWordGraph_correct (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (coins : ℕ) (ε : ℝ) :
    let G := frontierReaderWordGraph W scale count degree R k source hpos coins
    ((∃ proof : List Bool,
      proof.length = readerProofLength scale count (fun s => 2^(R s.length)) degree source ∧
      ∀ tape : Fin coins → Bool,
        frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) = true) →
      G.CompletelySatisfiable) ∧
    ((∀ proof : List Bool, Probability.eventProb (fun tape : Fin coins → Bool =>
      frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) = true) ≤ ε) →
      G.ValueAtMost ε) := by
  classical
  let G := frontierReaderWordGraph W scale count degree R k source hpos coins
  let context := frontierReaderFairContext (fun s => 2^(R s.length)) scale count k
  let queries := frontierReaderBlockQueries scale count degree R W k
  have hrun (tape : Fin coins → Bool) (proof : List Bool) :
      frontierReaderFairVerdict W scale count degree R k (source,List.ofFn tape,proof) =
        frontierReaderBlockVerdict W scale count degree R k
          (context (source,List.ofFn tape),
            frontierReaderBlockAnswers (queries (context (source,List.ofFn tape))) proof) :=
    frontierReaderFilteredVerdict_blocks W scale count degree R k source proof
      (context (source,List.ofFn tape)).2
  refine ⟨?_,?_⟩
  · rintro ⟨proof,hlen,hall⟩
    obtain ⟨left,right,hread⟩ := frontierReaderWordTables_decode W scale count degree R k
      source hpos coins proof hlen
    refine ⟨(left,right),fun tape => ?_⟩
    apply (frontierReaderWordGraph_satisfies_iff W scale count degree R k source hpos
      coins left right tape).mpr
    have hh := hall tape
    rw [hrun,hread tape] at hh
    exact hh
  · intro hno
    rintro ⟨left,right⟩
    obtain ⟨proof,_,hread⟩ := frontierReaderWordTables_represent W scale count degree R k
      source hpos coins left right
    have heq : (fun tape : Fin coins → Bool => G.SatisfiesEdge (left,right) tape) =
        (fun tape => frontierReaderFairVerdict W scale count degree R k
          (source,List.ofFn tape,proof) = true) := by
      funext tape
      apply propext
      rw [hrun,hread tape]
      exact frontierReaderWordGraph_satisfies_iff W scale count degree R k source hpos
        coins left right tape
    change G.satFrac (left,right) ≤ ε
    unfold PCP.ProjectionLabelCoverMultigraph.satFrac
    rw [← Probability.eventProb_eq_filterCard_div]
    exact (congrArg Probability.eventProb heq).le.trans (hno proof)

open Turing.MultiTapeTM in
/-- The uniform Frontier projection graph preserves the reader's completeness and soundness. -/
theorem exists_uniform_frontier_wordProjectionReader (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ (count : List Bool → ℕ) (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
      (margin : ℕ) (B : ℕ → ℕ) (C : ℝ),
      ComputableInPolyTime count encBits encUnary ∧ 0<t ∧ ComputableInPolyTime R encUnary encUnary ∧
      W.PolyTime encBits ∧ ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
      ComputableInPolyTime B encUnary encUnary ∧
      ComputableInPolyTime (fun source : List Bool => 2^(B source.length)) encBits encUnary ∧ 0<C ∧
      (∀ n : ℕ, (B n:ℝ) ≤ C*PCP.logInputSize n) ∧
      (let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
       let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
       ComputableInPolyTime scale encBits encUnary ∧ ComputableInPolyTime degree encBits encUnary ∧
       ComputableInPolyTime (readerProofLength scale count (fun source => 2^(R source.length)) degree) encBits encUnary ∧
       ComputableInPolyTime (frontierReaderFairContext (fun source => 2^(R source.length)) scale count (16*t))
         (encPair encBits encBits) (encPair encBits encUnary) ∧
       ComputableInPolyTime (frontierReaderBlockQueries scale count degree R W (16*t))
         (encPair encBits encUnary) (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) ∧
       ComputableInPolyTime (frontierReaderProjection W scale count degree R (16*t))
         (encPair (encPair encBits encUnary) encBits) encBits ∧
       ∀ (source : List Bool) ,
         ∃ hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) (16*t),
           let G := frontierReaderWordGraph W scale count degree R (16*t) source hpos (B source.length)
           (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage → G.CompletelySatisfiable) ∧
           (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → G.ValueAtMost ε)) := by
  classical
  obtain ⟨count,t,R,W,margin,B,C,hcount,ht,hR,hW,htapes,hB,hfull,hC,hlog,hreader⟩ :=
    exists_uniform_frontier_logReader ε hε hε1
  let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
  let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  obtain ⟨hs,hd,_,hlength,_,hsource⟩ := hreader
  refine ⟨count,t,R,W,margin,B,C,hcount,ht,hR,hW,htapes,hB,hfull,hC,hlog,hs,hd,hlength,
    frontierReaderFairContext_computableInPolyTime htapes hs hcount (16*t),
    frontierReaderBlockQueries_computableInPolyTime hs hcount hd hR hW htapes (16*t),
    frontierReaderProjection_computableInPolyTime hs hcount hd hR hW (16*t),?_⟩
  intro source
  obtain ⟨hpos,hyes,hno⟩ := hsource source
  obtain ⟨hcomplete, hsound⟩ := frontierReaderWordGraph_correct W scale count degree R
    (16*t) source hpos (B source.length) ε
  exact ⟨hpos, fun h => hcomplete (hyes h), fun h => hsound (hno h)⟩

end PCP.MRTwoQuery

