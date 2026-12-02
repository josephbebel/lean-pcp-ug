import PCP.MRTwoQuery.Encoded.Coins

/-! # Frontier two-block queries and verdicts -/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
attribute [local irreducible] readerLowerWord readerFieldEquiv


/-- Offsets and widths of the two Frontier proof-block queries. -/
def frontierReaderBlockQueries (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (p : List Bool × ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  let width := readerFieldDegree (scale p.1)
  let leftWidth := (degree p.1+1)^4*width
  let leftCount := readerLeftCount (2^(R p.1.length)) (scale p.1) (count p.1)
  let left := p.2 / readerConstrainedLabelCount (scale p.1) k
  let right := frontierReaderEdgeRightAddress scale count R W k p
  ((left*leftWidth,leftWidth),(leftCount*leftWidth+right*width,width))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderBlockQueries_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
      frontierReaderBlockQueries scale count degree R W (arity p.1) p)
      (encPair encBits encUnary) (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) := by
  have hx := fst encBits encUnary
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hwidth := readerLeftWidth_computableInPolyTime (hs.comp hx) (hd.comp hx)
  have hsize := readerLeftCount_computableInPolyTime (hs.comp hx) (hc.comp hx) (ht.comp hx)
  have hleft := unary_div' (snd encBits encUnary)
    (readerConstrainedLabelCount_runtime_computableInPolyTime (hs.comp hx) (hk.comp hx))
  have hright := frontierReaderEdgeRightAddress_runtime_computableInPolyTime hs hc hR hW hk
  exact ((unary_mul' hleft hwidth).prod hwidth).prod
    ((unary_add' (unary_mul' hsize hwidth) (unary_mul' hright hw)).prod hw)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderBlockQueries_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderBlockQueries scale count degree R W k)
      (encPair encBits encUnary) (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
  (frontierReaderBlockQueries_runtime_computableInPolyTime hs hc hd hR hW ht (const k)).of_enc_eq
    (fun _ => rfl)


/-- Check a numbered edge from its two supplied proof blocks. -/
def frontierReaderBlockVerdict (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (p : (List Bool × ℕ) × (List Bool × List Bool)) : Bool :=
  let source := p.1.1
  let c := readerConstrainedLabelCount (scale source) k
  let label := frontierReaderLabelWord scale k (source,p.1.2%c)
  let tape := (frontierReaderLeftWord scale count (source,p.1.2/c)).1
  let width := readerFieldDegree (scale source)
  let right := (p.2.2 ++ List.replicate width false).take width
  decide (frontierReaderLabelEval scale degree (source,label,p.2.1) = right) &&
    W.verdict ((source,Cslib.BitString.lowBits (R source.length) tape),
      frontierReaderLabelTupleBits scale degree k (source,p.2.1))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderBlockVerdict_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × (List Bool × List Bool) =>
      frontierReaderBlockVerdict W scale count degree R (arity p.1.1) p)
      (encPair (encPair encBits encUnary) (encPair encBits encBits)) encBool := by
  let edge := encPair encBits encUnary
  let answers := encPair encBits encBits
  have he := fst edge answers
  have ha := snd edge answers
  have hx := (fst encBits encUnary).comp he
  have hi := (snd encBits encUnary).comp he
  have hl := (fst encBits encBits).comp ha
  have hr := (snd encBits encBits).comp ha
  have hn := readerConstrainedLabelCount_runtime_computableInPolyTime (hs.comp hx) (hk.comp hx)
  have hlabel := (frontierReaderLabelWord_runtime_computableInPolyTime hs hk).comp (hx.prod (unary_mod' hi hn))
  have ht := ((frontierReaderLeftWord_computableInPolyTime hs hc).comp
    (hx.prod (unary_div' hi hn))).fst'
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hright := bitsTakeWithInput (bitsAppend hr ((bitsReplicate false).comp hw)) hw
  have hv := (frontierReaderLabelEval_computableInPolyTime hs hd).comp (hx.prod (hlabel.prod hl))
  have heq := ComputableInDegree.eqWords.computableInPolyTime.comp (hv.prod hright)
  have hcoins := bitsLow
    (hR.comp (length_bits.comp hx)) (unary_to_binary.comp ht)
  have htuple := (frontierReaderLabelTupleBits_runtime_computableInPolyTime hs hd hk).comp (hx.prod hl)
  apply (bool_and' heq (hW.verdict.comp ((hx.prod hcoins).prod htuple))).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderBlockVerdict_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) (k : ℕ) :
    ComputableInPolyTime (frontierReaderBlockVerdict W scale count degree R k)
      (encPair (encPair encBits encUnary) (encPair encBits encBits)) encBool :=
  (frontierReaderBlockVerdict_runtime_computableInPolyTime hs hc hd hR hW (const k)).of_enc_eq
    (fun _ => rfl)

theorem frontierReaderFilteredVerdict_blocks (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (source proof : List Bool) (index : ℕ) :
    let q := frontierReaderBlockQueries scale count degree R W k (source,index)
    frontierReaderFilteredVerdict W scale count degree R k (source,index,proof) =
      frontierReaderBlockVerdict W scale count degree R k ((source,index),
        (proof.drop q.1.1).take q.1.2,(proof.drop q.2.1).take q.2.2) := by
  rfl


/-- The sampled edge context shared by the Frontier query and verdict algorithms. -/
def frontierReaderFairContext (tapes scale count : List Bool → ℕ) (k : ℕ)
    (p : List Bool × List Bool) : List Bool × ℕ :=
  (p.1,frontierReaderEdgeSampleIndex tapes scale count k
    (p.1,p.2.take (readerEdgeTapeLength tapes scale count k p.1)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFairContext_runtime_computableInPolyTime {tapes scale count arity : List Bool → ℕ}
    (ht : ComputableInPolyTime tapes encBits encUnary)
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      frontierReaderFairContext tapes scale count (arity p.1) p)
      (encPair encBits encBits) (encPair encBits encUnary) := by
  have hx := fst encBits encBits
  have hw := binary_clog_two.comp (unary_to_binary.comp
    (unary_max' ((readerEdgeCount_runtime_computableInPolyTime ht hs hc hk).comp hx) (const 1)))
  have hc' := bitsTakeWithInput (snd encBits encBits) hw
  apply (hx.prod ((frontierReaderEdgeSampleIndex_runtime_computableInPolyTime ht hs hc hk).comp
    (hx.prod hc'))).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFairContext_computableInPolyTime {tapes scale count : List Bool → ℕ}
    (ht : ComputableInPolyTime tapes encBits encUnary)
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderFairContext tapes scale count k)
      (encPair encBits encBits) (encPair encBits encUnary) :=
  (frontierReaderFairContext_runtime_computableInPolyTime ht hs hc (const k)).of_enc_eq
    (fun _ => rfl)

/-- Read the two specified intervals, truncating at the end of the proof. -/
def frontierReaderBlockAnswers (q : (ℕ × ℕ) × (ℕ × ℕ)) (proof : List Bool) :
    List Bool × List Bool :=
  ((proof.drop q.1.1).take q.1.2,(proof.drop q.2.1).take q.2.2)

theorem frontierReaderBlockQueries_bounds
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool) (index : ℕ)
    (hi : index < readerEdgeCount (2^(R source.length)) (scale source) (count source) k) :
    let q := frontierReaderBlockQueries scale count degree R W k (source,index)
    0 < q.1.2 ∧ 0 < q.2.2 ∧ q.1.1+q.1.2 ≤ q.2.1 ∧
      q.2.1+q.2.2 ≤ readerProofLength scale count (fun s => 2^(R s.length)) degree source := by
  let c := readerConstrainedLabelCount (scale source) k
  let leftCount := readerLeftCount (2^(R source.length)) (scale source) (count source)
  let width := readerFieldDegree (scale source)
  let leftWidth := (degree source+1)^4*width
  let right := frontierReaderEdgeRightAddress scale count R W k (source,index)
  change index < leftCount*c at hi
  have hc : 0 < c := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hi)
  have hl : index/c < leftCount := (Nat.div_lt_iff_lt_mul hc).mpr (by simpa only [Nat.mul_comm] using hi)
  have hw : 0 < width := readerFieldDegree_pos _
  have hr : right < readerPointCount (scale source) (count source) := by
    let left := frontierReaderLeftWord scale count (source,index/c)
    let label := frontierReaderLabelWord scale k (source,index%c)
    change frontierReaderPointAddress scale count (source,
      frontierReaderManifold scale count R W k (source,left.1,label,left.2)) < _
    exact frontierReaderPointAddress_lt scale count source _
  change 0 < leftWidth ∧ 0 < width ∧ index/c*leftWidth+leftWidth ≤ leftCount*leftWidth+right*width ∧
    leftCount*leftWidth+right*width+width ≤
      leftCount*leftWidth+readerPointCount (scale source) (count source)*width
  refine ⟨Nat.mul_pos (pow_pos (by omega) _) hw,hw,?_,?_⟩
  · have h := Nat.mul_le_mul_right leftWidth (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at h
    exact h.trans (Nat.le_add_right _ _)
  · have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at h
    omega

theorem frontierReaderFairContext_index_lt (tapes scale count : List Bool → ℕ)
    (k : ℕ) (source coins : List Bool)
    (hpos : 0 < readerEdgeCount (tapes source) (scale source) (count source) k) :
    (frontierReaderFairContext tapes scale count k (source,coins)).2 <
      readerEdgeCount (tapes source) (scale source) (count source) k := by
  simp only [frontierReaderFairContext,frontierReaderEdgeSampleIndex,max_eq_left (Nat.succ_le_of_lt hpos)]
  exact Nat.mod_lt _ hpos

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The Frontier two-block reader with length-only logarithmic randomness. -/
theorem exists_uniform_frontier_twoBlockReader (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ (B : ℕ → ℕ) (C : ℝ) (length : List Bool → ℕ)
      (context : List Bool × List Bool → List Bool × ℕ)
      (queries : List Bool × List Bool → (ℕ × ℕ) × (ℕ × ℕ))
      (verdict : (List Bool × ℕ) × (List Bool × List Bool) → Bool),
      0<C ∧ (∀ n : ℕ, (B n:ℝ) ≤ C*PCP.logInputSize n) ∧
      ComputableInPolyTime B encUnary encUnary ∧ ComputableInPolyTime length encBits encUnary ∧
      ComputableInPolyTime context (encPair encBits encBits) (encPair encBits encUnary) ∧
      ComputableInPolyTime queries (encPair encBits encBits)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) ∧
      ComputableInPolyTime verdict (encPair (encPair encBits encUnary) (encPair encBits encBits)) encBool ∧
      ∀ source : List Bool,
        (∀ coins, let q := queries (source,coins)
          0 < q.1.2 ∧ 0 < q.2.2 ∧ q.1.1+q.1.2 ≤ q.2.1 ∧ q.2.1+q.2.2 ≤ length source) ∧
        (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
          ∃ proof : List Bool, proof.length = length source ∧ ∀ tape : Fin (B source.length) → Bool,
            verdict (context (source,List.ofFn tape),
              frontierReaderBlockAnswers (queries (source,List.ofFn tape)) proof) = true) ∧
        (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
          Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
            verdict (context (source,List.ofFn tape),
              frontierReaderBlockAnswers (queries (source,List.ofFn tape)) proof) = true) ≤ ε) := by
  classical
  obtain ⟨count,t,R,W,margin,B,C,hc,_,hR,hW,ht,hB,_,hC,hlog,hreader⟩ :=
    exists_uniform_frontier_logReader ε hε hε1
  let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
  let degree := fun source => (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  let tapes := fun source : List Bool => 2^(R source.length)
  let context := frontierReaderFairContext tapes scale count (16*t)
  let queries := frontierReaderBlockQueries scale count degree R W (16*t) ∘ context
  let verdict := frontierReaderBlockVerdict W scale count degree R (16*t)
  obtain ⟨hs,hd,_,hlen,_,hsource⟩ := hreader
  have hcontext := frontierReaderFairContext_computableInPolyTime ht hs hc (16*t)
  refine ⟨B,C,readerProofLength scale count tapes degree,context,queries,verdict,hC,hlog,hB,hlen,
    hcontext,(frontierReaderBlockQueries_computableInPolyTime hs hc hd hR hW ht (16*t)).comp hcontext,
    frontierReaderBlockVerdict_computableInPolyTime hs hc hd hR hW (16*t),?_⟩
  intro source
  obtain ⟨hpos,hyes,hno⟩ := hsource source
  have hrun (coins proof : List Bool) :
      verdict (context (source,coins),frontierReaderBlockAnswers (queries (source,coins)) proof) =
        frontierReaderFairVerdict W scale count degree R (16*t) (source,coins,proof) := by
    exact (frontierReaderFilteredVerdict_blocks W scale count degree R (16*t) source proof
      (context (source,coins)).2).symm
  refine ⟨?_,?_,?_⟩
  · intro coins
    have hi := frontierReaderFairContext_index_lt tapes scale count (16*t) source coins hpos
    exact frontierReaderBlockQueries_bounds scale count degree R W (16*t) source _ hi
  · intro hsat
    obtain ⟨proof,hproof,hall⟩ := hyes hsat
    exact ⟨proof,hproof,fun tape => (hrun _ _).trans (hall tape)⟩
  · intro hnot proof
    simp_rw [hrun]
    exact hno hnot proof

end PCP.MRTwoQuery

