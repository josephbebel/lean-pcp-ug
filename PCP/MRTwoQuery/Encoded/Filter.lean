import PCP.MRTwoQuery.Encoded.Verdict

/-! # Frontier reader filter -/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- Read the source-verifier bits from the left label's values at the tuple nodes. -/
def frontierReaderLabelTupleBits (scale degree : List Bool → ℕ) (k : ℕ)
    (p : List Bool × List Bool) : List Bool :=
  let w := readerFieldDegree (scale p.1)
  let zero := List.replicate w false
  let one := ([true] ++ zero).take w
  (List.range k).map fun j =>
    decide (frontierReaderLabelEval scale degree
      (p.1,Cslib.BitString.lowBits w j ++ one ++ zero ++ zero,p.2) = one)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLabelTupleBits_runtime_computableInPolyTime {scale degree arity : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      frontierReaderLabelTupleBits scale degree (arity p.1) p)
      (encPair encBits encBits) encBits := by
  let input := encPair encBits encBits
  have hp := fst input encUnary
  have hx := (fst encBits encBits).comp hp
  have ha := (snd encBits encBits).comp hp
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hz := (bitsReplicate false).comp hw
  have ho := bitsTakeWithInput (bitsAppend (const [true]) hz) hw
  have hj := bitsLow hw
    (unary_to_binary.comp (snd input encUnary))
  have hpoint := bitsAppend (bitsAppend (bitsAppend hj ho) hz) hz
  have hv := (frontierReaderLabelEval_computableInPolyTime hs hd).comp
    (hx.prod (hpoint.prod ha))
  have htest := ComputableInDegree.eqWords.computableInPolyTime.comp (hv.prod ho)
  let test := fun (p : List Bool × List Bool) (j : ℕ) =>
    let w := readerFieldDegree (scale p.1)
    let zero := List.replicate w false
    let one := ([true] ++ zero).take w
    decide (frontierReaderLabelEval scale degree
      (p.1,Cslib.BitString.lowBits w j ++ one ++ zero ++ zero,p.2) = one)
  have he : ComputableInPolyTime (fun p => test p.1 p.2) (encPair input encUnary) encBool := by
    apply htest.of_enc_eq
    intro p
    rfl
  exact listToBits.comp (mapWithInput (f := test) (unary_range' (hk.comp (fst encBits encBits))) he)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLabelTupleBits_computableInPolyTime {scale degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderLabelTupleBits scale degree k)
      (encPair encBits encBits) encBits :=
  (frontierReaderLabelTupleBits_runtime_computableInPolyTime hs hd (const k)).of_enc_eq
    (fun _ => rfl)

/-- Read the source-verifier bits from the left label stored in a proof. -/
def frontierReaderTupleBits (scale degree : List Bool → ℕ) (k : ℕ)
    (p : List Bool × (ℕ × List Bool)) : List Bool :=
  frontierReaderLabelTupleBits scale degree k (p.1,frontierReaderLeftProof scale degree p)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderTupleBits_runtime_computableInPolyTime {scale degree arity : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) =>
      frontierReaderTupleBits scale degree (arity p.1) p)
      (encPair encBits (encPair encUnary encBits)) encBits :=
  (frontierReaderLabelTupleBits_runtime_computableInPolyTime hs hd hk).comp
    ((fst encBits (encPair encUnary encBits)).prod (frontierReaderLeftProof_computableInPolyTime hs hd))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderTupleBits_computableInPolyTime {scale degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderTupleBits scale degree k)
      (encPair encBits (encPair encUnary encBits)) encBits :=
  (frontierReaderTupleBits_runtime_computableInPolyTime hs hd (const k)).of_enc_eq
    (fun _ => rfl)

theorem frontierReaderTupleBits_reflect (scale count tapes degree : List Bool → ℕ)
    (source proof : List Bool) (k d : ℕ) (hd : (k+1)*d ≤ degree source)
    [DecidableEq (ReaderField (scale source))]
    (a : Section10Left (ReaderField (scale source))
      (readerGridDimension (scale source) (count source)) (tapes source)) :
    frontierReaderTupleBits scale degree k
      (source,((readerLeftNumber (scale source) _ (tapes source)) a).val,proof) =
      List.ofFn (fun j : Fin k => decide (section10Eval
        (fun h : Fin (k+1) => readerFieldDecode (scale source)
          (Cslib.BitString.lowBits (readerFieldDegree (scale source)) h.val))
        (readerProofLeft (scale source) _ (tapes source) k d (degree source) hd proof a).1 j = 1)) := by
  let w := readerFieldDegree (scale source)
  let one := ([true] ++ List.replicate w false).take w
  let left := ((readerLeftNumber (scale source) _ (tapes source)) a).val
  have heq : one = frontierReaderPad (List.replicate w true).length [true] := by
    simp only [one, frontierReaderPad, List.length_replicate]
  have hone : one = readerFieldEncode (scale source) 1 := by
    have hlen : one.length = w := by simp [one, List.length_take]
    have hvalue : readerFieldDecode (scale source) one = 1 := by
      rw [heq, readerFieldDecode]
      rw [frontierReaderPad_decode _ _ (by
        rw [List.length_replicate]
        exact readerFieldDegree_pos (scale source))]
      simp [decode, bit]
      rfl
    rw [← hvalue]
    exact (readerFieldEncode_decode _ _ hlen).symm
  have hinj : Function.Injective (readerFieldEncode (scale source)) := by
    intro x y h
    simpa only [readerFieldDecode_encode] using congrArg (readerFieldDecode (scale source)) h
  apply List.ext_getElem
  · simp [frontierReaderTupleBits, frontierReaderLabelTupleBits]
  · intro j hj hj'
    simp only [frontierReaderTupleBits, frontierReaderLabelTupleBits, List.getElem_map,
      List.getElem_range, List.getElem_ofFn]
    change decide (frontierReaderLeftValue scale degree
      (source,left,Cslib.BitString.lowBits w j ++ one ++ List.replicate w false ++ List.replicate w false,proof) =
      one) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    let slot : Fin k := ⟨j,by simpa using hj'⟩
    have hp := frontierReaderTuplePoint_reflect scale source k slot
    change Cslib.BitString.lowBits w j ++ one ++ List.replicate w false ++ List.replicate w false = _ at hp
    rw [hp, frontierReaderLeftValue_reflect scale count tapes degree source proof k d hd a, hone]
    exact hinj.eq_iff

/-- The geometric edge test and the source verifier's check of the left label's tuple bits. -/
def frontierReaderFilteredVerdict (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ) (k : ℕ)
    (p : List Bool × (ℕ × List Bool)) : Bool :=
  let left := p.2.1 / readerConstrainedLabelCount (scale p.1) k
  let tape := (frontierReaderLeftWord scale count (p.1,left)).1
  let coins := Cslib.BitString.lowBits (R p.1.length) tape
  frontierReaderEdgeVerdict scale count degree R W k p &&
    W.verdict ((p.1,coins),frontierReaderTupleBits scale degree k (p.1,left,p.2.2))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFilteredVerdict_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) =>
      frontierReaderFilteredVerdict W scale count degree R (arity p.1) p)
      (encPair encBits (encPair encUnary encBits)) encBool := by
  have hx := fst encBits (encPair encUnary encBits)
  have hp := snd encBits (encPair encUnary encBits)
  have hi := (fst encUnary encBits).comp hp
  have hb := (snd encUnary encBits).comp hp
  have hleft := unary_div' hi (readerConstrainedLabelCount_runtime_computableInPolyTime (hs.comp hx) (hk.comp hx))
  have htape := ((frontierReaderLeftWord_computableInPolyTime hs hc).comp (hx.prod hleft)).fst'
  have hcoins := bitsLow
    (hR.comp (length_bits.comp hx)) (unary_to_binary.comp htape)
  have htuple := (frontierReaderTupleBits_runtime_computableInPolyTime hs hd hk).comp
    (hx.prod (hleft.prod hb))
  have hsource := hW.verdict.comp ((hx.prod hcoins).prod htuple)
  apply (bool_and' (frontierReaderEdgeVerdict_runtime_computableInPolyTime hs hc hd hR hW ht hk)
    hsource).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFilteredVerdict_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderFilteredVerdict W scale count degree R k)
      (encPair encBits (encPair encUnary encBits)) encBool :=
  (frontierReaderFilteredVerdict_runtime_computableInPolyTime hs hc hd hR hW ht (const k)).of_enc_eq
    (fun _ => rfl)

/-- The Section 10 graph with the Frontier verifier's left-label test. -/
noncomputable def frontierReaderFilteredGraph {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (R : ℕ → ℕ) (source : List Bool) {m k : ℕ}
    (d D : ℕ) (hd : (k+1)*d ≤ D) (scalars : Fin (k+1) → F)
    (points : Fin (2^(R source.length)) → Fin k → (Fin m → F)) :
    ComposableConstraintGraph (section10SigmaA (F := F) k d D hd) (section10Target (F := F)) :=
  { section10ComposableGraph d D hd scalars points with
    sat := fun a label => W.verdict ((source, Cslib.BitString.lowBits (R source.length) a.1.val),
      List.ofFn (fun j : Fin k => decide (section10Eval scalars label.1 j = 1))) = true }

theorem frontierReaderFilteredVerdict_reflect
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (k d : ℕ) (source proof : List Bool) (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (hk : k ≤ 2^(readerFieldDegree (scale source))) (hd : (k+1)*d ≤ degree source)
    (position : Fin (2^(R source.length)) → Fin k → Fin (count source))
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val) =
      List.ofFn (fun h => (position i h).val)) [DecidableEq (ReaderField (scale source))]
    (index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) k)) :
    let scalars := fun j : Fin (k+1) => readerFieldDecode (scale source)
      (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val)
    let points := fun a h => readerGridPoint (scale source) _ (count source) hcap (position a h)
    let e := (readerEdgeNumber (scale source) (readerGridDimension (scale source) (count source))
      (2^(R source.length)) k hk).symm index
    frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true ↔
      (frontierReaderFilteredGraph W R source d (degree source) hd scalars points).SatisfiesEdgeUnder
        (readerProofLeft (scale source) _ (2^(R source.length)) k d (degree source) hd proof)
        (readerProofRight (scale source) _ (2^(R source.length)) (degree source) proof) e := by
  intro scalars points e
  have hg := frontierReaderEdgeVerdict_reflect scale count degree R W k d source proof hb hL hcap
    hk hd position hpositions index
  have hl := readerEdgeLeftIndex_reflect scale count k source hk (2^(R source.length)) index
  have htape : (frontierReaderLeftWord scale count
      (source,index.val / readerConstrainedLabelCount (scale source) k)).1 = e.1.1.1.val := by
    rw [hl, frontierReaderLeftWord_reflect scale count source (2^(R source.length))
      ((readerLeftNumber (scale source) _ (2^(R source.length))) e.1.1)]
    simp only [Equiv.symm_apply_apply]
  simp only [frontierReaderFilteredVerdict,Bool.and_eq_true,hg,htape]
  rw [hl,frontierReaderTupleBits_reflect scale count
    (fun s => 2^(R s.length)) degree source proof k d hd]
  simp only [ComposableConstraintGraph.SatisfiesEdgeUnder,ComposableConstraintGraph.SatisfiesEdge,
    frontierReaderFilteredGraph,section10ComposableGraph,true_and]
  exact and_comm


theorem frontierReaderFilteredVerdict_eventProb (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (k d : ℕ) (source proof : List Bool) (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (hk : k ≤ 2^(readerFieldDegree (scale source))) (hd : (k+1)*d ≤ degree source)
    (position : Fin (2^(R source.length)) → Fin k → Fin (count source))
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)=
      List.ofFn (fun h => (position i h).val)) [DecidableEq (ReaderField (scale source))] :
    Probability.eventProb (fun index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) k) =>
      frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true) =
      Probability.eventProb (fun e => (frontierReaderFilteredGraph W R source d (degree source) hd
        (fun j : Fin (k+1) => readerFieldDecode (scale source) (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
        (fun a h => readerGridPoint (scale source) _ (count source) hcap (position a h))).SatisfiesEdgeUnder
          (readerProofLeft (scale source) _ (2^(R source.length)) k d (degree source) hd proof)
          (readerProofRight (scale source) _ (2^(R source.length)) (degree source) proof) e) := by
  apply Probability.eventProb_equiv
    (readerEdgeNumber (scale source) (readerGridDimension (scale source) (count source)) (2^(R source.length)) k hk).symm
  intro index
  exact frontierReaderFilteredVerdict_reflect W scale count degree R k d source proof hb hL hcap hk hd position hpositions index

/-- Every pair of left and right assignments of the filtered graph is realized by one raw proof
of the exact length: each numbered edge passes the encoded verdict iff the assignments satisfy
the corresponding edge. -/
theorem frontierReaderFilteredProof_represent (W : Cslib.Complexity.PCPVerifier (List Bool))
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (k d : ℕ) (source : List Bool) (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (hk : k ≤ 2^(readerFieldDegree (scale source))) (hd : (k+1)*d ≤ degree source)
    (position : Fin (2^(R source.length)) → Fin k → Fin (count source))
    (hpositions : ∀ i, W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)=
      List.ofFn (fun h => (position i h).val)) [DecidableEq (ReaderField (scale source))]
    (left : Section10Left (ReaderField (scale source)) (readerGridDimension (scale source) (count source)) (2^(R source.length)) →
      (section10SigmaA (F := ReaderField (scale source)) k d (degree source) hd).Decoded)
    (right : (Fin (readerGridDimension (scale source) (count source)) → ReaderField (scale source)) →
      (section10Target (F := ReaderField (scale source))).Decoded) :
    ∃ proof : List Bool, proof.length=readerProofLength scale count (fun source => 2^(R source.length)) degree source ∧
      ∀ index : Fin (readerEdgeCount (2^(R source.length)) (scale source) (count source) k),
        frontierReaderFilteredVerdict W scale count degree R k (source,index.val,proof) = true ↔
          (frontierReaderFilteredGraph W R source d (degree source) hd
            (fun j : Fin (k+1) => readerFieldDecode (scale source) (Cslib.BitString.lowBits (readerFieldDegree (scale source)) j.val))
            (fun a h => readerGridPoint (scale source) _ (count source) hcap (position a h))).SatisfiesEdgeUnder left right
              ((readerEdgeNumber (scale source) (readerGridDimension (scale source) (count source)) (2^(R source.length)) k hk).symm index) := by
  obtain ⟨proof,hlen,hleft,hright⟩ := readerProof_represent (scale source)
    (readerGridDimension (scale source) (count source)) (2^(R source.length)) k d (degree source) hd left right
  refine ⟨proof,?_,?_⟩
  · simpa only [readerProofLength,readerLeftCount,readerPointCount] using hlen
  · intro index
    have h := frontierReaderFilteredVerdict_reflect W scale count degree R k d source proof hb hL hcap hk hd position hpositions index
    rw [hleft,hright] at h
    exact h

end PCP.MRTwoQuery
