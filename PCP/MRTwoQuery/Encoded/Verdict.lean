import PCP.MRTwoQuery.Encoded.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-! # Frontier reader verdict -/

namespace PCP.MRTwoQuery
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- Test the left polynomial value against the right field word of a numbered edge. -/
def frontierReaderEdgeVerdict (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ)
    (p : List Bool × (ℕ × List Bool)) : Bool :=
  let left := p.2.1 / readerConstrainedLabelCount (scale p.1) k
  let label := frontierReaderLabelWord scale k
    (p.1,p.2.1 % readerConstrainedLabelCount (scale p.1) k)
  let right := frontierReaderEdgeRightAddress scale count R W k (p.1,p.2.1)
  decide (frontierReaderLeftValue scale degree (p.1,left,label,p.2.2) =
    frontierReaderRightProof scale count (fun s => 2^(R s.length)) degree (p.1,right,p.2.2))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEdgeVerdict_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) =>
      frontierReaderEdgeVerdict scale count degree R W (arity p.1) p)
      (encPair encBits (encPair encUnary encBits)) encBool := by
  have hx := fst encBits (encPair encUnary encBits)
  have hp := snd encBits (encPair encUnary encBits)
  have hi := (fst encUnary encBits).comp hp
  have hb := (snd encUnary encBits).comp hp
  have hn := readerConstrainedLabelCount_runtime_computableInPolyTime (hs.comp hx) (hk.comp hx)
  have hl := unary_div' hi hn
  have hlabel := (frontierReaderLabelWord_runtime_computableInPolyTime hs hk).comp
    (hx.prod (unary_mod' hi hn))
  have hr := (frontierReaderEdgeRightAddress_runtime_computableInPolyTime hs hc hR hW hk).comp (hx.prod hi)
  have hleft := (frontierReaderLeftValue_computableInPolyTime hs hd).comp
    (hx.prod (hl.prod (hlabel.prod hb)))
  have hright := (frontierReaderRightProof_computableInPolyTime hs hc ht hd).comp
    (hx.prod (hr.prod hb))
  apply (ComputableInDegree.eqWords.computableInPolyTime.comp (hleft.prod hright)).of_enc_eq
  intro p
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEdgeVerdict_computableInPolyTime
    {scale count degree : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderEdgeVerdict scale count degree R W k)
      (encPair encBits (encPair encUnary encBits)) encBool :=
  (frontierReaderEdgeVerdict_runtime_computableInPolyTime hs hc hd hR hW ht (const k)).of_enc_eq
    (fun _ => rfl)


theorem frontierReaderEdgeVerdict_reflect
    (scale count degree : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool))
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
    frontierReaderEdgeVerdict scale count degree R W k (source,index.val,proof) = true ↔
      (section10ComposableGraph d (degree source) hd scalars points).SatisfiesEdgeUnder
        (readerProofLeft (scale source) _ (2^(R source.length)) k d (degree source) hd proof)
        (readerProofRight (scale source) _ (2^(R source.length)) (degree source) proof) e := by
  intro scalars points e
  let outer : Fin (readerLeftCount (2^(R source.length)) (scale source) (count source)) ×
      Fin (readerConstrainedLabelCount (scale source) k) := finProdFinEquiv.symm index
  have hl := readerEdgeLeftIndex_reflect scale count k source hk (2^(R source.length)) index
  have hr := frontierReaderEdgeRightAddress_reflect scale count R W k source hb hL hcap
    hk position hpositions index
  simp only [frontierReaderEdgeVerdict,decide_eq_true_eq]
  rw [hl,hr]
  change frontierReaderLeftValue scale degree (source,_,
    frontierReaderLabelWord scale k (source,outer.2.val),proof) =
    _ ↔ _
  rw [frontierReaderLabelWord_reflect scale k source hk]
  rw [frontierReaderLeftValue_reflect scale count (fun source => 2^(R source.length)) degree source proof k d hd,
    frontierReaderRightProof_reflect scale count (fun source => 2^(R source.length)) degree source proof]
  have hinj : Function.Injective (readerFieldEncode (scale source)) := by
    intro a b he
    simpa only [readerFieldDecode_encode] using congrArg (readerFieldDecode (scale source)) he
  erw [hinj.eq_iff]
  simp only [ComposableConstraintGraph.SatisfiesEdgeUnder,ComposableConstraintGraph.SatisfiesEdge,
    section10ComposableGraph,true_and,section10Proj,fieldValue_decoded_eq_iff_value]
  rfl


end PCP.MRTwoQuery
