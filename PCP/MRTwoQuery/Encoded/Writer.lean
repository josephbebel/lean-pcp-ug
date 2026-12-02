import PCP.MRTwoQuery.Encoded.Alphabet
import PCP.EncodedLabelCover.Succinct.Verifier

/-! # Frontier writer for succinct two-query projection games -/

namespace PCP.MRTwoQuery
open UniqueGames.DKKMS
attribute [local irreducible] readerLowerWord readerFieldEquiv


/-- Serialize the two Frontier graph endpoints for one numbered fair tape. -/
def frontierReaderEndpointRow (scale count : List Bool → ℕ) (R B : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (p : List Bool × ℕ) : List Bool :=
  let source := p.1
  let tapes := fun s : List Bool => 2^(R s.length)
  let edge := frontierReaderFairContext tapes scale count k
    (source,Cslib.BitString.lowBits (B source.length) p.2)
  Cslib.BitString.lowBits (readerLeftCount (tapes source) (scale source) (count source))
    (edge.2 / readerConstrainedLabelCount (scale source) k) ++
  Cslib.BitString.lowBits (readerPointCount (scale source) (count source))
    (frontierReaderEdgeRightAddress scale count R W k edge)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEndpointRow_runtime_computableInPolyTime
    {scale count arity : List Bool → ℕ} {R B : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierReaderEndpointRow scale count R B W (arity p.1) p)
      (encPair encBits encUnary) encBits := by
  have hx := fst encBits encUnary
  have hcoins := bitsLow
    (hB.comp (length_bits.comp hx)) (unary_to_binary.comp (snd encBits encUnary))
  have hedge := (frontierReaderFairContext_runtime_computableInPolyTime ht hs hc hk).comp (hx.prod hcoins)
  have hl := unary_div' hedge.snd' (readerConstrainedLabelCount_runtime_computableInPolyTime (hs.comp hx) (hk.comp hx))
  have hr := (frontierReaderEdgeRightAddress_runtime_computableInPolyTime hs hc hR hW hk).comp hedge
  have hleft := bitsLow
    ((readerLeftCount_computableInPolyTime hs hc ht).comp hx) (unary_to_binary.comp hl)
  have hright := bitsLow
    ((readerPointCount_computableInPolyTime hs hc).comp hx) (unary_to_binary.comp hr)
  exact (bitsAppend hleft hright).of_enc_eq fun _ => rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEndpointRow_computableInPolyTime
    {scale count : List Bool → ℕ} {R B : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderEndpointRow scale count R B W k)
      (encPair encBits encUnary) encBits :=
  (frontierReaderEndpointRow_runtime_computableInPolyTime hs hc hR hW ht hB (const k)).of_enc_eq
    (fun _ => rfl)

/-- List the frontier endpoints in numeric tape order, retaining parallel edges. -/
def frontierReaderEndpointTable (scale count : List Bool → ℕ) (R B : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool) : List Bool :=
  (List.range (2^(B source.length))).flatMap fun i =>
    frontierReaderEndpointRow scale count R B W k (source,i)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEndpointTable_runtime_computableInPolyTime
    {scale count arity : List Bool → ℕ} {R B : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hfull : ComputableInPolyTime (fun s : List Bool => 2^(B s.length)) encBits encUnary)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime (fun source => frontierReaderEndpointTable scale count R B W (arity source) source) encBits encBits :=
  flatMapToBitsWithInput (f := fun s i => frontierReaderEndpointRow scale count R B W (arity s) (s,i))
    (unary_range' hfull) (frontierReaderEndpointRow_runtime_computableInPolyTime hs hc hR hW ht hB hk)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderEndpointTable_computableInPolyTime
    {scale count : List Bool → ℕ} {R B : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hfull : ComputableInPolyTime (fun s : List Bool => 2^(B s.length)) encBits encUnary) (k : ℕ) :
    ComputableInPolyTime (frontierReaderEndpointTable scale count R B W k) encBits encBits :=
  (frontierReaderEndpointTable_runtime_computableInPolyTime hs hc hR hW ht hB hfull (const k)).of_enc_eq
    (fun _ => rfl)


/-- The succinct reader instance generated by the Frontier verifier. -/
def frontierReaderSuccinctInstance (scale count degree : List Bool → ℕ) (R B : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (code : List Bool → List Bool) (k : ℕ)
    (source : List Bool) : PCP.Succinct.Instance where
  publicInput := source
  leftCount := readerLeftCount (2^(R source.length)) (scale source) (count source)
  rightCount := readerPointCount (scale source) (count source)
  leftWidth := (degree source+1)^4*readerFieldDegree (scale source)
  rightWidth := readerFieldDegree (scale source)
  coinLength := B source.length
  queryTable := frontierReaderEndpointTable scale count R B W k source
  circuit := code source

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderSuccinctInstance_encode_runtime_computableInPolyTime
    {scale count degree arity : List Bool → ℕ} {code : List Bool → List Bool} {R B : ℕ → ℕ}
    {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hfull : ComputableInPolyTime (fun s : List Bool => 2^(B s.length)) encBits encUnary)
    (hcode : ComputableInPolyTime code encBits encBits)
    (hk : ComputableInPolyTime arity encBits encUnary) :
    ComputableInPolyTime
      (fun source => (frontierReaderSuccinctInstance scale count degree R B W code (arity source) source).encode)
      encBits encBits := by
  have hleft := (bitsReplicate true).comp (readerLeftCount_computableInPolyTime hs hc ht)
  have hright := (bitsReplicate true).comp (readerPointCount_computableInPolyTime hs hc)
  have hlw := (bitsReplicate true).comp (readerLeftWidth_computableInPolyTime hs hd)
  have hrw := (bitsReplicate true).comp (readerFieldDegree_computableInPolyTime hs)
  have hcoins := (bitsReplicate true).comp (hB.comp length_bits)
  have hrows := frontierReaderEndpointTable_runtime_computableInPolyTime hs hc hR hW ht hB hfull hk
  let combine := UniqueGames.DKKMS.wirePair_computableInPolyTime
  have body := combine.comp (hrows.prod hcode)
  have coins := combine.comp (hcoins.prod body)
  have rightWidth := combine.comp (hrw.prod coins)
  have leftWidth := combine.comp (hlw.prod rightWidth)
  have rightCount := combine.comp (hright.prod leftWidth)
  have leftCount := combine.comp (hleft.prod rightCount)
  exact of_enc_eq (combine.comp ((id' (encIn := encBits)).prod leftCount)) (fun _ => rfl)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderSuccinctInstance_encode_computableInPolyTime
    {scale count degree : List Bool → ℕ} {code : List Bool → List Bool} {R B : ℕ → ℕ}
    {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits)
    (ht : ComputableInPolyTime (fun s : List Bool => 2^(R s.length)) encBits encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hfull : ComputableInPolyTime (fun s : List Bool => 2^(B s.length)) encBits encUnary)
    (hcode : ComputableInPolyTime code encBits encBits) (k : ℕ) :
    ComputableInPolyTime
      (fun source => (frontierReaderSuccinctInstance scale count degree R B W code k source).encode)
      encBits encBits :=
  (frontierReaderSuccinctInstance_encode_runtime_computableInPolyTime hs hc hd hR hW ht hB hfull hcode (const k)).of_enc_eq
    (fun _ => rfl)

theorem frontierReaderSuccinctInstance_valid (scale count degree : List Bool → ℕ)
    (R B : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
    (code : List Bool → List Bool) (k : ℕ) (source : List Bool) :
    (frontierReaderSuccinctInstance scale count degree R B W code k source).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [frontierReaderSuccinctInstance, readerLeftCount, readerPointCount]
    positivity
  · simp only [frontierReaderSuccinctInstance, readerPointCount]
    positivity
  · simp only [frontierReaderSuccinctInstance, frontierReaderEndpointTable, List.length_flatMap,
      frontierReaderEndpointRow, List.length_append, Cslib.BitString.length_lowBits, List.map_const',
      List.length_range, List.sum_replicate, smul_eq_mul]

theorem frontierReaderEndpointTable_read (scale count : List Bool → ℕ) (R B : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (k : ℕ) (source : List Bool)
    (i : ℕ) (hi : i < 2^(B source.length)) :
    let width := readerLeftCount (2^(R source.length)) (scale source) (count source) +
      readerPointCount (scale source) (count source)
    ((frontierReaderEndpointTable scale count R B W k source).drop (i * width)).take width =
      frontierReaderEndpointRow scale count R B W k (source, i) := by
  let width := readerLeftCount (2^(R source.length)) (scale source) (count source) +
    readerPointCount (scale source) (count source)
  let rows := (List.range (2^(B source.length))).map fun j =>
    frontierReaderEndpointRow scale count R B W k (source, j)
  have hrows : ∀ row ∈ rows, row.length = width := by
    intro row hrow
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow
    simp only [frontierReaderEndpointRow, List.length_append, Cslib.BitString.length_lowBits, width]
  have hread := PCP.Succinct.take_drop_flatten_row width rows hrows i
    (by simpa only [rows, List.length_map, List.length_range] using hi)
  simpa only [rows, frontierReaderEndpointTable, List.flatMap_def,
    List.getElem_map, List.getElem_range] using hread

theorem frontierReaderSuccinctInstance_endpoints (scale count degree : List Bool → ℕ)
    (R B : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
    (code : List Bool → List Bool) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (tape : Fin (B source.length) → Bool) :
    let I := frontierReaderSuccinctInstance scale count degree R B W code k source
    let G := frontierReaderWordGraph W scale count degree R k source hpos (B source.length)
    let i := Turing.MultiTapeTM.ofBits (List.ofFn tape)
    I.leftIndex i = (G.left tape).val ∧ I.rightIndex i = (G.right tape).val := by
  let A := readerLeftCount (2^(R source.length)) (scale source) (count source)
  let N := readerPointCount (scale source) (count source)
  let G := frontierReaderWordGraph W scale count degree R k source hpos (B source.length)
  let a := G.left tape
  let b := G.right tape
  let i := Turing.MultiTapeTM.ofBits (List.ofFn tape)
  let table := frontierReaderEndpointTable scale count R B W k source
  have hi : i < 2^(B source.length) := by
    simpa only [i, List.length_ofFn] using Turing.MultiTapeTM.ofBits_lt_two_pow (List.ofFn tape)
  have hcoins : Cslib.BitString.lowBits (B source.length) i = List.ofFn tape := by
    simpa only [i, List.length_ofFn, Turing.MultiTapeTM.ofBits_eq_lsbValue] using
      Cslib.BitString.lowBits_lsbValue (List.ofFn tape)
  have hrow : (table.drop (i*(A+N))).take (A+N) = Cslib.BitString.lowBits A a.val ++ Cslib.BitString.lowBits N b.val := by
    rw [show (table.drop (i*(A+N))).take (A+N) = _ from
      frontierReaderEndpointTable_read scale count R B W k source i hi]
    simp only [frontierReaderEndpointRow, hcoins]
    rfl
  have htake : (Cslib.BitString.lowBits A a.val ++ Cslib.BitString.lowBits N b.val).take A = Cslib.BitString.lowBits A a.val := by
    simpa only [Cslib.BitString.length_lowBits] using
      List.take_left (l₁ := Cslib.BitString.lowBits A a.val) (l₂ := Cslib.BitString.lowBits N b.val)
  have hdrop : (Cslib.BitString.lowBits A a.val ++ Cslib.BitString.lowBits N b.val).drop A = Cslib.BitString.lowBits N b.val := by
    simpa only [Cslib.BitString.length_lowBits] using
      List.drop_left (l₁ := Cslib.BitString.lowBits A a.val) (l₂ := Cslib.BitString.lowBits N b.val)
  have hleft := congrArg (fun row : List Bool => row.take A) hrow
  simp only [List.take_take, min_eq_left (Nat.le_add_right A N), htake] at hleft
  have hright := congrArg (fun row : List Bool => row.drop A) hrow
  simp only [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, hdrop] at hright
  simp only [PCP.Succinct.Instance.leftIndex, PCP.Succinct.Instance.rightIndex]
  change min (Turing.MultiTapeTM.ofBits ((table.drop (i*(A+N))).take A)) (A-1) = a.val ∧
    min (Turing.MultiTapeTM.ofBits ((table.drop (i*(A+N)+A)).take N)) (N-1) = b.val
  have ha : a.val < A := a.isLt
  have hb : b.val < N := b.isLt
  rw [hleft, hright, Turing.MultiTapeTM.ofBits_lowBits (ha.trans Nat.lt_two_pow_self),
    Turing.MultiTapeTM.ofBits_lowBits (hb.trans Nat.lt_two_pow_self)]
  exact ⟨min_eq_left (by omega), min_eq_left (by omega)⟩

theorem frontierReaderSuccinctInstance_labelInput (scale count degree : List Bool → ℕ)
    (R B : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
    (code : List Bool → List Bool) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (labels : (frontierReaderSuccinctInstance scale count degree R B W code k source).Labeling)
    (tape : Fin (B source.length) → Bool) :
    let G := frontierReaderWordGraph W scale count degree R k source hpos (B source.length)
    (frontierReaderSuccinctInstance scale count degree R B W code k source).labelInput
      (frontierReaderSuccinctInstance_valid scale count degree R B W code k source) labels
      (Turing.MultiTapeTM.ofBits (List.ofFn tape)) =
      wirePair source (wirePair (List.ofFn tape)
        (wirePair (List.ofFn (labels.1 (G.left tape))) (List.ofFn (labels.2 (G.right tape))))) := by
  let I := frontierReaderSuccinctInstance scale count degree R B W code k source
  let hI := frontierReaderSuccinctInstance_valid scale count degree R B W code k source
  let G := frontierReaderWordGraph W scale count degree R k source hpos (B source.length)
  let i := Turing.MultiTapeTM.ofBits (List.ofFn tape)
  have hcoins : Cslib.BitString.lowBits (B source.length) i = List.ofFn tape := by
    simpa only [i, List.length_ofFn, Turing.MultiTapeTM.ofBits_eq_lsbValue] using
      Cslib.BitString.lowBits_lsbValue (List.ofFn tape)
  obtain ⟨hl, hr⟩ :=
    frontierReaderSuccinctInstance_endpoints scale count degree R B W code k source hpos tape
  have hleft : (⟨I.leftIndex i, I.leftIndex_lt hI.1 i⟩ : Fin I.leftCount) = G.left tape :=
    Fin.ext hl
  have hright : (⟨I.rightIndex i, I.rightIndex_lt hI.2.1 i⟩ : Fin I.rightCount) = G.right tape :=
    Fin.ext hr
  change wirePair source (wirePair (Cslib.BitString.lowBits (B source.length) i)
    (wirePair (List.ofFn (labels.1 ⟨I.leftIndex i, _⟩))
      (List.ofFn (labels.2 ⟨I.rightIndex i, _⟩)))) = _
  erw [hcoins, hleft, hright]



end PCP.MRTwoQuery

