import PCP.MRTwoQuery.Encoded.Repetition
import PCP.MRTwoQuery.Encoded.Grid

/-!
# Frontier source query tables and addresses

The query table lists the verifier's tuples in little-endian tape order. The address reader
selects a query by tape index and slot and provides its grid-point encoding.
-/

namespace PCP.MRTwoQuery

/-- The Frontier verifier's query tuples in little-endian random-tape order. -/
def frontierSourceQueryTable (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
    (source : List Bool) : List (List ℕ) :=
  List.ofFn fun i : Fin (2^(R source.length)) =>
    W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceQueryTable_computableInPolyTime (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (hW : W.PolyTime encBits)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (htapes : ComputableInPolyTime (fun source : List Bool => 2^(R source.length))
      encBits encUnary) :
    ComputableInPolyTime (frontierSourceQueryTable R W) encBits (encList (encList encNat)) := by
  have hs := fst encBits encUnary
  have hi := unary_to_binary.comp (snd encBits encUnary)
  have htape := bitsLow
    (hR.comp (length_bits.comp hs)) hi
  have hentry : ComputableInPolyTime
      (fun p : List Bool × ℕ => W.queries (p.1, Cslib.BitString.lowBits (R p.1.length) p.2))
      (encPair encBits encUnary) (encList encNat) := hW.queries.comp (hs.prod htape)
  apply (mapWithInput (f := fun source i => W.queries (source, Cslib.BitString.lowBits (R source.length) i))
    (unary_range' htapes) hentry).of_enc_eq
  intro source
  rw [frontierSourceQueryTable, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The address selected by a numeric tape index and slot, capped at the proof length. -/
def frontierSourceTupleAddress (R : ℕ → ℕ) (count : List Bool → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (p : List Bool × (ℕ × ℕ)) : ℕ :=
  min (((W.queries (p.1, Cslib.BitString.lowBits (R p.1.length) p.2.1)).getD p.2.2 0)) (count p.1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceTupleAddress_computableInPolyTime (R : ℕ → ℕ) (count : List Bool → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (hW : W.PolyTime encBits)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hcount : ComputableInPolyTime count encBits encUnary) :
    ComputableInPolyTime (frontierSourceTupleAddress R count W)
      (encPair encBits (encPair encUnary encUnary)) encUnary := by
  have hs := fst encBits (encPair encUnary encUnary)
  have hp := snd encBits (encPair encUnary encUnary)
  have hi := unary_to_binary.comp ((fst encUnary encUnary).comp hp)
  have hj := (snd encUnary encUnary).comp hp
  have htape := bitsLow
    (hR.comp (length_bits.comp hs)) hi
  have haddress := listGetDWithInput (hW.queries.comp (hs.prod htape)) hj 0
  apply ((hcount.comp hs).binary_min_unary' haddress).of_enc_eq
  intro p
  simp only [frontierSourceTupleAddress, Function.comp_def, Nat.min_comm]

theorem frontierSourceTupleAddress_eq (R : ℕ → ℕ) (count : List Bool → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (source : List Bool) (i j : ℕ)
    (hj : j < (W.queries (source, Cslib.BitString.lowBits (R source.length) i)).length)
    (hbound : (W.queries (source, Cslib.BitString.lowBits (R source.length) i))[j] < count source) :
    frontierSourceTupleAddress R count W (source,i,j) =
      (W.queries (source, Cslib.BitString.lowBits (R source.length) i))[j] := by
  simp only [frontierSourceTupleAddress, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, Nat.min_eq_left hbound.le]

/-- Read a coordinate of the source-grid point for a Frontier query. -/
def frontierSourceTupleCoordinate (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (p : (List Bool × (ℕ × ℕ)) × ℕ) :
    List Bool :=
  frontierReaderGridCoordinate scale count (p.1.1, frontierSourceTupleAddress R count W p.1, p.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceTupleCoordinate_computableInPolyTime
    {scale count : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hscale : ComputableInPolyTime scale encBits encUnary)
    (hcount : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) :
    ComputableInPolyTime (frontierSourceTupleCoordinate scale count R W)
      (encPair (encPair encBits (encPair encUnary encUnary)) encUnary) encBits := by
  let encQuery := encPair encBits (encPair encUnary encUnary)
  have hq := fst encQuery encUnary
  have hs := (fst encBits (encPair encUnary encUnary)).comp hq
  have ha := (frontierSourceTupleAddress_computableInPolyTime R count W hW hR hcount).comp hq
  exact (frontierReaderGridCoordinate_computableInPolyTime hscale hcount).comp
    (hs.prod (ha.prod (snd encQuery encUnary)))

/-- Serialize the grid point addressed by a Frontier query. -/
def frontierSourceTupleGridPoint (scale count : List Bool → ℕ) (R : ℕ → ℕ)
    (W : Cslib.Complexity.PCPVerifier (List Bool)) (p : List Bool × (ℕ × ℕ)) : List Bool :=
  frontierReaderGridPoint scale count (p.1, frontierSourceTupleAddress R count W p)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceTupleGridPoint_computableInPolyTime
    {scale count : List Bool → ℕ} {R : ℕ → ℕ} {W : Cslib.Complexity.PCPVerifier (List Bool)}
    (hscale : ComputableInPolyTime scale encBits encUnary)
    (hcount : ComputableInPolyTime count encBits encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary) (hW : W.PolyTime encBits) :
    ComputableInPolyTime (frontierSourceTupleGridPoint scale count R W)
      (encPair encBits (encPair encUnary encUnary)) encBits :=
  (frontierReaderGridPoint_computableInPolyTime hscale hcount).comp
    ((fst encBits (encPair encUnary encUnary)).prod
      (frontierSourceTupleAddress_computableInPolyTime R count W hW hR hcount))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The Frontier low-error verifier supplies a table and bounded unary addresses
for the same queries. -/
theorem exists_uniform_frontier_lowError_queryTable :
    ∃ (r : ℕ → ℕ) (count : List Bool → ℕ) (coinC N : ℕ) (walkC : ℝ),
      0 < coinC ∧ 0 < walkC ∧ ComputableInPolyTime r encUnary encUnary ∧
      ComputableInPolyTime count encBits encUnary ∧
      (∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∃ (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
          (tuple : (source : List Bool) → Fin (2^(R source.length)) → Fin (16*t) → Fin (count source)),
          0 < t ∧ (t : ℝ) ≤ walkC*Real.log (1/η)+walkC ∧
          ComputableInPolyTime R encUnary encUnary ∧ (∀ n, R n ≤ r n+coinC*t) ∧
          W.PolyTime encBits ∧ W.coins = (fun source => R source.length) ∧
          ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
          ComputableInPolyTime (frontierSourceQueryTable R W) encBits (encList (encList encNat)) ∧
          ComputableInPolyTime (frontierSourceTupleAddress R count W)
            (encPair encBits (encPair encUnary encUnary)) encUnary ∧
          ∀ source : List Bool,
            (∀ tape, (W.queries (source,tape)).length = 16*t) ∧
            (∀ tape i, i ∈ W.queries (source,tape) → i < count source) ∧
            frontierSourceQueryTable R W source =
              List.ofFn (fun i => List.ofFn (fun j => (tuple source i j).val)) ∧
            (∀ i j, frontierSourceTupleAddress R count W (source,i.val,j.val) =
              (tuple source i j).val) ∧
            (∀ proof i, Cslib.Complexity.PCPVerifier.answers proof
              (W.queries (source, Cslib.BitString.lowBits (R source.length) i.val)) =
                List.ofFn (fun j => proof.getD (tuple source i j).val false)) ∧
            (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
              ∃ proof : List Bool, proof.length = count source ∧
                ∀ tape, W.accepts source proof tape = true) ∧
            (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
              Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
                W.accepts source proof (List.ofFn tape) = true) ≤ η) := by
  obtain ⟨r,count,coinC,N,walkC,hcoin,hwalk,hr,hcount,hbudget,hfamily⟩ :=
    exists_uniform_frontier_lowError_source
  have hbase := seedTapeCount_computableInPolyTime r hr ⟨N,hbudget⟩
  refine ⟨r,count,coinC,N,walkC,hcoin,hwalk,hr,hcount,hbudget,?_⟩
  intro η hη hη1
  obtain ⟨t,R,W,ht,htbound,hR,hcoins,hW,hcoinEq,hcorrect⟩ := hfamily η hη hη1
  have htapes : ComputableInPolyTime (fun source : List Bool => 2^(R source.length))
      encBits encUnary := by
    apply binary_to_unary_bounded (binary_two_pow.comp (hR.comp length_bits))
      (unary_mul' (const (2^(coinC*t))) hbase)
    intro source
    calc
      2^(R source.length) ≤ 2^(r source.length+coinC*t) :=
        Nat.pow_le_pow_right (by decide) (hcoins source.length)
      _ = 2^(coinC*t)*2^(r source.length) := by rw [pow_add,Nat.mul_comm]
  let tuple : (source : List Bool) → Fin (2^(R source.length)) → Fin (16*t) → Fin (count source) :=
    fun source i j => ⟨(W.queries (source, Cslib.BitString.lowBits (R source.length) i.val))[j.val]'(by
      rw [(hcorrect source).1]
      exact j.isLt),
      (hcorrect source).2.1 _ _ (List.getElem_mem _)⟩
  refine ⟨t,R,W,tuple,ht,htbound,hR,hcoins,hW,hcoinEq,htapes,
    frontierSourceQueryTable_computableInPolyTime R W hW hR htapes,
    frontierSourceTupleAddress_computableInPolyTime R count W hW hR hcount,?_⟩
  intro source
  refine ⟨(hcorrect source).1,(hcorrect source).2.1,?_,?_,?_,
    (hcorrect source).2.2.1,(hcorrect source).2.2.2⟩
  · unfold frontierSourceQueryTable
    apply congrArg List.ofFn
    funext i
    apply List.ext_getElem
    · simp only [List.length_ofFn,(hcorrect source).1]
    · intro j hj hj'
      simp only [List.getElem_ofFn,tuple]
  · intro i j
    exact frontierSourceTupleAddress_eq R count W source i.val j.val _ (tuple source i j).isLt
  · intro proof i
    unfold Cslib.Complexity.PCPVerifier.answers
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn,(hcorrect source).1]
    · intro j hj hj'
      simp only [List.getElem_map,List.getElem_ofFn,tuple]

end PCP.MRTwoQuery

