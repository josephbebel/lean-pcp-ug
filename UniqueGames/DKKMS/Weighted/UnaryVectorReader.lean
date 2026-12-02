import UniqueGames.DKKMS.Weighted.Encoding
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace UniqueGames.DKKMS

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- Each unary block in the paired vector doubles its entries and adds a two-bit delimiter. -/
theorem unaryVec_length_eq_sum {n : ℕ} (v : Fin n → ℕ) :
    (unaryVec v).length = 2 * (∑ i, v i) + 2 * n := by
  induction n with
  | zero => simp [unaryVec]
  | succ n ih =>
    simp only [unaryVec, wirePair_length, length_unary, Fin.sum_univ_succ, ih]
    omega

/-- The sum of the unary entries, recovered from the serialized block length. -/
def multiplicitySum (n : ℕ) (w : List Bool) : ℕ := w.length / 2 - n

theorem multiplicitySum_unaryVec {n : ℕ} (v : Fin n → ℕ) :
    multiplicitySum n (unaryVec v) = ∑ i, v i := by
  unfold multiplicitySum
  rw [unaryVec_length_eq_sum]
  omega

theorem multiplicitySum_computableInPolyTime {n : List Bool → ℕ} {w : List Bool → List Bool}
    (hn : ComputableInPolyTime n encBits encUnary)
    (hw : ComputableInPolyTime w encBits encBits) :
    ComputableInPolyTime (fun x => multiplicitySum (n x) (w x)) encBits encUnary :=
  unary_sub' (unary_div' (Decoder.unary.computableInPolyTime.comp hw) (const 2)) hn

theorem unaryVectorSuffix_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {i : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => wirePairSuffix^[i x] (w x)) enc encBits :=
  iterate_of_bounded_growth hi hw wirePairSuffix_computableInPolyTime
    (growth := 0) (fun w => by simpa using wirePairSuffix_length_le w)

/-- Read one entry of a vector written as nested pairs of unary blocks. -/
def unaryVectorEntry (w : List Bool) (i : ℕ) : ℕ :=
  (wirePairPrefix (wirePairSuffix^[i] w)).length

theorem unaryVectorEntry_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {i : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => unaryVectorEntry (w x) (i x)) enc encUnary :=
  Decoder.unary.computableInPolyTime.comp
    (wirePairPrefix_computableInPolyTime.comp (unaryVectorSuffix_computableInPolyTime hw hi))

namespace MultWeightedGame

/-- Read the right vertex count from the second unary field. -/
def encodedRightVertexCount (w : List Bool) : ℕ := unaryVectorEntry w 1

@[simp] theorem encodedRightVertexCount_encode (Q : MultWeightedGame) :
    encodedRightVertexCount Q.encode = Q.nB := by
  simp [encodedRightVertexCount, encode, unaryVectorEntry, Function.iterate_succ_apply', unary]

theorem encodedRightVertexCount_computableInPolyTime :
    ComputableInPolyTime encodedRightVertexCount encBits encUnary :=
  unaryVectorEntry_computableInPolyTime id' (const 1)

/-- Read the left alphabet size from the third unary field of the weighted-game encoding. -/
def encodedLeftAlphabetSize (w : List Bool) : ℕ :=
  unaryVectorEntry w 2

theorem encodedLeftAlphabetSize_encode (Q : MultWeightedGame) :
    encodedLeftAlphabetSize Q.encode = Q.sA := by
  simp [encodedLeftAlphabetSize, encode, unaryVectorEntry, Function.iterate_succ_apply',
    unary]

theorem encodedLeftAlphabetSize_computableInPolyTime :
    ComputableInPolyTime encodedLeftAlphabetSize encBits encUnary :=
  unaryVectorEntry_computableInPolyTime id' (const 2)

/-- The encoded left alphabet fits the fixed bound used in the graph reduction. -/
def encodedLeftAlphabetFits (K : ℕ) (w : List Bool) : Bool :=
  decide (encodedLeftAlphabetSize w ≤ K)

@[simp] theorem encodedLeftAlphabetFits_encode (K : ℕ) (Q : MultWeightedGame) :
    encodedLeftAlphabetFits K Q.encode = decide (Q.sA ≤ K) := by
  simp [encodedLeftAlphabetFits, encodedLeftAlphabetSize_encode]

theorem encodedLeftAlphabetFits_computableInPolyTime (K : ℕ) :
    ComputableInPolyTime (encodedLeftAlphabetFits K) encBits encBool :=
  unary_le' encodedLeftAlphabetSize_computableInPolyTime (const K)

end MultWeightedGame

theorem unaryVectorEntry_unaryVec {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    unaryVectorEntry (unaryVec v) i.val = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unaryVectorEntry, unaryVec]
    · simpa [unaryVectorEntry, unaryVec, Function.iterate_succ_apply] using
        ih (fun j => v j.succ) j

namespace MultWeightedGame

/-- Read an entry from one of the weighted game's three unary edge vectors. -/
def encodedEdgeField (field : ℕ) (w : List Bool) (i : ℕ) : ℕ :=
  unaryVectorEntry (wirePairPrefix (wirePairSuffix^[field] w)) i

theorem encodedEdgeField_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (field : ℕ) {w : A → List Bool} {i : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => encodedEdgeField field (w a) (i a)) input encUnary :=
  unaryVectorEntry_computableInPolyTime
    (wirePairPrefix_computableInPolyTime.comp (unaryVectorSuffix_computableInPolyTime hw (const field))) hi

@[simp] theorem encodedEdgeField_left_encode (Q : MultWeightedGame) (i : Fin Q.nE) :
    encodedEdgeField 5 Q.encode i = Q.leftIdx i := by
  simpa only [encodedEdgeField, encode, Function.iterate_succ_apply', Function.iterate_zero_apply,
    wirePairSuffix_wirePair, wirePairPrefix_wirePair] using
    unaryVectorEntry_unaryVec Q.leftIdx i

@[simp] theorem encodedEdgeField_right_encode (Q : MultWeightedGame) (i : Fin Q.nE) :
    encodedEdgeField 6 Q.encode i = Q.rightIdx i := by
  simpa only [encodedEdgeField, encode, Function.iterate_succ_apply', Function.iterate_zero_apply,
    wirePairSuffix_wirePair, wirePairPrefix_wirePair] using
    unaryVectorEntry_unaryVec Q.rightIdx i

@[simp] theorem encodedEdgeField_mult_encode (Q : MultWeightedGame) (i : Fin Q.nE) :
    encodedEdgeField 7 Q.encode i = Q.mult i := by
  simpa only [encodedEdgeField, encode, Function.iterate_succ_apply', Function.iterate_zero_apply,
    wirePairSuffix_wirePair, wirePairPrefix_wirePair] using
    unaryVectorEntry_unaryVec Q.mult i

end MultWeightedGame

/-- Recover a prefix sum from the number of bits removed by peeling the prefix. -/
def unaryVectorPrefixSum (w : List Bool) (i : ℕ) : ℕ :=
  (w.length - (wirePairSuffix^[i] w).length) / 2 - i

theorem unaryVectorPrefixSum_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {i : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => unaryVectorPrefixSum (w x) (i x)) enc encUnary := by
  have hlen : ComputableInPolyTime List.length encBits encUnary :=
    Decoder.unary.computableInPolyTime
  exact unary_sub'
    (unary_div' (unary_sub' (hlen.comp hw)
      (hlen.comp (unaryVectorSuffix_computableInPolyTime hw hi))) (const 2)) hi

theorem unaryVec_length_peel {n : ℕ} (v : Fin n → ℕ) (i : ℕ) (hi : i ≤ n) :
    (unaryVec v).length = (wirePairSuffix^[i] (unaryVec v)).length +
      2 * (∑ j ∈ Finset.range i, if h : j < n then v ⟨j, h⟩ else 0) + 2 * i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
      have htail := ih (fun j => v j.succ) i (by omega)
      have hsum :
          (∑ j ∈ Finset.range i, if h : j + 1 < n + 1 then v ⟨j + 1, h⟩ else 0) =
          ∑ j ∈ Finset.range i, if h : j < n then v (⟨j, h⟩ : Fin n).succ else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j < n <;> simp [h]
      simp only [unaryVec, wirePair_length, length_unary, Function.iterate_succ_apply,
        wirePairSuffix_wirePair, Finset.sum_range_succ']
      rw [hsum]
      simp only [Nat.zero_lt_succ, dite_true]
      change _ = _ + 2 * (_ + v 0) + _
      omega

theorem unaryVectorPrefixSum_unaryVec {n : ℕ} (v : Fin n → ℕ) (i : ℕ) (hi : i ≤ n) :
    unaryVectorPrefixSum (unaryVec v) i =
      ∑ j ∈ Finset.range i, if h : j < n then v ⟨j, h⟩ else 0 := by
  have hlen := unaryVec_length_peel v i hi
  unfold unaryVectorPrefixSum
  omega

/-- Sum a polynomial number of polynomially bounded unary terms. -/
theorem sumRange_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {n : X → ℕ} {f : X → ℕ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2)
      (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun x => ∑ i ∈ Finset.range (n x), f x i) enc encUnary := by
  have h := Decoder.unary.computableInPolyTime.comp
    (flatMapToBitsWithInput (f := fun x i => List.replicate (f x i) true)
      (range.comp hn) ((bitsReplicate true).comp hf))
  apply h.of_enc_eq
  intro x
  have hlength (k : ℕ) :
      ((List.range k).flatMap fun i => List.replicate (f x i) true).length =
        ∑ i ∈ Finset.range k, f x i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
      simp
  exact congrArg encUnary (hlength (n x)).symm

end UniqueGames.DKKMS
