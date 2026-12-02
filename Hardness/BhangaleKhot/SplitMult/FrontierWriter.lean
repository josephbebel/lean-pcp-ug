import Hardness.BhangaleKhot.SplitMult.FrontierTable
import UniqueGames.DKKMS.Weighted.UnaryVectorWriter

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS Apps.AKS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

def frontierSplitLeft (w : List Bool) (k : ℕ) : ℕ :=
  let sA := weightedWireSize 2 w
  copyIdx sA (unaryVectorEntry (weightedWireField 5 w) (baseOf sA k)) (xOf sA k) (bOf k)

def frontierSplitRight (w : List Bool) (k : ℕ) : ℕ :=
  unaryVectorEntry (weightedWireField 6 w) (baseOf (weightedWireSize 2 w) k)

def frontierSplitMult (w : List Bool) (k : ℕ) : ℕ :=
  let sA := weightedWireSize 2 w
  let e := baseOf sA k
  if frontierSep w e (xOf sA k) then unaryVectorEntry (weightedWireField 7 w) e else 0

theorem frontierSplitLeft_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {k : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => frontierSplitLeft (w x) (k x)) enc encUnary := by
  obtain ⟨he, hx⟩ := splitCopyIndices_computableInPolyTime hw hk
  have hwidth := unary_mul' (const 2) ((weightedWireSize_computableInPolyTime 2).comp hw)
  have ha := unaryVectorEntry_computableInPolyTime ((weightedWireField_computableInPolyTime 5).comp hw) he
  have hb := unary_mod' hk (const 2)
  have h := unary_add' (unary_add' (unary_mul' ha hwidth) (unary_mul' (const 2) hx)) hb
  exact h.of_enc_eq fun x => by
    unfold frontierSplitLeft copyIdx bOf
    have hr : k x % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h₁ : k x % 2 = 1
    · simp [h₁]
    · have h₀ : k x % 2 = 0 := by omega
      simp [h₀]

theorem frontierSplitRight_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {k : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => frontierSplitRight (w x) (k x)) enc encUnary :=
  unaryVectorEntry_computableInPolyTime ((weightedWireField_computableInPolyTime 6).comp hw)
    (splitCopyIndices_computableInPolyTime hw hk).1

theorem frontierSplitMult_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {k : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => frontierSplitMult (w x) (k x)) enc encUnary := by
  obtain ⟨he, hx⟩ := splitCopyIndices_computableInPolyTime hw hk
  exact ite (frontierSep_computableInPolyTime hw he hx)
    (unaryVectorEntry_computableInPolyTime ((weightedWireField_computableInPolyTime 7).comp hw) he)
    (const 0)

theorem frontierSplitLeft_encode (Q : MultWeightedGame) (k : Fin (nE' Q)) :
    frontierSplitLeft Q.encode k.val = leftIdx' Q k := by
  have he : baseOf Q.sA k.val = (edgeOf Q k).val := rfl
  have hf : weightedWireField 5 Q.encode = unaryVec Q.leftIdx := weightedWireField_endpoint Q false
  simp only [frontierSplitLeft, weightedWireSize_sA, he, hf, unaryVectorEntry_unaryVec, leftIdx']

theorem frontierSplitRight_encode (Q : MultWeightedGame) (k : Fin (nE' Q)) :
    frontierSplitRight Q.encode k.val = rightIdx' Q k := by
  have he : baseOf Q.sA k.val = (edgeOf Q k).val := rfl
  have hf : weightedWireField 6 Q.encode = unaryVec Q.rightIdx := weightedWireField_endpoint Q true
  simp only [frontierSplitRight, weightedWireSize_sA, he, hf, unaryVectorEntry_unaryVec, rightIdx']

theorem frontierSplitMult_encode (Q : MultWeightedGame) (k : Fin (nE' Q)) :
    frontierSplitMult Q.encode k.val = mult' Q k := by
  have he : baseOf Q.sA k.val = (edgeOf Q k).val := rfl
  simp only [frontierSplitMult, weightedWireSize_sA, he, weightedWireField_mult,
    unaryVectorEntry_unaryVec, frontierSep_encode, mult']
  split <;> simp_all

def frontierSplitNE (w : List Bool) : ℕ := weightedWireSize 4 w * (2 * weightedWireSize 2 w)

theorem frontierSplitNE_computableInPolyTime :
    ComputableInPolyTime frontierSplitNE encBits encUnary :=
  unary_mul' (weightedWireSize_computableInPolyTime 4)
    (unary_mul' (const 2) (weightedWireSize_computableInPolyTime 2))

theorem frontierSplitNE_encode (Q : MultWeightedGame) : frontierSplitNE Q.encode = nE' Q := by
  have hE : weightedWireSize 4 Q.encode = Q.nE := by
    simp only [weightedWireSize, weightedWireField_nE, length_unary]
  simp only [frontierSplitNE, weightedWireSize_sA, hE, nE']

def frontierSplitTotal (w : List Bool) : ℕ :=
  ∑ k ∈ Finset.range (frontierSplitNE w), frontierSplitMult w k

theorem frontierSplitTotal_computableInPolyTime :
    ComputableInPolyTime frontierSplitTotal encBits encUnary :=
  sumRange_computableInPolyTime frontierSplitNE_computableInPolyTime
    (frontierSplitMult_computableInPolyTime (fst encBits encUnary) (snd encBits encUnary))

theorem frontierSplitTotal_encode (Q : MultWeightedGame) :
    frontierSplitTotal Q.encode = ∑ k, mult' Q k := by
  rw [frontierSplitTotal, frontierSplitNE_encode, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => frontierSplitMult_encode Q k

def frontierSplitTable (w : List Bool) : List Bool :=
  let s := weightedWireSize 3 w
  let block := s * s
  (List.range (frontierSplitNE w * block)).map fun t =>
    frontierSplitAcc w (t / block) (t % block / s) (t % block % s)

theorem frontierSplitTable_computableInPolyTime :
    ComputableInPolyTime frontierSplitTable encBits encBits := by
  have hs := weightedWireSize_computableInPolyTime 3
  have hblock := unary_mul' hs hs
  unfold frontierSplitTable
  apply mapToBitsWithInput (range.comp (unary_mul' frontierSplitNE_computableInPolyTime hblock))
  have hw := fst encBits encUnary
  have ht := snd encBits encUnary
  have hrem := unary_mod' ht (hblock.comp hw)
  exact frontierSplitAcc_computableInPolyTime hw (unary_div' ht (hblock.comp hw))
    (unary_div' hrem (hs.comp hw)) (unary_mod' hrem (hs.comp hw))

theorem frontierSplitTable_encode (Q : MultWeightedGame) (h : 0 < ∑ k, mult' Q k) :
    frontierSplitTable Q.encode = (splitCore Q h).accBits := by
  simp only [frontierSplitTable, weightedWireSize_sB, frontierSplitNE_encode,
    MultWeightedGame.accBits, splitCore]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro t ht ht'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    let k : Fin (nE' Q * (Q.sB * Q.sB)) := ⟨t, by simpa using ht'⟩
    let e := (finProdFinEquiv.symm k).1
    let ij : Fin Q.sB × Fin Q.sB := finProdFinEquiv.symm (finProdFinEquiv.symm k).2
    exact frontierSplitAcc_encode Q e ij.1 ij.2

def frontierSplitCore (w : List Bool) : List Bool :=
  let nA := weightedWireSize 0 w * (2 * weightedWireSize 2 w)
  let nB := weightedWireSize 1 w
  let s := weightedWireSize 3 w
  let nE := frontierSplitNE w
  wirePair (unary nA) (wirePair (unary nB) (wirePair (unary s) (wirePair (unary s)
    (wirePair (unary nE) (wirePair (writeUnaryVector nE (frontierSplitLeft w))
      (wirePair (writeUnaryVector nE (frontierSplitRight w))
        (wirePair (writeUnaryVector nE (frontierSplitMult w)) (frontierSplitTable w))))))))

theorem frontierSplitCore_computableInPolyTime :
    ComputableInPolyTime frontierSplitCore encBits encBits := by
  have hA := unary_mul' (weightedWireSize_computableInPolyTime 0)
    (unary_mul' (const 2) (weightedWireSize_computableInPolyTime 2))
  have hn := frontierSplitNE_computableInPolyTime
  have hw := fst encBits encUnary
  have hk := snd encBits encUnary
  have hl := writeUnaryVector_computableInPolyTime hn (frontierSplitLeft_computableInPolyTime hw hk)
  have hr := writeUnaryVector_computableInPolyTime hn (frontierSplitRight_computableInPolyTime hw hk)
  have hm := writeUnaryVector_computableInPolyTime hn (frontierSplitMult_computableInPolyTime hw hk)
  have hs := (bitsReplicate true).comp (weightedWireSize_computableInPolyTime 3)
  have hp {a b : List Bool → List Bool} (ha : ComputableInPolyTime a encBits encBits)
      (hb : ComputableInPolyTime b encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (a w) (b w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (ha.prod hb)
  exact hp ((bitsReplicate true).comp hA)
    (hp ((bitsReplicate true).comp (weightedWireSize_computableInPolyTime 1))
      (hp hs (hp hs (hp ((bitsReplicate true).comp hn)
        (hp hl (hp hr (hp hm frontierSplitTable_computableInPolyTime)))))))

theorem frontierSplitCore_encode (Q : MultWeightedGame) (h : 0 < ∑ k, mult' Q k) :
    frontierSplitCore Q.encode = (splitCore Q h).encode := by
  have hA : weightedWireSize 0 Q.encode = Q.nA := by
    simp only [weightedWireSize, weightedWireField, Function.iterate_zero_apply,
      MultWeightedGame.encode, wirePairPrefix_wirePair, length_unary]
  have hB : weightedWireSize 1 Q.encode = Q.nB := by
    simp only [weightedWireSize, weightedWireField, Function.iterate_succ_apply,
      Function.iterate_zero_apply, MultWeightedGame.encode, wirePairSuffix_wirePair,
      wirePairPrefix_wirePair, length_unary]
  simp only [frontierSplitCore, hA, hB, weightedWireSize_sA, weightedWireSize_sB,
    frontierSplitNE_encode, frontierSplitTable_encode Q h]
  conv_rhs => unfold MultWeightedGame.encode
  rw [writeUnaryVector_eq _ _ (frontierSplitLeft_encode Q),
    writeUnaryVector_eq _ _ (frontierSplitRight_encode Q),
    writeUnaryVector_eq _ _ (frontierSplitMult_encode Q)]
  rfl

/-- The complete split writer, including the existing fallback for zero total multiplicity. -/
def frontierSplit (w : List Bool) : List Bool :=
  if 0 < frontierSplitTotal w then frontierSplitCore w else fallbackGame.encode

theorem frontierSplit_computableInPolyTime :
    ComputableInPolyTime frontierSplit encBits encBits :=
  ite_decide (unary_lt' (const 0) frontierSplitTotal_computableInPolyTime)
    frontierSplitCore_computableInPolyTime (const fallbackGame.encode)

theorem frontierSplit_encode (Q : MultWeightedGame) :
    frontierSplit Q.encode = (bkSplitMult Q).encode := by
  simp only [frontierSplit, frontierSplitTotal_encode, bkSplitMult]
  split_ifs with h
  · exact frontierSplitCore_encode Q h
  · rfl

theorem computableInPolyTime_of_wireMap {α β : Type}
    (E : α ↪ List Bool) (F : β ↪ List Bool) (f : α → β) {write : List Bool → List Bool}
    (hw : ComputableInPolyTime write encBits encBits) (he : ∀ x, F (f x) = write (E x)) :
    ComputableInPolyTime f E F := by
  have hin : ComputableInPolyTime E E encBits :=
    (ComputableInPolyTime.id' (encIn := E)).of_enc_eq fun _ => rfl
  exact (hw.comp hin).of_enc_eq he

theorem bkSplitMult_computableInPolyTime :
    ComputableInPolyTime bkSplitMult multWeightedGameEncoding.embedding
      multWeightedGameEncoding.embedding :=
  computableInPolyTime_of_wireMap multWeightedGameEncoding.embedding
    multWeightedGameEncoding.embedding bkSplitMult frontierSplit_computableInPolyTime
    (fun Q => (frontierSplit_encode Q).symm)

end Hardness.BhangaleKhot.Poly
