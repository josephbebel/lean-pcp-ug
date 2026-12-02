import Hardness.BhangaleKhot.AKS.FrontierWeights
import UniqueGames.DKKMS.Weighted.UnaryVectorWriter

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def frontierTupEntry (L : ℕ) (w : List Bool) (i : ℕ) : ℕ :=
  if i % 2 = 1 then frontierTupv L true w (i / 2) else frontierTupv L false w (i / 2)

theorem frontierTupEntry_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (L : ℕ) {w : X → List Bool} {i : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => frontierTupEntry L (w x) (i x)) enc encUnary := by
  have hq := unary_div' hi (const 2)
  exact ite_decide (unary_eq' (unary_mod' hi (const 2)) (const 1))
    (frontierTupv_computableInPolyTime L true hw hq)
    (frontierTupv_computableInPolyTime L false hw hq)

/-- Encode the AKS tuple for the fixed input alphabet. -/
def frontierAKSCore (p η : ℚ) (L : ℕ) (w : List Bool) : List Bool :=
  let nV := weightedWireSize 0 w * 2 ^ L
  let nC := frontierNCon L w
  wirePair (unary nV)
    (wirePair (writeUnaryVector nV (frontierVmult p L w))
      (wirePair (unary nC) (wirePair (unary 2)
        (wirePair (writeUnaryVector (nC * 2) (frontierTupEntry L w))
          (wirePair (writeUnaryVector (nC * 2) (fun _ => 0))
            (writeUnaryVector nC (frontierCmult p η L w)))))))

theorem frontierAKSCore_computableInPolyTime (p η : ℚ) (L : ℕ) :
    ComputableInPolyTime (frontierAKSCore p η L) encBits encBits := by
  have hV := unary_mul' (weightedWireSize_computableInPolyTime 0) (const (2 ^ L))
  have hC := frontierNCon_computableInPolyTime L
  have h2C := unary_mul' hC (const 2)
  have hw := fst encBits encUnary
  have hi := snd encBits encUnary
  have hv := writeUnaryVector_computableInPolyTime hV (frontierVmult_computableInPolyTime p L hw hi)
  have ht := writeUnaryVector_computableInPolyTime h2C (frontierTupEntry_computableInPolyTime L hw hi)
  have hl := writeUnaryVector_computableInPolyTime h2C (f := fun _ _ => 0) (const 0)
  have hc := writeUnaryVector_computableInPolyTime hC (frontierCmult_computableInPolyTime p η L hw hi)
  have hpair {a b : List Bool → List Bool} (ha : ComputableInPolyTime a encBits encBits)
      (hb : ComputableInPolyTime b encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (a w) (b w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (ha.prod hb)
  exact hpair ((bitsReplicate true).comp hV)
    (hpair hv (hpair ((bitsReplicate true).comp hC)
      (hpair (const (unary 2)) (hpair ht (hpair hl hc)))))

theorem frontierAKSCore_encode (p η : ℚ) (L : ℕ) (Q : MultWeightedGame)
    (hp : 0 ≤ p ∧ p ≤ 1 / 2) (hB : Q.sB = L) :
    frontierAKSCore p η L Q.encode = (aksCore p η L Q hp).encode := by
  have hV : weightedWireSize 0 Q.encode = Q.nA := by
    simp only [weightedWireSize, weightedWireField, Function.iterate_zero_apply,
      MultWeightedGame.encode, wirePairPrefix_wirePair, length_unary]
  have ht (i : Fin (nCon Q L * 2)) :
      frontierTupEntry L Q.encode i.val =
        WeightedTupleInstance.flat (aksCore p η L Q hp).tup i := by
    let c := (finProdFinEquiv.symm i : Fin (nCon Q L) × Fin 2).1
    let j := (finProdFinEquiv.symm i : Fin (nCon Q L) × Fin 2).2
    have hc : i.val / 2 = c.val := rfl
    have hj : i.val % 2 = j.val := rfl
    change _ = tupv Q L c (decide (j.val = 1))
    by_cases h : j.val = 1 <;>
      simp [frontierTupEntry, hc, hj, h, frontierTupv_encode Q L hB]
  simp only [frontierAKSCore, hV, frontierNCon_encode, WeightedTupleInstance.encode]
  rw [writeUnaryVector_eq _ _ (frontierVmult_encode p L Q),
    writeUnaryVector_eq _ _ ht, writeUnaryVector_eq _ _ (frontierCmult_encode p η L Q)]
  rw [writeUnaryVector_eq (v := WeightedTupleInstance.flat (aksCore p η L Q hp).lab)
    _ (fun _ => rfl)]

/-- The total AKS writer with the same shape guard and fallback as `aksMult`. -/
def frontierAKS (p η : ℚ) (L : ℕ) (w : List Bool) : List Bool :=
  if (0 ≤ p ∧ p ≤ 1 / 2) ∧ weightedWireSize 2 w = L ∧ weightedWireSize 3 w = L then
    frontierAKSCore p η L w
  else (WeightedTupleInstance.trivial 2).encode

theorem frontierAKS_computableInPolyTime (p η : ℚ) (L : ℕ) :
    ComputableInPolyTime (frontierAKS p η L) encBits encBits := by
  have hparam : ComputableInPolyTime (fun _ : List Bool => decide (0 ≤ p ∧ p ≤ 1 / 2))
      encBits encBool := const _
  have hA := unary_eq' (weightedWireSize_computableInPolyTime 2) (const L)
  have hB := unary_eq' (weightedWireSize_computableInPolyTime 3) (const L)
  have h := ite (bool_and' hparam (bool_and' hA hB))
    (frontierAKSCore_computableInPolyTime p η L) (const (WeightedTupleInstance.trivial 2).encode)
  exact h.of_enc_eq fun w => by simp [frontierAKS, ← Bool.decide_and]

theorem frontierAKS_encode (p η : ℚ) (L : ℕ) (Q : MultWeightedGame) :
    frontierAKS p η L Q.encode = (aksMult p η L Q).encode := by
  simp only [frontierAKS, weightedWireSize_sA, weightedWireSize_sB, aksMult, AKSShape]
  split_ifs with h
  · exact frontierAKSCore_encode p η L Q h.1 h.2.2
  · rfl

theorem aksMult_computableInPolyTime (p η : ℚ) (L : ℕ) :
    ComputableInPolyTime (aksMult p η L) multWeightedGameEncoding.embedding
      weightedTupleEncoding.embedding := by
  have hin : ComputableInPolyTime MultWeightedGame.encode multWeightedGameEncoding.embedding encBits :=
    (ComputableInPolyTime.id' (encIn := multWeightedGameEncoding.embedding)).of_enc_eq fun _ => rfl
  have h := (frontierAKS_computableInPolyTime p η L).comp hin
  exact h.of_enc_eq fun Q => (frontierAKS_encode p η L Q).symm

end Hardness.BhangaleKhot.Poly.Apps.AKS
