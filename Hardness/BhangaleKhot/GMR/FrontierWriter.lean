import Hardness.BhangaleKhot.GMR.FrontierVertices
import Hardness.BhangaleKhot.SplitMult.FrontierWriter

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

variable (C : Consts)

def frontierMASCore (w : List Bool) : List Bool :=
  let nv := weightedWireSize 1 w * C.m ^ C.L
  let nc := frontierNC C w
  wirePair (unary nv) (wirePair (writeUnaryVector nv fun _ => 1)
    (wirePair (unary nc) (wirePair (unary 2)
      (wirePair (writeUnaryVector (nc * 2) fun t => frontierMASVertex C w (t / 2) (t % 2))
        (wirePair (writeUnaryVector (nc * 2) fun _ => 0)
          (writeUnaryVector nc (frontierCMult C w)))))))

theorem frontierMASCore_computableInPolyTime :
    ComputableInPolyTime (frontierMASCore C) encBits encBits := by
  have hv := unary_mul' (weightedWireSize_computableInPolyTime 1) (const (C.m ^ C.L))
  have hc := frontierNC_computableInPolyTime C
  have ht := unary_mul' hc (const 2)
  have hw := fst encBits encUnary
  have hi := snd encBits encUnary
  have htuple := writeUnaryVector_computableInPolyTime
    (f := fun w t => frontierMASVertex C w (t / 2) (t % 2)) ht
    (frontierMASVertex_computableInPolyTime C hw (unary_div' hi (const 2)) (unary_mod' hi (const 2)))
  have hm := writeUnaryVector_computableInPolyTime hc (frontierCMult_computableInPolyTime C hw hi)
  have hp {a b : List Bool → List Bool} (ha : ComputableInPolyTime a encBits encBits)
      (hb : ComputableInPolyTime b encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (a w) (b w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (ha.prod hb)
  exact hp ((bitsReplicate true).comp hv) (hp (writeUnaryVector_computableInPolyTime hv (const 1))
    (hp ((bitsReplicate true).comp hc) (hp (const (unary 2))
      (hp htuple (hp (writeUnaryVector_computableInPolyTime ht (const 0)) hm)))))

theorem frontierMASCore_encode (Q : MultWeightedGame)
    (h : 0 < ∑ c : Fin (nCN C Q), cmultN C Q c) :
    frontierMASCore C Q.encode = (core C Q h).encode := by
  have hB : weightedWireSize 1 Q.encode = Q.nB := by
    simp [weightedWireSize, weightedWireField, MultWeightedGame.encode]
  simp only [frontierMASCore, hB, frontierNC_encode]
  have htuple : ∀ t : Fin (nCN C Q * 2),
      frontierMASVertex C Q.encode (t.val / 2) (t.val % 2) = WeightedTupleInstance.flat (core C Q h).tup t :=
    fun t => frontierMASVertex_encode C Q (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  rw [writeUnaryVector_eq (fun t => frontierMASVertex C Q.encode (t / 2) (t % 2)) _ htuple,
    writeUnaryVector_eq (frontierCMult C Q.encode) _ (frontierCMult_encode C Q),
    writeUnaryVector_eq _ (fun _ : Fin (Q.nB * C.m ^ C.L) => 1) (fun _ => rfl),
    writeUnaryVector_eq _ (fun _ : Fin (nCN C Q * 2) => 0) (fun _ => rfl)]
  rfl

def frontierMASTotal (w : List Bool) : ℕ :=
  ∑ c ∈ Finset.range (frontierNC C w), frontierCMult C w c

theorem frontierMASTotal_computableInPolyTime :
    ComputableInPolyTime (frontierMASTotal C) encBits encUnary :=
  sumRange_computableInPolyTime (frontierNC_computableInPolyTime C)
    (frontierCMult_computableInPolyTime C (fst encBits encUnary) (snd encBits encUnary))

theorem frontierMASTotal_encode (Q : MultWeightedGame) :
    frontierMASTotal C Q.encode = ∑ c : Fin (nCN C Q), cmultN C Q c := by
  rw [frontierMASTotal, frontierNC_encode, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun c _ => frontierCMult_encode C Q c

def frontierMASWrite (w : List Bool) : List Bool :=
  if 0 < frontierMASTotal C w then frontierMASCore C w else (WeightedTupleInstance.trivial 2).encode

theorem frontierMASWrite_computableInPolyTime :
    ComputableInPolyTime (frontierMASWrite C) encBits encBits :=
  ite_decide (unary_lt' (const 0) (frontierMASTotal_computableInPolyTime C))
    (frontierMASCore_computableInPolyTime C) (const (WeightedTupleInstance.trivial 2).encode)

theorem frontierMASWrite_encode (Q : MultWeightedGame) :
    frontierMASWrite C Q.encode = (coreMult C Q).encode := by
  simp only [frontierMASWrite, frontierMASTotal_encode, coreMult]
  split_ifs with h
  · exact frontierMASCore_encode C Q h
  · rfl

theorem coreMult_computableInPolyTime :
    ComputableInPolyTime (coreMult C) multWeightedGameEncoding.embedding weightedTupleEncoding.embedding :=
  computableInPolyTime_of_wireMap multWeightedGameEncoding.embedding weightedTupleEncoding.embedding
    (coreMult C) (frontierMASWrite_computableInPolyTime C) (fun Q => (frontierMASWrite_encode C Q).symm)

end Hardness.BhangaleKhot.Poly.Apps.MAS
