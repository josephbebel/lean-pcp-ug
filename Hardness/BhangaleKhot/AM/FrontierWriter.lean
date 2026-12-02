import Hardness.BhangaleKhot.AM.FrontierLabels
import Hardness.BhangaleKhot.AM.FrontierWeights
import Hardness.BhangaleKhot.SplitMult.FrontierWriter

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS Turing.MultiTapeTM AKS
open Turing.MultiTapeTM.ComputableInPolyTime

def frontierAMSlot (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if j = n then f n else frontierAMSlot f j n

theorem frontierAMSlot_eq (f : ℕ → ℕ) {j k : ℕ} (hj : j < k) :
    frontierAMSlot f j k = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · simp [frontierAMSlot, he]
    · simpa [frontierAMSlot, he] using ih (by omega)

theorem frontierAMSlot_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {j : X → ℕ} (hj : ComputableInPolyTime j enc encUnary)
    {f : X → ℕ → ℕ} (h : ∀ i, ComputableInPolyTime (fun x => f x i) enc encUnary) (k : ℕ) :
    ComputableInPolyTime (fun x => frontierAMSlot (f x) (j x) k) enc encUnary := by
  induction k with
  | zero => exact const 0
  | succ k ih => exact ite_decide (unary_eq' hj (const k)) (h k) ih

variable {k q : ℕ} {P : (Fin k → Fin q) → Bool}

def frontierAMCore (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ) (w : List Bool) : List Bool :=
  let nv := weightedWireSize 1 w * q ^ (L - 1)
  let nc := frontierAMCount k q L w
  wirePair (unary nv) (wirePair (writeUnaryVector nv fun _ => 1)
    (wirePair (unary nc) (wirePair (unary k)
      (wirePair (writeUnaryVector (nc * k) fun t =>
        frontierAMSlot (fun j => frontierAMTuple k q L j w (t / k)) (t % k) k)
        (wirePair (writeUnaryVector (nc * k) fun t =>
          frontierAMSlot (fun j => frontierAMSymbol k q L j w (t / k) 0) (t % k) k)
          (writeUnaryVector nc (frontierAMWeight D ε L η w)))))))

theorem frontierAMCore_computableInPolyTime (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ)
    (hq : 0 < q) : ComputableInPolyTime (frontierAMCore D ε L η) encBits encBits := by
  have hv := unary_mul' (weightedWireSize_computableInPolyTime 1) (const (q ^ (L - 1)))
  have hc := frontierAMCount_computableInPolyTime k q L
  have ht := unary_mul' hc (const k)
  have hw := fst encBits encUnary
  have hi := snd encBits encUnary
  have hci := unary_div' hi (const k)
  have hji := unary_mod' hi (const k)
  have htuple := writeUnaryVector_computableInPolyTime
    (f := fun w t => frontierAMSlot (fun j => frontierAMTuple k q L j w (t / k)) (t % k) k) ht
    (frontierAMSlot_computableInPolyTime hji
      (fun j => frontierAMTuple_computableInPolyTime k q L j hq hw hci) k)
  have hlab := writeUnaryVector_computableInPolyTime
    (f := fun w t => frontierAMSlot (fun j => frontierAMSymbol k q L j w (t / k) 0) (t % k) k) ht
    (frontierAMSlot_computableInPolyTime hji
      (fun j => frontierAMSymbol_computableInPolyTime k q L j hq hw hci (const 0)) k)
  have hm := writeUnaryVector_computableInPolyTime hc (frontierAMWeight_computableInPolyTime D ε L η hw hi)
  have hp {a b : List Bool → List Bool} (ha : ComputableInPolyTime a encBits encBits)
      (hb : ComputableInPolyTime b encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (a w) (b w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (ha.prod hb)
  exact hp ((bitsReplicate true).comp hv) (hp (writeUnaryVector_computableInPolyTime hv (const 1))
    (hp ((bitsReplicate true).comp hc) (hp (const (unary k)) (hp htuple (hp hlab hm)))))

theorem frontierAMCore_encode [NeZero q] (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) [NeZero L]
    (η : ℚ) (Q : MultWeightedGame) (h : 0 < ∑ c, cmultV D ε L η Q c) :
    frontierAMCore D ε L η Q.encode = (amCore D ε L η Q h).encode := by
  have hB : weightedWireSize 1 Q.encode = Q.nB := by
    simp [weightedWireSize, weightedWireField, MultWeightedGame.encode]
  simp only [frontierAMCore, hB, frontierAMCount_encode]
  have htuple (t : Fin (nCon k q L Q * k)) :
      frontierAMSlot (fun j => frontierAMTuple k q L j Q.encode (t.val / k)) (t.val % k) k =
        WeightedTupleInstance.flat (amCore D ε L η Q h).tup t := by
    let cj := finProdFinEquiv.symm t
    have hj : t.val % k < k := cj.2.isLt
    rw [frontierAMSlot_eq _ hj]
    exact frontierAMTuple_encode Q cj.1 cj.2
  have hlab (t : Fin (nCon k q L Q * k)) :
      frontierAMSlot (fun j => frontierAMSymbol k q L j Q.encode (t.val / k) 0) (t.val % k) k =
        WeightedTupleInstance.flat (amCore D ε L η Q h).lab t := by
    let cj := finProdFinEquiv.symm t
    have hj : t.val % k < k := cj.2.isLt
    rw [frontierAMSlot_eq _ hj]
    exact frontierAMSymbol_encode Q cj.1 cj.2 0
  rw [writeUnaryVector_eq _ (fun _ : Fin (Q.nB * q ^ (L - 1)) => 1) (fun _ => rfl),
    writeUnaryVector_eq (fun t => frontierAMSlot (fun j => frontierAMTuple k q L j Q.encode (t / k))
      (t % k) k) _ htuple,
    writeUnaryVector_eq (fun t => frontierAMSlot (fun j => frontierAMSymbol k q L j Q.encode (t / k) 0)
      (t % k) k) _ hlab,
    writeUnaryVector_eq _ _ (frontierAMWeight_encode D ε L η Q)]
  rfl

def frontierAMTotal (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ) (w : List Bool) : ℕ :=
  ∑ c ∈ Finset.range (frontierAMCount k q L w), frontierAMWeight D ε L η w c

theorem frontierAMTotal_encode (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ)
    (Q : MultWeightedGame) : frontierAMTotal D ε L η Q.encode = ∑ c, cmultV D ε L η Q c := by
  rw [frontierAMTotal, frontierAMCount_encode, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun c _ => frontierAMWeight_encode D ε L η Q c

def frontierAMWrite (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ) (w : List Bool) : List Bool :=
  if 0 < frontierAMTotal D ε L η w then frontierAMCore D ε L η w
  else (WeightedTupleInstance.trivial k).encode

theorem frontierAMWrite_computableInPolyTime (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (η : ℚ)
    (hq : 0 < q) : ComputableInPolyTime (frontierAMWrite D ε L η) encBits encBits := by
  have ht : ComputableInPolyTime (frontierAMTotal D ε L η) encBits encUnary :=
    sumRange_computableInPolyTime (frontierAMCount_computableInPolyTime k q L)
      (frontierAMWeight_computableInPolyTime D ε L η (fst encBits encUnary) (snd encBits encUnary))
  exact ite_decide (unary_lt' (const 0) ht)
    (frontierAMCore_computableInPolyTime D ε L η hq) (const (WeightedTupleInstance.trivial k).encode)

theorem frontierAMWrite_encode [NeZero q] (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) [NeZero L]
    (η : ℚ) (Q : MultWeightedGame) : frontierAMWrite D ε L η Q.encode = (amMult D ε L η Q).encode := by
  simp only [frontierAMWrite, frontierAMTotal_encode, amMult]
  split_ifs with h
  · exact frontierAMCore_encode D ε L η Q h
  · rfl

theorem amMult_computableInPolyTime [NeZero q] (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) [NeZero L]
    (η : ℚ) : ComputableInPolyTime (fun Q => amMult D ε L η Q) multWeightedGameEncoding.embedding
      weightedTupleEncoding.embedding :=
  computableInPolyTime_of_wireMap multWeightedGameEncoding.embedding weightedTupleEncoding.embedding
    (fun Q => amMult D ε L η Q)
    (frontierAMWrite_computableInPolyTime D ε L η (Nat.pos_of_ne_zero (NeZero.ne q)))
    (fun Q => (frontierAMWrite_encode D ε L η Q).symm)

end Hardness.BhangaleKhot.Poly.Apps.AM
