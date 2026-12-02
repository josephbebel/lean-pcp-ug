import Hardness.BhangaleKhot.Emitter.Frontier.Edge
import Hardness.BhangaleKhot.SplitMult.FrontierWriter

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS Turing.MultiTapeTM BhangaleKhot.Poly.Apps.AKS
open Turing.MultiTapeTM.ComputableInPolyTime

noncomputable section

variable (Pa : Params)

def frontierNE (w : List Bool) : ℕ :=
  weightedWireSize 1 w ^ Pa.k * NR Pa * NB Pa * NA Pa

theorem frontierNE_computableInPolyTime :
    ComputableInPolyTime (frontierNE Pa) encBits encUnary :=
  unary_mul' (unary_mul' (unary_mul' (frontierTupleCount_computableInPolyTime Pa.k id')
    (const (NR Pa))) (const (NB Pa))) (const (NA Pa))

theorem frontierNE_encode (I : BundledThreeLin) : frontierNE Pa I.encode = nE Pa I := by
  simp only [frontierNE, nE, nBS, NT, threeLinWireSize_m]

def frontierEmitTable (w : List Bool) : List Bool :=
  let sA := 2 ^ (Pa.e + 1)
  let sB := 2 ^ Pa.e
  let block := sA * sB
  (List.range (frontierNE Pa w * block)).map fun t =>
    frontierEmitAcc Pa w (t / block) (t % block / sB) (t % block % sB)

theorem frontierEmitTable_computableInPolyTime :
    ComputableInPolyTime (frontierEmitTable Pa) encBits encBits := by
  let sB := 2 ^ Pa.e
  let block := 2 ^ (Pa.e + 1) * sB
  apply mapToBitsWithInput (range.comp
    (unary_mul' (frontierNE_computableInPolyTime Pa) (const block)))
  have hw := fst encBits encUnary
  have ht := snd encBits encUnary
  have hr := unary_mod' ht (const block)
  exact frontierEmitAcc_computableInPolyTime Pa hw (unary_div' ht (const block))
    (unary_div' hr (const sB)) (unary_mod' hr (const sB))

theorem frontierEmitTable_encode (I : BundledThreeLin) (h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) :
    frontierEmitTable Pa I.encode = (foldedCore Pa I h).accBits := by
  simp only [frontierEmitTable, frontierNE_encode, MultWeightedGame.accBits, foldedCore]
  apply List.ext_getElem
  · simp
  · intro t ht ht'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    let k : Fin (nE Pa I * (2 ^ (Pa.e + 1) * 2 ^ Pa.e)) := ⟨t, by simpa using ht'⟩
    let e := (finProdFinEquiv.symm k).1
    let ij : Fin (2 ^ (Pa.e + 1)) × Fin (2 ^ Pa.e) := finProdFinEquiv.symm (finProdFinEquiv.symm k).2
    exact frontierEmitAcc_encode Pa I e ij.1 ij.2

def frontierEmitCore (w : List Bool) : List Bool :=
  let n := frontierNE Pa w
  wirePair (unary (max (frontierNumA Pa w) 1))
    (wirePair (unary (max (frontierNumB Pa w) 1))
      (wirePair (unary (2 ^ (Pa.e + 1))) (wirePair (unary (2 ^ Pa.e))
        (wirePair (unary n) (wirePair (writeUnaryVector n (frontierLeftIdx Pa w))
          (wirePair (writeUnaryVector n (frontierRightIdx Pa w))
            (wirePair (writeUnaryVector n (frontierMultE Pa w)) (frontierEmitTable Pa w))))))))

theorem frontierEmitCore_computableInPolyTime :
    ComputableInPolyTime (frontierEmitCore Pa) encBits encBits := by
  have hn := frontierNE_computableInPolyTime Pa
  have hw := fst encBits encUnary
  have hk := snd encBits encUnary
  have hl := writeUnaryVector_computableInPolyTime hn (frontierLeftIdx_computableInPolyTime Pa hw hk)
  have hr := writeUnaryVector_computableInPolyTime hn (frontierRightIdx_computableInPolyTime Pa hw hk)
  have hm := writeUnaryVector_computableInPolyTime hn (frontierMultE_computableInPolyTime Pa hw hk)
  have ha := unary_max.comp ((frontierNumA_computableInPolyTime Pa).prod (const 1))
  have hb := unary_max.comp ((frontierNumB_computableInPolyTime Pa).prod (const 1))
  have hp {a b : List Bool → List Bool} (ha : ComputableInPolyTime a encBits encBits)
      (hb : ComputableInPolyTime b encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (a w) (b w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (ha.prod hb)
  exact hp ((bitsReplicate true).comp ha) (hp ((bitsReplicate true).comp hb)
    (hp (const (unary (2 ^ (Pa.e + 1)))) (hp (const (unary (2 ^ Pa.e)))
      (hp ((bitsReplicate true).comp hn) (hp hl (hp hr (hp hm
        (frontierEmitTable_computableInPolyTime Pa))))))))

theorem frontierEmitCore_encode (I : BundledThreeLin) (h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) :
    frontierEmitCore Pa I.encode = (foldedCore Pa I h).encode := by
  simp only [frontierEmitCore, frontierNE_encode, frontierNumA_encode, frontierNumB_encode,
    frontierEmitTable_encode Pa I h]
  conv_rhs => unfold MultWeightedGame.encode
  rw [writeUnaryVector_eq _ _ (frontierLeftIdx_encode Pa I h),
    writeUnaryVector_eq _ _ (frontierRightIdx_encode Pa I h),
    writeUnaryVector_eq _ _ (fun q => frontierMultE_encode Pa I q)]
  rfl

def frontierEmitTotal (w : List Bool) : ℕ :=
  ∑ q ∈ Finset.range (frontierNE Pa w), frontierMultE Pa w q

theorem frontierEmitTotal_computableInPolyTime :
    ComputableInPolyTime (frontierEmitTotal Pa) encBits encUnary :=
  sumRange_computableInPolyTime (frontierNE_computableInPolyTime Pa)
    (frontierMultE_computableInPolyTime Pa (fst encBits encUnary) (snd encBits encUnary))

theorem frontierEmitTotal_encode (I : BundledThreeLin) :
    frontierEmitTotal Pa I.encode = ∑ q : Fin (nE Pa I), multE Pa I q := by
  simp only [frontierEmitTotal, frontierNE_encode, frontierMultE_encode, Fin.sum_univ_eq_sum_range]

/-- Serialize the folded game, including the existing zero-total-weight fallback. -/
def frontierEmit (w : List Bool) : List Bool :=
  if 0 < frontierEmitTotal Pa w then frontierEmitCore Pa w else (fallbackCore Pa).encode

theorem frontierEmit_computableInPolyTime :
    ComputableInPolyTime (frontierEmit Pa) encBits encBits :=
  ite_decide (unary_lt' (const 0) (frontierEmitTotal_computableInPolyTime Pa))
    (frontierEmitCore_computableInPolyTime Pa) (const (fallbackCore Pa).encode)

theorem frontierEmit_encode (I : BundledThreeLin) :
    frontierEmit Pa I.encode = (foldedMult Pa I).encode := by
  simp only [frontierEmit, frontierEmitTotal_encode, foldedMult]
  split_ifs with h
  · exact frontierEmitCore_encode Pa I h
  · rfl

theorem foldedMult_computableInPolyTime :
    ComputableInPolyTime (foldedMult Pa) bundledThreeLinEncoding.embedding
      multWeightedGameEncoding.embedding :=
  computableInPolyTime_of_wireMap bundledThreeLinEncoding.embedding multWeightedGameEncoding.embedding
    (foldedMult Pa) (frontierEmit_computableInPolyTime Pa) (fun I => (frontierEmit_encode Pa I).symm)

end

end Hardness.BhangaleKhot.Poly.FE
