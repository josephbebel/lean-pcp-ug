import PCP.BGHSV05.CSP.ConcreteFrame

/-!
# Covariance of the fixed affine neighbour maps

`affineNeighbor_covariance_concrete`: for the layer frame `concreteFrame` on `k ^ 2` layers (layer
`i` reads the word reversed and cyclically shifted by `i`), the affine neighbour map
`affineNeighborMap` sends the embedded vertex `vertexEmbed (i, w)` to the embedding of its de
Bruijn successor `deBruijnSucc (i, w) branch`. The hypotheses are that `S` is monic of degree
`s > 1` with `S ∣ X^(2^s-1) - 1`, and that `k ^ 2 < 2 ^ s - 1`.

The proof reduces to the covariance statement `deBruijnAffine_neighbor_covariance` for the de
Bruijn graph whose layers are indexed modulo `2 ^ s - 1` (`WrappedDeBruijnVertex`). On the last
layer, where the `k ^ 2`-layer graph returns to layer `0` instead of advancing, the correction
term `layerWrapCorrection` is added.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace FixedAffineEmbedding

open PCP.BenSassonSudan
open PCP.BGHSV05.ExtendedAffineEmbedding

private lemma embedding_add_wrap_correction
    {s k l : ℕ} {S q : Polynomial (ZMod 2)} (w : Fin k → Bool) :
    deBruijnFieldEmbedding (s := s) S q w l +
        layerWrapCorrection S q l =
      deBruijnFieldEmbedding (s := s) S q w 0 := by
  unfold deBruijnFieldEmbedding layerWrapCorrection quotientRepresentative
  rw [← map_add]
  apply congrArg (AdjoinRoot.mk q)
  linear_combination polynomial_add_self_eq_zero (wordRemainder S l)

/-- Covariance of the affine embedding of the extended de Bruijn graph on `k ^ 2` layers: if `S`
is monic of degree `s > 1`, `S ∣ X^(2^s-1) - 1` and `k ^ 2 < 2 ^ s - 1`, then applying the affine
neighbour map selected by `(i, w, branch)` to the embedding of the vertex `(i, w)` gives the
embedding of its successor `deBruijnSucc (i, w) branch`. -/
theorem affineNeighbor_covariance_concrete
    {s k : ℕ} [NeZero k]
    {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (hs : 1 < s) (hS : S.Monic) (hSdeg : S.natDegree = s)
    (hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1))
    (hlbound : k ^ 2 < 2 ^ s - 1)
    (i : Fin (k ^ 2)) (w : Fin k → Bool) (branch : Bool) :
    AffineMap.eval
        (affineNeighborMap
          (s := s)
          (frame := concreteFrame (k := k) (k ^ 2)) S q i w branch)
        (vertexEmbed (s := s) (frame := concreteFrame (k := k) (k ^ 2)) S q
          ((i, w) : DeBruijnVertex k (k ^ 2))) =
      vertexEmbed (s := s) (frame := concreteFrame (k := k) (k ^ 2)) S q
        (deBruijnSucc (k := k) (l := k ^ 2)
          ((i, w) : DeBruijnVertex k (k ^ 2)) branch) := by
  have hp : 0 < 2 ^ s - 1 := by
    have hpow : 2 ^ 1 ≤ 2 ^ s := by
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow' : 2 ≤ 2 ^ s := by simpa using hpow
    omega
  let : NeZero (2 ^ s - 1) := ⟨hp.ne'⟩
  let vi : WrappedDeBruijnVertex k (2 ^ s - 1) :=
    (concreteFrame (k := k) (k ^ 2) i w,
      ⟨i.val, i.isLt.trans hlbound⟩)
  have hbase := deBruijnAffine_neighbor_covariance
    (s := s) (k := k) (S := S) (q := q) hS hSdeg hs hperiod vi branch
  by_cases hwrap : i.val + 1 = k ^ 2
  · have hnext : (nextLayer i).val = 0 := by
      simp [nextLayer, hwrap]
    have hframe := concreteFrameLaws (k := k)
    cases branch with
    | false =>
        have hbaseMap :
            affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false =
              deBruijnAffineNeighborMap S q vi false := by
          simp [affineMap, deBruijnAffineNeighborMap,
            deBruijnAffineNeighborIndex, vi]
          rfl
        have hactual :
            affineNeighborMap (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q i w false =
              affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true := by
          simp [affineNeighborMap, affineNeighborIndex,
            affineMaps_affineIndex, hwrap]
        rw [hactual]
        have heval :
            (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true).eval
                (vertexEmbed (s := s)
                  (frame := concreteFrame (k := k) (k ^ 2)) S q
                  ((i, w) : DeBruijnVertex k (k ^ 2))) =
              (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (vertexEmbed (s := s)
                  (frame := concreteFrame (k := k) (k ^ 2)) S q
                  ((i, w) : DeBruijnVertex k (k ^ 2))) +
                layerWrapCorrection S q (k ^ 2) := by
          simp [affineMap, AffineMap.eval]
          ring
        rw [heval]
        rw [← hbaseMap] at hbase
        calc
          _ = (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (deBruijnFieldEmbedding (s := s) S q vi.1 vi.2.val) +
                layerWrapCorrection S q (k ^ 2) := by
            simp [vi, vertexEmbed]
          _ = deBruijnFieldEmbedding (s := s) S q
                (wrappedDeBruijnNeighbor false vi).1
                (wrappedDeBruijnNeighbor false vi).2.val +
                layerWrapCorrection S q (k ^ 2) := by rw [hbase]
          _ = deBruijnFieldEmbedding (s := s) S q (cyclicShift vi.1) 0 := by
            have hwrapped :
                deBruijnFieldEmbedding (s := s) S q
                    (wrappedDeBruijnNeighbor false vi).1
                    (wrappedDeBruijnNeighbor false vi).2.val +
                    layerWrapCorrection S q (k ^ 2) =
                  deBruijnFieldEmbedding (s := s) S q (cyclicShift vi.1) (k ^ 2) +
                    layerWrapCorrection S q (k ^ 2) := by
              simp [wrappedDeBruijnNeighbor, wrappedNext, vi, hwrap,
                Nat.mod_eq_of_lt hlbound]
            rw [hwrapped, embedding_add_wrap_correction]
          _ = vertexEmbed (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q
                (deBruijnSucc (k := k) (l := k ^ 2)
                  ((i, w) : DeBruijnVertex k (k ^ 2)) false) := by
            have hsucc : (i : Fin (k ^ 2)) + 1 = nextLayer i := by
              apply Fin.ext
              simp [nextLayer, Fin.val_add]
            change deBruijnFieldEmbedding (s := s) S q
                (cyclicShift (concreteFrame (k := k) (k ^ 2) i w)) 0 =
              deBruijnFieldEmbedding (s := s) S q
                (concreteFrame (k := k) (k ^ 2) ((i : Fin (k ^ 2)) + 1) w)
                (((i : Fin (k ^ 2)) + 1).val)
            rw [hsucc, hframe.straight i w]
            simp [hwrap]
    | true =>
        have hbaseMap :
            affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false =
              deBruijnAffineNeighborMap S q vi true := by
          simp [affineMap, deBruijnAffineNeighborMap,
            deBruijnAffineNeighborIndex, vi]
          rfl
        have hactual :
            affineNeighborMap (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q i w true =
              affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true := by
          simp [affineNeighborMap, affineNeighborIndex,
            affineMaps_affineIndex, hwrap]
        rw [hactual]
        have heval :
            (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true).eval
                (vertexEmbed (s := s)
                  (frame := concreteFrame (k := k) (k ^ 2)) S q
                  ((i, w) : DeBruijnVertex k (k ^ 2))) =
              (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (vertexEmbed (s := s)
                  (frame := concreteFrame (k := k) (k ^ 2)) S q
                  ((i, w) : DeBruijnVertex k (k ^ 2))) +
                layerWrapCorrection S q (k ^ 2) := by
          simp [affineMap, AffineMap.eval]
          ring
        rw [heval]
        rw [← hbaseMap] at hbase
        calc
          _ = (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (deBruijnFieldEmbedding (s := s) S q vi.1 vi.2.val) +
                layerWrapCorrection S q (k ^ 2) := by
            simp [vi, vertexEmbed]
          _ = deBruijnFieldEmbedding (s := s) S q
                (wrappedDeBruijnNeighbor true vi).1
                (wrappedDeBruijnNeighbor true vi).2.val +
                layerWrapCorrection S q (k ^ 2) := by rw [hbase]
          _ = deBruijnFieldEmbedding (s := s) S q
                (toggleFirst (cyclicShift vi.1)) 0 := by
            have hwrapped :
                deBruijnFieldEmbedding (s := s) S q
                    (wrappedDeBruijnNeighbor true vi).1
                    (wrappedDeBruijnNeighbor true vi).2.val +
                    layerWrapCorrection S q (k ^ 2) =
                  deBruijnFieldEmbedding (s := s) S q
                    (toggleFirst (cyclicShift vi.1)) (k ^ 2) +
                    layerWrapCorrection S q (k ^ 2) := by
              simp [wrappedDeBruijnNeighbor, wrappedNext, vi, hwrap,
                Nat.mod_eq_of_lt hlbound]
            rw [hwrapped, embedding_add_wrap_correction]
          _ = vertexEmbed (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q
                (deBruijnSucc (k := k) (l := k ^ 2)
                  ((i, w) : DeBruijnVertex k (k ^ 2)) true) := by
            have hsucc : (i : Fin (k ^ 2)) + 1 = nextLayer i := by
              apply Fin.ext
              simp [nextLayer, Fin.val_add]
            change deBruijnFieldEmbedding (s := s) S q
                (toggleFirst (cyclicShift (concreteFrame (k := k) (k ^ 2) i w))) 0 =
              deBruijnFieldEmbedding (s := s) S q
                (concreteFrame (k := k) (k ^ 2) ((i : Fin (k ^ 2)) + 1)
                  (flipBit w (deBruijnFlipIndex (k := k) i)))
                (((i : Fin (k ^ 2)) + 1).val)
            rw [hsucc, hframe.flipped i w]
            simp [hwrap]
  · have hframe := concreteFrameLaws (k := k)
    cases branch with
    | false =>
        have hbaseMap :
            affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false =
              deBruijnAffineNeighborMap S q vi false := by
          simp [affineMap, deBruijnAffineNeighborMap,
            deBruijnAffineNeighborIndex, vi]
          rfl
        have hactual :
            affineNeighborMap (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q i w false =
              affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false := by
          simp [affineNeighborMap, affineNeighborIndex,
            affineMaps_affineIndex, hwrap]
        rw [hactual]
        rw [← hbaseMap] at hbase
        have hsucc : (i : Fin (k ^ 2)) + 1 = nextLayer i := by
          apply Fin.ext
          simp [nextLayer, Fin.val_add]
        have hbase' :
            (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (deBruijnFieldEmbedding (s := s) S q vi.1 vi.2.val) =
              deBruijnFieldEmbedding (s := s) S q
                (cyclicShift vi.1) (i.val + 1) := by
          simpa [wrappedDeBruijnNeighbor, wrappedNext, vi,
            Nat.mod_eq_of_lt (show i.val + 1 < 2 ^ s - 1 by omega)] using hbase
        calc
          _ = (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (deBruijnFieldEmbedding (s := s) S q vi.1 vi.2.val) := by
            simp [vi, vertexEmbed]
          _ = deBruijnFieldEmbedding (s := s) S q
                (cyclicShift vi.1) (i.val + 1) := hbase'
          _ = vertexEmbed (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q
                (deBruijnSucc (k := k) (l := k ^ 2)
                  ((i, w) : DeBruijnVertex k (k ^ 2)) false) := by
            change deBruijnFieldEmbedding (s := s) S q
                (cyclicShift (concreteFrame (k := k) (k ^ 2) i w)) (i.val + 1) =
              deBruijnFieldEmbedding (s := s) S q
                (concreteFrame (k := k) (k ^ 2) ((i : Fin (k ^ 2)) + 1) w)
                (((i : Fin (k ^ 2)) + 1).val)
            rw [hsucc, hframe.straight i w]
            rw [← congrArg Fin.val hsucc]
            simp [Fin.val_add,
              Nat.mod_eq_of_lt (show i.val + 1 < k ^ 2 by omega)]
    | true =>
        have hbaseMap :
            affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false =
              deBruijnAffineNeighborMap S q vi true := by
          simp [affineMap, deBruijnAffineNeighborMap,
            deBruijnAffineNeighborIndex, vi]
          rfl
        have hactual :
            affineNeighborMap (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q i w true =
              affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false := by
          simp [affineNeighborMap, affineNeighborIndex,
            affineMaps_affineIndex, hwrap]
        rw [hactual]
        rw [← hbaseMap] at hbase
        have hsucc : (i : Fin (k ^ 2)) + 1 = nextLayer i := by
          apply Fin.ext
          simp [nextLayer, Fin.val_add]
        have hbase' :
            (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (deBruijnFieldEmbedding (s := s) S q vi.1 vi.2.val) =
              deBruijnFieldEmbedding (s := s) S q
                (toggleFirst (cyclicShift vi.1)) (i.val + 1) := by
          simpa [wrappedDeBruijnNeighbor, wrappedNext, vi,
            Nat.mod_eq_of_lt (show i.val + 1 < 2 ^ s - 1 by omega)] using hbase
        calc
          _ = (affineMap (s := s) (k := k) (l := k ^ 2) S q
                (remainderCarryBit S i.val)
                (deBruijnAffineSecondBit
                  (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) true)
                (concreteFrame (k := k) (k ^ 2) i w (lastBit : Fin k)) false).eval
                (deBruijnFieldEmbedding (s := s) S q vi.1 vi.2.val) := by
            simp [vi, vertexEmbed]
          _ = deBruijnFieldEmbedding (s := s) S q
                (toggleFirst (cyclicShift vi.1)) (i.val + 1) := hbase'
          _ = vertexEmbed (s := s)
                (frame := concreteFrame (k := k) (k ^ 2)) S q
                (deBruijnSucc (k := k) (l := k ^ 2)
                  ((i, w) : DeBruijnVertex k (k ^ 2)) true) := by
            change deBruijnFieldEmbedding (s := s) S q
                (toggleFirst (cyclicShift (concreteFrame (k := k) (k ^ 2) i w)))
                (i.val + 1) =
              deBruijnFieldEmbedding (s := s) S q
                (concreteFrame (k := k) (k ^ 2) ((i : Fin (k ^ 2)) + 1)
                  (flipBit w (deBruijnFlipIndex (k := k) i)))
                (((i : Fin (k ^ 2)) + 1).val)
            rw [hsucc, hframe.flipped i w]
            rw [← congrArg Fin.val hsucc]
            simp [Fin.val_add,
              Nat.mod_eq_of_lt (show i.val + 1 < k ^ 2 by omega)]

end FixedAffineEmbedding

end
end
end PCP.BGHSV05
