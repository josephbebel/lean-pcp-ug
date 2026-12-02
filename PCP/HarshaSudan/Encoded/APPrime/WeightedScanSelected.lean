import PCP.HarshaSudan.Encoded.APPrime.WeightedScan
import PCP.HarshaSudan.Encoded.APPrimeSource.THSelected
import PCP.HarshaSudan.AP.PrimeInterpolationRank

/-!
# The weighted scan computes the first-rule interpolation

`apPrimeWeightedScanProgram_selected_reflect`: on the inner and outer binary fields and the
embedding root selected by the encoded 3SAT source, the output of `apPrimeWeightedScanProgram` at
the outer point of rank `pointRank` is the value there of `gridExtend ι (ι ∘ T_H)`, the grid
interpolation of the theorem-color table `T_H` of the `AP′` instance that the first rule uses.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS Polynomial
open scoped BigOperators

attribute [local irreducible] apPrimeWeightedScanProgram
  sourceTHWordProgram apPrimeSelectedTensorProgram
  graphSourceSearchInput apPrimeGridRulerProgram

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- Under the block schedule of the encoded 3SAT source, there are irreducible inner and outer
moduli, selected by `graphSourceSearchInput`, and the root `beta` found by `rootSearchProgram`
embeds the inner field into the outer one; for every outer point of rank `pointRank`,
`apPrimeWeightedScanProgram` outputs the value at that point of the interpolation
`gridExtend ι (ι ∘ T_H)` of the source's theorem-color table `T_H`. -/
theorem apPrimeWeightedScanProgram_selected_reflect (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ hgraph : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW (wirePair beta
          (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : NeZero (mm * e) :=
        ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
      letI : Fintype (AdjoinRoot (modulus innerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let innerCA := colorPsiCanonicalCA innerW
        (by simpa [innerW] using hcolor)
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
      let phi : PCP.SizedThreeSAT n :=
        ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
      let T := frontierThreeSATColorTable phi (mm * e) hcapacity
      let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
        (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
      let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
        (modulus_monic outerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
      ∀ (pointRank : Fin ((2 ^ (e * u)) ^ (mm + 2))) (frontier : Bool),
        AdjoinRoot.mk (modulus outerW)
          (decode (bif frontier then frontierWeightedScan C scale u source pointRank.val
            else apPrimeWeightedScanProgram C scale u
              (wirePair source (List.replicate pointRank.val true)))) =
          MvPolynomial.eval
            ((coefficientPointEquiv outerBits).symm
              (Fin.cast (by simp [outerW]) pointRank))
            (gridExtend iota (fun a => iota (TH (fun i => a i.castSucc)))) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hTH⟩ :=
    sourceTHWordProgram_selected_reflect C scale u source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only [Bool.cond_false] at hTH ⊢
  intro pointRank frontier
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  letI : NeZero (mm * e) :=
    ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  letI : Fintype (AdjoinRoot (modulus innerW)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
  letI : Fintype (AdjoinRoot (modulus outerW)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
  let : CharP (AdjoinRoot (modulus innerW)) 2 :=
    charP_of_injective_algebraMap
      (AdjoinRoot.coe_injective' (f := modulus innerW)) 2
  let : CharP (AdjoinRoot (modulus outerW)) 2 :=
    charP_of_injective_algebraMap
      (AdjoinRoot.coe_injective' (f := modulus outerW)) 2
  have hlen : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    simp only [sourceMMProgram_length, sourceSizeRuler_length]
    exact hmm.symm
  have hcard : Fintype.card (AdjoinRoot (modulus innerW)) =
      2 ^ innerW.length := by
    let bits := quotientCoeffEquiv (modulus innerW) innerW.length
      (modulus_monic innerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    rw [← Fintype.card_congr bits]
    simp
  let innerBits := quotientCoeffEquiv (modulus innerW) innerW.length
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  let innerCA := colorPsiCanonicalCA innerW
    (by simpa [innerW] using hcolor)
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let phi : PCP.SizedThreeSAT n :=
    ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
  let T := frontierThreeSATColorTable phi (mm * e) hcapacity
  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
    (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
  have hgrid := eval_gridExtend_coefficientRanks iota innerBits
    (fun a => iota (TH (fun i => a i.castSucc)))
    ((coefficientPointEquiv outerBits).symm
      (Fin.cast (by simp [outerW]) pointRank))
  have hmmBound : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) := by
    rw [hmm]
    exact Nat.div_le_self _ _
  have hfront : AdjoinRoot.mk (modulus outerW)
      (decode (frontierWeightedScan C scale u source pointRank.val)) =
      MvPolynomial.eval
        ((coefficientPointEquiv outerBits).symm (Fin.cast (by simp [outerW]) pointRank))
        (gridExtend iota (fun a => iota (TH (fun i => a i.castSucc)))) := by
    have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
      rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
    have hc := sourceCapProgram_covers C scale e source hroute
    have hf := frontierSourceModuli_eq_legacy C scale u source (hd.symm ▸ hepos)
      hupos (hd.symm ▸ hc)
    have hout := congrArg (fun w => wirePairPrefix (wirePairPrefix (wirePairPrefix w))) hgraph
    have hin := congrArg (fun w => wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix w))))) hgraph
    simp only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hout hin
    have hfields : frontierSourceModuli C scale u source = (outerW, innerW) := by
      exact hf.trans (Prod.ext hout hin)
    have hb := frontierRootSearch_eq_legacy outerW innerW
      (sourceOuterCapProgram C scale u source)
    have hm : frontierSourceMM C scale (frontierTotalSourceSize source) = mm := by
      simpa [frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length] using hlen
    have hE : frontierSourceE C scale (frontierTotalSourceSize source) = e := by
      simpa [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode,
        sourceEProgram_length] using hd
    have hcap := apPrimeGraphConstantGridFuel_covers C mm e source hQ
      (NeZero.pos mm) hmmBound hpad
    have hvalue := frontierWeightedScan_value C scale u source pointRank.val
    dsimp only at hvalue
    rw [hfields] at hvalue
    simp only [hm, hE, pow_mul, min_eq_right hcap, hb] at hvalue
    rw [hvalue, hgrid, ← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (finCongr (by simp [innerW]))
    intro j
    have hcolorj := hTH j true
    dsimp only [Bool.cond_true] at hcolorj
    rw [hcolorj]
    have ht := frontierSelectedTensor_reflect innerW outerW beta
      (sourceCapProgram C scale source) (mm + 2) hcard hroot
      (by simpa [innerW] using hc) (Fin.cast (by simp [innerW]) j)
      (Fin.cast (by simp [outerW]) pointRank)
    dsimp only at ht
    simp only [Fin.val_cast] at ht
    rw [ht]
    rfl
  cases frontier
  case true => exact hfront
  simp only [Bool.cond_false]
  have hdegree : outerW.length = innerW.length * u := by
    simp [innerW, outerW]
  have hroute' : 2 ^ innerW.length ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale := by
    simpa [innerW] using hroute
  have hTensor (j : Fin ((2 ^ e) ^ (mm + 2))) :=
    apPrimeSelectedTensorProgram_reflect C scale u source innerW outerW beta
      hcard hdegree hroot hroute'
      (Fin.cast (by simp [innerW, hlen]) j)
      (Fin.cast (by simp [outerW, hlen]) pointRank)
  let P : (List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) → Prop :=
    fun data =>
    let src := data.1
    let rank := data.2.1
    let out := data.2.2.1
    let inn := data.2.2.2.1
    let be := data.2.2.2.2.1
    let m := data.2.2.2.2.2
    let fuel := apPrimeGridRulerProgram C
      (UniqueGames.DKKMS.wirePair src (UniqueGames.DKKMS.wirePair inn (m ++ [false, false])))
    AdjoinRoot.mk (modulus out)
      (decode (apPrimeWeightedScanProgram C scale u
        (UniqueGames.DKKMS.wirePair source (List.replicate pointRank.val true)))) =
      ∑ j : Fin fuel.length,
        AdjoinRoot.mk (modulus out)
          (decode (sourceTHWordProgram C scale u
            (UniqueGames.DKKMS.wirePair src (apPrimeEmbeddedTupleProgram C scale u
              (UniqueGames.DKKMS.wirePair src (List.replicate j.val true)))))) *
        AdjoinRoot.mk (modulus out)
          (decode (apPrimeSelectedTensorProgram C scale u
            (UniqueGames.DKKMS.wirePair src (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair inn out)
              (UniqueGames.DKKMS.wirePair be (UniqueGames.DKKMS.wirePair (List.replicate j.val true) rank))))))
  let input := UniqueGames.DKKMS.wirePair source (List.replicate pointRank.val true)
  let src := UniqueGames.DKKMS.wirePairPrefix input
  let rank := UniqueGames.DKKMS.wirePairSuffix input
  let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair src [])
  let geo := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph)
  let out := UniqueGames.DKKMS.wirePairPrefix geo
  let rest := UniqueGames.DKKMS.wirePairSuffix geo
  let be := UniqueGames.DKKMS.wirePairPrefix rest
  let inn := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix rest)
  let m := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix rest)
  have hraw : P (src, rank, out, inn, be, m) :=
    apPrimeWeightedScanProgram_value C scale u input
  have hdata : (src, rank, out, inn, be, m) =
      (source, List.replicate pointRank.val true, outerW, innerW,
        beta, List.replicate mm false) := by
    simp only [src, rank, out, inn, be, m, rest, geo, graph, input,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, hgraph, outerW, innerW, beta]
  have hsum := Eq.mp (congrArg P hdata) hraw
  dsimp only [P] at hsum
  have hfuel : (apPrimeGridRulerProgram C
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair innerW
        (List.replicate mm false ++ [false, false])))).length =
      (2 ^ e) ^ (mm + 2) :=
    apPrimeGridRulerProgram_length C mm e source innerW
      (List.replicate mm false ++ [false, false])
      (by simp [innerW]) (by simp) hQ
      (Nat.pos_of_ne_zero (NeZero.ne mm)) hmmBound hpad
  rw [hfuel] at hsum
  simp only [innerW] at hgrid
  rw [hsum, hgrid]
  apply Fintype.sum_equiv (finCongr (by simp))
  intro j
  have hcolorj := hTH j false
  dsimp only [Bool.cond_false] at hcolorj
  rw [hcolorj]
  have ht := hTensor j
  dsimp only at ht
  simp only [Fin.val_cast] at ht
  rw [ht]
  have hprod (d : Nat) (hd : d = mm + 2)
      (jr : Fin ((2 ^ innerW.length) ^ d))
      (pr : Fin ((2 ^ outerW.length) ^ d)) :
      (∏ i : Fin d,
        Polynomial.eval ((coefficientPointEquiv outerBits).symm pr i)
          (Lagrange.basis (gridOf iota) id
            (iota ((coefficientPointEquiv innerBits).symm jr i)))) =
      ∏ i : Fin (mm + 2),
        Polynomial.eval ((coefficientPointEquiv outerBits).symm
          (Fin.cast (congrArg (fun n => (2 ^ outerW.length) ^ n) hd) pr) i)
          (Lagrange.basis (gridOf iota) id
            (iota ((coefficientPointEquiv innerBits).symm
              (Fin.cast (congrArg (fun n => (2 ^ innerW.length) ^ n) hd) jr) i))) := by
    subst d
    rfl
  congr 1
  exact hprod _ (congrArg (fun n => n + 2) hlen) _ _

theorem frontierWeightedScan_mk_eq_legacy (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) (rank : Fin ((2 ^ (e * u)) ^ (mm + 2))) :
    let outer := (frontierSourceModuli C scale u source).1
    AdjoinRoot.mk (modulus outer) (decode (frontierWeightedScan C scale u source rank.val)) =
      AdjoinRoot.mk (modulus outer)
        (decode (apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank.val true)))) := by
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hvalue⟩ :=
    apPrimeWeightedScanProgram_selected_reflect C scale u source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  have hc := sourceCapProgram_covers C scale e source hroute
  have hfields := frontierSourceGraphGeometry_eq_legacy C scale u source [] (hd.symm ▸ hepos) hupos
    (hd.symm ▸ hc)
  have ho := congrArg Prod.fst hfields
  change (frontierSourceModuli C scale u source).1 =
    wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) at ho
  rw [hgraph] at ho
  simp only [wirePairPrefix_wirePair] at ho
  dsimp only
  rw [ho]
  exact (hvalue rank true).trans (hvalue rank false).symm

end BinaryPolynomial
end
end PCP.HarshaSudan
