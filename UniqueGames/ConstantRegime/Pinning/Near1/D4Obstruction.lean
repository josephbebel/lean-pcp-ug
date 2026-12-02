import UniqueGames.ConstantRegime.Walk.RankOneEigenvalues
import UniqueGames.ConstantRegime.Pinning.Collision.Obstruction
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadNoVecDualDot

/-!
# ConstantRegime: explicit `d = 4` obstruction to dimension-independent near-`1` pinning

This file packages the first concrete obstruction coming from the rank-one dictator formulas.

For tail dimensions `[K+1, 1, 1]`, there are `K + 1` distinct nonzero rank-one tails whose lazy
mixed-walk dictator eigenvalue is exactly `119/128`. Therefore any putative
`Near1PinningParams 4 τ K` fails as soon as `τ ≥ 9/128`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace Near1PinningD4Obstruction
open Boolean

/-- Standard rank-one tail family in dimensions `[K+1,1,1]`, indexed by the basis of the first
tail factor. -/
abbrev rankOneVecList (K : ℕ) (i : Fin (K + 1)) : VecList [K + 1, 1, 1] :=
  (headRankOneNoBasisVec (n := K + 1) i,
    (headRankOneNoBasisVec (n := 1) 0, (headRankOneNoBasisVec (n := 1) 0, PUnit.unit)))

/-- The corresponding rank-one tails in `Tensor [K+1,1,1]`. -/
abbrev rankOneTail (K : ℕ) (i : Fin (K + 1)) : W [K + 1, 1, 1] :=
  rankOne [K + 1, 1, 1] (rankOneVecList K i)

lemma basisVec_ne_zero {n : ℕ} (i : Fin n) : headRankOneNoBasisVec (n := n) i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [headRankOneNoBasisVec] at hi

lemma rankOneVecList_everyFactorNonzero (K : ℕ) (i : Fin (K + 1)) :
    everyFactorNonzero (rankOneVecList K i) := by
  refine ⟨basisVec_ne_zero i, ?_⟩
  refine ⟨basisVec_ne_zero (0 : Fin 1), ?_⟩
  refine ⟨basisVec_ne_zero (0 : Fin 1), ?_⟩
  trivial

lemma rankOneTail_ne_zero (K : ℕ) (i : Fin (K + 1)) :
    rankOneTail K i ≠ 0 := by
  intro h
  have hi := congrFun h (i, (0, (0, PUnit.unit)))
  rw [show (0 : W [K + 1, 1, 1]) (i, (0, (0, PUnit.unit))) = 0 by rfl] at hi
  simp [rankOneTail, rankOne, tensorHead, headRankOneNoBasisVec] at hi

lemma rankOneTail_injective (K : ℕ) : Function.Injective (rankOneTail K) := by
  intro i j hij
  by_cases h : i = j
  · exact h
  · have hij' := congrArg (fun t : W [K + 1, 1, 1] => t (i, (0, (0, PUnit.unit)))) hij
    simp [rankOneTail, rankOne, tensorHead, headRankOneNoBasisVec, h] at hij'

lemma explicitRankOne_muEigenvalue_eq (K : ℕ) (i : Fin (K + 1)) :
    let α : Vec 1 := headRankOneNoBasisVec (n := 1) 0
    dictatorMuEigenvalueMix (n1 := 1) (tailDims := [K + 1, 1, 1])
      (tensorHead (n := 1) (dims := [K + 1, 1, 1]) α (rankOneTail K i))
      =
    (119 : ℝ) / 128 := by
  let α : Vec 1 := headRankOneNoBasisVec (n := 1) 0
  have hα : α ≠ 0 := basisVec_ne_zero (0 : Fin 1)
  have hd2 : 2 ≤ [K + 1, 1, 1].length + 1 := by
    simp
  simp [rankOneTail]
  rw [muEigenvalueMix_dictator_rankOne_eq_of_nonzero
    (n1 := 1) (tailDims := [K + 1, 1, 1]) (hd2 := hd2) (hα := hα)
    (v := rankOneVecList K i) (hv := rankOneVecList_everyFactorNonzero K i)]
  simp [nonzeroRankOneDictatorScoreSum, nonzeroRankOneDictatorScoreCj,
    nonzeroRankOneDictatorScoreB, pureRankOneBiasOfLength, Finset.sum_range_succ]
  norm_num

lemma explicitRankOne_mixedEigenvalue_eq (K : ℕ) (i : Fin (K + 1)) :
    let α : Vec 1 := headRankOneNoBasisVec (n := 1) 0
    mixedEigenvalue (n1 := 1) (tailDims := [K + 1, 1, 1])
      (tensorHead (n := 1) (dims := [K + 1, 1, 1]) α (rankOneTail K i))
      =
    (119 : ℝ) / 128 := by
  let α : Vec 1 := headRankOneNoBasisVec (n := 1) 0
  have hμ :
      dictatorMuEigenvalueMix (n1 := 1) (tailDims := [K + 1, 1, 1])
        (tensorHead (n := 1) (dims := [K + 1, 1, 1]) α (rankOneTail K i))
        =
      (119 : ℝ) / 128 :=
    explicitRankOne_muEigenvalue_eq K i
  simpa [mixedEigenvalue, dictatorMuEigenvalueMix, eigenMix, BpairMix, mu, cayleyEigenvalue, chi]
    using hμ

/-- Concrete obstruction: once `τ ≥ 9/128`, the current global finite-`K` near-`1` pinning
statement already fails in `d = 4`. -/
theorem not_near1PinningParams_of_tau_ge_nine_div_128
    (K : ℕ) {τ : ℝ} (hτ : (9 : ℝ) / 128 ≤ τ) :
    ¬ Near1PinningParams 4 τ K := by
  let α : Vec 1 := headRankOneNoBasisVec (n := 1) 0
  have hα : α ≠ 0 := basisVec_ne_zero (0 : Fin 1)
  have hlen : ([K + 1, 1, 1].length + 1) = 4 := by
    simp
  refine not_near1PinningParams_of_injective_family
    (d := 4) (K := K) (τ := τ) (n1 := 1) (tailDims := [K + 1, 1, 1])
    hlen hα (rankOneTail K) (rankOneTail_injective K) (rankOneTail_ne_zero K) ?_
  intro i
  rw [explicitRankOne_mixedEigenvalue_eq K i]
  linarith

end Near1PinningD4Obstruction

end

end UniqueGames.ConstantRegime
