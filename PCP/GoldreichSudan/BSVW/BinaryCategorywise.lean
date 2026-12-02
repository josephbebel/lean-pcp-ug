import PCP.GoldreichSudan.BSVW.QueryCoverage
import PCP.GoldreichSudan.BSVW.FamilyAssembly

/-!
# Categorywise decoding for the binary BSVW tester

The extension-field decoder for the Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW) augmented code
bounds the distance to a codeword separately on the canonical-line queries and on the
projective-origin queries. This file transfers both bounds to the binary code obtained by
writing each field symbol in a fixed `ZMod 2`-basis: decoding a binary word symbolwise preserves
relative distance, and the binary tester has the same rejection probability as the field tester
on the decoded word.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open DHK.HadLintest

namespace BSVWConstruction

attribute [instance] instFintypeY instNonemptyY

local instance extFieldFintype {C n : ℕ} {D : BSVWConstruction C n} :
    Fintype D.ExtField := Fintype.ofFinite D.ExtField

local instance extFieldDecidableEq {C n : ℕ} {D : BSVWConstruction C n} :
    DecidableEq D.ExtField := Classical.decEq D.ExtField

set_option maxHeartbeats 1000000 in
/-- Pointwise basis decoding preserves relative distance on any finite query category. -/
theorem relativeDistance_basisDecodeVector_comp
    {F : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
    {k ell : ℕ} (b : Module.Basis (Fin k) (ZMod 2) F)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → Sym (ZMod 2) (ell * k)) :
    PCP.RobustLTC.relativeDistance
        (fun i => basisDecodeVector b (x i))
        (fun i => basisDecodeVector b (y i)) =
      PCP.RobustLTC.relativeDistance x y := by
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  congr 1
  norm_cast
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (basisDecodeVector_injective b).eq_iff

set_option maxHeartbeats 1000000 in
/-- Every binary word `w` for the BSVW construction has a binary codeword `c` such that, on the
canonical-line queries and on the projective-origin queries separately, the relative distance
between `w` and `c` is at most `2^44` times the rejection probability of the binary tester on
`w`. -/
theorem binaryTester_exists_categorywise_close {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) →
      Sym (ZMod 2) ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1))) :
    ∃ c : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) →
        Sym (ZMod 2) ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1)),
      c ∈ (D.binaryCode hC).codewords ∧
      PCP.RobustLTC.relativeDistance
        (fun line => w (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))
        (fun line => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) ≤
          2 ^ 44 * (D.binaryTester hC).rejProb w ∧
      PCP.RobustLTC.relativeDistance
        (fun dir => w (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))
        (fun dir => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) ≤
          2 ^ 44 * (D.binaryTester hC).rejProb w := by
  classical
  let b := D.basis hC
  let fieldWord := basisDecodeBlockWord b w
  obtain ⟨P, hP, hline, horigin⟩ := exists_bsvwAugmentedFSWord_categorywise_close
    (lambda := bsvwBias C n) (bsvwDegree (n + 1)) D.direction D.pivot
      D.pivot_ne_zero fieldWord (D.five_degree_le_card hC)
      (by simpa [Nat.mul_assoc] using D.six_dimension_degree_le_card hC) D.fieldLarge
      (by unfold bsvwBias bsvwBiasNumerator; positivity) D.smallBias
      (D.bias_le_testerThreshold hC) D.card_le
  let fieldCodeword := bsvwAugmentedFSWordFin
    (bsvwDegree (n + 1)) D.direction D.pivot P
  let binaryCodeword := basisEncodeBlockWord b fieldCodeword
  have hfieldMem : fieldCodeword ∈ (D.fieldCode).codewords := by
    change fieldCodeword ∈
      (bsvwAugmentedBlockCode (d := bsvwDegree (n + 1))
        D.direction D.pivot).codewords
    rw [bsvwAugmentedBlockCode_codewords_eq]
    exact ⟨P, hP, rfl⟩
  have hbinaryMem : binaryCodeword ∈ (D.binaryCode hC).codewords := by
    change binaryCodeword ∈ (binaryBlockCode b D.fieldCode).codewords
    rw [← basisDecodeBlockWord_mem_binaryBlockCode_iff b D.fieldCode]
    simpa [binaryCodeword, fieldCodeword] using hfieldMem
  have hrej : (D.fieldTester).rejProb fieldWord = (D.binaryTester hC).rejProb w := by
    symm
    exact binaryLinearCodewordTester_rejProb b D.fieldTester w
  have hlineReceivedDecode :
      (fun line => basisDecodeVector b
        (w (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))) =
        fun line => fieldWord
          (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)) := by
    rfl
  have hlineCodeDecode :
      (fun line => basisDecodeVector b
        (binaryCodeword
          (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))) =
        canonicalFSWord (bsvwDegree (n + 1)) D.direction D.pivot P := by
    funext line
    change basisDecodeVector b (basisEncodeVector b (fieldCodeword
      (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))) = _
    rw [basisDecodeVector_encode]
    simp [fieldCodeword, bsvwAugmentedFSWordFin, bsvwAugmentedFSWord]
  have horiginReceivedDecode :
      (fun dir => basisDecodeVector b
        (w (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))) =
        fun dir => fieldWord
          (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)) := by
    rfl
  have horiginCodeDecode :
      (fun dir => basisDecodeVector b
        (binaryCodeword
          (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))) =
        projectiveOriginFSWord (bsvwDegree (n + 1)) P := by
    funext dir
    change basisDecodeVector b (basisEncodeVector b (fieldCodeword
      (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))) = _
    rw [basisDecodeVector_encode]
    simp [fieldCodeword, bsvwAugmentedFSWordFin, bsvwAugmentedFSWord]
  refine ⟨binaryCodeword, hbinaryMem, ?_, ?_⟩
  · rw [← relativeDistance_basisDecodeVector_comp b]
    rw [hlineReceivedDecode, hlineCodeDecode, ← hrej]
    exact hline
  · rw [← relativeDistance_basisDecodeVector_comp b]
    rw [horiginReceivedDecode, horiginCodeDecode, ← hrej]
    exact horigin

end BSVWConstruction

end

end
end PCP.GoldreichSudan
