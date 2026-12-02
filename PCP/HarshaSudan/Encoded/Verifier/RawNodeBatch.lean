import PCP.HarshaSudan.Encoded.Verifier.NodeBatchEval
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.Verifier.FrontierNodeBatch
import PCP.HarshaSudan.Encoded.Verifier.RawPolynomialValue

/-!
# Evaluating a raw variety answer at every node

`hsRawVarietyNodeBatchProgram` evaluates a raw tagged variety answer at every canonical node, in
query-index order.  It is in `FP`, and `hsRawVarietyNodeBatchProgram_reflect` identifies its
output blocks with the decoded polynomial's values.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- Evaluation of a raw variety answer at the first `q` canonical nodes. The input is
`wirePair lower (wirePair D (wirePair N (wirePair q raw)))`. When the two tag bits of `raw` are `false, true` (the
variety tag), the coefficient box after them is evaluated with `hsNodeBatchProgram`; otherwise
the output is the all-zero word of length `q.length * lower.length`. -/
def hsRawVarietyNodeBatchProgram (r : ℕ) (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let degreePacket := wirePairSuffix z
  let gridPacket := wirePairSuffix degreePacket
  let countPacket := wirePairSuffix gridPacket
  let D := wirePairPrefix degreePacket
  let N := wirePairPrefix gridPacket
  let q := wirePairPrefix countPacket
  let raw := wirePairSuffix countPacket
  frontierHSRawVarietyNodeBatch r lower raw D.length N.length q.length

attribute [local irreducible] hsNodeBatchProgram

theorem frontierHSRawVarietyNodeBatch_eq_legacy (r : ℕ) (lower D N q raw : List Bool) :
    frontierHSRawVarietyNodeBatch r lower raw D.length N.length q.length =
      hsRawVarietyNodeBatchProgram r (wirePair lower (wirePair D (wirePair N (wirePair q raw)))) := by
  change _ = hsRawVarietyNodeBatchProgram r (wirePair lower (wirePair D (wirePair N (wirePair q raw))))
  simp only [hsRawVarietyNodeBatchProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem hsRawVarietyNodeBatchProgram_eq (r : ℕ)
    (lower D N q raw : List Bool) :
    hsRawVarietyNodeBatchProgram r
      (wirePair lower (wirePair D (wirePair N (wirePair q raw)))) =
      if !raw.headD false && (raw.drop 1).headD false
      then hsNodeBatchProgram r
        (wirePair lower (wirePair D (wirePair N (wirePair q
          (((raw.drop 1).drop 1).take
            ((D.length + 1) ^ r * lower.length))))))
      else List.replicate (q.length * lower.length) false := by
  rw [← frontierHSRawVarietyNodeBatch_eq_legacy]
  unfold frontierHSRawVarietyNodeBatch
  dsimp only
  rw [← frontierHSNodeBatch_eq_legacy]
  cases raw with
  | nil => simp
  | cons b bs =>
    cases bs with
    | nil => cases b <;> simp
    | cons c cs => cases b <;> cases c <;> simp

theorem hsRawVarietyNodeBatchProgram_length (r : ℕ)
    (lower D N q raw : List Bool) :
    (hsRawVarietyNodeBatchProgram r
      (wirePair lower (wirePair D (wirePair N (wirePair q raw))))).length =
      q.length * lower.length := by
  rw [hsRawVarietyNodeBatchProgram_eq]
  split_ifs
  · exact hsNodeBatchProgram_length r lower D N q _
  · simp

theorem hsRawVarietyNodeBatchProgram_block (r : ℕ)
    (lower D N q raw : List Bool) (j : Fin q.length) :
    frontierFieldSlot lower.length (hsRawVarietyNodeBatchProgram r
      (wirePair lower (wirePair D (wirePair N (wirePair q raw))))) j.val =
    padCoefficientWord lower.length (hsRawPolynomialValueProgram r false
      (wirePair lower (wirePair D (wirePair
        (hsNodePointProgram r lower N (List.replicate j.val true)) raw)))) := by
  have heval := hsRawPolynomialValueProgram_eq r false lower D
    (hsNodePointProgram r lower N (List.replicate j.val true)) raw
  rw [hsRawVarietyNodeBatchProgram_eq, heval]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hg : (!raw.headD false && (raw.drop 1).headD false) = true
  · simp only [hg, ite_true]
    have hblock := hsNodeBatchProgram_block r lower D N q
      (((raw.drop 1).drop 1).take
        ((D.length + 1) ^ r * lower.length)) j
    exact hblock
  · simp only [hg, Bool.false_eq_true, ite_false]
    have hzero :
        frontierFieldSlot lower.length
          (List.replicate (q.length * lower.length) false) j.val =
          List.replicate lower.length false := by
      have hwidth := frontierFieldSlot_length_of_flat lower
        (List.replicate (q.length * lower.length) false) q.length j.val (by simp) j.isLt
      simp only [frontierFieldSlot, List.drop_replicate, List.take_replicate,
        List.length_replicate] at hwidth ⊢
      rw [hwidth]
    rw [hzero]
    simp [padCoefficientWord]

theorem hsRawPolynomialValueProgram_length_le (r : ℕ)
    (lower D points raw : List Bool) :
    (hsRawPolynomialValueProgram r false
      (wirePair lower (wirePair D (wirePair points raw)))).length ≤ lower.length := by
  have heval := hsRawPolynomialValueProgram_eq r false lower D points raw
  rw [heval]
  simp only [Bool.false_eq_true, ite_false]
  split_ifs
  · simpa only [wirePairPrefix_wirePair] using
      hsCoeffBoxEvalProgram_length_le r
        (wirePair lower (wirePair D (wirePair points
          (((raw.drop 1).drop 1).take
            ((D.length + 1) ^ r * lower.length)))))
  · simp

/-- Correctness of `hsRawVarietyNodeBatchProgram`: block `j` of the output decodes to the value
of the decoded raw variety polynomial `decodeHSVarietyPolynomialRaw` at the `j`-th canonical
node. -/
theorem hsRawVarietyNodeBatchProgram_reflect (lower : List Bool)
    (r d gridSize : ℕ) {N k : ℕ}
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (bits : Answer (hsAnswerBitBudget lower.length r d gridSize))
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    (hk : k ≤ N ^ r) (j : Fin k) :
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower)
      (decode (frontierFieldSlot lower.length
        (hsRawVarietyNodeBatchProgram r
          (wirePair lower (wirePair (List.replicate (r * gridSize * d) false)
            (wirePair (List.replicate N true)
              (wirePair (List.replicate k true) (List.ofFn bits)))))) j.val)) =
      MvPolynomial.eval
        (node (canonicalGridTupleEmbedding fieldBits hcap hk) j)
        (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus lower))
          fieldBits r d gridSize bits) := by
  let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  let D := List.replicate (r * gridSize * d) false
  let points : Fin r → List Bool := fun i =>
    gridDigitProgram i.val (wirePair lower
      (wirePair (List.replicate N true) (List.replicate j.val true)))
  have hpwidth : ∀ i, (points i).length = lower.length := by
    intro i
    simp [points, gridDigitProgram, frontierHSNodeDigit]
  have hrawlen : (hsRawPolynomialValueProgram r false
      (wirePair lower (wirePair D (wirePair
        (hsNodePointProgram r lower (List.replicate N true)
          (List.replicate j.val true)) (List.ofFn bits))))).length ≤
      lower.length := by
    exact hsRawPolynomialValueProgram_length_le r lower D _ _
  have hblock := hsRawVarietyNodeBatchProgram_block r lower D
    (List.replicate N true) (List.replicate k true)
    (List.ofFn bits) (⟨j.val, by simp⟩)
  change AdjoinRoot.mk (modulus lower)
    (decode (frontierFieldSlot lower.length
      (hsRawVarietyNodeBatchProgram r
        (wirePair lower (wirePair D (wirePair (List.replicate N true)
          (wirePair (List.replicate k true) (List.ofFn bits)))))) j.val)) = _
  rw [hblock, decode_padCoefficientWord lower.length _ hrawlen]
  rw [hsNodePointProgram_eq_flatten]
  change AdjoinRoot.mk (modulus lower)
    (decode (hsRawPolynomialValueProgram r false
      (wirePair lower (wirePair D (wirePair (List.ofFn points).flatten
        (List.ofFn bits)))))) = _
  have hvalue := hsRawVarietyValueProgram_reflect lower r d gridSize bits points hpwidth
  rw [hvalue]
  have hpointsEq :
      (fun i : Fin r => AdjoinRoot.mk (modulus lower) (decode (points i))) =
        node (canonicalGridTupleEmbedding fieldBits hcap hk) j := by
    funext i
    change AdjoinRoot.mk (modulus lower)
      (decode (gridDigitProgram i.val (wirePair lower
        (wirePair (List.replicate N true) (List.replicate j.val true))))) = _
    erw [gridDigitProgram_canonicalGridTupleEmbedding lower fieldBits hN hcap hk j i]
    change fieldBits (fieldBits.symm
      (node (canonicalGridTupleEmbedding fieldBits hcap hk) j i)) = _
    rw [Equiv.apply_symm_apply]
  rw [hpointsEq]

end BinaryPolynomial
end
end PCP.HarshaSudan
