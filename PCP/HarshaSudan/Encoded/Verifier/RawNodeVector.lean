import PCP.HarshaSudan.Encoded.Verifier.RawNodeBatch
import PCP.HarshaSudan.Encoded.MIP.TapeSlot

/-!
# Node values of a raw variety answer, read as a random tape

`hsRawVarietyNodeBatchProgram` outputs the values of a decoded variety answer at the first `k`
grid nodes, one field element per block. Reading that output as a random tape, its `j`-th field
slot is the `j`-th block (`hsRawNodeBatch_tape`), so it decodes to the answer polynomial's value at
the `j`-th node (`hsRawVarietyNodeVector_reflect`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS

theorem hsRawNodeBatch_tape (r : ℕ) (lower D N q raw : List Bool) :
    let output := hsRawVarietyNodeBatchProgram r
      (wirePair lower (wirePair D (wirePair N (wirePair q raw))))
    let tape : RandTape (lower.length * q.length) :=
      fun i => output.getD i.val false
    List.ofFn tape = output ∧
      ∀ j : Fin q.length,
        List.ofFn (mipTapeSlots lower.length q.length tape j) =
          frontierFieldSlot lower.length output j.val := by
  intro output tape
  have hlen : output.length = lower.length * q.length := by
    have hlength := hsRawVarietyNodeBatchProgram_length r lower D N q raw
    rw [hlength]
    exact Nat.mul_comm _ _
  have hrepr : List.ofFn tape = output := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [tape, List.getD, hi']
  refine ⟨hrepr, ?_⟩
  intro j
  have hslot := tapeFieldSlotProgram_reflect_wire tape j
  rw [hrepr] at hslot
  simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair,
    List.length_replicate] at hslot
  simpa only [frontierFieldSlot, Nat.mul_comm lower.length j.val] using hslot.symm

/-- With `N ≤ 2 ^ deg` grid points and `k ≤ N ^ r` nodes, the `j`-th field slot of the node batch
output, read as a random tape, decodes to the value of the raw variety answer `bits` at the `j`-th
node of the canonical grid. -/
theorem hsRawVarietyNodeVector_reflect (lower : List Bool)
    (r d gridSize : ℕ) {N k : ℕ}
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (bits : Answer (hsAnswerBitBudget lower.length r d gridSize))
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length) (hk : k ≤ N ^ r) :
    let D := List.replicate (r * gridSize * d) false
    let output := hsRawVarietyNodeBatchProgram r
      (wirePair lower (wirePair D (wirePair (List.replicate N true)
        (wirePair (List.replicate k true) (List.ofFn bits)))))
    let tape : RandTape (lower.length * k) := fun i => output.getD i.val false
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    ∀ j : Fin k,
      AdjoinRoot.mk (modulus lower)
        (decode (List.ofFn (mipTapeSlots lower.length k tape j))) =
      MvPolynomial.eval
        (node (canonicalGridTupleEmbedding fieldBits hcap hk) j)
        (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus lower))
          fieldBits r d gridSize bits) := by
  intro D output tape fieldBits j
  have htape := hsRawNodeBatch_tape r lower D
    (List.replicate N true) (List.replicate k true) (List.ofFn bits)
  dsimp only at htape
  have hslot := htape.2 (⟨j.val, by simp⟩)
  change List.ofFn (mipTapeSlots lower.length k tape j) =
    frontierFieldSlot lower.length output j.val at hslot
  rw [hslot]
  exact hsRawVarietyNodeBatchProgram_reflect lower r d gridSize bits hN hcap hk j

end BinaryPolynomial
end
end PCP.HarshaSudan
