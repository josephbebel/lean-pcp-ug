import PCP.HarshaSudan.Encoded.Verifier.RawNodeBatch
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit

/-!
# Checking the variety constraint

`hsRawVarietyConstraintCircuit_reflect`: evaluate the raw third answer at every canonical grid node,
in query-index order, and run the `GapPCS` (gap polynomial constraint satisfaction) constraint
circuit `apPrimeGapPCSConstraintCircuit` on those values. The circuit outputs `0` exactly when the
`AP'` constraint `APPrimeConstraintHolds` holds for the answer polynomial's values at the nodes.
-/

namespace PCP.HarshaSudan
section
open BinaryPolynomial

/-- The circuit `apPrimeGapPCSConstraintCircuit`, evaluated on the decoded blocks of the node batch
computed from the raw third answer `bits`, outputs `0` if and only if `APPrimeConstraintHolds`
holds for the values of the decoded answer polynomial at the canonical nodes (indexed through
`queryIdxEquiv`). The hypothesis `hpsi` says that `psiCircuit` computes `psiHat`. -/
theorem hsRawVarietyConstraintCircuit_reflect (lower : List Bool)
    (r d gridSize N n h : ℕ)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    [Fintype (AdjoinRoot (BinaryPolynomial.modulus lower))]
    [DecidableEq (AdjoinRoot (BinaryPolynomial.modulus lower))]
    (bits : Answer (hsAnswerBitBudget lower.length r d gridSize))
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    (hk : gapPCSQueryCount n h ≤ N ^ r)
    (That : MvPolynomial (Fin n) (AdjoinRoot (BinaryPolynomial.modulus lower)))
    (psiHat : MvPolynomial (Fin 7) (AdjoinRoot (BinaryPolynomial.modulus lower)))
    (psiCircuit : PCP.BGHSV05.AlgCircuit (AdjoinRoot (BinaryPolynomial.modulus lower)) 7)
    (rhoLastHat : MvPolynomial (Fin n) (AdjoinRoot (BinaryPolynomial.modulus lower)))
    (hpsi : ∀ z, psiCircuit.eval z = MvPolynomial.eval z psiHat)
    (x : Fin n → AdjoinRoot (BinaryPolynomial.modulus lower)) :
    let fieldBits := BinaryPolynomial.quotientCoeffEquiv
      (BinaryPolynomial.modulus lower) lower.length
      (BinaryPolynomial.modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (BinaryPolynomial.modulus_degree lower))
    let E := canonicalGridTupleEmbedding fieldBits hcap hk
    let output := BinaryPolynomial.hsRawVarietyNodeBatchProgram r
      (UniqueGames.DKKMS.wirePair lower
        (UniqueGames.DKKMS.wirePair (List.replicate (r * gridSize * d) false)
          (UniqueGames.DKKMS.wirePair (List.replicate N true)
            (UniqueGames.DKKMS.wirePair (List.replicate (gapPCSQueryCount n h) true)
              (List.ofFn bits)))))
    (apPrimeGapPCSConstraintCircuit n h That psiCircuit rhoLastHat x).eval
      (fun i => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
        (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot lower.length output i.val))) = 0 ↔
      APPrimeConstraintHolds n h That psiHat rhoLastHat x
        (fun a => MvPolynomial.eval (node E (queryIdxEquiv n h a))
          (decodeHSVarietyPolynomialRaw (AdjoinRoot (BinaryPolynomial.modulus lower))
            fieldBits r d gridSize bits)) := by
  intro fieldBits E output
  let w : QueryIdx n h → AdjoinRoot (BinaryPolynomial.modulus lower) :=
    fun a => MvPolynomial.eval (node E (queryIdxEquiv n h a))
      (decodeHSVarietyPolynomialRaw (AdjoinRoot (BinaryPolynomial.modulus lower))
        fieldBits r d gridSize bits)
  have hvals : (fun i : Fin (gapPCSQueryCount n h) =>
      AdjoinRoot.mk (BinaryPolynomial.modulus lower)
        (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot lower.length output i.val))) =
      (fun i => w ((queryIdxEquiv n h).symm i)) := by
    funext i
    simp only [w, Equiv.apply_symm_apply]
    exact BinaryPolynomial.hsRawVarietyNodeBatchProgram_reflect
      lower r d gridSize bits hN hcap hk i
  rw [hvals]
  exact eval_apPrimeGapPCSConstraintCircuit n h That psiHat psiCircuit
    rhoLastHat hpsi x w

end
end PCP.HarshaSudan
