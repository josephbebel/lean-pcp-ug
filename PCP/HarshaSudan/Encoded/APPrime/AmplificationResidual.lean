import PCP.HarshaSudan.Encoded.APPrimeGrid.Answers
import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit

/-!
# One amplification residual of the `AP′` evolution

`queryAmplificationResidualProgram` reads node answer `j+2` from the answer stream and tests the
corresponding amplification rule of the `AP′` polynomial evolution: it outputs `[true]` exactly
when node answer `j+2` equals the weighted power sum `queryAmplificationProgram` computes from the
previous row.
`queryAmplificationResidualProgram_reflect` identifies this test, on arbitrary answers, with the
vanishing of the residual `apPrimeResidStep … j.succ`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS

/-- Reads node answer `j+2` from the full answer stream.  The input has the same layout as for
`queryAmplificationProgram`. -/
def queryAmplificationNextProgram (z : List Bool) : List Bool :=
  let params := wirePairPrefix z
  let lower := wirePairPrefix params
  let j := wirePairSuffix (wirePairSuffix (wirePairSuffix params))
  let answers := wirePairSuffix (wirePairSuffix z)
  frontierFieldSlot lower.length answers (j.length + 2)

/-- The amplification residual test for row `j+1`: outputs `[true]` iff the field elements read as
node answer `j+2` and computed by `queryAmplificationProgram` are equal (their sum in
characteristic two is zero modulo `modulus lower`). -/
def queryAmplificationResidualProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix (wirePairPrefix z)
  let next := queryAmplificationNextProgram z
  let sum := queryAmplificationProgram z
  [frontierQuotientZero lower (Cslib.AffineDisperser.Li.polyAdd next sum)]

attribute [local irreducible] queryAmplificationProgram

theorem queryAmplificationNextProgram_reflect (lower base : List Bool) (n h : ℕ)
    (j : Fin n) (answers : RandTape (lower.length * gapPCSQueryCount n h)) :
    queryAmplificationNextProgram
      (wirePair (wirePair lower (wirePair (List.replicate n false)
        (wirePair (List.replicate h false) (List.replicate j.val false))))
        (wirePair base (List.ofFn answers))) =
      List.ofFn (mipTapeSlots lower.length (gapPCSQueryCount n h) answers
        (queryIdxEquiv n h (Sum.inl j.succ.succ))) := by
  have ht := frontierFieldSlot_reflect answers
    (queryIdxEquiv n h (Sum.inl j.succ.succ))
  simp only [queryIdxEquiv_node, Fin.val_succ] at ht
  simp only [queryAmplificationNextProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  exact ht

/-- The program `queryAmplificationResidualProgram` accepts exactly when the `AP′` residual
`apPrimeResidStep … j.succ` (a nonzero index) vanishes at the decoded answers, for arbitrary
answers. -/
theorem queryAmplificationResidualProgram_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (n h : ℕ) (j : Fin n) (point : Fin n → List Bool)
    (answers : RandTape (lower.length * gapPCSQueryCount n h))
    (That rhoLastHat : MvPolynomial (Fin n) (AdjoinRoot (modulus lower)))
    (psiCircuit : PCP.BGHSV05.AlgCircuit (AdjoinRoot (modulus lower)) 7) :
    queryAmplificationResidualProgram
      (wirePair (wirePair lower (wirePair (List.replicate n false)
        (wirePair (List.replicate h false) (List.replicate j.val false))))
        (wirePair (point j) (List.ofFn answers))) = [true] ↔
      (apPrimeResidStep n h That psiCircuit rhoLastHat
        (fun i => AdjoinRoot.mk (modulus lower) (decode (point i))) j.succ).eval
          (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
            (mipTapeSlots lower.length (gapPCSQueryCount n h) answers i)))) = 0 := by
  let input := wirePair (wirePair lower (wirePair (List.replicate n false)
    (wirePair (List.replicate h false) (List.replicate j.val false))))
    (wirePair (point j) (List.ofFn answers))
  have hnext := queryAmplificationNextProgram_reflect lower (point j) n h j answers
  have hsum := queryAmplificationProgram_reflect lower n h j point answers
  have hcompare : queryAmplificationResidualProgram input = [true] ↔
      AdjoinRoot.mk (modulus lower) (decode (queryAmplificationNextProgram input)) =
        AdjoinRoot.mk (modulus lower) (decode (queryAmplificationProgram input)) := by
    simp only [queryAmplificationResidualProgram, input, wirePairPrefix_wirePair, List.cons.injEq, and_true]
    rw [frontierQuotientZero_reflect, ← frontierPolyOfBits_eq_decode,
      Cslib.AffineDisperser.Li.polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add,
      add_eq_zero_iff_eq_neg, ← map_neg, CharTwo.neg_eq]
  change queryAmplificationResidualProgram input = [true] ↔ _
  rw [hcompare]
  change AdjoinRoot.mk (modulus lower) (decode (queryAmplificationNextProgram
    (wirePair (wirePair lower (wirePair (List.replicate n false)
      (wirePair (List.replicate h false) (List.replicate j.val false))))
      (wirePair (point j) (List.ofFn answers))))) = _ ↔ _
  rw [hnext, hsum]
  simp only [apPrimeResidStep, PCP.BGHSV05.AlgCircuit.eval, Fin.cases_succ,
    queryVar, neg_mul, one_mul]
  rw [← sub_eq_add_neg, sub_eq_zero]

end BinaryPolynomial
end
end PCP.HarshaSudan
