import PCP.HarshaSudan.Encoded.APPrime.GraphConstantCensus
import PCP.HarshaSudan.Encoded.APPrime.EmbeddedTuple

/-!
# The iteration count for the interpolation-grid scan

`apPrimeGridRulerProgram` computes, in `FP` from the encoded source, the zero word of length
`(2^e)^(mm+2)`, one entry per tuple of the interpolation grid (`apPrimeGridRulerProgram_exact`).
It is the iteration count of the scan in `apPrimeWeightedScanProgram`.
-/

namespace PCP.HarshaSudan
section

open Polynomial UniqueGames.DKKMS

/-- The zero word of length `2^(|inner|·dim)`, computed by capped doubling with the source-derived
bound `apPrimeGraphConstantGridFuel C source` as the cap.  The input is
`wirePair source (wirePair inner unaryDim)`. -/
def apPrimeGridRulerProgram (C : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let inner := wirePairPrefix (wirePairSuffix z)
  let dim := wirePairSuffix (wirePairSuffix z)
  let degree := List.replicate (inner.length * dim.length) false
  BinaryPolynomial.orderRulerProgram
    (UniqueGames.DKKMS.wirePair degree (apPrimeGraphConstantGridFuel C source))

/-- Under the block schedule, `apPrimeGridRulerProgram` is exactly the zero word of length
`(2^e)^(mm+2)`, the number of grid tuples: the cap is large enough
(`apPrimeGraphConstantGridFuel_covers`), so the doubling is not truncated. -/
theorem apPrimeGridRulerProgram_exact (C mm e : ℕ)
    (source inner dim : List Bool)
    (hinner : inner.length = e) (hdim : dim.length = mm + 2)
    (hQ : 1 < C * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source))
    (hmm : 0 < mm)
    (hmmBound : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    apPrimeGridRulerProgram C (wirePair source (wirePair inner dim)) =
      List.replicate ((2 ^ e) ^ (mm + 2)) false := by
  have hcap := apPrimeGraphConstantGridFuel_covers C mm e source
    hQ hmm hmmBound hpad
  have hdegree : 2 ^ (inner.length * dim.length) ≤
      (apPrimeGraphConstantGridFuel C source).length := by
    rw [hinner, hdim, pow_mul]
    exact hcap
  have hdegree' : 2 ^ (List.replicate (inner.length * dim.length) false).length ≤
      (apPrimeGraphConstantGridFuel C source).length := by
    simpa only [List.length_replicate] using hdegree
  simp only [apPrimeGridRulerProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [BinaryPolynomial.orderRulerProgram_replicate _ _ hdegree',
    List.length_replicate, hinner, hdim, pow_mul]

theorem apPrimeGridRulerProgram_length (C mm e : ℕ)
    (source inner dim : List Bool)
    (hinner : inner.length = e) (hdim : dim.length = mm + 2)
    (hQ : 1 < C * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source))
    (hmm : 0 < mm)
    (hmmBound : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    (apPrimeGridRulerProgram C (wirePair source (wirePair inner dim))).length =
      (2 ^ e) ^ (mm + 2) := by
  rw [apPrimeGridRulerProgram_exact C mm e source inner dim
    hinner hdim hQ hmm hmmBound hpad]
  simp

end
end PCP.HarshaSudan
