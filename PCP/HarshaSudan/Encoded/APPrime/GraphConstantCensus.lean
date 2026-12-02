import PCP.HarshaSudan.Encoded.Graph.SourceFuel
import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import Mathlib.Tactic

/-!
# Size of the first-rule interpolation grid

`apPrimeGraphConstantGridCensus`: under the block schedule (`0 < mm ≤ ⌈log₂ Q⌉` and
`mm·e < ⌈log₂ Q⌉ + mm`), the whole `H^(mm+2)` interpolation grid of the first rule, with
`|H| = 2^e`, has at most `16·Q⁴` points, polynomial in the source size `Q`.

`apPrimeGraphConstantGridFuel C z` is a list of `false`s whose length, computed from the
encoded 3SAT instance `z`, is at least the number of grid points
(`apPrimeGraphConstantGridFuel_covers`); a program iterating over the grid uses it as its
iteration bound (fuel).
-/

namespace PCP.HarshaSudan
section

/-- Under the block schedule `0 < mm ≤ ⌈log₂ Q⌉`, `mm·e < ⌈log₂ Q⌉ + mm` (with `1 < Q`), the grid
`H^(mm+2)` with `|H| = 2^e` has at most `16·Q⁴` points. -/
theorem apPrimeGraphConstantGridCensus (Q mm e : ℕ) (hQ : 1 < Q)
    (hmm : 0 < mm) (hmmBound : mm ≤ Nat.clog 2 Q)
    (hpad : mm * e < Nat.clog 2 Q + mm) :
    (2 ^ e) ^ (mm + 2) ≤ 16 * Q ^ 4 := by
  let L := Nat.clog 2 Q
  have hL : 0 < L := Nat.clog_pos (by norm_num) hQ
  have he : e ≤ L := by
    by_contra h
    have he' : L + 1 ≤ e := by omega
    nlinarith
  have hExp : e * (mm + 2) ≤ 4 * L := by
    nlinarith
  have hPow : 2 ^ L ≤ 2 * Q := by
    have hpred : 2 ^ (L - 1) < Q :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have heq : L = (L - 1) + 1 := by omega
    rw [heq, pow_succ]
    omega
  have hbase := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hExp
  have hQpow := Nat.pow_le_pow_left hPow 4
  calc
    (2 ^ e) ^ (mm + 2) = 2 ^ (e * (mm + 2)) := by rw [pow_mul]
    _ ≤ 2 ^ (4 * L) := hbase
    _ = (2 ^ L) ^ 4 := by rw [mul_comm, pow_mul]
    _ ≤ (2 * Q) ^ 4 := hQpow
    _ = 16 * Q ^ 4 := by ring

/-- The fuel `apPrimeGraphConstantGridFuel C z` is at least the size `(2^e)^(mm+2)` of the grid
selected by the source `z`, under the block-schedule inequalities for
`Q = C · threeSATSize (decode z)`. -/
theorem apPrimeGraphConstantGridFuel_covers (C mm e : ℕ) (z : List Bool)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z))
    (hmm : 0 < mm)
    (hmmBound : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) + mm) :
    (2 ^ e) ^ (mm + 2) ≤ (apPrimeGraphConstantGridFuel C z).length := by
  have h := apPrimeGraphConstantGridCensus
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z))
    mm e hQ hmm hmmBound hpad
  have hsize := PCP.DHK.EncodedThreeSAT.decode_size_le z
  have hQbound := Nat.mul_le_mul_left C hsize
  have hpow := Nat.pow_le_pow_left hQbound 4
  simp only [apPrimeGraphConstantGridFuel, List.length_replicate]
  exact h.trans (Nat.mul_le_mul_left 16 hpow)

end
end PCP.HarshaSudan
