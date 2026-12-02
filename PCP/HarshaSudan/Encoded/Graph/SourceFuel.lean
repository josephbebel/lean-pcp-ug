import PCP.HarshaSudan.Encoded.ThreeSATSourceCap
import PCP.HarshaSudan.Encoded.Graph.FrontierFuel

/-!
# Fuel for the graph search

`graphSourceFuelProgram C` outputs, from the encoded 3SAT input `z`, the unary word of length
`40 (C (2|z| + 3))³`. When the graph parameters `mm`, `e` satisfy `mm ≤ ⌈log₂ Q⌉` and
`mm · e < ⌈log₂ Q⌉ + mm`, where `Q` is `C` times the size of the decoded instance, this length is
at least the number `2^(mm e) · 5 mm e` of candidate vertices scanned by `graphSearchProgram`
(`graphSourceFuelProgram_covers`).
-/

namespace PCP.HarshaSudan
section

/-- Under the parameter bounds of `graphCensus_of_routeBounds` for `Q = C · size(decode z)`,
`graphSourceFuelProgram C z` is long enough to scan all `2^(mm e) · 5 mm e` candidate vertices. -/
theorem graphSourceFuelProgram_covers (C mm e : ℕ) (z : List Bool)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z))
    (hmm : mm ≤ Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) + mm) :
    2 ^ (mm * e) * (5 * (mm * e)) ≤ (graphSourceFuelProgram C z).length := by
  have h := graphCensus_of_routeBounds _ mm e hQ hmm hpad
  have hsize := PCP.DHK.EncodedThreeSAT.decode_size_le z
  have hQbound := Nat.mul_le_mul_left C hsize
  have hpow := Nat.pow_le_pow_left hQbound 3
  simp only [graphSourceFuelProgram, List.length_replicate]
  exact h.trans (Nat.mul_le_mul_left 40 hpow)

end
end PCP.HarshaSudan
