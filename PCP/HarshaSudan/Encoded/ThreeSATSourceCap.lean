import PCP.DHK.FrontierThreeSAT
import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# A polynomial cap from the source

`sourceCapProgram c scale z` is the unary word of length `2^(scale+1)·(c(2|z|+3))^scale`, computed
in polynomial time from the encoded 3SAT input `z`. `sourceCapProgram_covers` shows that every
`2^e ≤ 2^(scale+1)·⌈log₂ (c·s)⌉^scale`, where `s` is the size of the decoded instance, is at most
the length of the cap; bounds of this form occur in the parameter schedule of Lemma 4.
-/

namespace PCP.HarshaSudan
section

theorem nat_clog_le_self (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply Nat.clog_le_of_le_pow
  induction x with
  | zero => simp
  | succ x ih =>
    have hpos : 0 < 2 ^ x := pow_pos (by omega) _
    rw [pow_succ]
    omega

/-- If `2^e ≤ 2^(scale+1)·⌈log₂ (c·s)⌉^scale`, where `s` is the size of the 3SAT instance decoded
from `z`, then `2^e` is at most the length of `sourceCapProgram c scale z`. -/
theorem sourceCapProgram_covers (c scale e : ℕ) (z : List Bool)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (c * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode z))) ^ scale) :
    2 ^ e ≤ (sourceCapProgram c scale z).length := by
  simp only [sourceCapProgram, List.length_replicate]
  have hsize := PCP.DHK.EncodedThreeSAT.decode_size_le z
  have hclog := nat_clog_le_self (c * PCP.threeSATSize
    (PCP.DHK.EncodedThreeSAT.decode z))
  have hbase : Nat.clog 2 (c * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode z)) ≤ c * (2 * z.length + 3) := by
    exact hclog.trans (Nat.mul_le_mul_left c hsize)
  exact hroute.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase scale))

end
end PCP.HarshaSudan
