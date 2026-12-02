import PCP.BenSassonSudan.Recursive.Family

/-!
# Proof size and randomness of the recursive Reed–Solomon verifier family

This file relates the numerical recurrences of `PCP.BenSassonSudan.Recursive.Resources` to the
proof-index and random-tape types of the verifier family `rsVerifierFamily` (Proposition 6.9 of
Ben-Sasson–Sudan, full version): the random tape has `rsRandomnessBitsBound k + 1` bits, which is
`k + O(log k)`, and the proof has at most `4096 · 2^k · (k - 6)^4` symbols for `k > 6`. The
running-time claim of Proposition 6.9 is not formalized.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

universe uF

variable {F : Type uF} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The random tape of the family has `2^(rsRandomnessBitsBound k + 1)` elements: one bit choosing
between row and column tests, and `rsRandomnessBitsBound k` further bits. -/
theorem rsVerifierFamily_randomTape_card (k : ℕ) :
    Fintype.card (structuredRecursiveBitTape (rsRandomnessBitsBound k)) =
      2 ^ (rsRandomnessBitsBound k + 1) := by
  exact structuredRecursiveBitTape_card (rsRandomnessBitsBound k)

/-- For `k > 6`, the number of random bits of the family is at most
`k + 6 (log₂(k - 6) + 1) + 1`, the paper's `k + O(log k)` bound. The final `+1` is the
row-or-column bit of `structuredRecursiveBitTape`. -/
theorem rsVerifierFamily_randomBits_le_log (k : ℕ) (hk : 6 < k) :
    rsRandomnessBitsBound k + 1 ≤
      k + 6 * (Nat.log 2 (k - 6) + 1) + 1 := by
  have hbound := rsRandomnessBitsBound_le_dimension_add_six_log k hk
  omega

/-- For `k ≤ 6` (the base case) the proof is empty: its size is at most `rsProofSizeBound k`, which
is `0` there (`rsProofSizeBound_of_le_six`). -/
theorem rsVerifierFamily_proofIndex_card_of_le_six
    (k : ℕ) (L : AddSubgroup F) [Fintype L]
    (hcard : Fintype.card L = 2 ^ k) (hk : k ≤ 6) :
    @Fintype.card (rsVerifierFamily k L hcard).ProofIndex
      (rsVerifierFamily k L hcard).proofFintype ≤
      rsProofSizeBound k := by
  let V := rsVerifierFamily k L hcard
  let : Fintype V.ProofIndex := V.proofFintype
  rw [rsProofSizeBound_of_le_six k hk]
  simp [rsVerifierFamily, hk]

/-- The proof of the depth-`k` family member has at most `rsProofSizeBound k` symbols. -/
theorem rsVerifierFamily_proofIndex_card_le
    (k : ℕ) (L : AddSubgroup F) [Fintype L]
    (hcard : Fintype.card L = 2 ^ k) :
  @Fintype.card (rsVerifierFamily k L hcard).ProofIndex
      (rsVerifierFamily k L hcard).proofFintype ≤
      rsProofSizeBound k :=
  (rsVerifierFamily k L hcard).proofIndexCard

/-- For `k > 6`, the proof of the depth-`k` family member has at most `4096 · |L| · (k - 6)^4`
symbols, the `2^k poly(k)` bound of Proposition 6.9. -/
theorem rsVerifierFamily_proofIndex_card_le_two_pow_mul_poly
    (k : ℕ) (L : AddSubgroup F) [Fintype L]
    (hcard : Fintype.card L = 2 ^ k) (hk : 6 < k) :
    @Fintype.card (rsVerifierFamily k L hcard).ProofIndex
      (rsVerifierFamily k L hcard).proofFintype ≤
        4096 * Fintype.card L * (k - 6) ^ 4 := by
  calc
    @Fintype.card (rsVerifierFamily k L hcard).ProofIndex
        (rsVerifierFamily k L hcard).proofFintype ≤ rsProofSizeBound k :=
      rsVerifierFamily_proofIndex_card_le k L hcard
    _ ≤ 4096 * 2 ^ k * (k - 6) ^ 4 :=
      rsProofSizeBound_le_two_pow_mul_poly k hk
    _ = 4096 * Fintype.card L * (k - 6) ^ 4 := by rw [hcard]

end
end
end PCP.BenSassonSudan
