import UniqueGames.DKKMS.Weighted.Encoding

namespace UniqueGames.DKKMS.MultWeightedGame

/-- Two bits per unary data bit and a two-bit separator per entry. -/
theorem unaryVec_length : ∀ {n : ℕ} (v : Fin n → ℕ),
    (unaryVec v).length = 2 * (∑ i, v i) + 2 * n := by
  intro n
  induction n with
  | zero => intro v; simp [unaryVec]
  | succ n ih =>
    intro v
    show (wirePair (unary (v 0)) (unaryVec (fun i => v i.succ))).length = _
    rw [wirePair_length, length_unary, ih (fun i => v i.succ), Fin.sum_univ_succ]
    ring

/-- **The length of the constraint table.** -/
@[simp] theorem accBits_length (Q : MultWeightedGame) :
    Q.accBits.length = Q.nE * (Q.sA * Q.sB) := by
  simp [accBits]

/-- **The exact length of the encoding.**  Eight nested `wirePair`s, each charging
`2 * |left| + 2`, over five unary sizes, three `unaryVec` blocks and the flat table. -/
theorem encode_length (Q : MultWeightedGame) :
    Q.encode.length
      = 2 * Q.nA + 2 * Q.nB + 2 * Q.sA + 2 * Q.sB + 14 * Q.nE
        + 4 * (∑ e, Q.leftIdx e) + 4 * (∑ e, Q.rightIdx e) + 4 * (∑ e, Q.mult e)
        + Q.nE * (Q.sA * Q.sB) + 16 := by
  simp only [encode, wirePair_length, length_unary, unaryVec_length, accBits_length]
  ring

/-- **The encoding is polynomial in the sizes and the total multiplicity.**

This is `encode_length` with the two endpoint sums bounded by `leftIdx_lt`/`rightIdx_lt`.  The
bound mentions only `nA`, `nB`, `sA`, `sB`, `nE` and `∑ mult`, which are the quantities bounded
for the emitted game in `UniqueGames.DKKMS.TheoremB.DenominatorSize`,
`UniqueGames.DKKMS.TheoremB.FoldedVertexCount` and `UniqueGames.DKKMS.TheoremB.RoundedChain`. -/
theorem encode_length_le (Q : MultWeightedGame) :
    Q.encode.length
      ≤ 2 * Q.nA + 2 * Q.nB + 2 * Q.sA + 2 * Q.sB + 14 * Q.nE
        + 4 * (Q.nE * Q.nA) + 4 * (Q.nE * Q.nB) + 4 * (∑ e, Q.mult e)
        + Q.nE * (Q.sA * Q.sB) + 16 := by
  have hl : (∑ e, Q.leftIdx e) ≤ Q.nE * Q.nA := by
    calc (∑ e, Q.leftIdx e) ≤ ∑ _e : Fin Q.nE, Q.nA :=
          Finset.sum_le_sum fun e _ => (Q.leftIdx_lt e).le
      _ = Q.nE * Q.nA := by simp [mul_comm]
  have hr : (∑ e, Q.rightIdx e) ≤ Q.nE * Q.nB := by
    calc (∑ e, Q.rightIdx e) ≤ ∑ _e : Fin Q.nE, Q.nB :=
          Finset.sum_le_sum fun e _ => (Q.rightIdx_lt e).le
      _ = Q.nE * Q.nB := by simp [mul_comm]
  rw [encode_length]
  omega

end UniqueGames.DKKMS.MultWeightedGame
