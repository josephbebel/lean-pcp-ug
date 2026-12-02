import Codes.Spielman.TannerAssembly
import Codes.Spielman.Parameters

/-!
# The exact-width error-reduction layers in Spielman's Theorem 19

The explicit strong expanders of `Codes.Spielman.StrongExpander` exist only for a dense set of
vertex counts, not for every count.  This file performs the padding step of Spielman,
*Linear-time encodable and decodable error-correcting codes*, once: for every
large enough message width `M = 2 * K` it builds an error-reduction layer from `M` to `K` bits
whose circuit has size at most `strongFiberDegree * M` (`exists_strong_padded_tanner_layer`).  The
padding is zero padding of the message and check words, so it introduces no gates.  The theorem
records only the size bound (an `ErrorReductionLayer` is just a circuit); the separation property
of padded layers is proved in `Codes.Spielman.PaddedCorrection`
(`exists_strong_padded_tanner_separation`).  The file also provides the zero-gate base block
`zeroBaseCircuit` of the recursive encoder.
-/

namespace Codes.Spielman

open PCP
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open SharedBinaryEncoderCircuit

noncomputable section

theorem strongLocalCheckLength_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < 256 * n - 1 := by
  omega

theorem strongLocalCheckLength_four_lt_degree (n : ℕ)
    (hnD : strongFiberDegree = 1024 * n) (hn : 1 ≤ n) :
    4 * (256 * n - 1) < strongFiberDegree := by
  rw [hnD]
  have hlt : 256 * n - 1 < 256 * n := by
    apply Nat.sub_lt
    · positivity
    · omega
  calc
    4 * (256 * n - 1) < 4 * (256 * n) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    _ = 1024 * n := by ring

/-- For all large enough even message widths `M = 2 * K` there is an error-reduction layer from
`M` to `K` bits whose circuit has at most `strongFiberDegree * M` gates.  The proof builds it as a
padded Tanner check circuit over an explicit strong expander; the statement records only the size
bound. -/
theorem exists_strong_padded_tanner_layer :
    ∃ M₀ : ℕ, ∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
      ∃ (R : ErrorReductionLayer M K),
        R.circuit.size ≤ strongFiberDegree * M := by
  obtain ⟨n, S, I, hdim, hIcard, hsep, hJcard, C, hnD, hn, hCeval, hCsize⟩ :=
    exists_strongSystematicSharedLocalCircuit
  let q : ℕ := 256 * n - 1
  have hq : 0 < q := strongLocalCheckLength_pos n hn
  have hD : 0 < strongFiberDegree := strongFiberDegree_pos
  have h4q : 4 * q < strongFiberDegree := by
    dsimp [q]
    exact strongLocalCheckLength_four_lt_degree n hnD hn
  obtain ⟨M₀, hM₀⟩ := exists_dense_expander_for_half_layer
    hD hq h4q denseSizes_strongExpanderGraphAt
  refine ⟨M₀, ?_⟩
  intro M K hM hK
  obtain ⟨n', X, hMcard, hqK⟩ := hM₀ M K hM hK
  let M' : ℕ := Fintype.card X.E
  have hE : Fintype.card X.E = M' := rfl
  have hIn : M ≤ M' := by
    exact hMcard
  have hOut : q * n' ≤ K := hqK
  let P : SharedBinaryEncoderCircuit M K :=
    paddedTannerCheckCircuit X hE hIn hOut C
  refine ⟨{ circuit := P }, ?_⟩
  have hsize : P.size ≤ n' * C.size := by
    exact paddedTannerCheckCircuit_size_le X hE hIn hOut C
  have hCsize' : C.size ≤ q * strongFiberDegree := by
    simpa [q] using hCsize
  have hsize' : P.size ≤ n' * (q * strongFiberDegree) :=
    hsize.trans (Nat.mul_le_mul_left n' hCsize')
  have hqmul : n' * q ≤ K := by
    simpa [Nat.mul_comm] using hOut
  have hsize'' : P.size ≤ K * strongFiberDegree := by
    calc
      P.size ≤ n' * (q * strongFiberDegree) := hsize'
      _ = (n' * q) * strongFiberDegree := by ring
      _ ≤ K * strongFiberDegree := Nat.mul_le_mul_right strongFiberDegree hqmul
  have hKM : K ≤ M := by omega
  exact le_trans hsize'' (by simpa [Nat.mul_comm] using
    (Nat.mul_le_mul_right strongFiberDegree hKM))

/-- The zero-gate base block of the recursive encoder: it copies the `n₀` message bits and appends
`3 * n₀` constant-false bits, giving the width `blockLength n₀ 0 = 4 * n₀`.  It is used only on
the encoding side and carries no distance guarantee. -/

def zeroBaseCircuit (n₀ : ℕ) :
    SharedBinaryEncoderCircuit (messageLength n₀ 0) (blockLength n₀ 0) := by
  exact castOutputs (by simp [messageLength, blockLength]; omega)
    (parallel
      (wireCircuit (fun i : Fin (messageLength n₀ 0) => i))
      (constFalseVector (messageLength n₀ 0) (3 * n₀)))

theorem zeroBaseCircuit_size (n₀ : ℕ) :
    (zeroBaseCircuit n₀).size = 0 := by
  simp [zeroBaseCircuit, castOutputs_size, parallel_size, wireCircuit_size,
    constFalseVector_size]

end

end Codes.Spielman
