import PCP.HarshaSudan.Encoded.Uniform.BitVerifier
import PCP.HarshaSudan.Encoded.Uniform.FrontierLengthCoins
import Probability.Events.Card
import Probability.Events.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# A randomness budget depending only on the input length, and a bit-query PCP for 3SAT

`sourceLengthCoinBudget k n = 6 L + ⌈L / k⌉` with `L = ⌈log₂ (max n 2)⌉` is a constructible
randomness budget that depends only on the input length, dominates `(6 + 1/k) log n`, and for
large `k` is at most `(6 + ε) log n` for large `n`. `exists_constructible_frontierThreeSAT_PCP`
certifies the Frontier verifier at this exact tape length by running the bit-query verifier of
`PCP.HarshaSudan.Encoded.Uniform.BitVerifier` on a prefix of the random tape.

This is the nine-prover MIP of the proof of Theorem 2 of Harsha–Sudan (Lemma 4 followed by two
applications of Lemma 5), read as a PCP that queries all bits of the nine answers. Its randomness
is `(6 + ε) log n` rather than the paper's `(3 + ε) log n`; see `ERRATA.md` E163.

## References

* P. Harsha, M. Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Frontier's PCP verifier for encoded 3SAT has unary polynomial-time randomness
and query budgets depending on input length alone. -/
theorem exists_constructible_frontierThreeSAT_PCP (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ → ℕ) (K : ℕ),
      let q := fun n => 9*K*(Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (200*(n+2))))+1)^5
      ComputableInPolyTime r encUnary encUnary ∧
      ComputableInPolyTime q encUnary encUnary ∧
      (∃ V : Cslib.Complexity.PCPVerifier (List Bool),
        V.PolyTime encBits ∧ V.coins = (fun source => r source.length) ∧
        Cslib.Complexity.IsPCPVerifier encBits r q V frontierThreeSATLanguage) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ (6+ε)*PCP.logInputSize n := by
  obtain ⟨k,hk,hbudget⟩ := exists_sourceLengthCoinBudget ε hε
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨V,K,hV,hcorrect⟩ := frontierThreeSATLanguage_hasPCP (1/k) (by positivity)
  let r := sourceLengthCoinBudget k
  have hr := sourceLengthCoinBudget_computableInPolyTime k
  have hdom (source : List Bool) : V.coins source ≤ r source.length :=
    (hcorrect.coins_le source).trans (Nat.ceil_le.mpr (sourceLengthCoinBudget_dominates k source.length hk))
  obtain ⟨W,hW,hcoins,hqueries,haccept⟩ := frontierPCPVerifier_padCoins V r hV hr
  refine ⟨r, K, hr, ?_, ⟨W,hW,hcoins,⟨?_,?_,?_,?_⟩⟩, hbudget⟩
  · have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hL := binary_clog_two.comp (unary_to_binary.comp (unary_mul' (const 200)
      (unary_add' hn (const 2))))
    have hLL := binary_clog_two.comp (unary_to_binary.comp hL)
    have hLLL := binary_clog_two.comp (unary_to_binary.comp hLL)
    have hbase := unary_add' hLLL (const 1)
    have hp := (unary_pow 5).comp hbase
    have hq := unary_mul' (const (9*K)) hp
    apply hq.of_enc_eq
    intro n
    simp only [Function.comp_def]
  · intro source
    rw [hcoins]
    exact le_rfl
  · intro source tape htape
    have hlength : (tape.take (V.coins source)).length = V.coins source := by
      rw [List.length_take, htape, hcoins, Nat.min_eq_left (hdom source)]
    rw [hqueries]
    exact hcorrect.length_queries_le source _ hlength
  · intro source hsat
    obtain ⟨proof,hproof⟩ := hcorrect.complete source hsat
    refine ⟨proof, fun tape htape => ?_⟩
    rw [haccept]
    apply hproof
    rw [List.length_take, htape, hcoins, Nat.min_eq_left (hdom source)]
  · intro source hno proof
    apply (frontierPCP_eventProb_le_half_iff W source proof).mp
    simp_rw [haccept]
    have hle : V.coins source ≤ W.coins source := by
      rw [hcoins]
      exact hdom source
    rw [sourceCoinEvent_take hle (fun tape => V.accepts source proof tape = true)]
    exact (frontierPCP_eventProb_le_half_iff V source proof).mpr (hcorrect.sound source hno proof)

end PCP.HarshaSudan.BinaryPolynomial
