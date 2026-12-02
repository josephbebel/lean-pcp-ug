import PCP.Dinur.BenSassonSudan.SourceParameters
import PCP.Dinur.BenSassonSudan.Section5Query

/-!
# The Ben-Sasson–Sudan Section 5 verifier for sized 3SAT

This file composes the reduction from sized 3SAT to the de Bruijn coloring CSP
(`exists_bss_sizedThreeSAT_source`) with the Section 5 query test
(`exists_deBruijnColoringCSP_section5Joined`). The result,
`exists_bss_sizedThreeSAT_fieldVerifier`, is a verifier over a binary extension field with
bounds on the field size and bit width, completeness and soundness `1/2`, bounds on the proof
length and randomness, and circuits for its acceptance predicates. The conversion to a Boolean
CSP and the uniform resource bounds are done separately, for `benSassonSudan_main`.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
noncomputable section
open PCP.BGHSV05 Codes.Spielman

/-- **Ben-Sasson–Sudan Section 5 for a sized 3SAT formula `φ`.** There are an irreducible
`q` over `ZMod 2` of degree `f` with `3 ≤ f ≤ 2 log₂(n+1) + 27` and
`|F| = 2^f ≤ 524288 (n+1)(log₂(n+1) + 8)` for `F = AdjoinRoot q`, a basis of `F`, and a query
test on `2^e` random strings with `Q` queries into a proof of length at most
`3 |F| + 2 · rsProofSizeBound f`, such that satisfiable `φ` have a proof accepted on every
random string, every proof for unsatisfiable `φ` is rejected with probability at least `1/2`,
and every acceptance predicate has a circuit of explicitly bounded size on bit-encoded
answers. -/
theorem _root_.PCP.BenSassonSudan.exists_bss_sizedThreeSAT_fieldVerifier {n : ℕ}
    (φ : PCP.SizedThreeSAT n) :
    ∃ (q : Polynomial (ZMod 2)) (hqirr : Fact (Irreducible q))
      (hF : Fintype (AdjoinRoot q)),
      letI := hqirr
      letI := hF
      ∃ (basis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q)),
      let f := q.natDegree
      let e := max (rsRandomnessBitsBound f + 1) f
      ∃ (Q : ℕ) (I : Type) (hI : Fintype I)
        (query : Fin (2 ^ e) → Fin Q → I)
        (accept : Fin (2 ^ e) → (Fin Q → AdjoinRoot q) → Prop),
        0 < Q ∧
        3 ≤ f ∧ f ≤ 2 * Nat.log 2 (n + 1) + 27 ∧
        Fintype.card (AdjoinRoot q) = 2 ^ f ∧
        Fintype.card (AdjoinRoot q) ≤
          524288 * (n + 1) * (Nat.log 2 (n + 1) + 8) ∧
        (Q : ℝ) ≤ 130 * ((PCP.DinurReingold.hitterDegBase : ℝ) *
          (1 + 281600 * ((f : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 ∧
        @Fintype.card I hI ≤
          3 * Fintype.card (AdjoinRoot q) + 2 * rsProofSizeBound f ∧
        e ≤ f + 6 * (Nat.log 2 (f + 1) + 1) + 1 ∧
        ((PCP.sizedThreeSATSatisfiable φ →
          ∃ π : I → AdjoinRoot q, ∀ r, accept r (fun i => π (query r i))) ∧
        (¬ PCP.sizedThreeSATSatisfiable φ →
          ∀ π : I → AdjoinRoot q, (1 : ℝ) / 2 ≤
            Probability.eventProb (fun r => ¬ accept r (fun i => π (query r i))))) ∧
        ∀ r, ∃ C : SharedBinaryEncoderCircuit (Q * f) 1,
          (∀ a : Fin Q → AdjoinRoot q,
            C.evalOutputs (fun p => fieldBasisBitsEquiv basis
              (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
              accept r a) ∧
          C.size ≤ Q * (4162 * f ^ 2 + 130 * f + 6) + 4 * f +
            4 ^ 10 * fieldPolynomialTermCostBound f 3 + 5 := by
  obtain ⟨k, s, S, q, hk, hm, hqirr, hF, hsource⟩ :=
    exists_bss_sizedThreeSAT_source φ
  let : NeZero k := hk
  let : NeZero (2 ^ s - 1) := hm
  let : Fact (Irreducible q) := hqirr
  let : Fintype (AdjoinRoot q) := hF
  obtain ⟨hprimitive, hs, hq, hqdegree, hf, hbits, ⟨basis⟩, allowedBool,
    hsat, hslopes, hslack, hcard, hsize⟩ := hsource
  obtain ⟨Q, I, hI, query, accept, hQpos, hQ, hproof, hseed, hcorrect, hcircuits⟩ :=
    exists_deBruijnColoringCSP_section5Joined hprimitive hs hq hqdegree
      (fieldRule q allowedBool) basis hf hcard hslopes hslack
  refine ⟨q, hqirr, hF, basis, Q, I, hI, query, accept,
    hQpos, hf, hbits, hcard, hsize, hQ, hproof, hseed, ?_, hcircuits⟩
  exact ⟨fun h => hcorrect.1 (hsat.mpr h),
    fun h => hcorrect.2 (fun hP => h (hsat.mp hP))⟩

end
end
end PCP.Dinur
