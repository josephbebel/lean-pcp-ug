import PCP.Dinur.ShortPCP.TwoVariable
import PCP.Verifier.ThreeSAT
import PCP.Dinur.BenSassonSudan.SizedThreeSATCSP
import PCP.Dinur.BenSassonSudan.ResourceBounds

/-!
# The Ben-Sasson–Sudan short-PCP seed

In Dinur, *The PCP Theorem by Gap Amplification*, the proof of Lemma 8.3 begins: *"Since
SAT ∈ NTIME(O(n)), Theorem 8.2 yields some constants `a1, a2 > 0` and a reduction from SAT to a
system `Ψ0` of at most `m = n · (log n)^a1` constraints, each over at most `(log n)^a2` Boolean
variables, such that satisfiable inputs go to satisfiable systems, and
unsatisfiable inputs result in systems for which any assignment satisfies at most
`1/2` of the constraints."*

Dinur's paper labels this statement `[8, Theorem 2.2]`, but its bibliography entry
and the displayed theorem do not match.  The intended source for the displayed
short-PCP inclusion is Ben-Sasson--Sudan, *Simple PCPs with Poly-log Rate and
Query Complexity* (preliminary version ECCC TR04-060, STOC 2005):

**`[Ben-Sasson–Sudan, "Simple PCPs with poly-log rate and query complexity",
Theorem 2.2]`**:
`NTIME(t(n)) ⊆ PCP_{1/2,1}[log(t(n)·polylog t(n)), polylog t(n)]`.

The paper formalized in `PCP.RobustLTC` (Ben-Sasson–Sudan, *Robust Locally Testable Codes and
Products of Codes*, ECCC TR04-046) is a different paper. Its Theorem 2.2
is a tensor-product locally-testable-code family theorem, not an NTIME-to-PCP
inclusion, so `PCP.RobustLTC.Final` is not a source for this statement; it is relevant to
the short-LTC discussion in Section 8.3 of Dinur's paper instead.

This file states the consequence that Lemma 8.3 draws from the Ben-Sasson--Sudan theorem,
specialized to exact-size 3SAT and phrased over the `BoolCSP` type that the two-variable
reduction `PCP.Dinur.ConstraintGraph.ShortPCPSeed.twoVariableGraph` (in
`PCP.Dinur.ShortPCP.TwoVariable`) takes as input. `benSassonSudan_main`
is proved from the Reed–Solomon PCPP (proof of proximity) coloring reduction and the
Section 5 verifier of Ben-Sasson–Sudan, its Boolean expansion, and uniform resource bounds.
The statement is the finite exact-size 3SAT statement below; encoded construction time and
the inclusion for arbitrary NTIME languages are not modeled here.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace RoutedPrep1

open ShortPCPSeed

noncomputable section

/-- Output of Ben-Sasson--Sudan's Theorem 2.2 specialized to exact-size
3SAT of size `n`: a Boolean constraint system of uniform arity `q ≤ (log₂ n + 2)^a2` over a
variable type `X`, with at least one and at most `n · (log₂ n + 2)^a1` constraints, at most
`n · (log₂ n + 2)^a1` variables, and every predicate circuit of size at most
`(log₂ n + 2)^a2`.  The circuit-size clause is
the compact-description hypothesis used by Lemma 8.3's polynomial-output
assignment tester; it is missing from the displayed Theorem 8.2 in
Dinur's paper and recorded in `PCP/Dinur/ERRATA.md`. -/
structure BenSassonSudanCSP (n a1 a2 : ℕ) where
  /-- The type of Boolean variables. -/
  X : Type
  fintypeX : Fintype X
  decidableEqX : DecidableEq X
  /-- The (uniform) constraint arity. -/
  q : ℕ
  q_pos : 0 < q
  q_le : q ≤ (Nat.log 2 n + 2) ^ a2
  /-- The reduced high-arity Boolean constraint system. -/
  csp : ShortPCPSeed.BoolCSP X q
  /-- Every local acceptance circuit has the same polylogarithmic size bound as
  the query arity, after enlarging the fixed exponent if necessary. -/
  predicateSize_le : ∀ c ∈ csp.constraints,
    c.predicate.numVars ≤ (Nat.log 2 n + 2) ^ a2
  constraints_pos : 0 < csp.constraints.length
  constraints_le : csp.constraints.length ≤ n * (Nat.log 2 n + 2) ^ a1
  varCard_le : Fintype.card X ≤ n * (Nat.log 2 n + 2) ^ a1

namespace BenSassonSudanCSP

instance instFintypeX {n a1 a2 : ℕ} (B : BenSassonSudanCSP n a1 a2) : Fintype B.X :=
  B.fintypeX

instance instDecidableEqX {n a1 a2 : ℕ} (B : BenSassonSudanCSP n a1 a2) :
    DecidableEq B.X :=
  B.decidableEqX

end BenSassonSudanCSP

/-- **Ben-Sasson--Sudan, Theorem 2.2, for exact-size 3SAT.** This is the statement Dinur's
paper cites as "Theorem 8.2" (with a mismatched `[8, Theorem 2.2]` bibliography entry): the
NTIME-to-PCP inclusion of *Simple PCPs with Poly-log Rate and Query Complexity*, specialized
to exact-size 3SAT (`SAT ∈ NTIME(O(n))`) as in the proof of Lemma 8.3.

There are exponents `a1, a2 > 0` such that every exact-size 3SAT formula `φ` of size `n` has a
`BenSassonSudanCSP n a1 a2` whose system is satisfiable iff `φ` is, and, if `φ` is
unsatisfiable, every Boolean assignment violates at least half of its constraints.
The construction uses the Reed–Solomon PCPP and the Section 5 query test, then the
Boolean circuit expansion `exists_boolCSP_of_fieldQuery`. -/
theorem benSassonSudan_main :
    ∃ a1 a2 : ℕ, 0 < a1 ∧ 0 < a2 ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
        ∃ B : BenSassonSudanCSP n a1 a2,
          (B.csp.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
          (¬ PCP.sizedThreeSATSatisfiable φ →
            ∀ σ : B.X → Bool, B.csp.constraints.length ≤ 2 * B.csp.unsatCount σ) := by
  classical
  obtain ⟨a2, ha2, hbudget⟩ := PCP.BenSassonSudan.bss_predicate_resource_bound
  refine ⟨64, a2, by decide, ha2, ?_⟩
  intro n φ
  have hn : 1 ≤ n := by
    have hc := List.length_pos_of_ne_nil φ.1.clauses_nonempty
    have hs := φ.2
    dsimp [PCP.threeSATSize] at hs
    omega
  obtain ⟨f, e, Q, X, hX, Ψ, hQpos, hf, hbits, hfield, hQ, hvars,
    hseed, hlen, hpred, hsat, hgap⟩ := PCP.BenSassonSudan.exists_bss_sizedThreeSAT_boolCSP φ
  let : Fintype X := hX
  obtain ⟨hwidth, hconstraints, hvariables⟩ :=
    PCP.BenSassonSudan.bss_count_resource_bounds hn hbits hfield hseed
  have hcost := hbudget (Nat.log 2 n + 2) f Q (by omega) hwidth hQ
  let B : BenSassonSudanCSP n 64 a2 :=
    { X := X
      fintypeX := hX
      decidableEqX := Classical.decEq X
      q := Q * f
      q_pos := Nat.mul_pos hQpos (by omega)
      q_le := by omega
      csp := Ψ
      predicateSize_le := fun c hc => (hpred c hc).trans hcost
      constraints_pos := by rw [hlen]; positivity
      constraints_le := by rw [hlen]; exact hconstraints
      varCard_le := hvars.trans hvariables }
  exact ⟨B, hsat, hgap⟩

end
end RoutedPrep1
end ConstraintGraph
end
end PCP.Dinur
