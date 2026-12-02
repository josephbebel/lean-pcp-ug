import PCP.Dinur.BenSassonSudan.BooleanExpansion
import PCP.Dinur.BenSassonSudan.SizedThreeSATVerifier

/-!
# The Ben-Sasson–Sudan Boolean CSP for sized 3SAT

This file expands the Section 5 field verifier of Ben-Sasson–Sudan for a sized 3SAT formula
(`exists_bss_sizedThreeSAT_fieldVerifier`) into a Boolean constraint system with one
constraint per random string and the same acceptance test, using
`exists_boolCSP_of_fieldQuery`. The result has compact Boolean predicates, and if the formula
is unsatisfiable every assignment violates at least half of the constraints. The bounds are
stated in terms of the field bit width `f`; their conversion to powers of `log n` is done in
`benSassonSudan_main`.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
noncomputable section
open PCP.BGHSV05 Codes.Spielman
open PCP.Dinur.ConstraintGraph.ShortPCPSeed

/-- **The Ben-Sasson–Sudan Boolean CSP for a sized 3SAT formula `φ`.** There are a bit width
`3 ≤ f ≤ 2 log₂(n+1) + 27` with `2^f ≤ 524288 (n+1)(log₂(n+1) + 8)`, a randomness length
`e ≤ f + 6 (log₂(f+1) + 1) + 1`, an arity factor `Q` (bounded in terms of `f`) and a Boolean
CSP `Ψ` of arity `Q·f` with `2^e` constraints, at most `(3 · 2^f + 2 · rsProofSizeBound f) · f`
variables and explicitly bounded predicate size, such that `Ψ` is satisfiable iff `φ` is, and
if `φ` is unsatisfiable every assignment violates at least half of the constraints. -/
theorem _root_.PCP.BenSassonSudan.exists_bss_sizedThreeSAT_boolCSP {n : ℕ}
    (φ : PCP.SizedThreeSAT n) :
    ∃ (f e Q : ℕ) (X : Type) (hX : Fintype X) (Ψ : BoolCSP X (Q * f)),
      0 < Q ∧ 3 ≤ f ∧ f ≤ 2 * Nat.log 2 (n + 1) + 27 ∧
      2 ^ f ≤ 524288 * (n + 1) * (Nat.log 2 (n + 1) + 8) ∧
      (Q : ℝ) ≤ 130 * ((PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 281600 * ((f : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 ∧
      @Fintype.card X hX ≤ (3 * 2 ^ f + 2 * rsProofSizeBound f) * f ∧
      e ≤ f + 6 * (Nat.log 2 (f + 1) + 1) + 1 ∧
      Ψ.constraints.length = 2 ^ e ∧
      (∀ c ∈ Ψ.constraints, c.predicate.numVars ≤ Q * f + 3 + 7 *
        (Q * (4162 * f ^ 2 + 130 * f + 6) + 4 * f +
          4 ^ 10 * fieldPolynomialTermCostBound f 3 + 5)) ∧
      (Ψ.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
      (¬ PCP.sizedThreeSATSatisfiable φ →
        ∀ σ, Ψ.constraints.length ≤ 2 * Ψ.unsatCount σ) := by
  classical
  obtain ⟨q, hqirr, hF, hsource⟩ := exists_bss_sizedThreeSAT_fieldVerifier φ
  let : Fact (Irreducible q) := hqirr
  let : Fintype (AdjoinRoot q) := hF
  obtain ⟨basis, Q, I, hI, query, accept, hQpos, hf, hbits, hcard, hsize,
    hQ, hproof, hseed, hcorrect, hcircuits⟩ := hsource
  let : Fintype I := hI
  let f := q.natDegree
  let e := max (rsRandomnessBitsBound f + 1) f
  obtain ⟨Ψ, hlen, hpred, hall, hcount⟩ := exists_boolCSP_of_fieldQuery
    (B := Q * (4162 * f ^ 2 + 130 * f + 6) + 4 * f +
      4 ^ 10 * fieldPolynomialTermCostBound f 3 + 5)
    (Nat.mul_pos hQpos (by omega)) basis query accept hcircuits
  have hgap (hnot : ¬ PCP.sizedThreeSATSatisfiable φ) (σ : I × Fin f → Bool) :
      Ψ.constraints.length ≤ 2 * Ψ.unsatCount σ := by
    have heq' : Probability.eventProb (fun r => ¬ accept r (fun i =>
        (fieldBasisBitsEquiv basis).symm (fun j => σ (query r i, j)))) =
        (Ψ.unsatCount σ : ℝ) / (2 ^ e : ℕ) := by
      rw [Probability.eventProb_eq_filter_card_div, hcount σ]
      simp only [Fintype.card_fin]
      congr 2
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hcorrect.2 hnot
      (fun i => (fieldBasisBitsEquiv basis).symm (fun j => σ (i, j)))
    rw [heq'] at h
    have hpos : (0 : ℝ) < (2 ^ e : ℕ) := by positivity
    have hmul := (le_div_iff₀ hpos).mp h
    rw [hlen]
    have hreal : ((2 ^ e : ℕ) : ℝ) ≤ 2 * (Ψ.unsatCount σ : ℝ) := by
      linarith
    exact_mod_cast hreal
  refine ⟨f, e, Q, I × Fin f, inferInstance, Ψ,
    hQpos, hf, hbits, ?_, hQ, ?_, hseed, hlen, hpred, ?_, hgap⟩
  · rw [← hcard]
    exact hsize
  · simp only [Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul_right
    rw [← hcard]
    exact hproof
  · constructor
    · rintro ⟨σ, hσ⟩
      by_contra hnot
      have h := hgap hnot σ
      rw [(Ψ.unsatCount_eq_zero_iff_satisfies σ).mpr hσ, hlen] at h
      have hp : 0 < (2 ^ max (rsRandomnessBitsBound q.natDegree + 1) q.natDegree : ℕ) := by positivity
      omega
    · intro hsat
      obtain ⟨π, hπ⟩ := hcorrect.1 hsat
      refine ⟨fun x => fieldBasisBitsEquiv basis (π x.1) x.2, (hall _).mpr ?_⟩
      intro r
      simp only [Equiv.symm_apply_apply]
      exact hπ r

end
end
end PCP.Dinur

