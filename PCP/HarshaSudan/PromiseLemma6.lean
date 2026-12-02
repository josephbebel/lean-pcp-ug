import PCP.HarshaSudan.Lemma6

/-!
# Harsha–Sudan Lemma 6 for promise problems

The MIP (multi-prover interactive proof) and PCP classes used in Goldreich–Sudan §4.3
(`PCP.GoldreichSudan.PCPComposition`) have separate YES and NO predicates.  The classes
`MIPMembership` and `PCPMembership` of this component are stated for a single language and
quantify soundness over its complement.  This file restates the two classes for promise problems,
with the YES and NO predicates kept separate, and proves Lemma 6 of Harsha–Sudan, *Small PCPs with
low query complexity*, in that form (`lemma6_promise`), reusing the composed-verifier analysis of
`PCP.HarshaSudan.Lemma6`.
-/

namespace PCP.HarshaSudan
section

open PCP

noncomputable section

/-- Membership of the promise problem `(Yes, No)` in the class `MIP_{c,s}` with `p` provers:
for each input size `n`, a `p`-prover verifier over a finite question set using `r n` random bits
and `a n`-bit answers, such that on every `Yes` instance some provers make it accept with
probability at least `c`, and on every `No` instance all provers make it accept with probability
strictly less than `s`. -/
structure MIPPromiseMembership (p : ℕ) (Stmt : ℕ → Type)
    (Yes No : ∀ n, Stmt n → Prop) (c s : ℝ) (r a : ℕ → ℕ) where
  Question : ℕ → Type*
  [questionFintype : ∀ n, Fintype (Question n)]
  verifier : ∀ n, MIPVerifier p (Stmt n) (Question n) (r n) (a n)
  completeness : ∀ n φ, Yes n φ →
    ∃ strat : MIPVerifier.Provers p (Question n) (a n),
      c ≤ (verifier n).acceptanceProb φ strat
  soundness : ∀ n φ, No n φ →
    ∀ strat : MIPVerifier.Provers p (Question n) (a n),
      (verifier n).acceptanceProb φ strat < s

attribute [instance] MIPPromiseMembership.questionFintype

/-- Membership of the promise problem `(Yes, No)` in `PCP_{c,s}[r,q]`: for each input size `n`,
a verifier with `r n` random bits making `q n` one-bit queries to a proof of length
`proofSize n`, such that every `Yes` instance has a proof accepted with probability at least `c`,
and on every `No` instance every proof is accepted with probability strictly less than `s`. -/
structure PCPPromiseMembership (Stmt : ℕ → Type)
    (Yes No : ∀ n, Stmt n → Prop) (c s : ℝ) (r q : ℕ → ℕ) where
  proofSize : ℕ → ℕ
  verifier : ∀ n, QueryPCPVerifier (Stmt n) (proofSize n) 1 (q n) (RandTape (r n))
  completeness : ∀ n φ, Yes n φ →
    ∃ π : QueryProof (proofSize n) 1, c ≤ (verifier n).acceptanceProb φ π
  soundness : ∀ n φ, No n φ →
    ∀ π : QueryProof (proofSize n) 1, (verifier n).acceptanceProb φ π < s

/-! ## The composed promise witness -/

/-- Compose a finite-question promise MIP with the Harsha–Sudan inner verifier: from a
`p`-prover MIP with perfect completeness and soundness `(ε/2)(ε)^{2p}`, a PCP with perfect
completeness, soundness `½ + ε`, randomness `r + innerBits p a` and `p + 7` queries, for the same
promise problem `(Yes, No)`. -/
def composedPromiseMembership {p : ℕ} {Stmt : ℕ → Type}
    {Yes No : ∀ n, Stmt n → Prop} {r a : ℕ → ℕ}
    (ε : ℝ) (hε : 0 < ε) (hp : 0 < p)
    (M : MIPPromiseMembership p Stmt Yes No 1
      (ε / 2 * (2 * (ε / 2)) ^ (2 * p)) r a) :
    PCPPromiseMembership Stmt Yes No 1 (1 / 2 + ε)
      (fun n => r n + innerBits p (a n)) (fun _ => p + 7) where
  proofSize := fun n => composedProofSize p (M.Question n) (r n) (a n)
  verifier := fun n => composedVerifier (M.verifier n)
  completeness := fun n φ hφ => by
    apply composed_completenessOne (M.verifier n)
    intro φ' hφ'
    exact M.completeness n φ' hφ'
    exact hφ
  soundness := by
    intro n φ hφ π
    by_contra hcon
    push Not at hcon
    obtain ⟨Prov, hProv⟩ :=
      exists_provers_of_composed_acceptance (M.verifier n) φ (ε / 2) (by linarith)
        hp π (by linarith)
    exact absurd (M.soundness n φ hφ Prov) (not_lt.mpr hProv)

/-! ## Promise form of Lemma 6 -/

/-- **Lemma 6, promise form**: for every `p ≥ 1` and `ε > 0` there is `γ > 0` such that every
`p`-prover promise MIP with perfect completeness, soundness `γ`, randomness `r` and answer length
`a` yields a PCP for the same promise problem with perfect completeness, soundness `½+ε`,
randomness `r + innerBits p a` and `p+7` queries.  `innerBits_le` (in
`PCP.HarshaSudan.Inner.ComposedVerifier`) bounds `innerBits p a ≤ (p+5)·2^(p·a)`, the paper's
`O(2^(pa))`. -/
theorem lemma6_promise (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ (Stmt : ℕ → Type) (Yes No : ∀ n, Stmt n → Prop) (r a : ℕ → ℕ),
        Nonempty (MIPPromiseMembership p Stmt Yes No 1 γ r a) →
        Nonempty (PCPPromiseMembership Stmt Yes No 1 (1 / 2 + ε)
          (fun n => r n + innerBits p (a n)) (fun _ => p + 7)) := by
  have hhalf : (0 : ℝ) < ε / 2 := by linarith
  have htwo : (0 : ℝ) < 2 * (ε / 2) := by linarith
  refine ⟨ε / 2 * (2 * (ε / 2)) ^ (2 * p), mul_pos hhalf (pow_pos htwo _), ?_⟩
  rintro Stmt Yes No r a ⟨M⟩
  exact ⟨composedPromiseMembership ε hε (by omega) M⟩

end

end
end PCP.HarshaSudan
