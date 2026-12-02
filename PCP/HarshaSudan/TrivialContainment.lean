import PCP.HarshaSudan.MIPClass

/-!
# Harsha–Sudan §2.1: the trivial containment `MIP_{c,s}[p,r,a] ⊆ PCP_{c,s}[r,pa]`

The remark after Definition 3 in Harsha–Sudan, *Small PCPs with low query complexity* (ECCC
TR00-061):

> It is easy to see that `MIP_{c,s}[p,r,a]` is a subclass of `PCP_{c,s}[r,pa]` and thus it is
> beneficial to show that SAT is contained in MIP with nice parameters.

This file proves it as `mip_subset_pcp`.

## Proof idea

Fix an MIP verifier `V` at input size `n`, with `p` provers, each answering one of finitely many
questions in `Question n` with an `a(n)`-bit string. Lay out one PCP proof table with one entry
per `(prover, question, bit index)` triple: `proofSize n := p * |Question n| * a n`. A PCP proof
for `V` is then a full table of every prover's answer to every possible question, i.e. a strategy
profile `Provers p (Question n) (a n)` (`proofEquivProvers` is this bijection). The PCP verifier
reads `p * a n` proof bits: on randomness `R`, it computes prover `i`'s question `V.query φ R i`
as the MIP verifier would, looks up the `a n` answer bits the proof table assigns to
`(i, V.query φ R i)`, and feeds them to `V`'s own `accept`.  This uses that
`MIPVerifier.Provers` is a function of the question alone (`PCP.HarshaSudan.MIPClass`): two random
strings producing the same question for prover `i` see the same proof-table entry, which matches
a prover whose answer depends only on its question.  Completeness and soundness then transfer
unchanged, since under the bijection `proofEquivProvers` acceptance is the same event
(`toQueryVerifier_accepts_iff`), so the two verifiers have equal acceptance probabilities on
corresponding proofs and strategies.
-/

namespace PCP.HarshaSudan
section

open Probability Probability

noncomputable section

namespace MIPMembership

variable {p : ℕ} {Stmt : ℕ → Type} {L : ∀ n, Stmt n → Prop} {c s : ℝ} {r a : ℕ → ℕ}
variable (M : MIPMembership p Stmt L c s r a) (n : ℕ)

/-- The PCP proof length at input size `n`: one bit per `(prover, question, answer-bit)` triple.
-/
def proofSize : ℕ := Fintype.card (Fin p × M.Question n × Fin (a n))

/-- The bijection between PCP proof positions and `(prover, question, answer-bit)` triples. -/
def posEquiv : Fin p × M.Question n × Fin (a n) ≃ Fin (M.proofSize n) :=
  Fintype.equivFin _

/-- A PCP proof table for `M.verifier n` is exactly a strategy profile for `M.verifier n`: the
proof assigns every prover an answer bit to every question, and a strategy profile is exactly
such an assignment. -/
def proofEquivProvers : QueryProof (M.proofSize n) 1 ≃ MIPVerifier.Provers p (M.Question n) (a n) where
  toFun π := fun i q j => finTwoEquiv (π (M.posEquiv n (i, q, j)))
  invFun strat := fun k =>
    finTwoEquiv.symm
      (strat (M.posEquiv n |>.symm k).1 (M.posEquiv n |>.symm k).2.1 (M.posEquiv n |>.symm k).2.2)
  left_inv π := by
    funext k
    simp only [Equiv.symm_apply_apply]
    exact congrArg π (Equiv.apply_symm_apply (M.posEquiv n) k)
  right_inv strat := by
    funext i q j
    simp

/-- The PCP verifier reading `p * a n` bits that simulates `M.verifier n`: on randomness `R` it
derives every prover's question exactly as the MIP verifier does, looks up the corresponding
proof-table entries, and defers to the MIP verifier's own `accept`. -/
def toQueryVerifier :
    QueryPCPVerifier (Stmt n) (M.proofSize n) 1 (p * a n) (RandTape (r n)) where
  query := fun φ R k =>
    let ⟨i, j⟩ := finProdFinEquiv.symm k
    M.posEquiv n (i, (M.verifier n).query φ R i, j)
  acceptLocal := fun φ R answers =>
    (M.verifier n).accept φ R (fun i j => finTwoEquiv (answers (finProdFinEquiv (i, j)))) = true
  validProof := fun φ _ => L n φ

/-- A PCP proof `π` makes `toQueryVerifier` accept on randomness `R` iff the corresponding
strategy profile `proofEquivProvers n π` makes `M.verifier n` accept on the same `R`. -/
theorem toQueryVerifier_accepts_iff (φ : Stmt n) (π : QueryProof (M.proofSize n) 1)
    (R : RandTape (r n)) :
    (M.toQueryVerifier n).accepts φ π R ↔
      (M.verifier n).accepts φ (M.proofEquivProvers n π) R := by
  unfold QueryPCPVerifier.accepts QueryPCPVerifier.localView toQueryVerifier
    MIPVerifier.accepts proofEquivProvers
  simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- Same acceptance *probability* on corresponding PCP proofs and strategy profiles, since the
underlying events coincide pointwise on the shared random-tape sample space. -/
theorem toQueryVerifier_acceptanceProb_eq (φ : Stmt n) (π : QueryProof (M.proofSize n) 1) :
    (M.toQueryVerifier n).acceptanceProb φ π =
      (M.verifier n).acceptanceProb φ (M.proofEquivProvers n π) := by
  unfold QueryPCPVerifier.acceptanceProb MIPVerifier.acceptanceProb
  exact eventProb_equiv (Equiv.refl (RandTape (r n))) _ _
    (fun R => M.toQueryVerifier_accepts_iff n φ π R)

end MIPMembership

/-- **Harsha–Sudan §2.1**: `MIP_{c,s}[p,r,a] ⊆ PCP_{c,s}[r,pa]`. Every `p`-prover
MIP membership witness with randomness `r` and answer length `a` yields a PCP membership witness
with the same completeness `c`, the same soundness `s`, the same randomness `r`, and query count
`p * a`, by laying the `p` provers' truth tables out as one proof table
(`MIPMembership.toQueryVerifier`). -/
def mip_subset_pcp {p : ℕ} {Stmt : ℕ → Type} {L : ∀ n, Stmt n → Prop} {c s : ℝ}
    {r a : ℕ → ℕ} (M : MIPMembership p Stmt L c s r a) :
    PCPMembership Stmt L c s r (fun n => p * a n) where
  proofSize := M.proofSize
  verifier := M.toQueryVerifier
  completeness := fun n φ hφ => by
    obtain ⟨strat, hstrat⟩ := M.completeness n φ hφ
    refine ⟨(M.proofEquivProvers n).symm strat, ?_⟩
    rw [M.toQueryVerifier_acceptanceProb_eq, Equiv.apply_symm_apply]
    exact hstrat
  soundness := fun n φ hφ π => by
    rw [M.toQueryVerifier_acceptanceProb_eq]
    exact M.soundness n φ hφ _

end

end
end PCP.HarshaSudan
