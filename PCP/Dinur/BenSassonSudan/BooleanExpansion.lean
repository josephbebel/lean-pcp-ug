import PCP.BGHSV05.MainConstruct.BundleEncoding
import PCP.Dinur.ShortPCP.TwoVariable
import PCP.BGHSV05.Circuit.SharedRawProgram
import Probability.Events.ProductConditioning

/-!
# Boolean expansion of a field query test

A basis of `F` over `ZMod 2` identifies each field symbol with a binary word of length `f`.
This file turns a query test over `F` (one acceptance predicate per seed, each given by a
shared binary-encoder circuit) into a Boolean constraint system that queries the coordinate
bits, with one constraint per seed and the same number of rejected seeds for every Boolean
proof (`exists_boolCSP_of_fieldQuery`).
-/

namespace PCP.Dinur
section
noncomputable section
open PCP.BGHSV05 Codes.Spielman Classical
open PCP.Dinur.ConstraintGraph.ShortPCPSeed

/-- **Boolean expansion of a field query test.** If each acceptance predicate `accept r` is
computed on the bit-encoded answers by a circuit of size at most `B`, there is a Boolean
constraint system `Ψ` over the variables `I × Fin f` with one constraint per seed, each of
predicate size at most `Q·f + 3 + 7B`, such that a Boolean assignment `σ` satisfies `Ψ` iff the
decoded field proof passes every seed, and `Ψ.unsatCount σ` equals the number of seeds that
reject the decoded proof. -/
theorem _root_.PCP.BenSassonSudan.exists_boolCSP_of_fieldQuery
    {F I : Type} [Field F] [Algebra (ZMod 2) F]
    {Q f N B : ℕ} (hinputs : 0 < Q * f)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (query : Fin N → Fin Q → I) (accept : Fin N → (Fin Q → F) → Prop)
    (hcircuits : ∀ r, ∃ C : SharedBinaryEncoderCircuit (Q * f) 1,
      (∀ a, C.evalOutputs (fun p => fieldBasisBitsEquiv basis
        (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        accept r a) ∧ C.size ≤ B) :
    ∃ Ψ : BoolCSP (I × Fin f) (Q * f),
      Ψ.constraints.length = N ∧
      (∀ c ∈ Ψ.constraints, c.predicate.numVars ≤ Q * f + 3 + 7 * B) ∧
      (∀ σ, Ψ.Satisfies σ ↔
        ∀ r, accept r (fun i => (fieldBasisBitsEquiv basis).symm
          (fun j => σ (query r i, j)))) ∧
      (∀ σ, Ψ.unsatCount σ =
        (Finset.univ.filter (fun r => ¬ accept r (fun i =>
          (fieldBasisBitsEquiv basis).symm (fun j => σ (query r i, j))))).card) := by
  classical
  choose C hC hB using hcircuits
  choose p hp hval using fun r => exists_rawProgram_of_sharedCircuit hinputs (C r) 0
  let c : Fin N → BoolConstraint (I × Fin f) (Q * f) := fun r =>
    { vars := fun z => (query r (finProdFinEquiv.symm z).1, (finProdFinEquiv.symm z).2)
      predicate := (p r).toCircuit }
  let Ψ : BoolCSP (I × Fin f) (Q * f) := ⟨List.ofFn c⟩
  have hlocal (σ : I × Fin f → Bool) (r : Fin N) :
      (c r).Satisfies σ ↔ accept r (fun i =>
        (fieldBasisBitsEquiv basis).symm (fun j => σ (query r i, j))) := by
    change (p r).toCircuit.satByInput _ ↔ _
    rw [RawProgram.satByInput_toCircuit, hval]
    have h := hC r (fun i =>
      (fieldBasisBitsEquiv basis).symm (fun j => σ (query r i, j)))
    simp only [Equiv.apply_symm_apply] at h
    exact h
  refine ⟨Ψ, List.length_ofFn, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hd
    change Q * f + (p r).numGates ≤ _
    have hg := hp r
    have hb := hB r
    omega
  · intro σ
    simp only [BoolCSP.Satisfies, BoolCSP.constraintAt, Ψ,
      List.getElem_ofFn]
    simp only [Fin.forall_iff, List.length_ofFn]
    exact forall_congr' fun r => forall_congr' fun hr => hlocal σ ⟨r, hr⟩
  · intro σ
    simp only [BoolCSP.unsatCount, BoolCSP.constraintAt, Ψ,
      List.getElem_ofFn, hlocal]
    refine Finset.card_bij (fun j _ => Fin.cast (List.length_ofFn (f := c)) j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro a ha b hb he
      exact Fin.cast_injective _ he
    · intro b hb
      refine ⟨Fin.cast (List.length_ofFn (f := c)).symm b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb
      · rfl

end
end
end PCP.Dinur

