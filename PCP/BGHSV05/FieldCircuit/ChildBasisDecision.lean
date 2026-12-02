import PCP.BGHSV05.FieldCircuit.CSPDecision

/-!
# Child acceptance circuit for basis-encoded replies

An answer slot contains a field-answer tag followed by the coordinates
of a field element in a binary basis. The circuit checks the selected
tags and passes the selected payloads directly to the child predicate.
-/

namespace PCP.BGHSV05

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV05.ColoringPredicateBoolCircuit
open PCP.BenSassonSudan

noncomputable section

/-- Read the selected field-answer payloads and test their tags and their
joint acceptance by the child circuit. -/
def fieldChildBasisCircuit {f q n : ℕ} (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    SharedBinaryEncoderCircuit (n * (f + 1)) 1 :=
  compose
    (parallel (fieldChildTagCheckCircuit f position)
      (compose (wireCircuit (fun p => finProdFinEquiv
        (position (finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2.succ))) acceptCircuit))
    andGateSharedCircuit

/-- The wire reindexing adds no gates to the child circuit. -/
theorem fieldChildBasisCircuit_size_le {f q n : ℕ} (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    (fieldChildBasisCircuit position acceptCircuit).size ≤ q + 2 + acceptCircuit.size := by
  rw [fieldChildBasisCircuit, compose_size, parallel_size, compose_size,
    wireCircuit_size, andGateSharedCircuit_size]
  have htag := fieldChildTagCheckCircuit_size_le f position
  omega

/-- Correctness on any vector of tagged answers when present payloads use the
stated binary basis. A selected non-field answer causes rejection. -/
theorem fieldChildBasisCircuit_eval_eq_true_iff
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f q n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (position : Fin q → Fin n)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) (accept : (Fin q → F) → Prop)
    (hacc : ∀ values : Fin q → F, acceptCircuit.evalOutputs
      (fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
        (finProdFinEquiv.symm p).2) 0 = true ↔ accept values)
    (answers : Fin n → PCP.BGHSV04.MixedQueryAnswer f) :
    (fieldChildBasisCircuit position acceptCircuit).evalOutputs
        (fun p => mixedAnswerBits (answers (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) 0 = true ↔
      ∃ values : Fin q → F, (∀ i, answers (position i) =
        Sum.inr (fieldBasisBitsEquiv basis (values i))) ∧ accept values := by
  classical
  let w : Fin (n * (f + 1)) → Bool := fun p =>
    mixedAnswerBits (answers (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  change (fieldChildBasisCircuit position acceptCircuit).evalOutputs w 0 = true ↔ _
  have hzero : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have hone : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
  rw [fieldChildBasisCircuit, compose_evalOutputs, andGateSharedCircuit_eval, parallel_evalOutputs]
  simp only [hzero, hone, Fin.append_left, Fin.append_right, Bool.and_eq_true]
  rw [fieldChildTagCheckCircuit_eval_eq_true_iff, compose_evalOutputs, wireCircuit_evalOutputs]
  have htag : (∀ i, w (finProdFinEquiv (position i, (0 : Fin (f + 1)))) = true) ↔
      ∀ i, ∃ bits, answers (position i) = Sum.inr bits := by
    simp only [w, Equiv.symm_apply_apply, mixedAnswerBits_zero]
  rw [htag]
  have payload (values : Fin q → F)
      (hv : ∀ i, answers (position i) = Sum.inr (fieldBasisBitsEquiv basis (values i))) :
      (fun p : Fin (q * f) => w (finProdFinEquiv
        (position (finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2.succ))) =
        fun p => fieldBasisBitsEquiv basis (values (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2 := by
    funext p
    simp only [w, Equiv.symm_apply_apply, hv, mixedAnswerBits_succ]
  constructor
  · rintro ⟨htags, haccept⟩
    choose bits hbits using htags
    let values (i : Fin q) : F := (fieldBasisBitsEquiv basis).symm (bits i)
    have hv (i : Fin q) : answers (position i) =
        Sum.inr (fieldBasisBitsEquiv basis (values i)) := by
      simp [values, hbits i]
    exact ⟨values, hv, (hacc values).mp (by rwa [← payload values hv])⟩
  · rintro ⟨values, hv, haccept⟩
    refine ⟨fun i => ⟨_, hv i⟩, ?_⟩
    rw [payload values hv]
    exact (hacc values).mpr haccept

end

end PCP.BGHSV05
