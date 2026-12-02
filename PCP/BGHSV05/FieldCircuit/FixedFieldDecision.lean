import PCP.BGHSV05.FieldCircuit.CSPBasisDecision

/-!
# Specializing a field circuit at a public field value

The verifier seed fixes the first field argument of each local check.
Constant gates supply this argument. The remaining wires carry the values
read from the proof and the input bit.
-/

namespace PCP.BGHSV05

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

noncomputable section

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {d f n k : ℕ}

/-- Prepend the encoded coordinates of a public field element. -/
def fixedFieldPrefixCircuit (basis : Module.Basis (Fin f) (ZMod 2) F) (x : F) (n : ℕ) :
    SharedBinaryEncoderCircuit n (f + n) :=
  parallel (fieldConstantSharedCircuit basis n x) (wireCircuit id)

theorem fixedFieldPrefixCircuit_eval (basis : Module.Basis (Fin f) (ZMod 2) F) (x : F)
    (w : Fin n → Bool) :
    (fixedFieldPrefixCircuit basis x n).evalOutputs w =
      Fin.append (fieldBasisBitsEquiv basis x) w := by
  rw [fixedFieldPrefixCircuit, parallel_evalOutputs, fieldConstantSharedCircuit_eval,
    wireCircuit_evalOutputs]
  rfl

theorem fixedFieldPrefixCircuit_size_le (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x : F) (n : ℕ) : (fixedFieldPrefixCircuit basis x n).size ≤ f := by
  rw [fixedFieldPrefixCircuit, parallel_size, wireCircuit_size, Nat.add_zero]
  exact fieldConstantSharedCircuit_size_le basis n x

/-- Fix the field prefix of an input-condition decision circuit. -/
def fixFieldDecisionPrefix (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x : F) (C : SharedBinaryEncoderCircuit (f + n) k) : SharedBinaryEncoderCircuit n k :=
  compose (fixedFieldPrefixCircuit basis x n) C

theorem fixFieldDecisionPrefix_eval (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x : F) (C : SharedBinaryEncoderCircuit (f + n) k) (w : Fin n → Bool) :
    (fixFieldDecisionPrefix basis x C).evalOutputs w =
      C.evalOutputs (Fin.append (fieldBasisBitsEquiv basis x) w) := by
  rw [fixFieldDecisionPrefix, compose_evalOutputs, fixedFieldPrefixCircuit_eval]

theorem fixFieldDecisionPrefix_size_le (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x : F) (C : SharedBinaryEncoderCircuit (f + n) k) :
    (fixFieldDecisionPrefix basis x C).size ≤ f + C.size := by
  rw [fixFieldDecisionPrefix, compose_size]
  exact Nat.add_le_add (fixedFieldPrefixCircuit_size_le basis x n) le_rfl

/-- Read the sample, neighbors, and claimed value in the order of the
tail-equation circuit. The input word contains the sample prefix, then
the claimed value and the neighbors. -/
def fixedSampleTailWires (d f : ℕ) :
    Fin ((d + 1) * f + f) → Fin (f + (d + 1) * f) :=
  Fin.addCases
    (fun p =>
      let i := (finProdFinEquiv.symm p).1
      let j := (finProdFinEquiv.symm p).2
      Fin.cases (Fin.castAdd ((d + 1) * f) j)
        (fun l : Fin d => Fin.natAdd f (finProdFinEquiv (l.succ, j))) i)
    (fun j => Fin.natAdd f (finProdFinEquiv ((0 : Fin (d + 1)), j)))

/-- Supply the public sample to the tail-equation circuit. The remaining
word contains the claimed value followed by the neighbor values. -/
def fixedSampleTailCircuit (basis : Module.Basis (Fin f) (ZMod 2) F)
    (sample : F) (C : SharedBinaryEncoderCircuit ((d + 1) * f + f) 1) :
    SharedBinaryEncoderCircuit ((d + 1) * f) 1 :=
  fixFieldDecisionPrefix basis sample (compose (wireCircuit (fixedSampleTailWires d f)) C)

theorem fixedSampleTailCircuit_size_le (basis : Module.Basis (Fin f) (ZMod 2) F)
    (sample : F) (C : SharedBinaryEncoderCircuit ((d + 1) * f + f) 1) :
    (fixedSampleTailCircuit basis sample C).size ≤ f + C.size := by
  unfold fixedSampleTailCircuit
  exact (fixFieldDecisionPrefix_size_le _ _ _).trans_eq (by rw [compose_size, wireCircuit_size,
    Nat.zero_add])

theorem fixedSampleTailCircuit_eval (basis : Module.Basis (Fin f) (ZMod 2) F)
    (sample : F) (C : SharedBinaryEncoderCircuit ((d + 1) * f + f) 1)
    (x : Fin (d + 1) → F) :
    (fixedSampleTailCircuit basis sample C).evalOutputs
        (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2) =
      C.evalOutputs (Fin.append
        (fun i : Fin ((d + 1) * f) =>
          fieldBasisBitsEquiv basis
            (Fin.cons sample (Fin.tail x) (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)
        (fieldBasisBitsEquiv basis (x 0))) := by
  rw [fixedSampleTailCircuit, fixFieldDecisionPrefix_eval, compose_evalOutputs,
    wireCircuit_evalOutputs]
  congr 1
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro p
    obtain ⟨⟨i, bit⟩, rfl⟩ := finProdFinEquiv.surjective p
    refine Fin.cases ?_ (fun k : Fin d => ?_) i
    · simp only [fixedSampleTailWires, Fin.addCases_left, Equiv.symm_apply_apply,
        Fin.cases_zero, Fin.append_left, Fin.cons_zero]
    · simp only [fixedSampleTailWires, Fin.addCases_left, Equiv.symm_apply_apply,
        Fin.cases_succ, Fin.append_left, Fin.append_right, Fin.cons_succ, Fin.tail_def]
  · intro bit
    simp only [fixedSampleTailWires, Fin.addCases_right, Fin.append_right,
      Equiv.symm_apply_apply]

/-- The polynomial constraint component in the assembled CSP's layout. -/
theorem fixedSampleConstraintCircuit_eval (basis : Module.Basis (Fin f) (ZMod 2) F)
    (sample : F) (poly : MvPolynomial (Fin (d + 1)) F) (x : Fin (d + 1) → F) :
    (fixedSampleTailCircuit basis sample (fieldConstraintTailEquationSharedCircuit basis poly)).evalOutputs
        (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2) 0 = true ↔
      x 0 = MvPolynomial.eval (Fin.cons sample (Fin.tail x)) poly := by
  rw [fixedSampleTailCircuit_eval]
  exact fieldConstraintTailEquationSharedCircuit_eval basis poly _ _

end

end PCP.BGHSV05
