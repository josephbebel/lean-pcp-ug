import Codes.Spielman.Circuit.XorHom

/-!
# Circuits for binary linear maps

In chosen bases, a linear map over `ZMod 2` can be evaluated using only XOR gates.
-/

namespace Codes.Spielman

open ForMathlib

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] {m n : ℕ}
  (source : Module.Basis (Fin m) (ZMod 2) V)
  (target : Module.Basis (Fin n) (ZMod 2) W)
  (L : V →ₗ[ZMod 2] W)

/-- Compile a binary linear map on basis-encoded vectors. -/
noncomputable def binaryLinearMapSharedCircuit : SharedBinaryEncoderCircuit m n :=
  xorHomSharedCircuit fun x =>
    binaryBasisBitsEquiv target (L ((binaryBasisBitsEquiv source).symm x))

theorem binaryLinearMapSharedCircuit_eval (x : Fin m → Bool) :
    (binaryLinearMapSharedCircuit source target L).evalOutputs x =
      binaryBasisBitsEquiv target (L ((binaryBasisBitsEquiv source).symm x)) := by
  apply xorHomSharedCircuit_eval
  · rw [binaryBasisBitsEquiv_symm_zero, map_zero]
    funext j
    exact binaryBasisBitsEquiv_zero target j
  · intro a b
    rw [binaryBasisBitsEquiv_symm_xor, map_add]
    funext j
    exact binaryBasisBitsEquiv_add target _ _ j

theorem binaryLinearMapSharedCircuit_eval_encode (v : V) :
    (binaryLinearMapSharedCircuit source target L).evalOutputs (binaryBasisBitsEquiv source v) =
      binaryBasisBitsEquiv target (L v) := by
  rw [binaryLinearMapSharedCircuit_eval, Equiv.symm_apply_apply]

theorem binaryLinearMapSharedCircuit_size_le :
    (binaryLinearMapSharedCircuit source target L).size ≤ n * m :=
  xorHomSharedCircuit_size_le _

/-- The compiler uses the matrix entries of the map in the chosen bases. -/
theorem binaryLinearMapSharedCircuit_eq_matrix :
    binaryLinearMapSharedCircuit source target L =
      parallelXorLinearSharedCircuit (fun j i => binaryBasisBitsEquiv target (L (source i)) j) := by
  unfold binaryLinearMapSharedCircuit xorHomSharedCircuit
  congr 1
  funext j i
  simp only [← binaryBasisBitsEquiv_basis source i, Equiv.symm_apply_apply]

end Codes.Spielman
