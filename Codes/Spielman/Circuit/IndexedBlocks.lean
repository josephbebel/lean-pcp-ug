import Codes.Spielman.TannerCircuit

/-!
# Circuits on indexed input blocks

Apply a family of circuits to selected input wires and concatenate their outputs
in block order. Input blocks may overlap or repeat.
-/

namespace Codes.Spielman

open SharedBinaryEncoderCircuit

noncomputable section

/-- Apply each local circuit to its chosen input wires. -/
def mapIndexedBlocks {inputs width outputWidth blocks : ℕ}
    (inputIndex : Fin blocks → Fin width → Fin inputs)
    (localCircuit : Fin blocks → SharedBinaryEncoderCircuit width outputWidth) :
    SharedBinaryEncoderCircuit inputs (outputWidth * blocks) :=
  parallelFixedOutput fun i => compose (wireCircuit (inputIndex i)) (localCircuit i)

theorem mapIndexedBlocks_eval_apply {inputs width outputWidth blocks : ℕ}
    (inputIndex : Fin blocks → Fin width → Fin inputs)
    (localCircuit : Fin blocks → SharedBinaryEncoderCircuit width outputWidth)
    (word : Fin inputs → Bool) (i : Fin blocks) (j : Fin outputWidth) :
    (mapIndexedBlocks inputIndex localCircuit).evalOutputs word (parallelFixedOutputIndex i j) =
      (localCircuit i).evalOutputs (word ∘ inputIndex i) j := by
  rw [mapIndexedBlocks, parallelFixedOutput_evalOutputs_apply, compose_evalOutputs,
    wireCircuit_evalOutputs]
  rfl

theorem mapIndexedBlocks_size_le {inputs width outputWidth blocks bound : ℕ}
    (inputIndex : Fin blocks → Fin width → Fin inputs)
    (localCircuit : Fin blocks → SharedBinaryEncoderCircuit width outputWidth)
    (hsize : ∀ i, (localCircuit i).size ≤ bound) :
    (mapIndexedBlocks inputIndex localCircuit).size ≤ blocks * bound := by
  apply parallelFixedOutput_size_le
  intro i
  simpa only [compose_size, wireCircuit_size, Nat.zero_add] using hsize i

end

end Codes.Spielman
