import PCP.Verifier.Query
import PCP.BGHSV04.Bundle.Physical.FullCarrier
import PCP.BGHSV04.Bundle.Paper.ParameterData

/-!
# Fixed-width physical bundled proof encoding

The physical verifier keeps its circuit-specific occurrence carrier, but its binary proof symbols
are encoded in the one max-layer bundle alphabet.  This leaf records only the canonical encoding
and the active-slot readback consumed by the fixed-width physical verifier.
-/

namespace PCP.BGHSV04

noncomputable section

def bundledPhysicalPaddedBinaryProof
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m bundleBits : ℕ}
    (hslot : l ≤ L)
    (hcard : Fintype.card (bundledProofAlphabet F L m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F) :
    PCP.QueryProof (bundledProofLength F m) bundleBits :=
  fun p =>
    paperBundleEncode hcard
      (paperBundlePad hslot
        (bundledPhysicalFieldOracle shiftHeight assignment constraint
          ((Fintype.equivFin (Fin m → F)).symm p)))

theorem bundledPhysicalPaddedBinaryProof_at
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m bundleBits : ℕ}
    (hslot : l ≤ L)
    (hcard : Fintype.card (bundledProofAlphabet F L m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) :
    bundledPhysicalPaddedBinaryProof hslot hcard shiftHeight assignment constraint
        (bundledProofPosition x) =
      paperBundleEncode hcard
        (paperBundlePad hslot
          (bundledPhysicalFieldOracle shiftHeight assignment constraint x)) := by
  simp [bundledPhysicalPaddedBinaryProof, bundledProofPosition]

theorem bundledPhysicalPaddedBinaryProof_decode_at
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m bundleBits : ℕ}
    (hslot : l ≤ L)
    (hcard : Fintype.card (bundledProofAlphabet F L m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) :
    paperBundleDecode
        (A := bundledProofAlphabet F L m)
        (bundledPhysicalPaddedBinaryProof hslot hcard shiftHeight assignment constraint
          (bundledProofPosition x)) =
      some (paperBundlePad hslot
        (bundledPhysicalFieldOracle shiftHeight assignment constraint x)) := by
  rw [bundledPhysicalPaddedBinaryProof_at]
  exact paperBundleDecode_encode hcard _

theorem bundledPhysicalPaddedBinaryProof_active_slot_readback
    {F : Type*} [Fintype F] [Inhabited F]
    {l L m bundleBits : ℕ}
    (hslot : l ≤ L)
    (hcard : Fintype.card (bundledProofAlphabet F L m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (assignment : Fin l → (Fin m → F) → F)
    (constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    (x : Fin m → F) (s : proofOracleSlot l m) :
    (paperBundleDecode
        (A := bundledProofAlphabet F L m)
        (bundledPhysicalPaddedBinaryProof hslot hcard shiftHeight assignment constraint
          (bundledProofPosition x))).map
        (fun bundle => bundle (paperBundleSlotEmbed (m := m) hslot s)) =
      some (bundledPhysicalFieldOracle shiftHeight assignment constraint x s) := by
  rw [bundledPhysicalPaddedBinaryProof_decode_at]
  simp [paperBundlePad_slotEmbed]

end

end PCP.BGHSV04
