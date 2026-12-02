import PCP.BGHSV04.Bundle.Physical.Proof
import PCP.BGHSV04.Bundle.Physical.ECC
import PCP.BGHSV04.Bundle.Paper.Carrier

/-!
# The physical and paper bundles agree in dimension one

At the final Short-PCP dimension `m = 1`, the physical occurrence-indexed bundle
(`bundledPhysicalFieldOracle`) and the bundled proof oracle in the paper's indexing
(`paperBundledFieldOracle`) use the same point/component alphabet.  The two shift operators may be
applied with different exponents, but every cyclic shift of a one-coordinate word is the identity,
so the two oracles, and their binary encodings, coincide
(`bundledPhysicalFieldOracle_one_eq_paperBundledFieldOracle`,
`bundledPhysicalBinaryProof_one_eq_paperBundledBinaryProof`).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The proof part of a binary word with a `K`-bit input prefix: the bits after the first `K`. -/
def binaryProofTail
    {K answerBits proofLen : ℕ}
    (z : Fin (K + binaryProofLength answerBits proofLen) → Fin 2) :
    Fin (binaryProofLength answerBits proofLen) → Fin 2 :=
  fun p => z (Fin.natAdd K p)

theorem binaryDecodedProofNearest_zeroInputBinaryProof_tail
    {K answerBits proofLen : ℕ}
    (z : Fin (K + binaryProofLength answerBits proofLen) → Fin 2) :
    binaryDecodedProofNearest
        (zeroInputBinaryProof (binaryProofTail z)) =
      binaryDecodedProofNearest z := by
  funext i j
  simp [binaryDecodedProofNearest, binaryProofTail, zeroInputBinaryProof]

theorem rightCyclicShiftIterate_one_eq
    {F : Type*} (k : ℕ) (x : Fin 1 → F) :
    rightCyclicShiftIterate k x = x := by
  have hshift : rightCyclicShift x = x := by
    funext i
    fin_cases i
    rfl
  induction k with
  | zero => rfl
  | succ k ih =>
      change rightCyclicShiftIterate k (rightCyclicShift x) = x
      rw [hshift, ih]

theorem bundledPhysicalFieldOracle_one_eq_paperBundledFieldOracle
    {F : Type*} [Field F]
    {l : ℕ} [NeZero (1 : ℕ)]
    (h : ℕ) (hh : 0 < h)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin (1 + 1) → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) :
    bundledPhysicalFieldOracle 1 assignment constraint x =
      paperBundledFieldOracle assignment constraint h hh x := by
  funext s
  cases s with
  | inl i =>
      change assignment i (rightCyclicShiftIterate (i.val / 1) x) =
        assignment i (paperCyclicShiftIterate (i.val / h) x)
      rw [rightCyclicShiftIterate_one_eq, paperCyclicShiftIterate_one_eq]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      change constraint i j b (rightCyclicShiftIterate (j.val + i.val / 1) x) =
        constraint i j b (paperCyclicShiftIterate (j.val + i.val / h) x)
      rw [rightCyclicShiftIterate_one_eq, paperCyclicShiftIterate_one_eq]

theorem bundledPhysical_hencode_of_paper_hencode
    {F : Type*} [Field F] [Fintype F]
    {K l answerBits : ℕ} [NeZero (1 : ℕ)]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin (1 + 1) → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength answerBits (bundledProofLength F 1)) → Fin 2)
    (hencode : ∀ p : paperBundledOneDimensionalSlot (F := F),
      paperBundleEncode hcard
          (paperBundledFieldOracle assignment constraint h hh
            ((Fintype.equivFin (Fin 1 → F)).symm p.1)) =
        Fin.ofBits (binaryDecodedProofNearest z p.1)) :
    ∀ x : Fin 1 → F,
      fieldSymbolEncode hcard
          (bundledPhysicalFieldOracle 1 assignment constraint x) =
        Fin.ofBits (binaryDecodedProofNearest
          (zeroInputBinaryProof (binaryProofTail z))
          (bundledProofPosition x)) := by
  intro x
  let p : paperBundledOneDimensionalSlot (F := F) :=
    paperBundledOneDimensionalSlotOfPoint x
  have hpx :
      (Fintype.equivFin (Fin 1 → F)).symm p.1 = x := by
    simp [p, paperBundledOneDimensionalSlotOfPoint]
  have hpos : p.1 = bundledProofPosition x := by
    rfl
  have hp := hencode p
  have horacle := bundledPhysicalFieldOracle_one_eq_paperBundledFieldOracle
    (h := h) (hh := hh) assignment constraint x
  have hnearest := binaryDecodedProofNearest_zeroInputBinaryProof_tail (z := z)
  rw [horacle]
  calc
    fieldSymbolEncode hcard
        (paperBundledFieldOracle assignment constraint h hh x) =
      paperBundleEncode hcard
        (paperBundledFieldOracle assignment constraint h hh x) := by
          rfl
    _ = Fin.ofBits (binaryDecodedProofNearest z p.1) := by
      rw [← hpx]
      exact hp
    _ = Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x)) := by
      rw [hpos]
    _ = Fin.ofBits (binaryDecodedProofNearest
        (zeroInputBinaryProof (binaryProofTail z))
        (bundledProofPosition x)) := by
      exact congrArg (fun bits => Fin.ofBits bits)
        (congrFun hnearest (bundledProofPosition x)).symm

/-- In dimension one the physical binary proof equals the paper's bundled binary proof. -/
theorem bundledPhysicalBinaryProof_one_eq_paperBundledBinaryProof
    {F : Type*} [Field F] [Fintype F]
    {l answerBits : ℕ} [NeZero (1 : ℕ)]
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin (1 + 1) → Fin 2 → (Fin 1 → F) → F) :
    bundledPhysicalBinaryProof hcard 1 assignment constraint =
      paperBundledBinaryProof h hh hcard assignment constraint := by
  funext p
  simp only [bundledPhysicalBinaryProof, paperBundledBinaryProof]
  rw [bundledPhysicalFieldOracle_one_eq_paperBundledFieldOracle (h := h) (hh := hh)]
  rfl

end

end
end PCP.BGHSV04
