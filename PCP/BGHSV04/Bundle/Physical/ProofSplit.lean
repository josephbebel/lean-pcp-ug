import PCP.BGHSV04.Bundle.Physical.Edge

/-!
# The global malformed/valid split for the physical bundled proof

The physical verifier stores all proof-oracle components in one symbol at an ambient point.  This
file proves the corresponding global case split of a binary proof, before any local query is
sampled (`bundledPhysicalProof_unbundle_or_invalid`): either some symbol does not decode, or the
proof is the encoding of `bundledPhysicalFieldOracle` for some assignment and constraint tables.
In the second case the tables are recovered by inverting the cyclic shifts of Equation (5), so they
are global tables rather than one locally decoded word.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The `k`-fold iterate of `leftCyclicShift`, the inverse of `rightCyclicShiftIterate k`. -/
def bundledPhysicalLeftCyclicShiftIterate
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) : Fin m → F :=
  (leftCyclicShift (F := F))^[k] x

theorem bundledPhysicalLeftCyclicShiftIterate_right
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    bundledPhysicalLeftCyclicShiftIterate k
        (rightCyclicShiftIterate k x) = x := by
  change (leftCyclicShift (F := F))^[k]
      ((rightCyclicShift (F := F))^[k] x) = x
  exact (Function.LeftInverse.iterate
    (leftCyclicShift_rightCyclicShift (F := F)) k) x

/-- Every bundled binary proof either has a symbol that does not decode, or decodes at every point
`x` to `bundledPhysicalFieldOracle shiftHeight assignment constraint x` for some assignment and
constraint tables, and is then the encoding of that oracle. -/
theorem bundledPhysicalProof_unbundle_or_invalid
    {F : Type*} [Fintype F] {l m bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l m) ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (proof : Fin (bundledProofLength F m) → Fin (2 ^ bundleBits)) :
    (∃ p, fieldSymbolDecode (F := bundledProofAlphabet F l m) (proof p) = none) ∨
      (∃ assignment : Fin l → (Fin m → F) → F,
        ∃ constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F,
          (∀ x,
            fieldSymbolDecode (F := bundledProofAlphabet F l m)
              (proof (bundledProofPosition x)) =
              some (bundledPhysicalFieldOracle shiftHeight assignment constraint x)) ∧
          (∀ x,
            fieldSymbolEncode hcard (bundledPhysicalFieldOracle shiftHeight assignment constraint x) =
              proof (bundledProofPosition x))) := by
  classical
  by_cases hvalid : ∀ p, ∃ z, fieldSymbolDecode (F := bundledProofAlphabet F l m)
      (proof p) = some z
  · right
    let decoded : Fin (bundledProofLength F m) → bundledProofAlphabet F l m := fun p =>
      Classical.choose (hvalid p)
    let decodedAt : (Fin m → F) → bundledProofAlphabet F l m := fun x =>
      decoded (bundledProofPosition x)
    let assignment : Fin l → (Fin m → F) → F := fun i x =>
      decodedAt (bundledPhysicalLeftCyclicShiftIterate (i.val / shiftHeight) x)
        (assignmentSlot i)
    let constraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F := fun i j b x =>
      decodedAt (bundledPhysicalLeftCyclicShiftIterate (j.val + i.val / shiftHeight) x)
        (constraintSlot i j b)
    have hdecodedAt (x : Fin m → F) :
        fieldSymbolDecode (F := bundledProofAlphabet F l m)
            (proof (bundledProofPosition x)) = some (decodedAt x) := by
      exact Classical.choose_spec (hvalid (bundledProofPosition x))
    have hphysical (x : Fin m → F) :
        bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x := by
      funext s
      cases s with
      | inl i =>
          change assignment i
              (rightCyclicShiftIterate (i.val / shiftHeight) x) =
            decodedAt x (assignmentSlot i)
          dsimp [assignment]
          rw [bundledPhysicalLeftCyclicShiftIterate_right]
      | inr q =>
          rcases q with ⟨i, j, b⟩
          change constraint i j b
              (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x) =
            decodedAt x (constraintSlot i j b)
          dsimp [constraint]
          rw [bundledPhysicalLeftCyclicShiftIterate_right]
    refine ⟨assignment, constraint, ?_, ?_⟩
    · intro x
      rw [hdecodedAt x, hphysical x]
    · intro x
      rw [hphysical x]
      exact fieldSymbolEncode_decode_of_some hcard (hdecodedAt x)
  · left
    have hbad : ∃ p, ¬ ∃ z,
        fieldSymbolDecode (F := bundledProofAlphabet F l m) (proof p) = some z :=
      Classical.not_forall.mp hvalid
    rcases hbad with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    cases hd : fieldSymbolDecode (F := bundledProofAlphabet F l m) (proof p) with
    | none => rfl
    | some z => exact (hp ⟨z, hd⟩).elim

end

end
end PCP.BGHSV04
