import Games.FeigeKilian.FixedSet.Residual

/-!
# Feige--Kilian: assembling a fixed-set pairing

For the fixed-set count of the configuration model, the half-edges are split into `a` half-edges
at a fixed vertex set (`Fin a`) and `b` half-edges elsewhere (`Fin b`).  A pairing of
`Fin a ⊕ Fin b` is described by `FixedSetPairingData`: `2j` fixed-side half-edges paired among
themselves, the remaining fixed-side half-edges matched bijectively to outside half-edges, and the
remaining outside half-edges paired among themselves.  This file assembles such data into one
pairing, `assembledPairing`.  The three cases on each side are kept explicit so that the inverse
decomposition recovers the same data directly.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The data of a pairing of `Fin a ⊕ Fin b` with exactly `j` internal pairs on the `Fin a` side:
the set of `2j` internally paired half-edges and their pairing, the set of outside half-edges
matched to the other `a - 2j` fixed-side half-edges together with that bijection (the cross
pairs), and a pairing of the outside half-edges not used by cross pairs. -/
structure FixedSetPairingData (a j : ℕ) (b : ℕ) where
  internalSet : Finset (Fin a)
  internal_card : internalSet.card = 2 * j
  internalPairing : FinitePairingOn internalSet
  crossSet : Finset (Fin b)
  crossEquiv :
    (↥((Finset.univ : Finset (Fin a)) \ internalSet)) ≃ crossSet
  residualPairing :
    FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ crossSet))

/-- The mate map of the pairing described by `FixedSetPairingData`: internal half-edges go to their
internal partner, cross half-edges to their partner on the other side, and residual outside
half-edges to their residual partner. -/
def assembledMate {a j b : ℕ} (d : FixedSetPairingData a j b) :
    Sum (Fin a) (Fin b) → Sum (Fin a) (Fin b) := by
  intro x
  cases x with
  | inl x =>
      by_cases hx : x ∈ d.internalSet
      · exact Sum.inl (d.internalPairing.val ⟨x, hx⟩).1
      · exact Sum.inr
          (d.crossEquiv ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
  | inr y =>
      by_cases hy : y ∈ d.crossSet
      · exact Sum.inl (d.crossEquiv.symm ⟨y, hy⟩).1
      · exact Sum.inr
          (d.residualPairing.val
            ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1

lemma assembledMate_inl_internal {a j b : ℕ}
    (d : FixedSetPairingData a j b) {x : Fin a} (hx : x ∈ d.internalSet) :
    assembledMate d (Sum.inl x) = Sum.inl (d.internalPairing.val ⟨x, hx⟩).1 := by
  simp [assembledMate, hx]

lemma assembledMate_inl_cross {a j b : ℕ}
    (d : FixedSetPairingData a j b) {x : Fin a} (hx : x ∉ d.internalSet) :
    assembledMate d (Sum.inl x) =
      Sum.inr (d.crossEquiv
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 := by
  simp [assembledMate, hx]

lemma assembledMate_inr_cross {a j b : ℕ}
    (d : FixedSetPairingData a j b) {y : Fin b} (hy : y ∈ d.crossSet) :
    assembledMate d (Sum.inr y) = Sum.inl (d.crossEquiv.symm ⟨y, hy⟩).1 := by
  simp [assembledMate, hy]

lemma assembledMate_inr_residual {a j b : ℕ}
    (d : FixedSetPairingData a j b) {y : Fin b} (hy : y ∉ d.crossSet) :
    assembledMate d (Sum.inr y) =
      Sum.inr (d.residualPairing.val
        ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 := by
  simp [assembledMate, hy]

lemma assembledMate_involutive {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    Function.Involutive (assembledMate d) := by
  intro x
  cases x with
  | inl x =>
      by_cases hx : x ∈ d.internalSet
      · rw [assembledMate_inl_internal d hx]
        rw [assembledMate_inl_internal d (d.internalPairing.val ⟨x, hx⟩).property]
        congr 1
        exact congrArg Subtype.val (d.internalPairing.property.1 ⟨x, hx⟩)
      · rw [assembledMate_inl_cross d hx]
        rw [assembledMate_inr_cross d (d.crossEquiv ⟨x,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).property]
        congr 1
        exact congrArg Subtype.val (d.crossEquiv.symm_apply_apply ⟨x,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  | inr y =>
      by_cases hy : y ∈ d.crossSet
      · rw [assembledMate_inr_cross d hy]
        have hnot := (Finset.mem_sdiff.mp
          (d.crossEquiv.symm ⟨y, hy⟩).property).2
        rw [assembledMate_inl_cross d hnot]
        congr 1
        exact congrArg Subtype.val (d.crossEquiv.apply_symm_apply ⟨y, hy⟩)
      · rw [assembledMate_inr_residual d hy]
        have hnot := (Finset.mem_sdiff.mp
          (d.residualPairing.val
            ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).property).2
        rw [assembledMate_inr_residual d hnot]
        congr 1
        exact congrArg Subtype.val (d.residualPairing.property.1
          ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩)

lemma assembledMate_fixedFree {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    ∀ x, assembledMate d x ≠ x := by
  intro x
  cases x with
  | inl x =>
      by_cases hx : x ∈ d.internalSet
      · rw [assembledMate_inl_internal d hx]
        intro h
        apply d.internalPairing.property.2 ⟨x, hx⟩
        apply Subtype.ext
        exact Sum.inl.inj h
      · rw [assembledMate_inl_cross d hx]
        intro h
        cases h
  | inr y =>
      by_cases hy : y ∈ d.crossSet
      · rw [assembledMate_inr_cross d hy]
        intro h
        cases h
      · rw [assembledMate_inr_residual d hy]
        intro h
        apply d.residualPairing.property.2
          ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩
        apply Subtype.ext
        exact Sum.inr.inj h

/-- The pairing of `Fin a ⊕ Fin b` assembled from `FixedSetPairingData`. -/
def assembledPairing {a j b : ℕ} (d : FixedSetPairingData a j b) :
    FinitePairingOn (Sum (Fin a) (Fin b)) :=
  ⟨assembledMate d, assembledMate_involutive d, assembledMate_fixedFree d⟩

end
end
end Games.FeigeKilian
