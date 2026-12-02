import Games.FeigeKilian.FixedSet.Assembly

/-!
# Feige--Kilian: decomposing a fixed-set pairing

This file splits a pairing of `Fin a ⊕ Fin b` with `2j` internally paired half-edges on the
`Fin a` side into `FixedSetPairingData`: the internal pairs, the cross pairs and the residual pairs
on the `Fin b` side (`decomposeFixedSetPairing`).  Reassembling these pieces recovers the original
pairing (`assembledPairing_decompose`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The fixed-set data of a pairing `p` of `Fin a ⊕ Fin b` whose internal set on the `Fin a` side
has `2j` elements. -/
noncomputable def decomposeFixedSetPairing {a j b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b)))
    (hcard : (internalLeftSet p).card = 2 * j) :
    FixedSetPairingData a j b where
  internalSet := internalLeftSet p
  internal_card := hcard
  internalPairing := internalLeftPairing p
  crossSet := crossRightSet p
  crossEquiv := crossPairingEquiv p
  residualPairing := residualRightPairing p

lemma decompose_cross_map {a j b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b)))
    (hcard : (internalLeftSet p).card = 2 * j)
    (x : Fin a) (hx : x ∉ internalLeftSet p) :
    (decomposeFixedSetPairing p hcard).crossEquiv
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ =
      crossRightMate p ⟨x, (mem_crossLeftSet_iff p x).mpr (by
        intro h
        exact hx ((mem_internalLeftSet_iff p x).mpr h))⟩ := by
  change crossRightMate p _ = _
  rfl

lemma decompose_cross_inv_map {a j b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b)))
    (hcard : (internalLeftSet p).card = 2 * j)
    (y : Fin b) (hy : y ∈ crossRightSet p) :
    (decomposeFixedSetPairing p hcard).crossEquiv.symm ⟨y, hy⟩ =
      crossLeftMate p ⟨y, hy⟩ := by
  change crossLeftMate p _ = _
  rfl

lemma decompose_residual_map {a j b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b)))
    (hcard : (internalLeftSet p).card = 2 * j)
    (y : Fin b) (hy : y ∉ crossRightSet p) :
    (decomposeFixedSetPairing p hcard).residualPairing.val
        ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ =
      residualRightMate p ⟨y, (mem_residualRightSet_iff p y).mpr (by
        intro h
        exact hy ((mem_crossRightSet_iff p y).mpr h))⟩ := by
  apply Subtype.ext
  rfl

lemma assembledMate_decompose {a j b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b)))
    (hcard : (internalLeftSet p).card = 2 * j) :
    assembledMate (decomposeFixedSetPairing p hcard) = p.val := by
  funext z
  cases z with
  | inl x =>
      by_cases hx : x ∈ internalLeftSet p
      · rw [assembledMate_inl_internal]
        exact (internalLeftMate_spec p ⟨x, hx⟩).symm
      · have hxd : x ∉ (decomposeFixedSetPairing p hcard).internalSet := by
          simpa [decomposeFixedSetPairing] using hx
        rw [assembledMate_inl_cross (decomposeFixedSetPairing p hcard) hxd]
        rw [decompose_cross_map p hcard x hx]
        exact (crossRightMate_spec p ⟨x, (mem_crossLeftSet_iff p x).mpr (by
          intro h
          exact hx ((mem_internalLeftSet_iff p x).mpr h))⟩).symm
  | inr y =>
      by_cases hy : y ∈ crossRightSet p
      · have hyd : y ∈ (decomposeFixedSetPairing p hcard).crossSet := by
          simpa [decomposeFixedSetPairing] using hy
        rw [assembledMate_inr_cross (decomposeFixedSetPairing p hcard) hyd]
        rw [decompose_cross_inv_map p hcard y hy]
        exact (crossLeftMate_right p ⟨y, hy⟩).symm
      · have hyd : y ∉ (decomposeFixedSetPairing p hcard).crossSet := by
          simpa [decomposeFixedSetPairing] using hy
        have hyr : y ∈ residualRightSet p :=
          (mem_residualRightSet_iff p y).mpr (by
            intro h
            exact hy ((mem_crossRightSet_iff p y).mpr h))
        rw [assembledMate_inr_residual (decomposeFixedSetPairing p hcard) hyd]
        rw [decompose_residual_map p hcard y hy]
        exact (residualRightMate_spec p ⟨y, hyr⟩).symm

/-- Assembling the fixed-set data of a pairing recovers the pairing. -/
theorem assembledPairing_decompose {a j b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b)))
    (hcard : (internalLeftSet p).card = 2 * j) :
    assembledPairing (decomposeFixedSetPairing p hcard) = p := by
  apply Subtype.ext
  exact assembledMate_decompose p hcard

end
end
end Games.FeigeKilian
