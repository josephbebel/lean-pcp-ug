import Games.FeigeKilian.FixedSet.Recovery

/-!
# Feige–Kilian: recovering the maps of a fixed-set pairing

The pairing `assembledPairing d` built from fixed-set data `d` determines the internal set, cross
set and residual set of `d`. This file shows that it also determines the maps: on these sets its
internal mate, cross bijection, inverse cross bijection and residual pairing agree pointwise with
the corresponding fields of `d`. These identities are used to show that `d` is recovered from its
assembled pairing.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

lemma internalLeftMate_assembled_apply {a j b : ℕ}
    (d : FixedSetPairingData a j b) (x : Fin a) (hx : x ∈ d.internalSet) :
    (internalLeftMate (assembledPairing d)
      ⟨x, (by simpa only [internalLeftSet_assembled d] using hx)⟩).1 =
      (d.internalPairing.val ⟨x, hx⟩).1 := by
  have h := internalLeftMate_spec (assembledPairing d)
    ⟨x, (by simpa only [internalLeftSet_assembled d] using hx)⟩
  change assembledMate d (Sum.inl x) =
      Sum.inl (internalLeftMate (assembledPairing d)
        ⟨x, (by simpa only [internalLeftSet_assembled d] using hx)⟩).1 at h
  rw [assembledMate_inl_internal d hx] at h
  exact Sum.inl.inj h.symm

lemma crossPairingEquiv_assembled_apply {a j b : ℕ}
    (d : FixedSetPairingData a j b) (x : Fin a) (hx : x ∉ d.internalSet) :
    (crossPairingEquiv (assembledPairing d)
      ⟨x, (mem_crossLeftSet_iff (assembledPairing d) x).mpr (by
        intro h
        have hi : x ∈ internalLeftSet (assembledPairing d) :=
          (mem_internalLeftSet_iff (assembledPairing d) x).mpr h
        have hid : x ∈ d.internalSet := by
          rw [← internalLeftSet_assembled d]
          exact hi
        exact hx hid)⟩).1 =
      (d.crossEquiv
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 := by
  let hx' : x ∈ crossLeftSet (assembledPairing d) :=
    (mem_crossLeftSet_iff (assembledPairing d) x).mpr (by
      intro h
      have hinternal : x ∈ internalLeftSet (assembledPairing d) :=
        (mem_internalLeftSet_iff (assembledPairing d) x).mpr h
      have hinternal' : x ∈ d.internalSet := by
        rw [← internalLeftSet_assembled d]
        exact hinternal
      exact hx hinternal')
  have h := crossRightMate_spec (assembledPairing d) ⟨x, hx'⟩
  change assembledMate d (Sum.inl x) =
      Sum.inr (crossPairingEquiv (assembledPairing d) ⟨x, hx'⟩).1 at h
  rw [assembledMate_inl_cross d hx] at h
  exact Sum.inr.inj h.symm

lemma crossPairingEquiv_assembled_inv_apply {a j b : ℕ}
    (d : FixedSetPairingData a j b) (y : Fin b) (hy : y ∈ d.crossSet) :
    ((crossPairingEquiv (assembledPairing d)).symm
      ⟨y, (by simpa only [crossRightSet_assembled d] using hy)⟩).1 =
      (d.crossEquiv.symm ⟨y, hy⟩).1 := by
  let hy' : y ∈ crossRightSet (assembledPairing d) :=
    by simpa only [crossRightSet_assembled d] using hy
  have h := crossLeftMate_right (assembledPairing d) ⟨y, hy'⟩
  change assembledMate d (Sum.inr y) =
      Sum.inl ((crossPairingEquiv (assembledPairing d)).symm ⟨y, hy'⟩).1 at h
  rw [assembledMate_inr_cross d hy] at h
  exact Sum.inl.inj h.symm

lemma residualPairing_assembled_apply {a j b : ℕ}
    (d : FixedSetPairingData a j b) (y : Fin b) (hy : y ∉ d.crossSet) :
    ((residualRightPairing (assembledPairing d)).val
      ⟨y, (by
        have h : y ∉ crossRightSet (assembledPairing d) := by
          simpa only [crossRightSet_assembled d] using hy
        exact (mem_residualRightSet_iff (assembledPairing d) y).mpr (by
          intro hcross
          exact h ((mem_crossRightSet_iff (assembledPairing d) y).mpr hcross)))⟩).1 =
      (d.residualPairing.val
        ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 := by
  have hres : y ∈ residualRightSet (assembledPairing d) := by
    have hcross : y ∉ crossRightSet (assembledPairing d) := by
      simpa only [crossRightSet_assembled d] using hy
    exact (mem_residualRightSet_iff (assembledPairing d) y).mpr (by
      intro h
      exact hcross ((mem_crossRightSet_iff (assembledPairing d) y).mpr h))
  have h := residualRightMate_spec (assembledPairing d) ⟨y, hres⟩
  change assembledMate d (Sum.inr y) =
      Sum.inr ((residualRightPairing (assembledPairing d)).val
        ⟨y, hres⟩).1 at h
  rw [assembledMate_inr_residual d hy] at h
  exact Sum.inr.inj h.symm

end
end
end Games.FeigeKilian
