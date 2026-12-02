import Games.FeigeKilian.FixedSet.Decomposition

/-!
# Feige–Kilian: recovering the internal and cross sets

The pairing `assembledPairing d` built from fixed-set data `d` has internal set
`d.internalSet` and cross set `d.crossSet`. Together with the map identities of
`Games.FeigeKilian.FixedSet.MapRecovery` this shows that `d` is recovered from its assembled
pairing.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

lemma internalLeftSet_assembled {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    internalLeftSet (assembledPairing d) = d.internalSet := by
  ext x
  constructor
  · intro hx
    have hx' : ∃ y, assembledMate d (Sum.inl x) = Sum.inl y := by
      exact (mem_internalLeftSet_iff (assembledPairing d) x).mp hx
    by_cases hxin : x ∈ d.internalSet
    · exact hxin
    · rw [assembledMate_inl_cross d hxin] at hx'
      rcases hx' with ⟨w, h⟩
      cases h
  · intro hx
    apply (mem_internalLeftSet_iff (assembledPairing d) x).mpr
    refine ⟨(d.internalPairing.val ⟨x, hx⟩).1, ?_⟩
    change assembledMate d (Sum.inl x) = _
    rw [assembledMate_inl_internal d hx]

lemma crossRightSet_assembled {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    crossRightSet (assembledPairing d) = d.crossSet := by
  ext y
  constructor
  · intro hy
    rcases (mem_crossRightSet_iff (assembledPairing d) y).mp hy with ⟨x, hx⟩
    change assembledMate d (Sum.inl x) = Sum.inr y at hx
    by_cases hxin : x ∈ d.internalSet
    · rw [assembledMate_inl_internal d hxin] at hx
      cases hx
    · rw [assembledMate_inl_cross d hxin] at hx
      have hxy : d.crossEquiv
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxin⟩⟩ = y := by
        exact Sum.inr.inj hx
      rw [← hxy]
      exact (d.crossEquiv
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxin⟩⟩).property
  · intro hy
    apply (mem_crossRightSet_iff (assembledPairing d) y).mpr
    refine ⟨(d.crossEquiv.symm ⟨y, hy⟩).1, ?_⟩
    have hnot := (Finset.mem_sdiff.mp (d.crossEquiv.symm ⟨y, hy⟩).property).2
    change assembledMate d (Sum.inl _) = _
    rw [assembledMate_inl_cross d hnot]
    have hmap :
        (d.crossEquiv (d.crossEquiv.symm ⟨y, hy⟩)).1 = y :=
      congrArg Subtype.val (d.crossEquiv.apply_symm_apply ⟨y, hy⟩)
    exact congrArg Sum.inr hmap

end
end
end Games.FeigeKilian
