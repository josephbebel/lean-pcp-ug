import Games.FeigeKilian.FixedSet.Equiv

/-!
# Feige–Kilian: cardinalities of the parts of a fixed-set pairing

For a pairing of `Fin a ⊕ Fin b` with `j` internal pairs on the fixed side `Fin a`
(`FixedSetPairingData a j b`), there are `C(a, 2j)` choices of the internal set
(`fixedSetInternalCarrier_card`), the cross set has `a - 2j` elements, and the residual set of
outside half-edges has `b - (a - 2j)` elements, an even number because it carries a pairing
(`fixedSetPairingData_residualSet_even`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- There are `C(a, 2j)` subsets of `Fin a` of size `2j`. -/
theorem fixedSetInternalCarrier_card (a j : ℕ) :
    Fintype.card {s : Finset (Fin a) // s.card = 2 * j} = Nat.choose a (2 * j) := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_finset_len (α := Fin a) (2 * j))

lemma fixedSetPairingData_crossSet_card {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    d.crossSet.card = a - 2 * j := by
  have heq := Fintype.card_congr d.crossEquiv
  calc
    d.crossSet.card = Fintype.card (↥d.crossSet) :=
      (Fintype.card_coe d.crossSet).symm
    _ = Fintype.card
        (↥((Finset.univ : Finset (Fin a)) \ d.internalSet)) := heq.symm
    _ = ((Finset.univ : Finset (Fin a)) \ d.internalSet).card :=
      Fintype.card_coe _
    _ = (Finset.univ : Finset (Fin a)).card - d.internalSet.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ _)
    _ = a - 2 * j := by
      rw [Finset.card_univ, Fintype.card_fin, d.internal_card]

lemma fixedSetPairingData_residualSet_card {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    ((Finset.univ : Finset (Fin b)) \ d.crossSet).card = b - (a - 2 * j) := by
  calc
    ((Finset.univ : Finset (Fin b)) \ d.crossSet).card =
        (Finset.univ : Finset (Fin b)).card - d.crossSet.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ _)
    _ = b - (a - 2 * j) := by
      rw [Finset.card_univ, Fintype.card_fin, fixedSetPairingData_crossSet_card d]

/-- The residual outside set of a fixed-set pairing has even size `b - (a - 2j)`. -/
theorem fixedSetPairingData_residualSet_even {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    Even (b - (a - 2 * j)) := by
  have h := finitePairingOn_card_even d.residualPairing
  rw [Fintype.card_coe, fixedSetPairingData_residualSet_card d] at h
  exact h

end
end
end Games.FeigeKilian
