import Games.FeigeKilian.FixedSet.DataRecovery

/-!
# Feige--Kilian: fixed-set pairings and their decomposition data

The pairings of `Fin a ⊕ Fin b` with exactly `2j` internally paired half-edges on the `Fin a`
side are in bijection with `FixedSetPairingData a j b` (`fixedSetPairingDataEquiv`).  This is the
bijection behind the product formula for the number of configurations with a prescribed number of
edges inside a fixed vertex set.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The pairings of `Fin a ⊕ Fin b` in which exactly `2j` half-edges of `Fin a` are paired within
`Fin a`. -/
def fixedSetPairingWithInternalCard (a j b : ℕ) :=
  {p : FinitePairingOn (Sum (Fin a) (Fin b)) // (internalLeftSet p).card = 2 * j}

noncomputable instance fixedSetPairingWithInternalCardFintype (a j b : ℕ) :
    Fintype (fixedSetPairingWithInternalCard a j b) := by
  unfold fixedSetPairingWithInternalCard
  infer_instance

/-- Fixed-set data assembled into a pairing with `2j` internally paired half-edges. -/
noncomputable def assembleFixedSetPairing {a j b : ℕ} :
    FixedSetPairingData a j b → fixedSetPairingWithInternalCard a j b :=
  fun d => ⟨assembledPairing d, by
    rw [internalLeftSet_assembled d]
    exact d.internal_card⟩

/-- The fixed-set data of a pairing with `2j` internally paired half-edges. -/
noncomputable def decomposeFixedSetPairingWithInternalCard {a j b : ℕ} :
    fixedSetPairingWithInternalCard a j b → FixedSetPairingData a j b :=
  fun p => decomposeFixedSetPairing p.1 p.2

/-- Fixed-set data correspond bijectively to pairings of `Fin a ⊕ Fin b` with `2j` internally
paired half-edges on the `Fin a` side. -/
noncomputable def fixedSetPairingDataEquiv {a j b : ℕ} :
    FixedSetPairingData a j b ≃ fixedSetPairingWithInternalCard a j b where
  toFun := assembleFixedSetPairing
  invFun := decomposeFixedSetPairingWithInternalCard
  left_inv d := recoveredFixedSetPairingData_eq d
  right_inv p := by
    apply Subtype.ext
    exact assembledPairing_decompose p.1 p.2

end
end
end Games.FeigeKilian
