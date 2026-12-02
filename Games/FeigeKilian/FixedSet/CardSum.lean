import Games.FeigeKilian.FixedSet.ResidualFactor

/-!
# Feige--Kilian: the fixed-set pairing data as a nested sum

This file identifies `FixedSetPairingData a j b` with an iterated sigma type over its fields: the
set of internally paired half-edges, its pairing, the set of outside half-edges used by cross
pairs, the cross bijection, and the residual pairing.  This gives the `Fintype` instance and
expresses the number of such data as a nested finite sum (`fixedSetPairingData_card_eq_nested_sum`),
into which the factor counts of the individual fields are substituted elsewhere.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- `FixedSetPairingData a j b` written as an iterated sigma type over its fields. -/
def fixedSetPairingDataSigma (a j b : ℕ) :=
  Σ s : {s : Finset (Fin a) // s.card = 2 * j},
    Σ _p : FinitePairingOn s.1,
      Σ K : Finset (Fin b),
        ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
          FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ K))

noncomputable instance fixedSetPairingDataSigmaFintype (a j b : ℕ) :
    Fintype (fixedSetPairingDataSigma a j b) := by
  unfold fixedSetPairingDataSigma
  infer_instance

/-- `FixedSetPairingData a j b` is equivalent to the iterated sigma type
`fixedSetPairingDataSigma a j b`. -/
noncomputable def fixedSetPairingDataSigmaEquiv {a j b : ℕ} :
    FixedSetPairingData a j b ≃ fixedSetPairingDataSigma a j b where
  toFun d :=
    ⟨⟨d.internalSet, d.internal_card⟩, d.internalPairing, d.crossSet,
      ⟨d.crossEquiv, d.residualPairing⟩⟩
  invFun x :=
    ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv d := by
    cases d
    rfl
  right_inv x := by
    cases x with
    | mk s x =>
      cases x with
      | mk _p x =>
        cases x with
        | mk K x =>
          cases x
          rfl

noncomputable instance fixedSetPairingDataFintype (a j b : ℕ) :
    Fintype (FixedSetPairingData a j b) :=
  Fintype.ofEquiv (fixedSetPairingDataSigma a j b)
    (fixedSetPairingDataSigmaEquiv).symm

/-- The number of fixed-set pairing data, as a sum over the internal set, its pairing and the cross
set of the number of cross bijections and residual pairings. -/
theorem fixedSetPairingData_card_eq_nested_sum {a j b : ℕ} :
    Fintype.card (FixedSetPairingData a j b) =
      ∑ s : {s : Finset (Fin a) // s.card = 2 * j},
        ∑ _p : FinitePairingOn s.1,
          ∑ K : Finset (Fin b),
            Fintype.card
              (((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
                FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ K))) := by
  rw [Fintype.card_congr fixedSetPairingDataSigmaEquiv]
  change Fintype.card
      (Σ s : {s : Finset (Fin a) // s.card = 2 * j},
        Σ _p : FinitePairingOn s.1,
          Σ K : Finset (Fin b),
            ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
              FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ K))) = _
  simp only [Fintype.card_sigma]

end
end
end Games.FeigeKilian
