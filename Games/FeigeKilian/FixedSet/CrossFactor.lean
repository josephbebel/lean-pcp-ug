import Games.FeigeKilian.FixedSet.PairingFactor

/-!
# Feige–Kilian: the cross-pairing factor

When the internal set `J ⊆ Fin a` has `2j` elements and the cross set `K ⊆ Fin b` has `a - 2j`
elements, there are `(a - 2j)!` bijections from `Fin a \ J` to `K`. This is the cross factor in
the product formula for the number of fixed-set pairings.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `|J| = 2j` and `|K| = a - 2j`, there are `(a - 2j)!` bijections `Fin a \ J ≃ K`. -/
theorem fixedSetCrossEquiv_card {a j b : ℕ}
    (J : Finset (Fin a)) (hJ : J.card = 2 * j)
    (K : Finset (Fin b)) (hK : K.card = a - 2 * j) :
    Fintype.card
        ((↥((Finset.univ : Finset (Fin a)) \ J)) ≃ ↥K) =
      Nat.factorial (a - 2 * j) := by
  have hdomain :
      Fintype.card (↥((Finset.univ : Finset (Fin a)) \ J)) =
        a - 2 * j := by
    calc
      Fintype.card (↥((Finset.univ : Finset (Fin a)) \ J)) =
          ((Finset.univ : Finset (Fin a)) \ J).card :=
        Fintype.card_coe _
      _ = (Finset.univ : Finset (Fin a)).card - J.card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      _ = a - 2 * j := by
        rw [Finset.card_univ, Fintype.card_fin, hJ]
  have hcard :
      Fintype.card (↥((Finset.univ : Finset (Fin a)) \ J)) =
        Fintype.card (↥K) := by
    rw [hdomain, Fintype.card_coe, hK]
  calc
    Fintype.card
        ((↥((Finset.univ : Finset (Fin a)) \ J)) ≃ ↥K) =
        (Fintype.card (↥((Finset.univ : Finset (Fin a)) \ J))).factorial :=
      Fintype.card_equiv (Fintype.equivOfCardEq hcard)
    _ = Nat.factorial (a - 2 * j) := by rw [hdomain]

end
end
end Games.FeigeKilian
