import Games.FeigeKilian.FixedSet.OutsideFiber

/-!
# Feige–Kilian: the number of fixed-set pairings as a product

If `b - (a - 2j)` is even, the number of fixed-set pairings `FixedSetPairingData a j b` is

  `C(a, 2j) · (2j)! / (j! 2^j) · C(b, a - 2j) · (a - 2j)! · r! / ((r/2)! 2^(r/2))`

with `r = b - (a - 2j)`: choose the internal set, pair it, choose the cross set, choose the cross
bijection, and pair the residual set. The proof writes the cardinality as a nested sum over the
internal set, its pairing and the cross set, and evaluates each inner sum.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `r = b - (a - 2j)` is even, the number of fixed-set pairings is
`C(a, 2j) (2j)! / (j! 2^j) · C(b, a - 2j) (a - 2j)! · r! / ((r/2)! 2^(r/2))`. -/
theorem fixedSetPairingData_card_cast_eq_product {a j b : ℕ}
    (heven : Even (b - (a - 2 * j))) :
    (Fintype.card (FixedSetPairingData a j b) : ℚ) =
      (Nat.choose a (2 * j) : ℚ) *
        (Nat.factorial (2 * j) : ℚ) /
          ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j) *
        (Nat.choose b (a - 2 * j) : ℚ) *
        (Nat.factorial (a - 2 * j) : ℚ) *
        ((Nat.factorial (b - (a - 2 * j)) : ℚ) /
          ((Nat.factorial ((b - (a - 2 * j)) / 2) : ℚ) *
            (2 : ℚ) ^ ((b - (a - 2 * j)) / 2))) := by
  let C : ℚ :=
    (Nat.choose b (a - 2 * j) : ℚ) *
      (Nat.factorial (a - 2 * j) : ℚ) *
      ((Nat.factorial (b - (a - 2 * j)) : ℚ) /
        ((Nat.factorial ((b - (a - 2 * j)) / 2) : ℚ) *
          (2 : ℚ) ^ ((b - (a - 2 * j)) / 2)))
  have hinner (s : {s : Finset (Fin a) // s.card = 2 * j}) :
      (Fintype.card
        (fixedSetOutsideFiber (a := a) (j := j) (b := b) s) : ℚ) =
        ∑ K : Finset (Fin b),
          (Fintype.card
            (((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
              FinitePairingOn
                (↥((Finset.univ : Finset (Fin b)) \ K))) : ℚ) := by
    change (Fintype.card
      (Σ K : Finset (Fin b),
        ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
          FinitePairingOn
            (↥((Finset.univ : Finset (Fin b)) \ K))) : ℚ) = _
    rw [Fintype.card_sigma, Nat.cast_sum]
  have hinternal (s : {s : Finset (Fin a) // s.card = 2 * j}) :
      (Fintype.card (FinitePairingOn s.1) : ℚ) =
        (Nat.factorial (2 * j) : ℚ) /
          ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j) := by
    have hcard :
        Fintype.card (Fin (2 * j)) = Fintype.card (↥s.1) := by
      rw [Fintype.card_fin, Fintype.card_coe, s.2]
    exact finitePairingOn_card_cast_eq_internalPairingFactor j
      (Fintype.equivOfCardEq hcard)
  calc
    (Fintype.card (FixedSetPairingData a j b) : ℚ) =
        ((∑ s : {s : Finset (Fin a) // s.card = 2 * j},
          ∑ _p : FinitePairingOn s.1,
            ∑ K : Finset (Fin b),
              Fintype.card
                (((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
                  FinitePairingOn
                    (↥((Finset.univ : Finset (Fin b)) \ K)))) : ℚ) := by
      rw [fixedSetPairingData_card_eq_nested_sum]
      simp only [Nat.cast_sum]
    _ = ∑ s : {s : Finset (Fin a) // s.card = 2 * j},
          ∑ _p : FinitePairingOn s.1,
            ∑ K : Finset (Fin b),
              (Fintype.card
                (((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
                  FinitePairingOn
                    (↥((Finset.univ : Finset (Fin b)) \ K))) : ℚ) := by
      rfl
    _ = ∑ s : {s : Finset (Fin a) // s.card = 2 * j},
          ∑ _p : FinitePairingOn s.1,
          (Fintype.card
            (fixedSetOutsideFiber (a := a) (j := j) (b := b) s) : ℚ) := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro p hp
      exact (hinner s).symm
    _ = ∑ s : {s : Finset (Fin a) // s.card = 2 * j},
          ∑ _p : FinitePairingOn s.1, C := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro p hp
      rw [fixedSetOutsideFiber_card_cast (s := s) heven]
    _ = ∑ s : {s : Finset (Fin a) // s.card = 2 * j},
          (Fintype.card (FinitePairingOn s.1) : ℚ) * C := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [Finset.sum_const]
    _ = ∑ s : {s : Finset (Fin a) // s.card = 2 * j},
        ((Nat.factorial (2 * j) : ℚ) /
          ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j)) * C := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hinternal s]
    _ = (Fintype.card {s : Finset (Fin a) // s.card = 2 * j} : ℚ) *
        ((Nat.factorial (2 * j) : ℚ) /
          ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j)) * C := by
      simp [Finset.sum_const]
      ring
    _ = (Nat.choose a (2 * j) : ℚ) *
        ((Nat.factorial (2 * j) : ℚ) /
          ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j)) * C := by
      rw [Fintype.card_finset_len, Fintype.card_fin]
    _ = _ := by
      dsimp [C]
      ring

end
end
end Games.FeigeKilian
