import Games.FeigeKilian.FixedSet.CardSum

/-!
# Feige--Kilian: the outside fiber of a fixed internal set

Fix a set `s ⊆ Fin a` of `2j` left half-edges that are paired among themselves. The rest of a
pairing of `Fin a ⊕ Fin b` consists of a set `K ⊆ Fin b`, a bijection from the `a - 2j` remaining
left half-edges onto `K` (the cross pairs), and a pairing of `Fin b \ K` (the residual pairs).
The bijection forces `|K| = a - 2j`, so the count of these data is
`C(b, a - 2j) · (a - 2j)! · (b - (a - 2j))! / (((b - (a - 2j)) / 2)! · 2^((b - (a - 2j)) / 2))`
(`fixedSetOutsideFiber_card_cast`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The data completing a pairing outside a fixed internal set `s`: a set `K ⊆ Fin b`, a
bijection from `Fin a \ s` onto `K`, and a pairing of `Fin b \ K`. -/
def fixedSetOutsideFiber {a j b : ℕ}
    (s : {s : Finset (Fin a) // s.card = 2 * j}) :=
  Σ K : Finset (Fin b),
    ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K) ×
      FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ K))

/-- `fixedSetOutsideFiber s` with `K` restricted to sets of the forced size `a - 2j`. -/
def fixedSetOutsideFiberValid {a j b : ℕ}
    (s : {s : Finset (Fin a) // s.card = 2 * j}) :=
  Σ K : {K : Finset (Fin b) // K.card = a - 2 * j},
    ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K.1) ×
      FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ K.1))

noncomputable instance fixedSetOutsideFiberFintype (a j b : ℕ)
    (s : {s : Finset (Fin a) // s.card = 2 * j}) :
    Fintype (fixedSetOutsideFiber (a := a) (j := j) (b := b) s) := by
  unfold fixedSetOutsideFiber
  infer_instance

noncomputable instance fixedSetOutsideFiberValidFintype (a j b : ℕ)
    (s : {s : Finset (Fin a) // s.card = 2 * j}) :
    Fintype (fixedSetOutsideFiberValid (a := a) (j := j) (b := b) s) := by
  unfold fixedSetOutsideFiberValid
  infer_instance

/-- The two descriptions of the outside fiber agree: the bijection forces `|K| = a - 2j`. -/
noncomputable def fixedSetOutsideFiberEquiv {a j b : ℕ}
    (s : {s : Finset (Fin a) // s.card = 2 * j}) :
    fixedSetOutsideFiber (a := a) (j := j) (b := b) s ≃
      fixedSetOutsideFiberValid (a := a) (j := j) (b := b) s where
  toFun x := by
    have hdomain :
        Fintype.card (↥((Finset.univ : Finset (Fin a)) \ s.1)) =
          a - 2 * j := by
      calc
        Fintype.card (↥((Finset.univ : Finset (Fin a)) \ s.1)) =
            ((Finset.univ : Finset (Fin a)) \ s.1).card :=
          Fintype.card_coe _
        _ = (Finset.univ : Finset (Fin a)).card - s.1.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ _)
        _ = a - 2 * j := by
          rw [Finset.card_univ, Fintype.card_fin, s.2]
    have hK :
        x.1.card = a - 2 * j := by
      calc
        x.1.card = Fintype.card (↥x.1) := (Fintype.card_coe x.1).symm
        _ = Fintype.card (↥((Finset.univ : Finset (Fin a)) \ s.1)) :=
          (Fintype.card_congr x.2.1).symm
        _ = a - 2 * j := hdomain
    exact ⟨⟨x.1, hK⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv x := by
    rfl
  right_inv x := by
    rfl

/-- The number of outside completions of an internal set of size `2j`, when
`b - (a - 2j)` is even: a choice of `K`, a bijection onto it, and a pairing of the rest. -/
theorem fixedSetOutsideFiber_card_cast {a j b : ℕ}
    (s : {s : Finset (Fin a) // s.card = 2 * j})
    (heven : Even (b - (a - 2 * j))) :
    (Fintype.card (fixedSetOutsideFiber (a := a) (j := j) (b := b) s) : ℚ) =
      (Nat.choose b (a - 2 * j) : ℚ) *
        (Nat.factorial (a - 2 * j) : ℚ) *
        ((Nat.factorial (b - (a - 2 * j)) : ℚ) /
          ((Nat.factorial ((b - (a - 2 * j)) / 2) : ℚ) *
            (2 : ℚ) ^ ((b - (a - 2 * j)) / 2))) := by
  have hterm (K : {K : Finset (Fin b) // K.card = a - 2 * j}) :
      (Fintype.card
          ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K.1) : ℚ) *
        (Fintype.card
          (FinitePairingOn
            (↥((Finset.univ : Finset (Fin b)) \ K.1))) : ℚ) =
      (Nat.factorial (a - 2 * j) : ℚ) *
        ((Nat.factorial (b - (a - 2 * j)) : ℚ) /
          ((Nat.factorial ((b - (a - 2 * j)) / 2) : ℚ) *
            (2 : ℚ) ^ ((b - (a - 2 * j)) / 2))) := by
    have hres :
        ((Finset.univ : Finset (Fin b)) \ K.1).card =
          b - (a - 2 * j) := by
      calc
        ((Finset.univ : Finset (Fin b)) \ K.1).card =
            (Finset.univ : Finset (Fin b)).card - K.1.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ _)
        _ = b - (a - 2 * j) := by
          rw [Finset.card_univ, Fintype.card_fin, K.2]
    rw [fixedSetCrossEquiv_card s.1 s.2 K.1 K.2]
    rw [fixedSetResidualPairing_factor K.1 hres heven]

  rw [Fintype.card_congr (fixedSetOutsideFiberEquiv s)]
  change (Fintype.card (fixedSetOutsideFiberValid
    (a := a) (j := j) (b := b) s) : ℚ) = _
  change (Fintype.card
      (Σ K : {K : Finset (Fin b) // K.card = a - 2 * j},
        ((↥((Finset.univ : Finset (Fin a)) \ s.1)) ≃ ↥K.1) ×
          FinitePairingOn (↥((Finset.univ : Finset (Fin b)) \ K.1))) : ℚ) = _
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_prod, Nat.cast_mul]
  simp_rw [hterm]
  simp only [Finset.sum_const]
  rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]
  ring

end
end
end Games.FeigeKilian
