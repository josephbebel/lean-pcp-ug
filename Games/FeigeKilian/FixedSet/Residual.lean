import Games.FeigeKilian.FixedSet.Cross

/-!
# Feige--Kilian: the residual right pairing

For a pairing `p` of `Fin a ⊕ Fin b`, the right half-edges not matched to a left half-edge (the
complement of `crossRightSet p`) are closed under `p`. This file restricts `p` to that residual
set, deduces that the set has even size, and computes its size as
`b - (a - |internalLeftSet p|)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The right half-edges that `p` does not match to a left half-edge. -/
def residualRightSet {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) : Finset (Fin b) :=
  Finset.univ \ (crossRightSet p)

lemma mem_residualRightSet_iff {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : Fin b) :
    y ∈ residualRightSet p ↔ ¬ ∃ x, p.val (Sum.inl x) = Sum.inr y := by
  simp [residualRightSet, mem_crossRightSet_iff]

lemma residualRightWitness {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : residualRightSet p) :
    ∃ z, p.val (Sum.inr y.1) = Sum.inr z := by
  cases h : p.val (Sum.inr y.1) with
  | inl x =>
      have hcross : ∃ z, p.val (Sum.inl z) = Sum.inr y.1 := by
        refine ⟨x, ?_⟩
        calc
          p.val (Sum.inl x) = p.val (p.val (Sum.inr y.1)) := by rw [h]
          _ = Sum.inr y.1 := p.property.1 _
      exact False.elim ((mem_residualRightSet_iff p y.1).mp y.2 hcross)
  | inr z =>
      exact ⟨z, rfl⟩

/-- The partner under `p` of a residual right half-edge, which is again a right half-edge. -/
noncomputable def residualRightMateValue {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : residualRightSet p) : Fin b :=
  Classical.choose (residualRightWitness p y)

lemma residualRightMateValue_spec {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : residualRightSet p) :
    p.val (Sum.inr y.1) = Sum.inr (residualRightMateValue p y) :=
  Classical.choose_spec (residualRightWitness p y)

/-- The partner of a residual right half-edge, as an element of `residualRightSet p`. -/
def residualRightMate {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : residualRightSet p) :
    residualRightSet p :=
  ⟨residualRightMateValue p y, (mem_residualRightSet_iff p _).mpr (by
    intro h
    rcases h with ⟨x, hx⟩
    have h₁ := residualRightMateValue_spec p y
    have hleft :
        p.val (Sum.inr (residualRightMateValue p y)) = Sum.inl x := by
      calc
        p.val (Sum.inr (residualRightMateValue p y)) =
            p.val (p.val (Sum.inl x)) := by rw [hx]
        _ = Sum.inl x := p.property.1 _
    have hright :
        p.val (Sum.inr (residualRightMateValue p y)) = Sum.inr y.1 := by
      calc
        p.val (Sum.inr (residualRightMateValue p y)) =
            p.val (p.val (Sum.inr y.1)) := by rw [h₁]
        _ = Sum.inr y.1 := p.property.1 _
    have hbad : (Sum.inl x : Sum (Fin a) (Fin b)) = Sum.inr y.1 :=
      hleft.symm.trans hright
    cases hbad)⟩

lemma residualRightMate_spec {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : residualRightSet p) :
    p.val (Sum.inr y.1) = Sum.inr (residualRightMate p y).1 :=
  residualRightMateValue_spec p y

lemma residualRightMate_involutive {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Function.Involutive (residualRightMate p) := by
  intro y
  apply Subtype.ext
  have hy := residualRightMate_spec p y
  have hyy := residualRightMate_spec p (residualRightMate p y)
  have hinv := p.property.1 (Sum.inr y.1)
  have h :
      (Sum.inr (residualRightMate p (residualRightMate p y)).1 : Sum (Fin a) (Fin b)) =
        Sum.inr y.1 := by
    calc
      (Sum.inr (residualRightMate p (residualRightMate p y)).1 : Sum (Fin a) (Fin b)) =
          p.val (Sum.inr (residualRightMate p y).1) := hyy.symm
      _ = p.val (p.val (Sum.inr y.1)) := by rw [hy]
      _ = Sum.inr y.1 := hinv
  exact Sum.inr.inj h

lemma residualRightMate_fixedFree {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    ∀ y, residualRightMate p y ≠ y := by
  intro y h
  apply p.property.2 (Sum.inr y.1)
  calc
    p.val (Sum.inr y.1) = Sum.inr (residualRightMate p y).1 :=
      residualRightMate_spec p y
    _ = Sum.inr y.1 := by rw [h]

/-- The restriction of `p` to `residualRightSet p`, as a perfect matching of that set. -/
def residualRightPairing {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    FinitePairingOn (residualRightSet p) :=
  ⟨residualRightMate p, residualRightMate_involutive p, residualRightMate_fixedFree p⟩

theorem residualRightSet_card_even {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Even (Fintype.card (residualRightSet p)) := by
  exact finitePairingOn_card_even (residualRightPairing p)

theorem residualRightSet_card_eq_sub {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Fintype.card (residualRightSet p) =
      b - Fintype.card (crossRightSet p) := by
  change Fintype.card (↥(Finset.univ \ crossRightSet p)) = _
  simp [Fintype.card_coe]

/-- The residual set has `b - (a - i)` elements, where `i` is the number of internal left
half-edges. -/
theorem residualRightSet_card_eq_cross_sub_internal {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Fintype.card (residualRightSet p) =
      b - (a - Fintype.card (internalLeftSet p)) := by
  rw [residualRightSet_card_eq_sub, ← crossLeftSet_card_eq_crossRightSet_card p,
    crossLeftSet_card_eq_sub]

end
end
end Games.FeigeKilian
