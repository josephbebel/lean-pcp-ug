import Games.FeigeKilian.FixedSet.Internal

/-!
# Feige--Kilian: the cross pairs of a fixed-set pairing

In a pairing of `Fin a ⊕ Fin b`, the half-edges of `Fin a` that are not paired within `Fin a`
(`crossLeftSet`) are paired with half-edges of `Fin b` (`crossRightSet`).  This file proves that
the pairing restricts to a bijection between these two sets (`crossPairingEquiv`), so both have
`a - |internalLeftSet p|` elements.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The half-edges of `Fin a` whose mate lies in `Fin b`. -/
def crossLeftSet {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) : Finset (Fin a) :=
  Finset.univ \ (internalLeftSet p)

/-- The half-edges of `Fin b` whose mate lies in `Fin a`. -/
def crossRightSet {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) : Finset (Fin b) :=
  Finset.univ.filter (fun y => ∃ x, p.val (Sum.inl x) = Sum.inr y)

lemma mem_crossLeftSet_iff {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : Fin a) :
    x ∈ crossLeftSet p ↔ ¬ ∃ y, p.val (Sum.inl x) = Sum.inl y := by
  simp [crossLeftSet, mem_internalLeftSet_iff]

lemma mem_crossRightSet_iff {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : Fin b) :
    y ∈ crossRightSet p ↔ ∃ x, p.val (Sum.inl x) = Sum.inr y := by
  simp [crossRightSet]

lemma crossRightWitness {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : crossLeftSet p) :
    ∃ y, p.val (Sum.inl x.1) = Sum.inr y := by
  cases h : p.val (Sum.inl x.1) with
  | inl y =>
      exact False.elim ((mem_crossLeftSet_iff p x.1).mp x.2 ⟨y, h⟩)
  | inr y =>
      exact ⟨y, rfl⟩

/-- The mate in `crossRightSet p` of a half-edge in `crossLeftSet p`. -/
noncomputable def crossRightMate {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : crossLeftSet p) :
    crossRightSet p :=
  let y : Fin b := Classical.choose (crossRightWitness p x)
  ⟨y, (mem_crossRightSet_iff p y).mpr
    ⟨x.1, Classical.choose_spec (crossRightWitness p x)⟩⟩

lemma crossRightMate_spec {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : crossLeftSet p) :
    p.val (Sum.inl x.1) = Sum.inr (crossRightMate p x).1 := by
  unfold crossRightMate
  exact Classical.choose_spec (crossRightWitness p x)

lemma crossLeftWitness {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) :
    ∃ x, p.val (Sum.inl x) = Sum.inr y.1 :=
  (mem_crossRightSet_iff p y.1).mp y.2

/-- The mate in `Fin a` of a half-edge in `crossRightSet p`. -/
noncomputable def crossLeftMateValue {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) : Fin a :=
  Classical.choose (crossLeftWitness p y)

lemma crossLeftMateValue_spec {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) :
    p.val (Sum.inl (crossLeftMateValue p y)) = Sum.inr y.1 :=
  Classical.choose_spec (crossLeftWitness p y)

/-- The mate in `crossLeftSet p` of a half-edge in `crossRightSet p`. -/
def crossLeftMate {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) :
    crossLeftSet p :=
  ⟨crossLeftMateValue p y, (mem_crossLeftSet_iff p _).mpr (by
    intro h
    rcases h with ⟨z, hz⟩
    have hbad : (Sum.inl z : Sum (Fin a) (Fin b)) = Sum.inr y.1 :=
      hz.symm.trans (crossLeftMateValue_spec p y)
    cases hbad)⟩

lemma crossLeftMate_spec {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) :
    p.val (Sum.inl (crossLeftMate p y).1) = Sum.inr y.1 :=
  crossLeftMateValue_spec p y

lemma crossLeftMate_right {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) :
    p.val (Sum.inr y.1) = Sum.inl (crossLeftMate p y).1 := by
  have h := crossLeftMate_spec p y
  calc
    p.val (Sum.inr y.1) =
        p.val (p.val (Sum.inl (crossLeftMate p y).1)) := (congrArg p.val h).symm
    _ = Sum.inl (crossLeftMate p y).1 := p.property.1 _

lemma crossRightMate_left {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : crossLeftSet p) :
    p.val (Sum.inr (crossRightMate p x).1) = Sum.inl x.1 := by
  have h := crossRightMate_spec p x
  calc
    p.val (Sum.inr (crossRightMate p x).1) =
        p.val (p.val (Sum.inl x.1)) := (congrArg p.val h).symm
    _ = Sum.inl x.1 := p.property.1 _

lemma crossLeftMate_crossRightMate {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : crossLeftSet p) :
    crossLeftMate p (crossRightMate p x) = x := by
  apply Subtype.ext
  have h₁ := crossRightMate_left p x
  have h₂ := crossLeftMate_spec p (crossRightMate p x)
  have h :
      (Sum.inl (crossLeftMate p (crossRightMate p x)).1 : Sum (Fin a) (Fin b)) =
        Sum.inl x.1 := by
    calc
      (Sum.inl (crossLeftMate p (crossRightMate p x)).1 : Sum (Fin a) (Fin b)) =
          p.val (p.val (Sum.inl (crossLeftMate p (crossRightMate p x)).1)) := by
            rw [p.property.1]
      _ = p.val (Sum.inr (crossRightMate p x).1) := congrArg p.val h₂
      _ = Sum.inl x.1 := h₁
  exact Sum.inl.inj h

lemma crossRightMate_crossLeftMate {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (y : crossRightSet p) :
    crossRightMate p (crossLeftMate p y) = y := by
  apply Subtype.ext
  have h₁ := crossLeftMate_right p y
  have h₂ := crossRightMate_left p (crossLeftMate p y)
  have hp :
      p.val (Sum.inr (crossRightMate p (crossLeftMate p y)).1) = p.val (Sum.inr y.1) :=
    h₂.trans h₁.symm
  have h := congrArg p.val hp
  have h' :
      (Sum.inr (crossRightMate p (crossLeftMate p y)).1 : Sum (Fin a) (Fin b)) =
        Sum.inr y.1 := by
    calc
      (Sum.inr (crossRightMate p (crossLeftMate p y)).1 : Sum (Fin a) (Fin b)) =
          p.val (p.val (Sum.inr (crossRightMate p (crossLeftMate p y)).1)) := by
            rw [p.property.1]
      _ = p.val (p.val (Sum.inr y.1)) := h
      _ = Sum.inr y.1 := p.property.1 _
  exact Sum.inr.inj h'

/-- The pairing restricts to a bijection between `crossLeftSet p` and `crossRightSet p`. -/
def crossPairingEquiv {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    crossLeftSet p ≃ crossRightSet p where
  toFun := crossRightMate p
  invFun := crossLeftMate p
  left_inv := crossLeftMate_crossRightMate p
  right_inv := crossRightMate_crossLeftMate p

theorem crossLeftSet_card_eq_crossRightSet_card {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Fintype.card (crossLeftSet p) = Fintype.card (crossRightSet p) := by
  exact Fintype.card_congr (crossPairingEquiv p)

theorem crossLeftSet_card_eq_sub {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Fintype.card (crossLeftSet p) = a - Fintype.card (internalLeftSet p) := by
  change Fintype.card (↥(Finset.univ \ internalLeftSet p)) = _
  simp [Fintype.card_coe]

end
end
end Games.FeigeKilian
