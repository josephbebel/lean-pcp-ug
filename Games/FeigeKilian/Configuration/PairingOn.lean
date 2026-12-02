import Games.FeigeKilian.Configuration.Pairing

/-!
# Feige--Kilian: pairings of an arbitrary finite set

In the fixed-set configuration count, the half-edges left after the internal and cross pairs are
selected form an arbitrary finite set of even size `2n`.  This file counts the perfect matchings
of such a set, `(2n - 1)!! = (2n)! / (n! 2^n)`, by transporting `FiniteConfigurationPairing n`
along an equivalence with `Fin (2n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The perfect matchings of a type `α`, as fixed-point-free involutions of `α`. -/
def FinitePairingOn (α : Type*) :=
  {f : α → α // Function.Involutive f ∧ ∀ x, f x ≠ x}

noncomputable instance finitePairingOnFintype (α : Type*) [Fintype α] :
    Fintype (FinitePairingOn α) := by
  unfold FinitePairingOn
  infer_instance

/-- Conjugation by `e : Fin (2 * n) ≃ α` identifies pairings of `Fin (2 * n)` with pairings of
`α`. -/
def pairingOnEquiv {α : Type*} [Fintype α] (n : ℕ) (e : Fin (2 * n) ≃ α) :
    FiniteConfigurationPairing n ≃ FinitePairingOn α where
  toFun q :=
    ⟨fun x => e (q.val (e.symm x)), by
      constructor
      · intro x
        simp only [Equiv.symm_apply_apply]
        rw [q.property.1]
        simp
      · intro x h
        apply q.property.2 (e.symm x)
        apply e.injective
        simpa using h⟩
  invFun r :=
    ⟨fun x => e.symm (r.val (e x)), by
      constructor
      · intro x
        simp only [Equiv.apply_symm_apply]
        rw [r.property.1]
        simp
      · intro x h
        apply r.property.2 (e x)
        apply e.symm.injective
        simpa using h⟩
  left_inv q := by
    apply Subtype.ext
    funext x
    simp
  right_inv r := by
    apply Subtype.ext
    funext x
    simp

/-- A finite set of size `2n` has `(2n - 1)!!` perfect matchings. -/
theorem finitePairingOn_card_eq_doubleFactorial {α : Type*} [Fintype α]
    (n : ℕ) (e : Fin (2 * n) ≃ α) :
    Fintype.card (FinitePairingOn α) = (2 * n - 1).doubleFactorial := by
  rw [← Fintype.card_congr (pairingOnEquiv n e)]
  exact finiteConfigurationPairing_card_eq_doubleFactorial n

/-- A finite set of size `2n` has `(2n)! / (n! 2^n)` perfect matchings. -/
theorem finitePairingOn_card_cast_eq_internalPairingFactor {α : Type*} [Fintype α]
    (n : ℕ) (e : Fin (2 * n) ≃ α) :
    (Fintype.card (FinitePairingOn α) : ℚ) =
      (Nat.factorial (2 * n) : ℚ) /
        ((Nat.factorial n : ℚ) * (2 : ℚ) ^ n) := by
  rw [← Fintype.card_congr (pairingOnEquiv n e)]
  exact finiteConfigurationPairing_card_cast_eq_internalPairingFactor n

end
end
end Games.FeigeKilian
