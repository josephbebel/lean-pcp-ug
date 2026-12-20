import Games.FeigeKilian.Configuration.PairingOn
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Feige--Kilian: the internal pairs of a pairing

Let `p` be a perfect matching (fixed-point-free involution) of the half-edges `Fin a ⊕ Fin b`.
The left half-edges that `p` matches to left half-edges form a set `internalLeftSet p`, and `p`
restricts to a perfect matching of that set (`internalLeftPairing`). Hence the set has even
size (`internalLeftSet_card_even`). This is used when a configuration-model pairing is split
into internal, cross and residual pairs relative to a fixed set of half-edges.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The left half-edges `x : Fin a` whose partner under `p` is again a left half-edge. -/
def internalLeftSet {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) : Finset (Fin a) :=
  Finset.univ.filter (fun x => ∃ y, p.val (Sum.inl x) = Sum.inl y)

lemma mem_internalLeftSet_iff {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : Fin a) :
    x ∈ internalLeftSet p ↔ ∃ y, p.val (Sum.inl x) = Sum.inl y := by
  simp [internalLeftSet]

/-- The partner of an internal left half-edge, as an element of `internalLeftSet p`. -/
noncomputable def internalLeftMate {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : internalLeftSet p) :
    internalLeftSet p := by
  let y : Fin a := Classical.choose ((mem_internalLeftSet_iff p x.1).mp x.2)
  have hy : p.val (Sum.inl x.1) = Sum.inl y :=
    Classical.choose_spec ((mem_internalLeftSet_iff p x.1).mp x.2)
  refine ⟨y, (mem_internalLeftSet_iff p y).mpr ?_⟩
  refine ⟨x.1, ?_⟩
  calc
    p.val (Sum.inl y) = p.val (p.val (Sum.inl x.1)) := congrArg p.val hy.symm
    _ = Sum.inl x.1 := p.property.1 _

lemma internalLeftMate_spec {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) (x : internalLeftSet p) :
    p.val (Sum.inl x.1) = Sum.inl (internalLeftMate p x).1 := by
  unfold internalLeftMate
  exact Classical.choose_spec ((mem_internalLeftSet_iff p x.1).mp x.2)

lemma internalLeftMate_involutive {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Function.Involutive (internalLeftMate p) := by
  intro x
  apply Subtype.ext
  have hx := internalLeftMate_spec p x
  have hxx := internalLeftMate_spec p (internalLeftMate p x)
  have hinv := p.property.1 (Sum.inl x.1)
  have h :
      (Sum.inl (internalLeftMate p (internalLeftMate p x)).1 : Sum (Fin a) (Fin b)) =
        Sum.inl x.1 := by
    calc
      (Sum.inl (internalLeftMate p (internalLeftMate p x)).1 : Sum (Fin a) (Fin b)) =
          p.val (Sum.inl (internalLeftMate p x).1) := hxx.symm
      _ = p.val (p.val (Sum.inl x.1)) := by rw [hx]
      _ = Sum.inl x.1 := hinv
  exact Sum.inl.inj h

lemma internalLeftMate_fixedFree {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    ∀ x, internalLeftMate p x ≠ x := by
  intro x h
  apply p.property.2 (Sum.inl x.1)
  calc
    p.val (Sum.inl x.1) = Sum.inl (internalLeftMate p x).1 :=
      internalLeftMate_spec p x
    _ = Sum.inl x.1 := by rw [h]

/-- The restriction of `p` to `internalLeftSet p`, as a perfect matching of that set. -/
def internalLeftPairing {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    FinitePairingOn (internalLeftSet p) :=
  ⟨internalLeftMate p, internalLeftMate_involutive p, internalLeftMate_fixedFree p⟩

/-- A finite type carrying a fixed-point-free involution has even cardinality. -/
theorem finitePairingOn_card_even {α : Type*} [Fintype α]
    (q : FinitePairingOn α) :
    Even (Fintype.card α) := by
  let e : Equiv.Perm α :=
    Equiv.ofBijective q.val ⟨fun x y h => by
      rw [← q.property.1 x, ← q.property.1 y, h], fun x => ⟨q.val x, q.property.1 x⟩⟩
  have hpow : e ^ 2 = 1 := by
    ext x
    change q.val (q.val x) = x
    exact q.property.1 x
  have hdiv : 2 ∣ e.supportFinset.card :=
    Equiv.Perm.two_dvd_card_supportFinset hpow
  have hsupport : e.supportFinset = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_supportFinset_iff]
    constructor
    · intro _
      simp only [Finset.mem_univ]
    · intro _
      exact q.property.2 x
  simpa [hsupport] using hdiv.even

/-- The set of left half-edges matched to left half-edges has even size. -/
theorem internalLeftSet_card_even {a b : ℕ}
    (p : FinitePairingOn (Sum (Fin a) (Fin b))) :
    Even (Fintype.card (internalLeftSet p)) := by
  exact finitePairingOn_card_even (internalLeftPairing p)

end
end
end Games.FeigeKilian
