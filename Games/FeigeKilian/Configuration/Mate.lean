import Games.FeigeKilian.Configuration.Code

/-!
# Feige--Kilian: the perfect matching denoted by a pairing code

`ConfigurationPairingCode n` (in `Games.FeigeKilian.Configuration.Code`) records a perfect
matching of the `2 * n` half-edges of the configuration model recursively: the partner of
half-edge `0`, then a code for the remaining `2 * n - 2` half-edges.  This file defines the mate
map `canonicalPairingMate` of a code.  It pairs `0` with the selected partner and transports the
mate map of the tail through the embedding that skips these two points.  Every code therefore
denotes a fixed-point-free involution (`canonicalPairingMate_involutive`,
`canonicalPairingMate_fixedFree`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- One recursive step of the pairing: given a partner `p` for half-edge `0` and a mate map on
`Fin (2 * n)`, the mate map on `Fin (2 * (n + 1))` that swaps `0` and `p.succ` and acts on every
other point `(p.succAbove i).succ` as `mate` acts on `i`. -/
def extendPairingMate {n : ℕ} (p : Fin (2 * n + 1))
    (mate : Fin (2 * n) → Fin (2 * n)) :
    Fin (2 * (n + 1)) → Fin (2 * (n + 1)) :=
  fun x =>
    match finSuccEquiv' (0 : Fin (2 * (n + 1))) x with
    | none => Fin.succ p
    | some y =>
        match finSuccEquiv' p y with
        | none => 0
        | some i => Fin.succ (p.succAbove (mate i))

lemma outer_partner_map {n : ℕ} (p : Fin (2 * n + 1)) :
    finSuccEquiv' (0 : Fin (2 * (n + 1))) (Fin.succ p) = some p := by
  apply finSuccEquiv'_above
  simp

lemma outer_rest_map {n : ℕ} (p : Fin (2 * n + 1)) (i : Fin (2 * n)) :
    finSuccEquiv' (0 : Fin (2 * (n + 1))) (Fin.succ (p.succAbove i)) =
      some (p.succAbove i) := by
  apply finSuccEquiv'_above
  simp

lemma extendPairingMate_zero {n : ℕ} (p : Fin (2 * n + 1))
    (mate : Fin (2 * n) → Fin (2 * n)) :
    extendPairingMate p mate 0 = Fin.succ p := by
  simp [extendPairingMate]

lemma extendPairingMate_partner {n : ℕ} (p : Fin (2 * n + 1))
    (mate : Fin (2 * n) → Fin (2 * n)) :
    extendPairingMate p mate (Fin.succ p) = 0 := by
  simp [extendPairingMate, outer_partner_map]

lemma extendPairingMate_rest {n : ℕ} (p : Fin (2 * n + 1))
    (mate : Fin (2 * n) → Fin (2 * n)) (i : Fin (2 * n)) :
    extendPairingMate p mate (Fin.succ (p.succAbove i)) =
      Fin.succ (p.succAbove (mate i)) := by
  simp [extendPairingMate, outer_rest_map]

lemma extendPairingMate_involutive {n : ℕ} (p : Fin (2 * n + 1))
    (mate : Fin (2 * n) → Fin (2 * n))
    (hinv : Function.Involutive mate) :
    Function.Involutive (extendPairingMate p mate) := by
  intro x
  by_cases hx0 : x = 0
  · subst x
    rw [extendPairingMate_zero, extendPairingMate_partner]
  · have houter : finSuccEquiv' (0 : Fin (2 * (n + 1))) x ≠ none := by
      intro hnone
      apply hx0
      exact (finSuccEquiv'_eq_none.mp hnone).symm
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp houter
    have hxy : x = Fin.succ y := by
      have h := congrArg (finSuccEquiv' (0 : Fin (2 * (n + 1)))).symm hy
      simpa using h
    by_cases hyp : y = p
    · subst y
      rw [hxy, extendPairingMate_partner, extendPairingMate_zero]
    · have hinner : finSuccEquiv' p y ≠ none := by
        intro hnone
        apply hyp
        exact (finSuccEquiv'_eq_none.mp hnone).symm
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hinner
      have hyi : y = p.succAbove i := by
        have h := congrArg (finSuccEquiv' p).symm hi
        simpa using h
      rw [hxy, hyi, extendPairingMate_rest, extendPairingMate_rest]
      simpa using hinv i

lemma extendPairingMate_fixedFree {n : ℕ} (p : Fin (2 * n + 1))
    (mate : Fin (2 * n) → Fin (2 * n))
    (hfree : ∀ i, mate i ≠ i) :
    ∀ x, extendPairingMate p mate x ≠ x := by
  intro x
  by_cases hx0 : x = 0
  · subst x
    rw [extendPairingMate_zero]
    exact Fin.succ_ne_zero p
  · have houter : finSuccEquiv' (0 : Fin (2 * (n + 1))) x ≠ none := by
      intro hnone
      apply hx0
      exact (finSuccEquiv'_eq_none.mp hnone).symm
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp houter
    have hxy : x = Fin.succ y := by
      have h := congrArg (finSuccEquiv' (0 : Fin (2 * (n + 1)))).symm hy
      simpa using h
    by_cases hyp : y = p
    · subst y
      rw [hxy, extendPairingMate_partner]
      exact (Fin.succ_ne_zero p).symm
    · have hinner : finSuccEquiv' p y ≠ none := by
        intro hnone
        apply hyp
        exact (finSuccEquiv'_eq_none.mp hnone).symm
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hinner
      have hyi : y = p.succAbove i := by
        have h := congrArg (finSuccEquiv' p).symm hi
        simpa using h
      rw [hxy, hyi, extendPairingMate_rest]
      intro heq
      apply hfree i
      apply p.succAbove_right_injective
      exact Fin.succ_inj.mp heq

/-- The mate map of a pairing code: the involution of `Fin (2 * n)` obtained by applying
`extendPairingMate` once for each step of the code. -/
def canonicalPairingMate : ∀ n, ConfigurationPairingCode n →
    Fin (2 * n) → Fin (2 * n)
  | 0, .nil => fun x => Fin.elim0 x
  | n + 1, .cons p tail => extendPairingMate p (canonicalPairingMate n tail)

/-- The mate map of every pairing code is an involution. -/
theorem canonicalPairingMate_involutive (n : ℕ) (c : ConfigurationPairingCode n) :
    Function.Involutive (canonicalPairingMate n c) := by
  induction c with
  | nil =>
      intro x
      exact Fin.elim0 x
  | cons p tail ih =>
      exact extendPairingMate_involutive p (canonicalPairingMate _ tail) ih

/-- The mate map of every pairing code has no fixed points. -/
theorem canonicalPairingMate_fixedFree (n : ℕ) (c : ConfigurationPairingCode n) :
    ∀ x, canonicalPairingMate n c x ≠ x := by
  induction c with
  | nil =>
      intro x
      exact Fin.elim0 x
  | cons p tail ih =>
      exact extendPairingMate_fixedFree p (canonicalPairingMate _ tail) ih

end
end
end Games.FeigeKilian
