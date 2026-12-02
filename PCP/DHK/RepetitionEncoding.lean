import PCP.Repetition.Independent

/-!
# Bit-tape layout for independent repetition

The independent-repetition sampler draws a tuple of base random strings,
`Fin t → (Fin r → Bool)`, while a bit-tape verifier receives one `(t * r)`-bit tape.  This file
gives the equivalence between the two (`bitTapeEquiv`), shows that the event "every base string
lies in `A`" has probability `Pr[A]ᵗ` on the flat tape, and builds the resulting
`HitterSampler` (`independentBitTape`).
-/

namespace PCP.DHK
section
open Probability

open scoped BigOperators

noncomputable section

/-- Flatten independent bit tapes, using repetition as the outer coordinate. -/
def flattenBitTape {t r : ℕ} :
    (Fin t → Fin r → Bool) → Fin (t * r) → Bool :=
  fun ω k =>
    let p := (finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r)).symm k
    ω p.1 p.2

/-- Unflatten one bit tape into its repeated base tapes. -/
def unflattenBitTape {t r : ℕ} :
    (Fin (t * r) → Bool) → Fin t → Fin r → Bool :=
  fun R j i => R (finProdFinEquiv (j, i))

/-- The flattened and unflattened bit-tape layouts form an equivalence. -/
def bitTapeEquiv (t r : ℕ) :
    (Fin t → Fin r → Bool) ≃ (Fin (t * r) → Bool) where
  toFun := flattenBitTape
  invFun := unflattenBitTape
  left_inv ω := by
    funext j i
    change ω ((finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r)).symm
      (finProdFinEquiv (j, i))).1
      ((finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r)).symm
      (finProdFinEquiv (j, i))).2 = ω j i
    rw [(finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r)).symm_apply_apply]
  right_inv R := by
    funext k
    change R ((finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r))
      ((finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r)).symm k)) = R k
    rw [(finProdFinEquiv : Fin t × Fin r ≃ Fin (t * r)).apply_symm_apply]

/-- The event on a flat `(t * r)`-bit tape that each of its `t` blocks of `r` bits lies in `A`. -/
def allBaseEvent {r t : ℕ} (A : (Fin r → Bool) → Prop)
    (R : Fin (t * r) → Bool) : Prop :=
  ∀ j : Fin t, A (fun i => R (finProdFinEquiv (j, i)))

/-- On a flattened tuple of tapes, `allBaseEvent A` holds exactly when every base tape lies in
`A`. -/
theorem flat_allBaseEvent_iff {r t : ℕ} (A : (Fin r → Bool) → Prop)
    (ω : Fin t → Fin r → Bool) :
    allBaseEvent A (flattenBitTape ω) ↔ ∀ j, A (ω j) := by
  simp [allBaseEvent, flattenBitTape]

/-- On a uniformly random flat tape, `allBaseEvent A` has probability `Pr[A]ᵗ`. -/
theorem independent_bitTape_eventProb_eq_pow {r t : ℕ}
    (A : (Fin r → Bool) → Prop) :
    eventProb (allBaseEvent A : (Fin (t * r) → Bool) → Prop) =
      (eventProb A) ^ t := by
  rw [← HitterSampler.independent_all_eventProb_eq_pow A t]
  exact (HitterSampler.eventProb_equiv (bitTapeEquiv t r)
    (fun ω => ∀ j, A (ω j)) (allBaseEvent A)
    (fun ω => (flat_allBaseEvent_iff A ω).symm)).symm

/-- There are `2 ^ (t * r)` tuples of `t` bit strings of length `r`. -/
@[simp] theorem card_repeatedBitTape (t r : ℕ) :
    Fintype.card (Fin t → Fin r → Bool) = 2 ^ (t * r) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  rw [← pow_mul, Nat.mul_comm]

/-- Independent repetition on a flat `(t * r)`-bit tape as a `HitterSampler`: the `j`-th query is
the `j`-th block of `r` bits, and an event of probability at most `s` contains all `t` queries
with probability at most `ε` when `sᵗ ≤ ε`. -/
def independentBitTape (t r : ℕ) {s ε : ℝ} (hpow : s ^ t ≤ ε) :
    HitterSampler (Fin r → Bool) (Fin (t * r) → Bool) t s ε where
  queries := fun R j i => R (finProdFinEquiv (j, i))
  sound := by
    intro A hA
    change eventProb (allBaseEvent A) ≤ ε
    rw [independent_bitTape_eventProb_eq_pow]
    exact (pow_le_pow_left₀ (eventProb_nonneg A) hA t).trans hpow

end
end
end PCP.DHK
