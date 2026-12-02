import Grassmann.HGraph.FourierCoeff

/-!
# Anchor cancellation in a squared-coefficient pair

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), expanding a squared partial Fourier coefficient produces
an *anchor* `a` and a *difference* `s`, and the two static characters of the pair are evaluated at
`a` and at `a + s`. Because tuple characters are `±1`-valued and additive in
their argument, the anchor cancels and only the difference survives:

```
χ_T(a) · χ_T(a + s) = χ_T(s).
```

This removes both anchors from the Lemma 7.2 character kernel, leaving a weight that depends only
on the two differences. The file proves the identity for a single tuple and for each component of
a pair of tuples.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Anchor cancellation for a character pair: the anchor `x` cancels against
itself and only the difference `y` survives. -/
theorem hCharacter_anchorPair_collapse {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V)
    (x y : HVertex ι V) :
    hCharacter B T x * hCharacter B T (x + y) = hCharacter B T y := by
  classical
  have hadd : hCharacter B T (x + y) = hCharacter B T x * hCharacter B T y := by
    have : (x + y) = fun i => x i + y i := rfl
    rw [this, hCharacter_add_right]
  rw [hadd, ← mul_assoc, ← sq, hCharacter_sq, one_mul]

/-- Anchor cancellation for the first component of a pair of assignments:
`χ_T(x.1) · χ_T((x + y).1) = χ_T(y.1)`. In the Lemma 7.2 square expansion the anchor and the
difference are static/live assignment pairs and only the static block carries the character. -/
theorem hCharacter_fst_anchorPair_collapse {ι : Type u} {κ : Type u'}
    {V : Type v} [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : ι → V)
    (x y : HVertex ι V × HVertex κ V) :
    hCharacter B T x.1 * hCharacter B T (x + y).1 = hCharacter B T y.1 := by
  have : (x + y).1 = x.1 + y.1 := rfl
  rw [this, hCharacter_anchorPair_collapse]

/-- Anchor cancellation for the second (live) component of a pair. -/
theorem hCharacter_snd_anchorPair_collapse {ι : Type u} {κ : Type u'}
    {V : Type v} [Fintype κ] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : κ → V)
    (x y : HVertex ι V × HVertex κ V) :
    hCharacter B T x.2 * hCharacter B T (x + y).2 = hCharacter B T y.2 := by
  have : (x + y).2 = x.2 + y.2 := rfl
  rw [this, hCharacter_anchorPair_collapse]

end Grassmann.Pseudorandom
