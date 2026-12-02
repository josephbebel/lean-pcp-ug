import Grassmann.Affine.BLR.ApproxHomomorphism

/-!
# Robust additive BLR test on finite abelian groups

The affine Blum–Luby–Rubinfeld (BLR) test reduces the parallelogram test for `f` to an additive
homomorphism test for the normalized function `x ↦ f x - f 0`. This file proves the stability
statement for the additive test on finite abelian groups
(`exists_additive_close_of_additiveFailure_le`): if `f (x + y) = f x + f y` fails with
probability at most `ε < 1/6`, then `f` agrees with an additive homomorphism outside a set of
density at most `3ε`. It is obtained from the multiplicative theorem
`ApproxHomomorphism.exists_hom_close_of_homFailure_le` by passing to the `Multiplicative` type
tag.
-/

namespace Grassmann.Affine

noncomputable section

namespace AdditiveBLR

variable {A B : Type*}

/-- The BLR test on the sample `(x, y)` rejects `f`: `f (x + y) ≠ f x + f y`. -/
def additiveFailure [Add A] [Add B] (f : A → B) (sample : A × A) : Prop :=
  f (sample.1 + sample.2) ≠ f sample.1 + f sample.2

/-- The additive group `A` as its multiplicative type-tag copy. -/
def additiveMultiplicativeEquiv : A ≃ Multiplicative A where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl

/-- A map between additive groups, viewed as a map between multiplicative copies. -/
def multiplicativeMapOfAdditive [Add A] (f : A → B) :
    Multiplicative A → Multiplicative B :=
  fun x => Multiplicative.ofAdd (f (Multiplicative.toAdd x))

/-- Product samples in the multiplicative copy are equivalent to additive samples. -/
def multiplicativePairEquiv : Multiplicative A × Multiplicative A ≃ A × A where
  toFun sample := (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2)
  invFun sample := (Multiplicative.ofAdd sample.1, Multiplicative.ofAdd sample.2)
  left_inv sample := by
    ext <;> rfl
  right_inv _ := rfl

/--
The multiplicative homomorphism-test failure for the type-tagged map is
definitionally the additive BLR failure for the original map.
-/
theorem homFailure_iff_additiveFailure
    [Add A] [Add B] (f : A → B) (sample : Multiplicative A × Multiplicative A) :
    ApproxHomomorphism.homFailure (multiplicativeMapOfAdditive f) sample ↔
      additiveFailure f
        (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2) := by
  rfl

/-- Probability form of `homFailure_iff_additiveFailure`. -/
theorem homFailure_eventProb_eq_additiveFailure
    [Add A] [Add B] [Fintype A] (f : A → B) :
    Probability.eventProb
        (ApproxHomomorphism.homFailure (multiplicativeMapOfAdditive f)) =
      Probability.eventProb (additiveFailure f) := by
  exact Probability.eventProb_equiv
    (multiplicativePairEquiv (A := A))
    (ApproxHomomorphism.homFailure (multiplicativeMapOfAdditive f))
    (additiveFailure f)
    (fun sample => homFailure_iff_additiveFailure f sample)

/--
Finite additive BLR stability: if the additive BLR failure probability over uniform pairs is at
most `ε` and `6ε < 1`, then there is an additive homomorphism `phi` with `f x ≠ phi x` on at most
a `3ε` fraction of `A`.
-/
theorem exists_additive_close_of_additiveFailure_le
    [AddCommGroup A] [Fintype A] [Nonempty A]
    [AddCommGroup B] [Fintype B] [Nonempty B] [DecidableEq B]
    (f : A → B) {ε : ℝ}
    (hfail : Probability.eventProb (additiveFailure f) ≤ ε)
    (hsmall : 6 * ε < 1) :
    ∃ phi : A → B,
      (∀ x y : A, phi (x + y) = phi x + phi y) ∧
        Probability.eventProb (fun x : A => f x ≠ phi x) ≤ 3 * ε := by
  have hfail_mul :
      Probability.eventProb
          (ApproxHomomorphism.homFailure (multiplicativeMapOfAdditive f)) ≤ ε := by
    rw [homFailure_eventProb_eq_additiveFailure]
    exact hfail
  rcases ApproxHomomorphism.exists_hom_close_of_homFailure_le
      (F := multiplicativeMapOfAdditive f)
      (ε := ε) hfail_mul hsmall with
    ⟨Phi, hPhi_hom, hPhi_close⟩
  let phi : A → B := fun x => Multiplicative.toAdd (Phi (Multiplicative.ofAdd x))
  refine ⟨phi, ?_, ?_⟩
  · intro x y
    have h := hPhi_hom (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    simpa [phi] using congrArg Multiplicative.toAdd h
  · have heq :
        Probability.eventProb (fun x : A => f x ≠ phi x) =
          Probability.eventProb
            (fun x : Multiplicative A =>
              multiplicativeMapOfAdditive f x ≠ Phi x) := by
      refine Probability.eventProb_equiv
        (additiveMultiplicativeEquiv (A := A))
        (fun x : A => f x ≠ phi x)
        (fun x : Multiplicative A =>
          multiplicativeMapOfAdditive f x ≠ Phi x) ?_
      intro x
      rfl
    rw [heq]
    exact hPhi_close

end AdditiveBLR

end

end Grassmann.Affine
