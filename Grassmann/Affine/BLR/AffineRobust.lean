import Grassmann.Affine.BLR.AdditiveRobust
import Grassmann.Affine.BLR.AffineExact

/-!
# Robust origin-normalized affine BLR test

The affine Blum–Luby–Rubinfeld (BLR) test with base point fixed at the origin checks
`f 0 + f (a + b) = f a + f b` for uniform `a, b`. This rejection event is exactly the additive BLR
failure of the normalized function `x ↦ f x - f 0`, so the additive stability theorem gives
`exists_additive_add_const_close_of_originParallelogramFailure_le`: rejection probability at most
`ε < 1/6` implies that `f` is `3ε`-close to an additive map plus the constant `f 0`. The test with a
random base point `x` is not treated here.
-/

namespace Grassmann.Affine

noncomputable section

namespace AffineBLR

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/--
The origin-normalized parallelogram test rejects `f` on the sample `(a, b)`:
`f 0 + f (a + b) ≠ f a + f b`. Acceptance is additivity of `x ↦ f x - f 0` on that sample.
-/
def originParallelogramFailure (f : V → K) (sample : V × V) : Prop :=
  f 0 + f (sample.1 + sample.2) ≠ f sample.1 + f sample.2

omit [Module K V] in
/-- The origin affine BLR failure is additive BLR failure for `normalized f`. -/
theorem originParallelogramFailure_iff_additiveFailure
    (f : V → K) (sample : V × V) :
    originParallelogramFailure f sample ↔
      AdditiveBLR.additiveFailure (normalized f) sample := by
  unfold originParallelogramFailure AdditiveBLR.additiveFailure normalized
  constructor
  · intro h hnorm
    apply h
    linear_combination hnorm
  · intro h hpar
    apply h
    linear_combination hpar

omit [Module K V] in
/-- Probability form of `originParallelogramFailure_iff_additiveFailure`. -/
theorem originParallelogramFailure_eventProb_eq_additiveFailure
    [Fintype V] (f : V → K) :
    Probability.eventProb (originParallelogramFailure f) =
      Probability.eventProb (AdditiveBLR.additiveFailure (normalized f)) := by
  exact Probability.eventProb_equiv (Equiv.refl (V × V))
    (originParallelogramFailure f)
    (AdditiveBLR.additiveFailure (normalized f))
    (fun sample => originParallelogramFailure_iff_additiveFailure f sample)

omit [Module K V] in
/--
Pointwise disagreement with the normalized function is the same as
disagreement with the affine function `x ↦ phi x + f 0`.
-/
theorem normalized_disagreement_eventProb_eq_affine_add_const
    [Fintype V] (f phi : V → K) :
    Probability.eventProb (fun x : V => normalized f x ≠ phi x) =
      Probability.eventProb (fun x : V => f x ≠ phi x + f 0) := by
  refine Probability.eventProb_equiv (Equiv.refl V)
    (fun x : V => normalized f x ≠ phi x)
    (fun x : V => f x ≠ phi x + f 0) ?_
  intro x
  unfold normalized
  constructor
  · intro hnorm hfx
    have hfx' : f x = phi x + f 0 := by
      simpa using hfx
    apply hnorm
    linear_combination hfx'
  · intro hfx hnorm
    apply hfx
    have hfx' : f x = phi x + f 0 := by
      linear_combination hnorm
    simpa using hfx'

omit [Module K V] in
/--
Robust origin-normalized affine BLR: if the origin parallelogram test rejects with probability at
most `ε` and `6ε < 1`, then `f` is `3ε`-close to `x ↦ phi x + f 0` for an additive map `phi`.

The map `phi` is only additive; making it `K`-linear needs a scalar-linearity check, or `K` a prime
field.
-/
theorem exists_additive_add_const_close_of_originParallelogramFailure_le
    [Fintype V] [Nonempty V] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) {ε : ℝ}
    (hfail : Probability.eventProb (originParallelogramFailure f) ≤ ε)
    (hsmall : 6 * ε < 1) :
    ∃ phi : V → K,
      (∀ x y : V, phi (x + y) = phi x + phi y) ∧
        Probability.eventProb (fun x : V => f x ≠ phi x + f 0) ≤ 3 * ε := by
  have hfail_add :
      Probability.eventProb (AdditiveBLR.additiveFailure (normalized f)) ≤ ε := by
    rw [← originParallelogramFailure_eventProb_eq_additiveFailure f]
    exact hfail
  rcases AdditiveBLR.exists_additive_close_of_additiveFailure_le
      (f := normalized f) hfail_add hsmall with
    ⟨phi, hphi_add, hphi_close⟩
  refine ⟨phi, hphi_add, ?_⟩
  rwa [normalized_disagreement_eventProb_eq_affine_add_const f phi] at hphi_close

end AffineBLR

end

end Grassmann.Affine
