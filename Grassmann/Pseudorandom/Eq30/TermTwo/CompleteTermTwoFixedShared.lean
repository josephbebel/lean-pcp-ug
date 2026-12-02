import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteTermTwoTarget

/-!
# Lemma 7.3 Cauchy--Schwarz at fixed shared K2 frequency

The equation-(29) target induced jointly by M1 and M3 has no shared K2
coordinate.  Consequently its translation preserves the shared `(W,Z,P,Q)`
frequency and acts only on the residual K2 frequency.  This file proves the
resulting fixed-shared finite Cauchy--Schwarz inequality.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

/-- Adding a target with zero shared component preserves the shared frequency
and translates only the residual frequency. -/
theorem MainTheorem.Eq30.sumElim_add_of_shared_zero
    {Shared Residual : Type*} {V : Type v}
    [AddCommMonoid V]
    (target : Shared ⊕ Residual → V)
    (htarget : ∀ shared, target (Sum.inl shared) = 0)
    (sharedFrequency : Shared → V) (residualFrequency : Residual → V) :
    Sum.elim sharedFrequency residualFrequency + target =
      Sum.elim sharedFrequency
        (residualFrequency + fun index => target (Sum.inr index)) := by
  funext coordinate
  rcases coordinate with coordinate | coordinate
  · change sharedFrequency coordinate + target (Sum.inl coordinate) =
      sharedFrequency coordinate
    rw [htarget]
    simp
  · rfl

/-- Lemma 7.3's Cauchy--Schwarz step with the shared K2 frequency retained.
Any target with zero shared projection translates only the residual K2
frequency. -/
theorem MainTheorem.Eq30.fixedSharedCauchy
    {Shared Residual : Type*}
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    [Fintype Residual] [DecidableEq Residual]
    (target : Shared ⊕ Residual → V)
    (htarget : ∀ shared, target (Sum.inl shared) = 0)
    (sharedFrequency : Shared → V)
    (firstFactor secondFactor : (Shared ⊕ Residual → V) → ℝ) :
    (∑ residualFrequency : Residual → V,
        firstFactor (Sum.elim sharedFrequency residualFrequency) *
          secondFactor
            (Sum.elim sharedFrequency residualFrequency + target)) ^ 2 ≤
      (∑ residualFrequency : Residual → V,
          firstFactor (Sum.elim sharedFrequency residualFrequency) ^ 2) *
        ∑ residualFrequency : Residual → V,
          secondFactor
            (Sum.elim sharedFrequency
              (residualFrequency + fun index =>
                target (Sum.inr index))) ^ 2 := by
  classical
  simp_rw [sumElim_add_of_shared_zero target htarget sharedFrequency]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

end Grassmann.Pseudorandom
