import Invariance.Mossel.Tensorization.Exact

/-!
# Exact correlation for finite tensor powers

This file extends the two-factor exact tensorization theorem
(`ExactPairMaximalCorrelationOnUnitInterval.tensor`) to nonempty finite tensor powers of one
correlated pair law: a law with full left support and exact constant `ρ ∈ [0, 1]` has all its
tensor powers with exact constant `ρ`. It is the identical-factor finite-product form of
Mossel's Proposition 2.13.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

/-- Right-associated nonempty finite power of a type: `X`, `X × X`, `X × (X × X)`, …; index `n`
gives `n + 1` factors. -/
def NonemptyTensorPowerType (X : Type u) : ℕ → Type u
  | 0 => X
  | n + 1 => X × NonemptyTensorPowerType X n

instance instFintypeNonemptyTensorPowerType {X : Type u} [Fintype X] :
    (n : ℕ) → Fintype (NonemptyTensorPowerType X n)
  | 0 => inferInstanceAs (Fintype X)
  | n + 1 =>
      letI : Fintype (NonemptyTensorPowerType X n) :=
        instFintypeNonemptyTensorPowerType n
      inferInstanceAs (Fintype (X × NonemptyTensorPowerType X n))

/--
Nonempty tensor power of a finite correlated pair law.

`n = 0` is one copy; `n + 1` adds one copy of `P` to the left of the right-associated product
of `n + 1` copies.
-/
def pairTensorPowerMass
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) :
    (n : ℕ) →
      FiniteProbabilityMass
        (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n)
  | 0 => P
  | n + 1 => pairTensorMass P (pairTensorPowerMass P n)

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- Full left support is preserved by nonempty tensor powers. -/
theorem leftFullSupport_pairTensorPowerMass
    (P : FiniteProbabilityMass (X × Y))
    (hPleft : LeftFullSupport P) :
    ∀ n : ℕ, LeftFullSupport (pairTensorPowerMass P n)
  | 0 => hPleft
  | n + 1 => by
      exact pairTensorMass_left_weight_ne
        P (pairTensorPowerMass P n) hPleft
        (leftFullSupport_pairTensorPowerMass P hPleft n)

/--
If `P` has full left support and exact correlation constant `ρ ∈ [0, 1]`, then every nonempty
tensor power of `P` has exact correlation constant `ρ`.
-/
theorem exactPairMaximalCorrelation_pairTensorPowerMass
    (P : FiniteProbabilityMass (X × Y)) {ρ : ℝ}
    (hPleft : LeftFullSupport P)
    (hP : ExactPairMaximalCorrelationOnUnitInterval P ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ n : ℕ,
      ExactPairMaximalCorrelationOnUnitInterval (pairTensorPowerMass P n) ρ
  | 0 => hP
  | n + 1 => by
      have hpower_left :
          LeftFullSupport (pairTensorPowerMass P n) :=
        leftFullSupport_pairTensorPowerMass P hPleft n
      have hpower_exact :
          ExactPairMaximalCorrelationOnUnitInterval
            (pairTensorPowerMass P n) ρ :=
        exactPairMaximalCorrelation_pairTensorPowerMass
          P hPleft hP hρ0 hρ1 n
      have htensor :
          ExactPairMaximalCorrelationOnUnitInterval
            (pairTensorPowerMass P (n + 1)) (max ρ ρ) :=
        hP.tensor hPleft hpower_left hpower_exact
      exact ⟨fun τ hτ0 hτ1 => by
        simpa [pairTensorPowerMass, max_self] using
          htensor.bound_iff τ hτ0 hτ1⟩

/--
The exact tensor-power theorem in Mossel's normalized maximal-correlation form: every nonempty
tensor power of `P` satisfies `maxCorrelationAtMost _ ρ`.
-/
theorem maxCorrelationAtMost_pairTensorPowerMass
    (P : FiniteProbabilityMass (X × Y)) {ρ : ℝ}
    (hPleft : LeftFullSupport P)
    (hP : ExactPairMaximalCorrelationOnUnitInterval P ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    maxCorrelationAtMost (pairTensorPowerMass P n) ρ :=
  (exactPairMaximalCorrelation_pairTensorPowerMass
    P hPleft hP hρ0 hρ1 n).maxCorrelationAtMost hρ0 hρ1

end FiniteProbabilityMass

end

end Invariance.Mossel
