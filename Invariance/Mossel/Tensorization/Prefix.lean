import Invariance.Mossel.Tensorization.Power

/-!
# Exact correlation for nonempty tensor prefixes

This file gives a finite-prefix, coordinate-varying version of the exact
tensorization theorem from Mossel's Proposition 2.13, on a fixed
finite alphabet.  The underlying type is the right-associated tensor-power type
`NonemptyTensorPowerType` from `Invariance.Mossel.Tensorization.Power`, but the pair law and
exact correlation constant may vary by coordinate.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

/-- Maximum of the first `n + 1` entries of a sequence, right-associated. -/
def nonemptyPrefixMax (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => ρ 0
  | n + 1 => max (ρ 0) (nonemptyPrefixMax (fun i => ρ (i + 1)) n)

/--
Tensor product of the first `n + 1` pair laws in a sequence, reindexed as a
correlated law between the corresponding left and right tensor prefixes.
-/
def pairTensorPrefixMass
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) →
      FiniteProbabilityMass
        (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n)
  | 0 => P 0
  | n + 1 =>
      pairTensorMass (P 0)
        (pairTensorPrefixMass (fun i => P (i + 1)) n)

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- A prefix maximum of nonnegative entries is nonnegative. -/
theorem nonemptyPrefixMax_nonneg
    (ρ : ℕ → ℝ) (hρ : ∀ i : ℕ, 0 ≤ ρ i) :
    ∀ n : ℕ, 0 ≤ nonemptyPrefixMax ρ n
  | 0 => hρ 0
  | n + 1 => by
      exact le_trans (hρ 0)
        (le_max_left (ρ 0) (nonemptyPrefixMax (fun i => ρ (i + 1)) n))

/-- A prefix maximum is bounded above by any uniform coordinate bound. -/
theorem nonemptyPrefixMax_le
    (ρ : ℕ → ℝ) {C : ℝ} (hρ : ∀ i : ℕ, ρ i ≤ C) :
    ∀ n : ℕ, nonemptyPrefixMax ρ n ≤ C
  | 0 => hρ 0
  | n + 1 => by
      exact max_le (hρ 0)
        (nonemptyPrefixMax_le (fun i => ρ (i + 1))
          (fun i => hρ (i + 1)) n)

/-- Full left support is preserved by tensor prefixes. -/
theorem leftFullSupport_pairTensorPrefixMass
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hPleft : ∀ i : ℕ, LeftFullSupport (P i)) :
    ∀ n : ℕ, LeftFullSupport (pairTensorPrefixMass P n)
  | 0 => hPleft 0
  | n + 1 => by
      exact pairTensorMass_left_weight_ne
        (P 0) (pairTensorPrefixMass (fun i => P (i + 1)) n)
        (hPleft 0)
        (leftFullSupport_pairTensorPrefixMass
          (fun i => P (i + 1)) (fun i => hPleft (i + 1)) n)

/--
Coordinate-varying finite-prefix form of Mossel's Proposition 2.13: if every coordinate law
`P i` has full left support and exact maximal-correlation constant `ρ i`, the tensor prefix of
`P 0, …, P n` has exact constant `nonemptyPrefixMax ρ n = max (ρ 0, …, ρ n)`.
-/
theorem exactPairMaximalCorrelation_pairTensorPrefixMass
    (P : ℕ → FiniteProbabilityMass (X × Y)) (ρ : ℕ → ℝ)
    (hPleft : ∀ i : ℕ, LeftFullSupport (P i))
    (hP : ∀ i : ℕ, ExactPairMaximalCorrelationOnUnitInterval (P i) (ρ i)) :
    ∀ n : ℕ,
      ExactPairMaximalCorrelationOnUnitInterval
        (pairTensorPrefixMass P n) (nonemptyPrefixMax ρ n)
  | 0 => hP 0
  | n + 1 => by
      have htail_left :
          LeftFullSupport
            (pairTensorPrefixMass (fun i => P (i + 1)) n) :=
        leftFullSupport_pairTensorPrefixMass
          (fun i => P (i + 1)) (fun i => hPleft (i + 1)) n
      have htail_exact :
          ExactPairMaximalCorrelationOnUnitInterval
            (pairTensorPrefixMass (fun i => P (i + 1)) n)
            (nonemptyPrefixMax (fun i => ρ (i + 1)) n) :=
        exactPairMaximalCorrelation_pairTensorPrefixMass
          (fun i => P (i + 1)) (fun i => ρ (i + 1))
          (fun i => hPleft (i + 1)) (fun i => hP (i + 1)) n
      exact ExactPairMaximalCorrelationOnUnitInterval.tensor
        (hPleft 0) htail_left (hP 0) htail_exact

/--
The exact tensorization theorem for coordinate-varying tensor prefixes, in the normalized
form `maxCorrelationAtMost`, assuming in addition `0 ≤ ρ i ≤ 1`.
-/
theorem maxCorrelationAtMost_pairTensorPrefixMass
    (P : ℕ → FiniteProbabilityMass (X × Y)) (ρ : ℕ → ℝ)
    (hPleft : ∀ i : ℕ, LeftFullSupport (P i))
    (hP : ∀ i : ℕ, ExactPairMaximalCorrelationOnUnitInterval (P i) (ρ i))
    (hρ0 : ∀ i : ℕ, 0 ≤ ρ i) (hρ1 : ∀ i : ℕ, ρ i ≤ 1)
    (n : ℕ) :
    maxCorrelationAtMost
      (pairTensorPrefixMass P n) (nonemptyPrefixMax ρ n) :=
  (exactPairMaximalCorrelation_pairTensorPrefixMass P ρ hPleft hP n).maxCorrelationAtMost
    (nonemptyPrefixMax_nonneg ρ hρ0 n)
    (nonemptyPrefixMax_le ρ hρ1 n)

end FiniteProbabilityMass

end

end Invariance.Mossel
