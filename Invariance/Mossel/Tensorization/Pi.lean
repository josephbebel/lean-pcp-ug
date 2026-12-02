import Invariance.Mossel.CorrelatedSpaces.Reindex
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact correlation for dependent finite products

This file states Mossel's Proposition 2.13 in a dependent finite
product form: the coordinate spaces may vary with `i : Fin (n + 1)`, and the
maximal-correlation constant of the product law is the maximum of the
coordinate constants.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

/-- The one-coordinate dependent product equivalence. -/
def piFinOneEquiv (X : Fin 1 → Type u) :
    ((i : Fin 1) → X i) ≃ X 0 :=
  Equiv.piUnique X

/-- Split a dependent tuple over `Fin (n + 1)` into its head and tail. -/
def piFinSuccEquiv {n : ℕ} (X : Fin (n + 1) → Type u) :
    ((i : Fin (n + 1)) → X i) ≃
      X 0 × ((i : Fin n) → X i.succ) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    ext i
    cases i using Fin.cases <;> simp [Fin.tail, Fin.cons]
  right_inv p := by
    cases p
    simp [Fin.cons]

/-- Maximum over a nonempty dependent `Fin` prefix. -/
def finPrefixMax : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, ρ => ρ 0
  | n + 1, ρ => max (ρ 0) (finPrefixMax n (fun i : Fin (n + 1) => ρ i.succ))

theorem finPrefixMax_nonneg :
    ∀ (n : ℕ) (ρ : Fin (n + 1) → ℝ),
      (∀ i : Fin (n + 1), 0 ≤ ρ i) → 0 ≤ finPrefixMax n ρ
  | 0, ρ, hρ => hρ 0
  | n + 1, ρ, hρ => by
      exact le_trans (hρ 0)
        (le_max_left (ρ 0)
          (finPrefixMax n (fun i : Fin (n + 1) => ρ i.succ)))

theorem finPrefixMax_le :
    ∀ (n : ℕ) (ρ : Fin (n + 1) → ℝ) {C : ℝ},
      (∀ i : Fin (n + 1), ρ i ≤ C) → finPrefixMax n ρ ≤ C
  | 0, ρ, C, hρ => hρ 0
  | n + 1, ρ, C, hρ => by
      exact max_le (hρ 0)
        (finPrefixMax_le n (fun i : Fin (n + 1) => ρ i.succ)
          (fun i => hρ i.succ))

/--
Dependent finite tensor product of coordinate pair laws, transported to the
natural pair of dependent product endpoint spaces.
-/
def pairTensorPiMass :
    (n : ℕ) →
      (X : Fin (n + 1) → Type u) →
      (Y : Fin (n + 1) → Type v) →
      [∀ i, Fintype (X i)] →
      [∀ i, Fintype (Y i)] →
      (P : ∀ i, FiniteProbabilityMass (X i × Y i)) →
      FiniteProbabilityMass
        (((i : Fin (n + 1)) → X i) × ((i : Fin (n + 1)) → Y i))
  | 0, X, Y, _, _, P =>
      reindexEquiv
        ((piFinOneEquiv X).symm.prodCongr (piFinOneEquiv Y).symm)
        (P 0)
  | n + 1, X, Y, _, _, P =>
      reindexEquiv
        ((piFinSuccEquiv X).symm.prodCongr (piFinSuccEquiv Y).symm)
        (pairTensorMass (P 0)
          (pairTensorPiMass n
            (fun i : Fin (n + 1) => X i.succ)
            (fun i : Fin (n + 1) => Y i.succ)
            (fun i : Fin (n + 1) => P i.succ)))

/-- Full left support is preserved by dependent finite tensor products. -/
theorem leftFullSupport_pairTensorPiMass :
    ∀ (n : ℕ)
      (X : Fin (n + 1) → Type u)
      (Y : Fin (n + 1) → Type v)
      [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (P : ∀ i, FiniteProbabilityMass (X i × Y i)),
      (∀ i, LeftFullSupport (P i)) →
        LeftFullSupport (pairTensorPiMass n X Y P)
  | 0, X, Y, _, _, P, hPleft => by
      exact leftFullSupport_reindexPairEquiv
        (P 0) (piFinOneEquiv X).symm (piFinOneEquiv Y).symm
        (hPleft 0)
  | n + 1, X, Y, _, _, P, hPleft => by
      let tailMass :=
        pairTensorPiMass n
          (fun i : Fin (n + 1) => X i.succ)
          (fun i : Fin (n + 1) => Y i.succ)
          (fun i : Fin (n + 1) => P i.succ)
      have htail :
          LeftFullSupport tailMass :=
        leftFullSupport_pairTensorPiMass n
          (fun i : Fin (n + 1) => X i.succ)
          (fun i : Fin (n + 1) => Y i.succ)
          (fun i : Fin (n + 1) => P i.succ)
          (fun i : Fin (n + 1) => hPleft i.succ)
      have hproduct :
          LeftFullSupport (pairTensorMass (P 0) tailMass) :=
        pairTensorMass_left_weight_ne (P 0) tailMass (hPleft 0) htail
      exact leftFullSupport_reindexPairEquiv
        (pairTensorMass (P 0) tailMass)
        (piFinSuccEquiv X).symm (piFinSuccEquiv Y).symm hproduct

/--
Dependent finite-product form of Mossel's Proposition 2.13: if every coordinate law has full
left support and exact maximal-correlation constant `ρ i`, the product law has exact constant
`finPrefixMax n ρ`, the maximum of the coordinate constants.
-/
theorem exactPairMaximalCorrelation_pairTensorPiMass :
    ∀ (n : ℕ)
      (X : Fin (n + 1) → Type u)
      (Y : Fin (n + 1) → Type v)
      [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (P : ∀ i, FiniteProbabilityMass (X i × Y i))
      (ρ : Fin (n + 1) → ℝ),
      (∀ i, LeftFullSupport (P i)) →
      (∀ i, ExactPairMaximalCorrelationOnUnitInterval (P i) (ρ i)) →
        ExactPairMaximalCorrelationOnUnitInterval
          (pairTensorPiMass n X Y P) (finPrefixMax n ρ)
  | 0, X, Y, _, _, P, ρ, _hPleft, hP => by
      exact ExactPairMaximalCorrelationOnUnitInterval.reindexPairEquiv
        (P 0) (piFinOneEquiv X).symm (piFinOneEquiv Y).symm (hP 0)
  | n + 1, X, Y, _, _, P, ρ, hPleft, hP => by
      let tailMass :=
        pairTensorPiMass n
          (fun i : Fin (n + 1) => X i.succ)
          (fun i : Fin (n + 1) => Y i.succ)
          (fun i : Fin (n + 1) => P i.succ)
      have htail_left :
          LeftFullSupport tailMass :=
        leftFullSupport_pairTensorPiMass n
          (fun i : Fin (n + 1) => X i.succ)
          (fun i : Fin (n + 1) => Y i.succ)
          (fun i : Fin (n + 1) => P i.succ)
          (fun i : Fin (n + 1) => hPleft i.succ)
      have htail_exact :
          ExactPairMaximalCorrelationOnUnitInterval tailMass
            (finPrefixMax n (fun i : Fin (n + 1) => ρ i.succ)) :=
        exactPairMaximalCorrelation_pairTensorPiMass n
          (fun i : Fin (n + 1) => X i.succ)
          (fun i : Fin (n + 1) => Y i.succ)
          (fun i : Fin (n + 1) => P i.succ)
          (fun i : Fin (n + 1) => ρ i.succ)
          (fun i : Fin (n + 1) => hPleft i.succ)
          (fun i : Fin (n + 1) => hP i.succ)
      have htensor :
          ExactPairMaximalCorrelationOnUnitInterval
            (pairTensorMass (P 0) tailMass)
            (max (ρ 0) (finPrefixMax n (fun i : Fin (n + 1) => ρ i.succ))) :=
        ExactPairMaximalCorrelationOnUnitInterval.tensor
          (hPleft 0) htail_left (hP 0) htail_exact
      exact ExactPairMaximalCorrelationOnUnitInterval.reindexPairEquiv
        (pairTensorMass (P 0) tailMass)
        (piFinSuccEquiv X).symm (piFinSuccEquiv Y).symm htensor

/--
The dependent finite-product tensorization theorem in the normalized form
`maxCorrelationAtMost`: under the hypotheses of `exactPairMaximalCorrelation_pairTensorPiMass`
and `0 ≤ ρ i ≤ 1`, the tensor product has maximal correlation at most the largest coordinate
constant.
-/
theorem maxCorrelationAtMost_pairTensorPiMass
    (n : ℕ)
    (X : Fin (n + 1) → Type u)
    (Y : Fin (n + 1) → Type v)
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (P : ∀ i, FiniteProbabilityMass (X i × Y i))
    (ρ : Fin (n + 1) → ℝ)
    (hPleft : ∀ i, LeftFullSupport (P i))
    (hP : ∀ i, ExactPairMaximalCorrelationOnUnitInterval (P i) (ρ i))
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1) :
    maxCorrelationAtMost (pairTensorPiMass n X Y P) (finPrefixMax n ρ) :=
  (exactPairMaximalCorrelation_pairTensorPiMass n X Y P ρ hPleft hP).maxCorrelationAtMost
    (finPrefixMax_nonneg n ρ hρ0)
    (finPrefixMax_le n ρ hρ1)

end FiniteProbabilityMass

end

end Invariance.Mossel
