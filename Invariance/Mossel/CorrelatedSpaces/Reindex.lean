import Invariance.Mossel.Tensorization.Exact

/-!
# Reindexing finite probability masses by equivalences

This file shows that the finite maximal-correlation bound `PairMaximalCorrelationAtMost` is
invariant under reindexing the two coordinates by equivalences. It is used when laws on product
coordinates are reassociated or transported along finite product equivalences.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v u' v'

/-- Transport a finite probability mass along an equivalence. -/
def reindexEquiv {Ω : Type u} {Ω' : Type v}
    [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω')
    (P : FiniteProbabilityMass Ω) : FiniteProbabilityMass Ω' where
  weight ω' := P.weight (e.symm ω')
  nonneg ω' := P.nonneg (e.symm ω')
  total := by
    calc
      (∑ ω' : Ω', P.weight (e.symm ω'))
          = ∑ ω : Ω, P.weight ω := by
          simpa using
            (e.sum_comp (fun ω' : Ω' => P.weight (e.symm ω'))).symm
      _ = 1 := P.total

theorem reindexEquiv_avg {Ω : Type u} {Ω' : Type v}
    [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω')
    (P : FiniteProbabilityMass Ω) (f : Ω' → ℝ) :
    (reindexEquiv e P).avg f = P.avg (fun ω : Ω => f (e ω)) := by
  unfold reindexEquiv Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω' : Ω', P.weight (e.symm ω') * f ω')
        = ∑ ω : Ω, P.weight ω * f (e ω) := by
        simpa using
          (e.sum_comp
            (fun ω' : Ω' => P.weight (e.symm ω') * f ω')).symm

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'}
variable [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

theorem leftAvg_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (A : X' → ℝ) :
    (reindexEquiv (eX.prodCongr eY) P).leftAvg A =
      P.leftAvg (fun x : X => A (eX x)) := by
  unfold Probability.FiniteProbabilityMass.leftAvg
  rw [reindexEquiv_avg]
  rfl

theorem rightAvg_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (B : Y' → ℝ) :
    (reindexEquiv (eX.prodCongr eY) P).rightAvg B =
      P.rightAvg (fun y : Y => B (eY y)) := by
  unfold Probability.FiniteProbabilityMass.rightAvg
  rw [reindexEquiv_avg]
  rfl

theorem pairProductAvg_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (A : X' → ℝ) (B : Y' → ℝ) :
    (reindexEquiv (eX.prodCongr eY) P).pairProductAvg A B =
      P.pairProductAvg (fun x : X => A (eX x)) (fun y : Y => B (eY y)) := by
  unfold Probability.FiniteProbabilityMass.pairProductAvg
  rw [reindexEquiv_avg]
  rfl

theorem leftSecondMoment_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (A : X' → ℝ) :
    (reindexEquiv (eX.prodCongr eY) P).leftSecondMoment A =
      P.leftSecondMoment (fun x : X => A (eX x)) := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  rw [reindexEquiv_avg]
  rfl

theorem rightSecondMoment_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (B : Y' → ℝ) :
    (reindexEquiv (eX.prodCongr eY) P).rightSecondMoment B =
      P.rightSecondMoment (fun y : Y => B (eY y)) := by
  unfold Probability.FiniteProbabilityMass.rightSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  rw [reindexEquiv_avg]
  rfl

/-- Left marginal weights are transported by endpoint reindexing. -/
theorem marginalLeft_reindexPairEquiv_weight
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (x' : X') :
    (marginalLeft (reindexEquiv (eX.prodCongr eY) P)).weight x' =
      (marginalLeft P).weight (eX.symm x') := by
  unfold marginalLeft reindexEquiv
  change
    (∑ y' : Y', P.weight (eX.symm x', eY.symm y')) =
      ∑ y : Y, P.weight (eX.symm x', y)
  simpa using
    (eY.sum_comp (fun y' : Y' => P.weight (eX.symm x', eY.symm y'))).symm

/-- Full left support is invariant under endpoint reindexing. -/
theorem leftFullSupport_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y')
    (hP : LeftFullSupport P) :
    LeftFullSupport (reindexEquiv (eX.prodCongr eY) P) := by
  intro x'
  rw [marginalLeft_reindexPairEquiv_weight]
  exact hP (eX.symm x')

/-- Endpoint equivalences preserve the finite maximal-correlation bound
`PairMaximalCorrelationAtMost`. -/
theorem pairMaximalCorrelationAtMost_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') {ρ : ℝ}
    (hP : P.PairMaximalCorrelationAtMost ρ) :
    (reindexEquiv (eX.prodCongr eY) P).PairMaximalCorrelationAtMost ρ := by
  intro A B hA hB
  have hA' :
      P.leftAvg (fun x : X => A (eX x)) = 0 := by
    rw [← leftAvg_reindexPairEquiv P eX eY A]
    exact hA
  have hB' :
      P.rightAvg (fun y : Y => B (eY y)) = 0 := by
    rw [← rightAvg_reindexPairEquiv P eX eY B]
    exact hB
  have hbase :=
    hP (fun x : X => A (eX x)) (fun y : Y => B (eY y)) hA' hB'
  simpa [pairProductAvg_reindexPairEquiv, leftSecondMoment_reindexPairEquiv,
    rightSecondMoment_reindexPairEquiv] using hbase

/-- Endpoint reindexing is an iff for maximal-correlation bounds. -/
theorem pairMaximalCorrelationAtMost_reindexPairEquiv_iff
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') {ρ : ℝ} :
    (reindexEquiv (eX.prodCongr eY) P).PairMaximalCorrelationAtMost ρ ↔
      P.PairMaximalCorrelationAtMost ρ := by
  constructor
  · intro hmap A B hA hB
    let A' : X' → ℝ := fun x' => A (eX.symm x')
    let B' : Y' → ℝ := fun y' => B (eY.symm y')
    have hAmap :
        (reindexEquiv (eX.prodCongr eY) P).leftAvg A' = 0 := by
      rw [leftAvg_reindexPairEquiv]
      simpa [A'] using hA
    have hBmap :
        (reindexEquiv (eX.prodCongr eY) P).rightAvg B' = 0 := by
      rw [rightAvg_reindexPairEquiv]
      simpa [B'] using hB
    have hbase := hmap A' B' hAmap hBmap
    simpa [A', B', pairProductAvg_reindexPairEquiv,
      leftSecondMoment_reindexPairEquiv, rightSecondMoment_reindexPairEquiv]
      using hbase
  · intro hP
    exact pairMaximalCorrelationAtMost_reindexPairEquiv P eX eY hP

/-- Exact finite maximal-correlation constants are invariant under endpoint equivalences. -/
theorem ExactPairMaximalCorrelationOnUnitInterval.reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') {ρ : ℝ}
    (hP : ExactPairMaximalCorrelationOnUnitInterval P ρ) :
    ExactPairMaximalCorrelationOnUnitInterval
      (reindexEquiv (eX.prodCongr eY) P) ρ := by
  exact ⟨fun τ hτ0 hτ1 => by
    rw [pairMaximalCorrelationAtMost_reindexPairEquiv_iff P eX eY]
    exact hP.bound_iff τ hτ0 hτ1⟩

end FiniteProbabilityMass

end

end Invariance.Mossel
