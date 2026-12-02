import Invariance.Mossel.CJ.ScalarTaylor
import Invariance.Mossel.CJ.TwoMassMomentMatching

/-!
# Moment matching for scalar Taylor low terms

This file proves the algebraic cancellation behind the low-degree part of the Taylor expansion
in the proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions* (the
invariance principle, called CJ in Lean names). If each active coordinate increment is linear
in the one-coordinate orthonormal basis, then the degree-two Taylor polynomial is a
degree-at-most-two basis expression. Consequently, degree-two moment matching identifies the
source and target fiber expectations.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- Constant coefficient of a scalar Taylor term with a linear active increment. -/
def scalarTaylorLinearFiberC0 {Β : Type*} {k : ℕ}
    (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ) (j : Fin k) (β : Β) : ℝ :=
  ψ (base β j)

/-- Linear coefficients of a scalar Taylor term with a linear active increment. -/
def scalarTaylorLinearFiberC1 {Β : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ) (j : Fin k)
    (β : Β) (a : Fin (m + 1)) : ℝ :=
  deriv ψ (base β j) * coeff j β a

/-- Quadratic coefficients of a scalar Taylor term with a linear active increment. -/
def scalarTaylorLinearFiberC2 {Β : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ) (j : Fin k)
    (β : Β) (a b : Fin (m + 1)) : ℝ :=
  (iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b

/--
Pointwise identification of a scalar degree-two Taylor term as a degree-at-most
two expression in the one-coordinate basis.
-/
theorem scalarTaylor2Term_linearBasis_eq_basisDegreeTwoEval
    {Ω Β : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (basis : Fin (m + 1) → Ω → ℝ)
    (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (β : Β) (ω : Ω) (j : Fin k) :
    scalarTaylor2Term ψ (base β)
        (fun r : Fin k => basisLinearEval basis (coeff r β) ω) j =
      basisDegreeTwoEval basis
        (scalarTaylorLinearFiberC0 ψ base j β)
        (scalarTaylorLinearFiberC1 ψ base coeff j β)
        (scalarTaylorLinearFiberC2 ψ base coeff j β) ω := by
  unfold scalarTaylor2Term basisDegreeTwoEval basisLinearEval basisQuadraticEval
    scalarTaylorLinearFiberC0 scalarTaylorLinearFiberC1 scalarTaylorLinearFiberC2
  have hlin :
      deriv ψ (base β j) *
          (∑ a : Fin (m + 1), coeff j β a * basis a ω)
        =
      ∑ a : Fin (m + 1), deriv ψ (base β j) * coeff j β a * basis a ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _ha
    ring
  have hquad :
      iteratedDeriv 2 ψ (base β j) *
          (∑ a : Fin (m + 1), coeff j β a * basis a ω) ^ (2 : ℕ) / 2
        =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
          (basis a ω * basis b ω) := by
    calc
      iteratedDeriv 2 ψ (base β j) *
            (∑ a : Fin (m + 1), coeff j β a * basis a ω) ^ (2 : ℕ) / 2
          =
        (iteratedDeriv 2 ψ (base β j) / 2) *
          ((∑ a : Fin (m + 1), coeff j β a * basis a ω) *
            (∑ b : Fin (m + 1), coeff j β b * basis b ω)) := by
          ring
      _ =
        (iteratedDeriv 2 ψ (base β j) / 2) *
          (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            (coeff j β a * coeff j β b) * (basis a ω * basis b ω)) := by
          rw [Finset.sum_mul]
          refine congrArg ((HMul.hMul ((iteratedDeriv 2 ψ (base β j)) / 2)) : ℝ → ℝ) ?_
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b _hb
          ring
      _ =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          (iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
            (basis a ω * basis b ω) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b _hb
          ring
  rw [hlin, hquad]

/--
Fiberwise degree-two moment matching identifies the expected scalar Taylor low
sum for linear active increments.
-/
theorem avg_prod_scalarTaylor2Sum_linearBasis_eq_of_momentMatch
    {Β ΩR ΩS : Type*} [Fintype Β] [Fintype ΩR] [Fintype ΩS]
    {m k : ℕ}
    (PB : FiniteProbabilityMass Β)
    {PR : FiniteProbabilityMass ΩR} {PS : FiniteProbabilityMass ΩS}
    {basisR : Fin (m + 1) → ΩR → ℝ}
    {basisS : Fin (m + 1) → ΩS → ℝ}
    (H : DegreeTwoMomentMatch PR PS basisR basisS)
    (ψ : ℝ → ℝ)
    (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ) :
    (PB.prod PR).avg
        (fun z : Β × ΩR =>
          scalarTaylor2Sum ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisR (coeff j z.1) z.2))
      =
    (PB.prod PS).avg
        (fun z : Β × ΩS =>
          scalarTaylor2Sum ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisS (coeff j z.1) z.2)) := by
  calc
    (PB.prod PR).avg
        (fun z : Β × ΩR =>
          scalarTaylor2Sum ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisR (coeff j z.1) z.2))
        =
      ∑ j : Fin k,
        degreeTwoFiberLowExpectation PB PR basisR
          (scalarTaylorLinearFiberC0 ψ base j)
          (scalarTaylorLinearFiberC1 ψ base coeff j)
          (scalarTaylorLinearFiberC2 ψ base coeff j) := by
        unfold scalarTaylor2Sum
        rw [Invariance.Mossel.FiniteProbabilityMass.avg_sum]
        refine Finset.sum_congr rfl ?_
        intro j _hj
        unfold degreeTwoFiberLowExpectation
        refine congrArg (FiniteProbabilityMass.avg (PB.prod PR)) ?_
        funext z
        exact scalarTaylor2Term_linearBasis_eq_basisDegreeTwoEval
          ψ basisR base coeff z.1 z.2 j
    _ =
      ∑ j : Fin k,
        degreeTwoFiberLowExpectation PB PS basisS
          (scalarTaylorLinearFiberC0 ψ base j)
          (scalarTaylorLinearFiberC1 ψ base coeff j)
          (scalarTaylorLinearFiberC2 ψ base coeff j) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact degreeTwoFiberLowExpectation_eq_of_momentMatch
          PB H
          (scalarTaylorLinearFiberC0 ψ base j)
          (scalarTaylorLinearFiberC1 ψ base coeff j)
          (scalarTaylorLinearFiberC2 ψ base coeff j)
    _ =
      (PB.prod PS).avg
        (fun z : Β × ΩS =>
          scalarTaylor2Sum ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisS (coeff j z.1) z.2)) := by
        unfold scalarTaylor2Sum
        rw [Invariance.Mossel.FiniteProbabilityMass.avg_sum]
        refine Finset.sum_congr rfl ?_
        intro j _hj
        unfold degreeTwoFiberLowExpectation
        refine congrArg (FiniteProbabilityMass.avg (PB.prod PS)) ?_
        funext z
        exact (scalarTaylor2Term_linearBasis_eq_basisDegreeTwoEval
          ψ basisS base coeff z.1 z.2 j).symm

end

end Invariance.Mossel
