import Invariance.Mossel.CJ.CoordinateMoments
import Probability.FiniteMass.Product

/-!
# Degree-two moment matching for the invariance principle

In the proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions* (the
invariance principle, called CJ in Lean names), the Taylor terms of degree `< 3` cancel because
the one-coordinate ensembles have matching moments through degree two. This file proves the
finite orthonormal-basis version of that cancellation: any expression of degree at most two in
a single orthonormal ensemble has expectation determined only by its constant and diagonal
quadratic coefficients.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Probability

noncomputable section

/-- A linear expression in an arbitrary one-coordinate basis family. -/
def basisLinearEval {Ω : Type*} {m : ℕ}
    (basis : Fin (m + 1) → Ω → ℝ) (c : Fin (m + 1) → ℝ) (ω : Ω) : ℝ :=
  ∑ a : Fin (m + 1), c a * basis a ω

/-- A quadratic expression in an arbitrary one-coordinate basis family. -/
def basisQuadraticEval {Ω : Type*} {m : ℕ}
    (basis : Fin (m + 1) → Ω → ℝ)
    (c : Fin (m + 1) → Fin (m + 1) → ℝ) (ω : Ω) : ℝ :=
  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
    c a b * (basis a ω * basis b ω)

/-- A degree-at-most-two expression in an arbitrary one-coordinate basis family. -/
def basisDegreeTwoEval {Ω : Type*} {m : ℕ}
    (basis : Fin (m + 1) → Ω → ℝ)
    (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) (ω : Ω) : ℝ :=
  c0 + basisLinearEval basis c1 ω + basisQuadraticEval basis c2 ω

/--
Two one-coordinate basis families have matching moments through degree two: each basis
function has the same mean, and each product of two basis functions has the same mean, under
`P₁` and `P₂`.

This is the algebraic hypothesis behind the low-degree Taylor cancellation in the proof of
Theorem 4.1 of Mossel.
-/
structure DegreeTwoMomentMatch
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {m : ℕ}
    (P₁ : FiniteProbabilityMass Ω₁) (P₂ : FiniteProbabilityMass Ω₂)
    (basis₁ : Fin (m + 1) → Ω₁ → ℝ)
    (basis₂ : Fin (m + 1) → Ω₂ → ℝ) : Prop where
  mean_eq : ∀ a : Fin (m + 1),
    P₁.avg (basis₁ a) = P₂.avg (basis₂ a)
  second_eq : ∀ a b : Fin (m + 1),
    P₁.avg (fun ω : Ω₁ => basis₁ a ω * basis₁ b ω) =
      P₂.avg (fun ω : Ω₂ => basis₂ a ω * basis₂ b ω)

namespace DegreeTwoMomentMatch

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {m : ℕ}
variable {P₁ : FiniteProbabilityMass Ω₁} {P₂ : FiniteProbabilityMass Ω₂}
variable {basis₁ : Fin (m + 1) → Ω₁ → ℝ}
variable {basis₂ : Fin (m + 1) → Ω₂ → ℝ}

/-- Moment matching gives equality of expectations for every linear expression. -/
theorem avg_basisLinearEval_eq
    (H : DegreeTwoMomentMatch P₁ P₂ basis₁ basis₂)
    (c : Fin (m + 1) → ℝ) :
    P₁.avg (basisLinearEval basis₁ c) =
      P₂.avg (basisLinearEval basis₂ c) := by
  calc
    P₁.avg (basisLinearEval basis₁ c)
        =
      ∑ a : Fin (m + 1), P₁.avg (fun ω : Ω₁ => c a * basis₁ a ω) := by
        unfold basisLinearEval
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : Fin (m + 1), c a * P₁.avg (basis₁ a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_const_mul_left]
    _ =
      ∑ a : Fin (m + 1), c a * P₂.avg (basis₂ a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [H.mean_eq a]
    _ =
      ∑ a : Fin (m + 1), P₂.avg (fun ω : Ω₂ => c a * basis₂ a ω) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_const_mul_left]
    _ = P₂.avg (basisLinearEval basis₂ c) := by
        unfold basisLinearEval
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]

/-- Moment matching gives equality of expectations for every quadratic expression. -/
theorem avg_basisQuadraticEval_eq
    (H : DegreeTwoMomentMatch P₁ P₂ basis₁ basis₂)
    (c : Fin (m + 1) → Fin (m + 1) → ℝ) :
    P₁.avg (basisQuadraticEval basis₁ c) =
      P₂.avg (basisQuadraticEval basis₂ c) := by
  calc
    P₁.avg (basisQuadraticEval basis₁ c)
        =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        P₁.avg (fun ω : Ω₁ =>
          c a b * (basis₁ a ω * basis₁ b ω)) := by
        unfold basisQuadraticEval
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        c a b * P₁.avg (fun ω : Ω₁ => basis₁ a ω * basis₁ b ω) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        c a b * P₂.avg (fun ω : Ω₂ => basis₂ a ω * basis₂ b ω) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [H.second_eq a b]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        P₂.avg (fun ω : Ω₂ =>
          c a b * (basis₂ a ω * basis₂ b ω)) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left]
    _ = P₂.avg (basisQuadraticEval basis₂ c) := by
        unfold basisQuadraticEval
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]

/-- Moment matching gives equality of expectations for every degree-at-most-two expression. -/
theorem avg_basisDegreeTwoEval_eq
    (H : DegreeTwoMomentMatch P₁ P₂ basis₁ basis₂)
    (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) :
    P₁.avg (basisDegreeTwoEval basis₁ c0 c1 c2) =
      P₂.avg (basisDegreeTwoEval basis₂ c0 c1 c2) := by
  calc
    P₁.avg (basisDegreeTwoEval basis₁ c0 c1 c2)
        =
      P₁.avg (fun _ω : Ω₁ => c0) +
        P₁.avg (basisLinearEval basis₁ c1) +
          P₁.avg (basisQuadraticEval basis₁ c2) := by
        unfold basisDegreeTwoEval
        rw [FiniteProbabilityMass.avg_add]
        rw [FiniteProbabilityMass.avg_add]
    _ =
      c0 + P₂.avg (basisLinearEval basis₂ c1) +
          P₂.avg (basisQuadraticEval basis₂ c2) := by
        rw [FiniteProbabilityMass.avg_const,
          H.avg_basisLinearEval_eq c1, H.avg_basisQuadraticEval_eq c2]
    _ =
      P₂.avg (fun _ω : Ω₂ => c0) +
        P₂.avg (basisLinearEval basis₂ c1) +
          P₂.avg (basisQuadraticEval basis₂ c2) := by
        rw [FiniteProbabilityMass.avg_const]
    _ = P₂.avg (basisDegreeTwoEval basis₂ c0 c1 c2) := by
        unfold basisDegreeTwoEval
        rw [FiniteProbabilityMass.avg_add]
        rw [FiniteProbabilityMass.avg_add]

/--
Fiberwise degree-two moment matching.

This is the finite conditional form of the moment-matching cancellation in the proof of
Theorem 4.1 of Mossel: after conditioning on the outside coordinates, the remaining
one-coordinate expression has degree at most two, so its expectation is unchanged when the
one-coordinate ensemble is replaced by a moment-matching one.
-/
theorem avg_prod_basisDegreeTwoEval_eq
    {Β Ω₁ Ω₂ : Type*} [Fintype Β] [Fintype Ω₁] [Fintype Ω₂]
    {m : ℕ}
    (PB : FiniteProbabilityMass Β)
    {P₁ : FiniteProbabilityMass Ω₁} {P₂ : FiniteProbabilityMass Ω₂}
    {basis₁ : Fin (m + 1) → Ω₁ → ℝ}
    {basis₂ : Fin (m + 1) → Ω₂ → ℝ}
    (H : DegreeTwoMomentMatch P₁ P₂ basis₁ basis₂)
    (c0 : Β → ℝ)
    (c1 : Β → Fin (m + 1) → ℝ)
    (c2 : Β → Fin (m + 1) → Fin (m + 1) → ℝ) :
    (PB.prod P₁).avg
        (fun z : Β × Ω₁ =>
          basisDegreeTwoEval basis₁ (c0 z.1) (c1 z.1) (c2 z.1) z.2)
      =
    (PB.prod P₂).avg
        (fun z : Β × Ω₂ =>
          basisDegreeTwoEval basis₂ (c0 z.1) (c1 z.1) (c2 z.1) z.2) := by
  calc
    (PB.prod P₁).avg
        (fun z : Β × Ω₁ =>
          basisDegreeTwoEval basis₁ (c0 z.1) (c1 z.1) (c2 z.1) z.2)
        =
      PB.avg
        (fun β : Β =>
          P₁.avg
            (fun ω : Ω₁ => basisDegreeTwoEval basis₁ (c0 β) (c1 β) (c2 β) ω)) := by
        exact FiniteProbabilityMass.prod_avg PB P₁
          (fun β : Β => fun ω : Ω₁ =>
            basisDegreeTwoEval basis₁ (c0 β) (c1 β) (c2 β) ω)
    _ =
      PB.avg
        (fun β : Β =>
          P₂.avg
            (fun ω : Ω₂ => basisDegreeTwoEval basis₂ (c0 β) (c1 β) (c2 β) ω)) := by
        congr 1
        funext β
        exact H.avg_basisDegreeTwoEval_eq (c0 β) (c1 β) (c2 β)
    _ =
      (PB.prod P₂).avg
        (fun z : Β × Ω₂ =>
          basisDegreeTwoEval basis₂ (c0 z.1) (c1 z.1) (c2 z.1) z.2) := by
        exact (FiniteProbabilityMass.prod_avg PB P₂
          (fun β : Β => fun ω : Ω₂ =>
            basisDegreeTwoEval basis₂ (c0 β) (c1 β) (c2 β) ω)).symm

end DegreeTwoMomentMatch

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω} (E : FiniteOrthonormalEnsemble P m)

/-- A one-coordinate quadratic coefficient expansion in an orthonormal ensemble. -/
def quadraticEval (c : Fin (m + 1) → Fin (m + 1) → ℝ) (ω : Ω) : ℝ :=
  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
    c a b * (E.basis a ω * E.basis b ω)

/--
Expectation of a one-coordinate quadratic expansion.  Only the diagonal
coefficients survive under orthonormality.
-/
theorem avg_quadraticEval
    (c : Fin (m + 1) → Fin (m + 1) → ℝ) :
    P.avg (E.quadraticEval c) =
      ∑ a : Fin (m + 1), c a a := by
  classical
  calc
    P.avg (E.quadraticEval c)
        =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        P.avg (fun ω : Ω =>
          c a b * (E.basis a ω * E.basis b ω)) := by
        unfold quadraticEval
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        c a b * (if a = b then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left, E.orthonormal a b]
    _ = ∑ a : Fin (m + 1), c a a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _hb hba
          simp [Ne.symm hba]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))

/--
Degree-at-most-two one-coordinate expression: constant, linear, and quadratic parts. This is the
algebraic shape of the Taylor terms of degree `< 3` in the one-coordinate variable in the proof
of Theorem 4.1 of Mossel.
-/
def degreeTwoEval
    (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) (ω : Ω) : ℝ :=
  c0 + E.linearEval c1 ω + E.quadraticEval c2 ω

/-- Expectation formula for one-coordinate degree-at-most-two expressions. -/
theorem avg_degreeTwoEval
    (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) :
    P.avg (E.degreeTwoEval c0 c1 c2) =
      c0 + c1 0 + ∑ a : Fin (m + 1), c2 a a := by
  calc
    P.avg (E.degreeTwoEval c0 c1 c2)
        =
      P.avg (fun _ω : Ω => c0) +
        P.avg (E.linearEval c1) +
          P.avg (E.quadraticEval c2) := by
        unfold degreeTwoEval
        rw [FiniteProbabilityMass.avg_add]
        rw [FiniteProbabilityMass.avg_add]
    _ = c0 + c1 0 + ∑ a : Fin (m + 1), c2 a a := by
        rw [FiniteProbabilityMass.avg_const, E.avg_linearEval, E.avg_quadraticEval]

/--
Finite orthonormal moment matching through degree two.

This is the finite-basis version of the low-degree Taylor cancellation used in the proof of
Theorem 4.1 of Mossel: two orthonormal one-coordinate ensembles give the same expectation to
every expression with the same constant, linear, and quadratic coefficients.
-/
theorem avg_degreeTwoEval_eq_of_orthonormal
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {P₁ : FiniteProbabilityMass Ω₁} {P₂ : FiniteProbabilityMass Ω₂}
    (E₁ : FiniteOrthonormalEnsemble P₁ m)
    (E₂ : FiniteOrthonormalEnsemble P₂ m)
    (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) :
    P₁.avg (E₁.degreeTwoEval c0 c1 c2) =
      P₂.avg (E₂.degreeTwoEval c0 c1 c2) := by
  rw [E₁.avg_degreeTwoEval, E₂.avg_degreeTwoEval]

/--
Any two orthonormal one-coordinate ensembles of the same size satisfy `DegreeTwoMomentMatch`.
-/
theorem degreeTwoMomentMatch_of_orthonormal
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {P₁ : FiniteProbabilityMass Ω₁} {P₂ : FiniteProbabilityMass Ω₂}
    (E₁ : FiniteOrthonormalEnsemble P₁ m)
    (E₂ : FiniteOrthonormalEnsemble P₂ m) :
    DegreeTwoMomentMatch P₁ P₂ E₁.basis E₂.basis where
  mean_eq := by
    intro a
    rw [E₁.avg_basis, E₂.avg_basis]
  second_eq := by
    intro a b
    rw [E₁.orthonormal, E₂.orthonormal]

end FiniteOrthonormalEnsemble

end

end Invariance.Mossel
