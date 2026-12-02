import Invariance.Mossel.CJ.ScalarTaylorMomentMatching

/-!
# Product Taylor low terms for the one-coordinate replacement step

This file supplies the low-degree Taylor terms of a product smoother, needed for the `truncProd`
case of Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of functions*. For a
scalar smoother `ψ`, the coordinatewise product `∏ i, ψ(x_i)` has a degree-at-most-two Taylor
part whose coefficients are explicit finite sums over output coordinates. When the active
one-coordinate increment is linear in a moment-matching basis, that low Taylor part is a
degree-at-most-two expression in the basis, and hence its source and target fiber expectations
agree.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The coordinatewise smooth product `x ↦ ∏ i, ψ (x i)`. -/
def productSmooth {k : ℕ} (ψ : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, ψ (x i)

/--
The constant coefficient in the degree-two Taylor expansion of
`∏ i, ψ (x_i)` at a fiber base point.
-/
def productTaylorLowC0 {Beta : Type*} {k : ℕ}
    (ψ : ℝ → ℝ) (base : Beta → Fin k → ℝ) (β : Beta) : ℝ :=
  productSmooth ψ (base β)

/--
The linear coefficients in the degree-two Taylor expansion of
`∏ i, ψ (x_i)` when each active coordinate increment is linear in a
one-coordinate basis.
-/
def productTaylorLowC1 {Beta : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ)
    (β : Beta) (a : Fin (m + 1)) : ℝ :=
  ∑ j : Fin k,
    deriv ψ (base β j) * coeff j β a *
      ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)

/--
The quadratic coefficients in the degree-two Taylor expansion of
`∏ i, ψ (x_i)` when each active coordinate increment is linear in a
one-coordinate basis.

The first sum is the pure second derivative contribution at one output
coordinate.  The second sum is the mixed contribution from two distinct output
coordinates.  The mixed sum is over ordered pairs and carries the Taylor
factor `1 / 2`.
-/
def productTaylorLowC2 {Beta : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ)
    (β : Beta) (a b : Fin (m + 1)) : ℝ :=
  (∑ j : Fin k,
    (iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
      ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) +
  (∑ j : Fin k,
    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
      (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
        coeff j β a * coeff l β b *
          ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
            ψ (base β r))

/--
The degree-at-most-two product Taylor low part as an expression in the active
one-coordinate basis.
-/
def productTaylorLowEval {Omega Beta : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (basis : Fin (m + 1) → Omega → ℝ)
    (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ)
    (β : Beta) (ω : Omega) : ℝ :=
  basisDegreeTwoEval basis
    (productTaylorLowC0 ψ base β)
    (productTaylorLowC1 ψ base coeff β)
    (productTaylorLowC2 ψ base coeff β) ω

/--
The degree-two Taylor polynomial of the coordinatewise product
`∏ i, ψ (x_i)` along an increment vector.
-/
def productTaylorLowAlong {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) : ℝ :=
  productSmooth ψ base +
    (∑ j : Fin k,
      deriv ψ (base j) * inc j *
        ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)) +
    (∑ j : Fin k,
      (iteratedDeriv 2 ψ (base j) / 2) * inc j ^ (2 : ℕ) *
        ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)) +
    (∑ j : Fin k,
      ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
        (deriv ψ (base j) * deriv ψ (base l) / 2) *
          inc j * inc l *
            ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
              ψ (base r))

theorem basisLinearEval_productTaylorLowC1_eq
    {Omega Beta : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (basis : Fin (m + 1) → Omega → ℝ)
    (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ)
    (β : Beta) (ω : Omega) :
    basisLinearEval basis (productTaylorLowC1 ψ base coeff β) ω =
      ∑ j : Fin k,
        deriv ψ (base β j) *
          basisLinearEval basis (coeff j β) ω *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r) := by
  unfold basisLinearEval productTaylorLowC1
  calc
    (∑ a : Fin (m + 1),
        (∑ j : Fin k,
          deriv ψ (base β j) * coeff j β a *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
          basis a ω)
        =
      ∑ a : Fin (m + 1), ∑ j : Fin k,
        (deriv ψ (base β j) * coeff j β a *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
          basis a ω := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]
    _ =
      ∑ j : Fin k, ∑ a : Fin (m + 1),
        (deriv ψ (base β j) * coeff j β a *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
          basis a ω := by
        rw [Finset.sum_comm]
    _ =
        ∑ j : Fin k,
        deriv ψ (base β j) *
          (∑ a : Fin (m + 1), coeff j β a * basis a ω) *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        calc
          (∑ a : Fin (m + 1),
              (deriv ψ (base β j) * coeff j β a *
                  ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
                basis a ω)
              =
            ∑ a : Fin (m + 1),
              (deriv ψ (base β j) *
                  ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
                (coeff j β a * basis a ω) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              ring
          _ =
            (deriv ψ (base β j) *
                ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
              (∑ a : Fin (m + 1), coeff j β a * basis a ω) := by
              rw [Finset.mul_sum]
          _ =
            deriv ψ (base β j) *
              (∑ a : Fin (m + 1), coeff j β a * basis a ω) *
                ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r) := by
              ring

theorem finset_sum_sum_weighted_products
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ℝ) (u v : ι → ℝ) (p q : κ → ℝ) :
    (∑ i : ι, ∑ j : κ, (A * u i * p j) * (v i * q j)) =
      A * (∑ i : ι, u i * v i) * (∑ j : κ, p j * q j) := by
  calc
    (∑ i : ι, ∑ j : κ, (A * u i * p j) * (v i * q j))
        =
      ∑ i : ι, ∑ j : κ, A * (u i * v i) * (p j * q j) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        refine Finset.sum_congr rfl ?_
        intro j _hj
        ring
    _ =
      ∑ i : ι, A * ((u i * v i) * (∑ j : κ, p j * q j)) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        calc
          (∑ j : κ, A * (u i * v i) * (p j * q j))
              =
            ∑ j : κ, (A * (u i * v i)) * (p j * q j) := by
            refine Finset.sum_congr rfl ?_
            intro j _hj
            ring
          _ =
            (A * (u i * v i)) * (∑ j : κ, p j * q j) := by
            rw [Finset.mul_sum]
          _ =
            A * ((u i * v i) * (∑ j : κ, p j * q j)) := by
            ring
    _ =
      A * (∑ i : ι, (u i * v i) * (∑ j : κ, p j * q j)) := by
        rw [Finset.mul_sum]
    _ =
      A * ((∑ i : ι, u i * v i) * (∑ j : κ, p j * q j)) := by
        rw [Finset.sum_mul]
    _ =
      A * (∑ i : ι, u i * v i) * (∑ j : κ, p j * q j) := by
        ring

theorem basisQuadraticEval_productTaylorLowC2_eq
    {Omega Beta : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (basis : Fin (m + 1) → Omega → ℝ)
    (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ)
    (β : Beta) (ω : Omega) :
    basisQuadraticEval basis (productTaylorLowC2 ψ base coeff β) ω =
      (∑ j : Fin k,
        (iteratedDeriv 2 ψ (base β j) / 2) *
          (basisLinearEval basis (coeff j β) ω) ^ (2 : ℕ) *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) +
      (∑ j : Fin k,
        ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
            basisLinearEval basis (coeff j β) ω *
              basisLinearEval basis (coeff l β) ω *
                ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                  ψ (base β r)) := by
  unfold basisQuadraticEval productTaylorLowC2 basisLinearEval
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · calc
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          (∑ j : Fin k,
            (iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
              ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
            (basis a ω * basis b ω))
          =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ j : Fin k,
          ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
              ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
            (basis a ω * basis b ω) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [Finset.sum_mul]
      _ =
        ∑ j : Fin k, ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
              ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
            (basis a ω * basis b ω) := by
          calc
            (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ j : Fin k,
                ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a *
                    coeff j β b *
                    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ψ (base β r)) *
                  (basis a ω * basis b ω))
                =
              ∑ a : Fin (m + 1), ∑ j : Fin k, ∑ b : Fin (m + 1),
                ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a *
                    coeff j β b *
                    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ψ (base β r)) *
                  (basis a ω * basis b ω) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              rw [Finset.sum_comm]
            _ =
              ∑ j : Fin k, ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a *
                    coeff j β b *
                    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ψ (base β r)) *
                  (basis a ω * basis b ω) := by
              rw [Finset.sum_comm]
      _ =
        ∑ j : Fin k,
          (iteratedDeriv 2 ψ (base β j) / 2) *
            (∑ a : Fin (m + 1), coeff j β a * basis a ω) ^ (2 : ℕ) *
              ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r) := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          calc
            (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a * coeff j β b *
                  ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r)) *
                (basis a ω * basis b ω))
                =
              (iteratedDeriv 2 ψ (base β j) / 2) *
                ((∑ a : Fin (m + 1), coeff j β a * basis a ω) *
                  (∑ b : Fin (m + 1), coeff j β b * basis b ω)) *
                    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ψ (base β r) := by
              let A : ℝ :=
                (iteratedDeriv 2 ψ (base β j) / 2) *
                  ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                    ψ (base β r)
              calc
                (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                  ((iteratedDeriv 2 ψ (base β j) / 2) * coeff j β a *
                      coeff j β b *
                      ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                        ψ (base β r)) *
                    (basis a ω * basis b ω))
                    =
                  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                    (A * coeff j β a * coeff j β b) *
                      (basis a ω * basis b ω) := by
                  refine Finset.sum_congr rfl ?_
                  intro a _ha
                  refine Finset.sum_congr rfl ?_
                  intro b _hb
                  dsimp [A]
                  ring_nf
                _ =
                  A *
                    (∑ a : Fin (m + 1), coeff j β a * basis a ω) *
                      (∑ b : Fin (m + 1), coeff j β b * basis b ω) := by
                  exact finset_sum_sum_weighted_products A
                    (fun a : Fin (m + 1) => coeff j β a)
                    (fun a : Fin (m + 1) => basis a ω)
                    (fun b : Fin (m + 1) => coeff j β b)
                    (fun b : Fin (m + 1) => basis b ω)
                _ =
                  (iteratedDeriv 2 ψ (base β j) / 2) *
                    ((∑ a : Fin (m + 1), coeff j β a * basis a ω) *
                      (∑ b : Fin (m + 1), coeff j β b * basis b ω)) *
                        ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
                          ψ (base β r) := by
                  simp [A]
                  ring
            _ =
              (iteratedDeriv 2 ψ (base β j) / 2) *
                (∑ a : Fin (m + 1), coeff j β a * basis a ω) ^ (2 : ℕ) *
                  ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base β r) := by
              ring
  · calc
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          (∑ j : Fin k,
            ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
              (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                coeff j β a * coeff l β b *
                  ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                    ψ (base β r)) *
            (basis a ω * basis b ω))
          =
        ∑ j : Fin k, ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
              coeff j β a * coeff l β b *
                ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                  ψ (base β r)) *
              (basis a ω * basis b ω) := by
          calc
            (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                (∑ j : Fin k,
                  ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                    (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                      coeff j β a * coeff l β b *
                        ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                          ψ (base β r)) *
                  (basis a ω * basis b ω))
                =
              ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ j : Fin k,
                ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                  ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                    coeff j β a * coeff l β b *
                      ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                        ψ (base β r)) *
                    (basis a ω * basis b ω) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              refine Finset.sum_congr rfl ?_
              intro b _hb
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro j _hj
              rw [Finset.sum_mul]
            _ =
              ∑ j : Fin k, ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                  ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                    coeff j β a * coeff l β b *
                      ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                        ψ (base β r)) *
                    (basis a ω * basis b ω) := by
              calc
                (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ j : Fin k,
                    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                        coeff j β a * coeff l β b *
                          ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                            ψ (base β r)) *
                        (basis a ω * basis b ω))
                    =
                  ∑ a : Fin (m + 1), ∑ j : Fin k, ∑ b : Fin (m + 1),
                    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                        coeff j β a * coeff l β b *
                          ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                            ψ (base β r)) *
                        (basis a ω * basis b ω) := by
                  refine Finset.sum_congr rfl ?_
                  intro a _ha
                  rw [Finset.sum_comm]
                _ =
                  ∑ j : Fin k, ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                      ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                        coeff j β a * coeff l β b *
                          ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                            ψ (base β r)) *
                        (basis a ω * basis b ω) := by
                  rw [Finset.sum_comm]
                _ =
                  ∑ j : Fin k, ∑ a : Fin (m + 1), ∑ l ∈
                    (Finset.univ.erase j : Finset (Fin k)), ∑ b : Fin (m + 1),
                      ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                        coeff j β a * coeff l β b *
                          ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                            ψ (base β r)) *
                        (basis a ω * basis b ω) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  refine Finset.sum_congr rfl ?_
                  intro a _ha
                  rw [Finset.sum_comm]
                _ =
                  ∑ j : Fin k, ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
                    ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                      ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                        coeff j β a * coeff l β b *
                          ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                            ψ (base β r)) *
                        (basis a ω * basis b ω) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  rw [Finset.sum_comm]
      _ =
        ∑ j : Fin k, ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
            (∑ a : Fin (m + 1), coeff j β a * basis a ω) *
              (∑ b : Fin (m + 1), coeff l β b * basis b ω) *
                ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                  ψ (base β r) := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          refine Finset.sum_congr rfl ?_
          intro l _hl
          let A : ℝ :=
            (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
              ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                ψ (base β r)
          calc
            (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                ((deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                  coeff j β a * coeff l β b *
                    ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                      ψ (base β r)) *
                  (basis a ω * basis b ω))
                =
              ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                (A * coeff j β a * coeff l β b) *
                  (basis a ω * basis b ω) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              refine Finset.sum_congr rfl ?_
              intro b _hb
              dsimp [A]
              ring_nf
            _ =
              A *
                (∑ a : Fin (m + 1), coeff j β a * basis a ω) *
                  (∑ b : Fin (m + 1), coeff l β b * basis b ω) := by
              exact finset_sum_sum_weighted_products A
                (fun a : Fin (m + 1) => coeff j β a)
                (fun a : Fin (m + 1) => basis a ω)
                (fun b : Fin (m + 1) => coeff l β b)
                (fun b : Fin (m + 1) => basis b ω)
            _ =
              (deriv ψ (base β j) * deriv ψ (base β l) / 2) *
                (∑ a : Fin (m + 1), coeff j β a * basis a ω) *
                  (∑ b : Fin (m + 1), coeff l β b * basis b ω) *
                    ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                      ψ (base β r) := by
              simp [A]
              ring

/--
Pointwise, the coefficient form `productTaylorLowEval` equals the second-order Taylor polynomial
`productTaylorLowAlong` along the active increment.
-/
theorem productTaylorLowEval_linearBasis_eq_productTaylorLowAlong
    {Omega Beta : Type*} {m k : ℕ}
    (ψ : ℝ → ℝ) (basis : Fin (m + 1) → Omega → ℝ)
    (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ)
    (β : Beta) (ω : Omega) :
    productTaylorLowEval ψ basis base coeff β ω =
      productTaylorLowAlong ψ (base β)
        (fun j : Fin k => basisLinearEval basis (coeff j β) ω) := by
  unfold productTaylorLowEval productTaylorLowAlong basisDegreeTwoEval
    productTaylorLowC0
  rw [basisLinearEval_productTaylorLowC1_eq,
    basisQuadraticEval_productTaylorLowC2_eq]
  ring

/--
Fiberwise degree-two moment matching cancels the low Taylor part of the coordinatewise product
smoother.

This is the product-side analogue of the scalar Taylor cancellation in the proof of Theorem 4.1
of Mossel, and the algebraic low-degree input for the `truncProd` case of Theorem 4.2.
-/
theorem avg_prod_productTaylorLowEval_eq_of_momentMatch
    {Beta OmegaR OmegaS : Type*} [Fintype Beta] [Fintype OmegaR] [Fintype OmegaS]
    {m k : ℕ}
    (PB : FiniteProbabilityMass Beta)
    {PR : FiniteProbabilityMass OmegaR} {PS : FiniteProbabilityMass OmegaS}
    {basisR : Fin (m + 1) → OmegaR → ℝ}
    {basisS : Fin (m + 1) → OmegaS → ℝ}
    (H : DegreeTwoMomentMatch PR PS basisR basisS)
    (ψ : ℝ → ℝ)
    (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ) :
    (PB.prod PR).avg
        (fun z : Beta × OmegaR =>
          productTaylorLowEval ψ basisR base coeff z.1 z.2)
      =
    (PB.prod PS).avg
        (fun z : Beta × OmegaS =>
          productTaylorLowEval ψ basisS base coeff z.1 z.2) := by
  simpa [productTaylorLowEval] using
    DegreeTwoMomentMatch.avg_prod_basisDegreeTwoEval_eq PB H
      (productTaylorLowC0 ψ base)
      (productTaylorLowC1 ψ base coeff)
      (productTaylorLowC2 ψ base coeff)

/--
Fiberwise degree-two moment matching cancels the product Taylor polynomial
`productTaylorLowAlong` along linear active increments.

This is the low-term cancellation in the form used by the one-coordinate replacement step for
the `truncProd` case of Theorem 4.2 of Mossel.
-/
theorem avg_prod_productTaylorLowAlong_linearBasis_eq_of_momentMatch
    {Beta OmegaR OmegaS : Type*} [Fintype Beta] [Fintype OmegaR] [Fintype OmegaS]
    {m k : ℕ}
    (PB : FiniteProbabilityMass Beta)
    {PR : FiniteProbabilityMass OmegaR} {PS : FiniteProbabilityMass OmegaS}
    {basisR : Fin (m + 1) → OmegaR → ℝ}
    {basisS : Fin (m + 1) → OmegaS → ℝ}
    (H : DegreeTwoMomentMatch PR PS basisR basisS)
    (ψ : ℝ → ℝ)
    (base : Beta → Fin k → ℝ)
    (coeff : Fin k → Beta → Fin (m + 1) → ℝ) :
    (PB.prod PR).avg
        (fun z : Beta × OmegaR =>
          productTaylorLowAlong ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisR (coeff j z.1) z.2))
      =
    (PB.prod PS).avg
        (fun z : Beta × OmegaS =>
          productTaylorLowAlong ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisS (coeff j z.1) z.2)) := by
  calc
    (PB.prod PR).avg
        (fun z : Beta × OmegaR =>
          productTaylorLowAlong ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisR (coeff j z.1) z.2))
        =
      (PB.prod PR).avg
        (fun z : Beta × OmegaR =>
          productTaylorLowEval ψ basisR base coeff z.1 z.2) := by
        refine congrArg (FiniteProbabilityMass.avg (PB.prod PR)) ?_
        funext z
        exact (productTaylorLowEval_linearBasis_eq_productTaylorLowAlong
          ψ basisR base coeff z.1 z.2).symm
    _ =
      (PB.prod PS).avg
        (fun z : Beta × OmegaS =>
          productTaylorLowEval ψ basisS base coeff z.1 z.2) := by
        exact avg_prod_productTaylorLowEval_eq_of_momentMatch
          PB H ψ base coeff
    _ =
      (PB.prod PS).avg
        (fun z : Beta × OmegaS =>
          productTaylorLowAlong ψ (base z.1)
            (fun j : Fin k => basisLinearEval basisS (coeff j z.1) z.2)) := by
        refine congrArg (FiniteProbabilityMass.avg (PB.prod PS)) ?_
        funext z
        exact productTaylorLowEval_linearBasis_eq_productTaylorLowAlong
          ψ basisS base coeff z.1 z.2

end

end Invariance.Mossel
