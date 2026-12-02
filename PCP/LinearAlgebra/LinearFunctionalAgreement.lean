import Probability.Events.Basic

/-!
# Finite-field linear-functional agreement

This file proves the elementary finite-field distance facts for global linear
functionals: a nonzero linear functional on a finite vector space is uniformly
distributed over the field, and two distinct linear functionals agree on
exactly a `1 / |K|` fraction of the ambient space.
-/

namespace PCP

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {K V : Type*}

section LinearFunctionalAgreement

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]

/-- Translation by a scalar multiple of a fixed vector. -/
def linearMapShiftEquiv (x₀ : V) (d : K) : V ≃ V where
  toFun x := x + d • x₀
  invFun x := x - d • x₀
  left_inv x := by
    simp [sub_eq_add_neg, add_assoc]
  right_inv x := by
    simp [sub_eq_add_neg, add_assoc]

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/--
All fibers of a nonzero linear functional on a finite vector space have the
same uniform probability.
-/
theorem linearMapFiber_eventProb_eq
    (f : V →ₗ[K] K) {x₀ : V} (hx₀ : f x₀ ≠ 0) (t u : K) :
    eventProb (fun x : V => f x = t) =
      eventProb (fun x : V => f x = u) := by
  let d : K := (u - t) / f x₀
  refine eventProb_equiv (linearMapShiftEquiv (K := K) x₀ d)
    (fun x : V => f x = t)
    (fun x : V => f x = u) ?_
  intro x
  constructor
  · intro hx
    dsimp [linearMapShiftEquiv]
    rw [map_add, map_smul, hx]
    dsimp [d]
    field_simp [hx₀]
    ring
  · intro hx
    dsimp [linearMapShiftEquiv] at hx
    rw [map_add, map_smul] at hx
    dsimp [d] at hx
    field_simp [hx₀] at hx
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at hx
    ring_nf at hx ⊢
    exact hx

/-- A nonzero linear functional `f` on a finite vector space takes each value `t` with
probability exactly `1 / |K|`. -/
theorem linearMapFiber_eventProb
    (f : V →ₗ[K] K) {x₀ : V} (hx₀ : f x₀ ≠ 0) (t : K) :
    eventProb (fun x : V => f x = t) =
      1 / (Fintype.card K : ℝ) := by
  let p : ℝ := eventProb (fun x : V => f x = t)
  have hsum := sum_eventProb_eq_one_of_unique (fun x : V => f x)
  have hall : ∀ u : K,
      eventProb (fun x : V => f x = u) = p := by
    intro u
    dsimp [p]
    exact (linearMapFiber_eventProb_eq f hx₀ t u).symm
  have hsum' :
      (∑ u : K, eventProb (fun x : V => f x = u)) =
        (Fintype.card K : ℝ) * p := by
    simp [hall, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hsum'] at hsum
  change p = 1 / (Fintype.card K : ℝ)
  field_simp [hcard]
  nlinarith [hsum]

/--
Finite-field distance of the global linear code: two distinct linear
functionals agree on exactly a `1 / |K|` fraction of the ambient vector space.
-/
theorem linearMap_agreement_eventProb
    {g h : V →ₗ[K] K} (hgh : g ≠ h) :
    eventProb (fun x : V => g x = h x) =
      1 / (Fintype.card K : ℝ) := by
  classical
  have hdiff : ∃ x₀ : V, (g - h) x₀ ≠ 0 := by
    by_contra hnone
    apply hgh
    ext x
    have hx : (g - h) x = 0 := by
      by_contra hx
      exact hnone ⟨x, hx⟩
    exact sub_eq_zero.mp (by simpa using hx)
  rcases hdiff with ⟨x₀, hx₀⟩
  have hprob := linearMapFiber_eventProb (K := K) (V := V)
    (f := g - h) (x₀ := x₀) hx₀ (0 : K)
  have hevent :
      (fun x : V => g x = h x) =
        (fun x : V => (g - h) x = 0) := by
    funext x
    apply propext
    constructor
    · intro hx
      simp [hx]
    · intro hx
      exact sub_eq_zero.mp (by simpa using hx)
  rw [hevent]
  exact hprob

/-- Two distinct linear functionals agree with probability at most `1 / |K|` (the inequality
form of `linearMap_agreement_eventProb`, used in list-size bounds). -/
theorem linearMap_agreement_eventProb_le
    {g h : V →ₗ[K] K} (hgh : g ≠ h) :
    eventProb (fun x : V => g x = h x) ≤
      1 / (Fintype.card K : ℝ) := by
  rw [linearMap_agreement_eventProb (K := K) (V := V) hgh]

end LinearFunctionalAgreement

end HadLintest

end

end PCP
