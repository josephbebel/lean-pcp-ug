import Mathlib.Algebra.Order.Chebyshev
import Invariance.Mossel.Regularization.ProductFiber
import Invariance.Mossel.Truncation.ProductPerturbation

/-!
# Product influence estimates

This file formalizes the elementary product-influence lemma (Lemma 6.5) of Mossel, *Gaussian
bounds for noise correlation of functions*, used in the proof of Proposition 6.4: for
`[0,1]`-valued functions `f_1, …, f_k`, the influence of their product is bounded by `k` times
the sum of their influences.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Base Fiber : Type*}

/-- Finite weighted expectation commutes with finite sums. -/
theorem avg_sum [Fintype Ω] {ι : Type*} [Fintype ι]
    (P : FiniteProbabilityMass Ω) (F : ι → Ω → ℝ) :
    P.avg (fun ω : Ω => ∑ i : ι, F i ω) =
      ∑ i : ι, P.avg (F i) := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * ∑ i : ι, F i ω)
        =
      ∑ ω : Ω, ∑ i : ι, P.weight ω * F i ω := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ ω : Ω, P.weight ω * F i ω := by
        rw [Finset.sum_comm]

/-- Variance as the mean squared deviation from the mean. -/
theorem variance_eq_avg_sq_sub_avg [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    variance P f = P.avg (fun ω : Ω => (f ω - P.avg f) ^ (2 : ℕ)) := by
  let μ := P.avg f
  unfold variance Probability.FiniteProbabilityMass.secondMoment
    Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * f ω ^ (2 : ℕ)) -
        (∑ ω : Ω, P.weight ω * f ω) ^ (2 : ℕ)
        =
      ∑ ω : Ω, P.weight ω * (f ω - μ) ^ (2 : ℕ) := by
        calc
          (∑ ω : Ω, P.weight ω * f ω ^ (2 : ℕ)) -
              (∑ ω : Ω, P.weight ω * f ω) ^ (2 : ℕ)
              =
            (∑ ω : Ω, P.weight ω * f ω ^ (2 : ℕ)) -
              2 * μ * (∑ ω : Ω, P.weight ω * f ω) +
              μ ^ (2 : ℕ) * (∑ ω : Ω, P.weight ω) := by
              rw [P.total]
              simp [μ, Probability.FiniteProbabilityMass.avg]
              ring
          _ =
            ∑ ω : Ω,
              (P.weight ω * f ω ^ (2 : ℕ) -
                2 * μ * (P.weight ω * f ω) +
                P.weight ω * μ ^ (2 : ℕ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              rw [← Finset.mul_sum, ← Finset.sum_mul]
              ring
          _ = ∑ ω : Ω, P.weight ω * (f ω - μ) ^ (2 : ℕ) := by
              refine Finset.sum_congr rfl ?_
              intro ω _hω
              ring

/--
Independent-copy identity: `E[(f(X)-f(Y))^2] = 2 Var(f)` for two independent
samples from the same finite probability mass.
-/
theorem productMass_avg_sq_sub_eq_two_mul_variance [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    (productMass P P).avg (fun z : Ω × Ω => (f z.1 - f z.2) ^ (2 : ℕ))
      = 2 * variance P f := by
  let μ := P.avg f
  have hcenter :
      (productMass P P).avg (fun z : Ω × Ω =>
          ((f z.1 - μ) - (f z.2 - μ)) ^ (2 : ℕ))
        =
      (productMass P P).avg (fun z : Ω × Ω =>
          (f z.1 - f z.2) ^ (2 : ℕ)) := by
    refine congrArg ((productMass P P).avg) ?_
    funext z
    ring
  have hleftMeanZero :
      P.avg (fun x : Ω => f x - μ) = 0 := by
    simpa [μ] using Probability.FiniteProbabilityMass.avg_sub_const P f μ
  have hcenter_sq :
      (productMass P P).avg (fun z : Ω × Ω =>
          ((f z.1 - μ) - (f z.2 - μ)) ^ (2 : ℕ))
        =
      P.avg (fun x : Ω => (f x - μ) ^ (2 : ℕ)) +
        P.avg (fun y : Ω => (f y - μ) ^ (2 : ℕ)) := by
    rw [productMass_avg]
    calc
      P.avg (fun x : Ω =>
          P.avg (fun y : Ω => ((f x - μ) - (f y - μ)) ^ (2 : ℕ)))
          =
        P.avg (fun x : Ω =>
          (f x - μ) ^ (2 : ℕ) +
            P.avg (fun y : Ω => (f y - μ) ^ (2 : ℕ))) := by
          refine congrArg (P.avg) ?_
          funext x
          unfold Probability.FiniteProbabilityMass.avg
          calc
            (∑ y : Ω, P.weight y * ((f x - μ) - (f y - μ)) ^ (2 : ℕ))
                =
              ∑ y : Ω,
                P.weight y *
                  ((f x - μ) ^ (2 : ℕ) -
                    2 * (f x - μ) * (f y - μ) +
                    (f y - μ) ^ (2 : ℕ)) := by
                refine Finset.sum_congr rfl ?_
                intro y _hy
                ring
            _ =
              (∑ y : Ω, P.weight y * (f x - μ) ^ (2 : ℕ)) -
                2 * (f x - μ) * (∑ y : Ω, P.weight y * (f y - μ)) +
                ∑ y : Ω, P.weight y * (f y - μ) ^ (2 : ℕ) := by
                calc
                  (∑ y : Ω,
                    P.weight y *
                      ((f x - μ) ^ (2 : ℕ) -
                        2 * (f x - μ) * (f y - μ) +
                        (f y - μ) ^ (2 : ℕ)))
                      =
                    ∑ y : Ω,
                      (P.weight y * (f x - μ) ^ (2 : ℕ) -
                        2 * (f x - μ) * (P.weight y * (f y - μ)) +
                        P.weight y * (f y - μ) ^ (2 : ℕ)) := by
                      refine Finset.sum_congr rfl ?_
                      intro y _hy
                      ring
                  _ =
                    (∑ y : Ω, P.weight y * (f x - μ) ^ (2 : ℕ)) -
                      2 * (f x - μ) * (∑ y : Ω, P.weight y * (f y - μ)) +
                      ∑ y : Ω, P.weight y * (f y - μ) ^ (2 : ℕ) := by
                      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                      rw [← Finset.mul_sum]
            _ =
              (f x - μ) ^ (2 : ℕ) +
                ∑ y : Ω, P.weight y * (f y - μ) ^ (2 : ℕ) := by
                rw [show (∑ y : Ω, P.weight y * (f y - μ)) = 0 by
                  simpa [Probability.FiniteProbabilityMass.avg] using hleftMeanZero]
                rw [show (∑ y : Ω, P.weight y * (f x - μ) ^ (2 : ℕ)) =
                    (f x - μ) ^ (2 : ℕ) by
                  rw [← Finset.sum_mul, P.total]
                  ring]
                ring
      _ =
        P.avg (fun x : Ω => (f x - μ) ^ (2 : ℕ)) +
          P.avg (fun y : Ω => (f y - μ) ^ (2 : ℕ)) := by
          rw [Probability.FiniteProbabilityMass.avg_add]
          rw [Probability.FiniteProbabilityMass.avg_const]
  rw [← hcenter, hcenter_sq]
  rw [← variance_eq_avg_sq_sub_avg P f]
  ring

/--
Squared product difference for `[0,1]` vectors.  This is the deterministic
core of the product-influence lemma.
-/
theorem sq_prod_sub_prod_le_card_mul_sum_sq_sub_of_mem_Icc
    {k : ℕ} (u v : Fin k → ℝ)
    (hu : ∀ i : Fin k, 0 ≤ u i ∧ u i ≤ 1)
    (hv : ∀ i : Fin k, 0 ≤ v i ∧ v i ≤ 1) :
    ((∏ i : Fin k, u i) - ∏ i : Fin k, v i) ^ (2 : ℕ)
      ≤ (k : ℝ) * ∑ i : Fin k, (u i - v i) ^ (2 : ℕ) := by
  have hprod_abs :
      |(∏ i : Fin k, u i) - ∏ i : Fin k, v i|
        ≤ ∑ i : Fin k, |u i - v i| := by
    exact abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
      (s := (Finset.univ : Finset (Fin k))) u v
      (fun i _hi => hu i) (fun i _hi => hv i)
  have hsquare :
      ((∑ i : Fin k, |u i - v i|) ^ (2 : ℕ))
        ≤ (k : ℝ) * ∑ i : Fin k, |u i - v i| ^ (2 : ℕ) := by
    simpa using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin k)))
        (f := fun i : Fin k => |u i - v i|))
  have hsum_abs_nonneg : 0 ≤ ∑ i : Fin k, |u i - v i| :=
    Finset.sum_nonneg fun i _hi => abs_nonneg (u i - v i)
  have hprod_sq_le :
      |(∏ i : Fin k, u i) - ∏ i : Fin k, v i| ^ (2 : ℕ)
        ≤ (∑ i : Fin k, |u i - v i|) ^ (2 : ℕ) := by
    nlinarith [hprod_abs, abs_nonneg ((∏ i : Fin k, u i) - ∏ i : Fin k, v i)]
  calc
    ((∏ i : Fin k, u i) - ∏ i : Fin k, v i) ^ (2 : ℕ)
        = |(∏ i : Fin k, u i) - ∏ i : Fin k, v i| ^ (2 : ℕ) := by
        rw [sq_abs]
    _ ≤ (∑ i : Fin k, |u i - v i|) ^ (2 : ℕ) :=
        hprod_sq_le
    _ ≤ (k : ℝ) * ∑ i : Fin k, |u i - v i| ^ (2 : ℕ) := hsquare
    _ = (k : ℝ) * ∑ i : Fin k, (u i - v i) ^ (2 : ℕ) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [sq_abs]

/--
Variance of a product of `[0,1]` functions is bounded by `k` times the sum of
the variances.  This is the one-fiber form of Lemma 6.5 of Mossel's paper.
-/
theorem variance_prod_le_card_mul_sum_variance
    [Fintype Ω] {k : ℕ} (P : FiniteProbabilityMass Ω)
    (F : Fin k → Ω → ℝ)
    (hF : ∀ j : Fin k, ∀ x : Ω, 0 ≤ F j x ∧ F j x ≤ 1) :
    variance P (fun x : Ω => ∏ j : Fin k, F j x)
      ≤ (k : ℝ) * ∑ j : Fin k, variance P (F j) := by
  have hpair_prod :=
    productMass_avg_sq_sub_eq_two_mul_variance P
      (fun x : Ω => ∏ j : Fin k, F j x)
  have hpoint :
      ∀ z : Ω × Ω,
        ((∏ j : Fin k, F j z.1) - ∏ j : Fin k, F j z.2) ^ (2 : ℕ)
          ≤ (k : ℝ) * ∑ j : Fin k, (F j z.1 - F j z.2) ^ (2 : ℕ) := by
    intro z
    exact sq_prod_sub_prod_le_card_mul_sum_sq_sub_of_mem_Icc
      (fun j : Fin k => F j z.1)
      (fun j : Fin k => F j z.2)
      (fun j => hF j z.1)
      (fun j => hF j z.2)
  have havg :
      (productMass P P).avg
          (fun z : Ω × Ω =>
            ((∏ j : Fin k, F j z.1) - ∏ j : Fin k, F j z.2) ^ (2 : ℕ))
        ≤
      (productMass P P).avg
          (fun z : Ω × Ω =>
            (k : ℝ) * ∑ j : Fin k, (F j z.1 - F j z.2) ^ (2 : ℕ)) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise (productMass P P) hpoint
  have hright :
      (productMass P P).avg
          (fun z : Ω × Ω =>
            (k : ℝ) * ∑ j : Fin k, (F j z.1 - F j z.2) ^ (2 : ℕ))
        =
      (k : ℝ) * (2 * ∑ j : Fin k, variance P (F j)) := by
    rw [avg_const_mul]
    rw [avg_sum
      (P := productMass P P)
      (F := fun j : Fin k =>
        fun z : Ω × Ω => (F j z.1 - F j z.2) ^ (2 : ℕ))]
    congr 1
    calc
      (∑ j : Fin k,
          (productMass P P).avg fun z : Ω × Ω =>
            (F j z.1 - F j z.2) ^ (2 : ℕ))
          =
        ∑ j : Fin k, 2 * variance P (F j) := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          rw [← productMass_avg_sq_sub_eq_two_mul_variance P (F j)]
      _ = 2 * ∑ j : Fin k, variance P (F j) := by
          rw [Finset.mul_sum]
  have hscaled :
      2 * variance P (fun x : Ω => ∏ j : Fin k, F j x)
        ≤ 2 * ((k : ℝ) * ∑ j : Fin k, variance P (F j)) := by
    rw [← hpair_prod]
    calc
      (productMass P P).avg
          (fun z : Ω × Ω =>
            ((∏ j : Fin k, F j z.1) - ∏ j : Fin k, F j z.2) ^ (2 : ℕ))
          ≤
        (productMass P P).avg
          (fun z : Ω × Ω =>
            (k : ℝ) * ∑ j : Fin k, (F j z.1 - F j z.2) ^ (2 : ℕ)) := havg
      _ = (k : ℝ) * (2 * ∑ j : Fin k, variance P (F j)) := hright
      _ = 2 * ((k : ℝ) * ∑ j : Fin k, variance P (F j)) := by ring
  nlinarith

/--
Coordinate-influence form of Lemma 6.5: applying
`variance_prod_le_card_mul_sum_variance` on the fiber at each base point and averaging gives
`Inf_j(∏ f_i) ≤ k ∑ Inf_j(f_i)`.
-/
theorem coordinateInfluence_prod_le_card_mul_sum_coordinateInfluence
    [Fintype Base] [Fintype Fiber] {k : ℕ}
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (F : Fin k → Base × Fiber → ℝ)
    (hF : ∀ j : Fin k, ∀ z : Base × Fiber, 0 ≤ F j z ∧ F j z ≤ 1) :
    coordinateInfluence Pbase Pfiber
        (fun z : Base × Fiber => ∏ j : Fin k, F j z)
      ≤
    (k : ℝ) *
      ∑ j : Fin k, coordinateInfluence Pbase Pfiber (F j) := by
  have hpoint :
      ∀ b : Base,
        fiberVariance Pfiber (fun z : Base × Fiber => ∏ j : Fin k, F j z) b
          ≤
        (k : ℝ) * ∑ j : Fin k, fiberVariance Pfiber (F j) b := by
    intro b
    exact variance_prod_le_card_mul_sum_variance
      (P := Pfiber)
      (F := fun j a => F j (b, a))
      (fun j a => hF j (b, a))
  have havg :
      Pbase.avg
          (fun b : Base =>
            fiberVariance Pfiber (fun z : Base × Fiber => ∏ j : Fin k, F j z) b)
        ≤
      Pbase.avg
          (fun b : Base =>
            (k : ℝ) * ∑ j : Fin k, fiberVariance Pfiber (F j) b) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise Pbase hpoint
  have hright :
      Pbase.avg
          (fun b : Base =>
            (k : ℝ) * ∑ j : Fin k, fiberVariance Pfiber (F j) b)
        =
      (k : ℝ) *
        ∑ j : Fin k, coordinateInfluence Pbase Pfiber (F j) := by
    rw [avg_const_mul]
    rw [avg_sum
      (P := Pbase)
      (F := fun j : Fin k =>
        fun b : Base => fiberVariance Pfiber (F j) b)]
    congr 1
  simpa [coordinateInfluence] using havg.trans_eq hright

/--
Uniform low-influence corollary of the product-influence lemma.  If each of
the `k` factors has coordinate influence at most `τ`, then their product has
coordinate influence at most `k^2 τ`.  This is the form used in the recursive
step of the proof of Proposition 6.4.
-/
theorem coordinateInfluence_prod_le_card_sq_mul_of_uniform_coordinateInfluence
    [Fintype Base] [Fintype Fiber] {k : ℕ}
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (F : Fin k → Base × Fiber → ℝ)
    (hF : ∀ j : Fin k, ∀ z : Base × Fiber, 0 ≤ F j z ∧ F j z ≤ 1)
    {τ : ℝ}
    (hτ : ∀ j : Fin k, coordinateInfluence Pbase Pfiber (F j) ≤ τ) :
    coordinateInfluence Pbase Pfiber
        (fun z : Base × Fiber => ∏ j : Fin k, F j z)
      ≤ (k : ℝ) ^ (2 : ℕ) * τ := by
  have hprod :
      coordinateInfluence Pbase Pfiber
          (fun z : Base × Fiber => ∏ j : Fin k, F j z)
        ≤
      (k : ℝ) *
        ∑ j : Fin k, coordinateInfluence Pbase Pfiber (F j) :=
    coordinateInfluence_prod_le_card_mul_sum_coordinateInfluence
      Pbase Pfiber F hF
  have hsum :
      (∑ j : Fin k, coordinateInfluence Pbase Pfiber (F j))
        ≤ ∑ _j : Fin k, τ :=
    Finset.sum_le_sum fun j _hj => hτ j
  have hscaled :
      (k : ℝ) * ∑ j : Fin k, coordinateInfluence Pbase Pfiber (F j)
        ≤ (k : ℝ) * ∑ _j : Fin k, τ :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)
  calc
    coordinateInfluence Pbase Pfiber
        (fun z : Base × Fiber => ∏ j : Fin k, F j z)
        ≤
      (k : ℝ) *
        ∑ j : Fin k, coordinateInfluence Pbase Pfiber (F j) := hprod
    _ ≤ (k : ℝ) * ∑ _j : Fin k, τ := hscaled
    _ = (k : ℝ) ^ (2 : ℕ) * τ := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

end FiniteProbabilityMass

end

end Invariance.Mossel
