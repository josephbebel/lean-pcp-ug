import Invariance.Mossel.Tensorization.Anova

/-!
# Two-coordinate tensor maximal correlation

This file proves the two-coordinate case of Mossel's Proposition 2.13: if two finite pair laws
with full left support have maximal-correlation bounds `ρ, σ ∈ [0, 1]`, their tensor product has
bound `max ρ σ` (`pairTensorMass_pairMaximalCorrelationAtMost_max`). The converse direction,
that a bound on the product restricts to each factor, is also recorded.

The proof introduces partial-coordinate Markov operators `partialMarkovFst` and
`partialMarkovSnd`, shows that the Markov operator of the product law is their composition, and
uses them to contract the ANOVA interaction term by `(ρσ)²`. Combined with the contractions of the
two main effects (`Invariance.Mossel.Tensorization.ProductAlgebra`) and the second-moment ANOVA
identity (`Invariance.Mossel.Tensorization.Anova`), this gives the bound
`E[(TH)²] ≤ (max ρ σ)² E[H²]` for every right-centered `H`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

theorem markovRightToLeft_add
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (f g : Y₁ → ℝ) :
    markovRightToLeft P (fun y : Y₁ => f y + g y) =
      fun x : X₁ => markovRightToLeft P f x + markovRightToLeft P g x := by
  funext x
  unfold markovRightToLeft
  have hsum :
      (∑ y : Y₁, P.weight (x, y) * (f y + g y))
        =
      (∑ y : Y₁, P.weight (x, y) * f y) +
        ∑ y : Y₁, P.weight (x, y) * g y := by
    calc
      (∑ y : Y₁, P.weight (x, y) * (f y + g y))
          =
        ∑ y : Y₁, (P.weight (x, y) * f y + P.weight (x, y) * g y) := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
      _ =
        (∑ y : Y₁, P.weight (x, y) * f y) +
          ∑ y : Y₁, P.weight (x, y) * g y := by
        rw [Finset.sum_add_distrib]
  rw [hsum]
  ring

theorem pairTensorMass_avg
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (F : (X₁ × X₂) × (Y₁ × Y₂) → ℝ) :
    (pairTensorMass P Q).avg F =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) =>
          F ((z.1.1, z.2.1), (z.1.2, z.2.2))) := by
  unfold Probability.FiniteProbabilityMass.avg pairTensorMass
  have h :=
    pairTensorEquiv.sum_comp
      (fun z : (X₁ × Y₁) × (X₂ × Y₂) =>
        (P.prod Q).weight z * F (pairTensorEquiv.symm z))
  simpa [pairTensorEquiv] using h

theorem pairTensorMass_leftAvg_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (A : X₁ → ℝ) :
    (pairTensorMass P Q).leftAvg (fun x : X₁ × X₂ => A x.1) =
      P.leftAvg A := by
  unfold Probability.FiniteProbabilityMass.leftAvg
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.1.1)
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.1.1 * (1 : ℝ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun z : X₁ × Y₁ => A z.1) *
        Q.avg (fun _z : X₂ × Y₂ => (1 : ℝ)) := by
        exact prod_avg_mul P Q
          (fun z : X₁ × Y₁ => A z.1)
          (fun _z : X₂ × Y₂ => (1 : ℝ))
    _ = P.avg (fun z : X₁ × Y₁ => A z.1) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_rightAvg_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (B : Y₁ → ℝ) :
    (pairTensorMass P Q).rightAvg (fun y : Y₁ × Y₂ => B y.1) =
      P.rightAvg B := by
  unfold Probability.FiniteProbabilityMass.rightAvg
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => B z.1.2)
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => B z.1.2 * (1 : ℝ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun z : X₁ × Y₁ => B z.2) *
        Q.avg (fun _z : X₂ × Y₂ => (1 : ℝ)) := by
        exact prod_avg_mul P Q
          (fun z : X₁ × Y₁ => B z.2)
          (fun _z : X₂ × Y₂ => (1 : ℝ))
    _ = P.avg (fun z : X₁ × Y₁ => B z.2) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_pairProductAvg_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (A : X₁ → ℝ) (B : Y₁ → ℝ) :
    (pairTensorMass P Q).pairProductAvg
        (fun x : X₁ × X₂ => A x.1)
        (fun y : Y₁ × Y₂ => B y.1)
      =
    P.pairProductAvg A B := by
  unfold Probability.FiniteProbabilityMass.pairProductAvg
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.1.1 * B z.1.2)
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) =>
          (A z.1.1 * B z.1.2) * (1 : ℝ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun z : X₁ × Y₁ => A z.1 * B z.2) *
        Q.avg (fun _z : X₂ × Y₂ => (1 : ℝ)) := by
        exact prod_avg_mul P Q
          (fun z : X₁ × Y₁ => A z.1 * B z.2)
          (fun _z : X₂ × Y₂ => (1 : ℝ))
    _ = P.avg (fun z : X₁ × Y₁ => A z.1 * B z.2) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_leftSecondMoment_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (A : X₁ → ℝ) :
    (pairTensorMass P Q).leftSecondMoment (fun x : X₁ × X₂ => A x.1) =
      P.leftSecondMoment A := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.1.1 ^ (2 : ℕ))
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.1.1 ^ (2 : ℕ) * (1 : ℝ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun z : X₁ × Y₁ => A z.1 ^ (2 : ℕ)) *
        Q.avg (fun _z : X₂ × Y₂ => (1 : ℝ)) := by
        exact prod_avg_mul P Q
          (fun z : X₁ × Y₁ => A z.1 ^ (2 : ℕ))
          (fun _z : X₂ × Y₂ => (1 : ℝ))
    _ = P.avg (fun z : X₁ × Y₁ => A z.1 ^ (2 : ℕ)) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_rightSecondMoment_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (B : Y₁ → ℝ) :
    (pairTensorMass P Q).rightSecondMoment (fun y : Y₁ × Y₂ => B y.1) =
      P.rightSecondMoment B := by
  unfold Probability.FiniteProbabilityMass.rightSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => B z.1.2 ^ (2 : ℕ))
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => B z.1.2 ^ (2 : ℕ) * (1 : ℝ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun z : X₁ × Y₁ => B z.2 ^ (2 : ℕ)) *
        Q.avg (fun _z : X₂ × Y₂ => (1 : ℝ)) := by
        exact prod_avg_mul P Q
          (fun z : X₁ × Y₁ => B z.2 ^ (2 : ℕ))
          (fun _z : X₂ × Y₂ => (1 : ℝ))
    _ = P.avg (fun z : X₁ × Y₁ => B z.2 ^ (2 : ℕ)) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

/-- A maximal-correlation bound for the product law restricts to the first factor `P`. -/
theorem pairTensorMass_pairMaximalCorrelationAtMost_left_of_product
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    {τ : ℝ}
    (hR : (pairTensorMass P Q).PairMaximalCorrelationAtMost τ) :
    P.PairMaximalCorrelationAtMost τ := by
  intro A B hA hB
  have hAprod :
      (pairTensorMass P Q).leftAvg (fun x : X₁ × X₂ => A x.1) = 0 := by
    rw [pairTensorMass_leftAvg_fst P Q A]
    exact hA
  have hBprod :
      (pairTensorMass P Q).rightAvg (fun y : Y₁ × Y₂ => B y.1) = 0 := by
    rw [pairTensorMass_rightAvg_fst P Q B]
    exact hB
  have h := hR
    (fun x : X₁ × X₂ => A x.1)
    (fun y : Y₁ × Y₂ => B y.1)
    hAprod hBprod
  rw [pairTensorMass_pairProductAvg_fst P Q A B] at h
  rw [pairTensorMass_leftSecondMoment_fst P Q A] at h
  rw [pairTensorMass_rightSecondMoment_fst P Q B] at h
  exact h

theorem pairTensorMass_leftAvg_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (A : X₂ → ℝ) :
    (pairTensorMass P Q).leftAvg (fun x : X₁ × X₂ => A x.2) =
      Q.leftAvg A := by
  unfold Probability.FiniteProbabilityMass.leftAvg
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.2.1)
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => (1 : ℝ) * A z.2.1) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun _z : X₁ × Y₁ => (1 : ℝ)) *
        Q.avg (fun z : X₂ × Y₂ => A z.1) := by
        exact prod_avg_mul P Q
          (fun _z : X₁ × Y₁ => (1 : ℝ))
          (fun z : X₂ × Y₂ => A z.1)
    _ = Q.avg (fun z : X₂ × Y₂ => A z.1) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_rightAvg_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (B : Y₂ → ℝ) :
    (pairTensorMass P Q).rightAvg (fun y : Y₁ × Y₂ => B y.2) =
      Q.rightAvg B := by
  unfold Probability.FiniteProbabilityMass.rightAvg
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => B z.2.2)
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => (1 : ℝ) * B z.2.2) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun _z : X₁ × Y₁ => (1 : ℝ)) *
        Q.avg (fun z : X₂ × Y₂ => B z.2) := by
        exact prod_avg_mul P Q
          (fun _z : X₁ × Y₁ => (1 : ℝ))
          (fun z : X₂ × Y₂ => B z.2)
    _ = Q.avg (fun z : X₂ × Y₂ => B z.2) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_pairProductAvg_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (A : X₂ → ℝ) (B : Y₂ → ℝ) :
    (pairTensorMass P Q).pairProductAvg
        (fun x : X₁ × X₂ => A x.2)
        (fun y : Y₁ × Y₂ => B y.2)
      =
    Q.pairProductAvg A B := by
  unfold Probability.FiniteProbabilityMass.pairProductAvg
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.2.1 * B z.2.2)
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) =>
          (1 : ℝ) * (A z.2.1 * B z.2.2)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun _z : X₁ × Y₁ => (1 : ℝ)) *
        Q.avg (fun z : X₂ × Y₂ => A z.1 * B z.2) := by
        exact prod_avg_mul P Q
          (fun _z : X₁ × Y₁ => (1 : ℝ))
          (fun z : X₂ × Y₂ => A z.1 * B z.2)
    _ = Q.avg (fun z : X₂ × Y₂ => A z.1 * B z.2) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_leftSecondMoment_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (A : X₂ → ℝ) :
    (pairTensorMass P Q).leftSecondMoment (fun x : X₁ × X₂ => A x.2) =
      Q.leftSecondMoment A := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => A z.2.1 ^ (2 : ℕ))
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => (1 : ℝ) * A z.2.1 ^ (2 : ℕ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun _z : X₁ × Y₁ => (1 : ℝ)) *
        Q.avg (fun z : X₂ × Y₂ => A z.1 ^ (2 : ℕ)) := by
        exact prod_avg_mul P Q
          (fun _z : X₁ × Y₁ => (1 : ℝ))
          (fun z : X₂ × Y₂ => A z.1 ^ (2 : ℕ))
    _ = Q.avg (fun z : X₂ × Y₂ => A z.1 ^ (2 : ℕ)) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

theorem pairTensorMass_rightSecondMoment_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (B : Y₂ → ℝ) :
    (pairTensorMass P Q).rightSecondMoment (fun y : Y₁ × Y₂ => B y.2) =
      Q.rightSecondMoment B := by
  unfold Probability.FiniteProbabilityMass.rightSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorMass_avg]
  calc
    (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => B z.2.2 ^ (2 : ℕ))
        =
      (P.prod Q).avg
        (fun z : (X₁ × Y₁) × (X₂ × Y₂) => (1 : ℝ) * B z.2.2 ^ (2 : ℕ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext z
        ring
    _ =
      P.avg (fun _z : X₁ × Y₁ => (1 : ℝ)) *
        Q.avg (fun z : X₂ × Y₂ => B z.2 ^ (2 : ℕ)) := by
        exact prod_avg_mul P Q
          (fun _z : X₁ × Y₁ => (1 : ℝ))
          (fun z : X₂ × Y₂ => B z.2 ^ (2 : ℕ))
    _ = Q.avg (fun z : X₂ × Y₂ => B z.2 ^ (2 : ℕ)) := by
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring

/-- A maximal-correlation bound for the product law restricts to the second factor `Q`. -/
theorem pairTensorMass_pairMaximalCorrelationAtMost_right_of_product
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    {τ : ℝ}
    (hR : (pairTensorMass P Q).PairMaximalCorrelationAtMost τ) :
    Q.PairMaximalCorrelationAtMost τ := by
  intro A B hA hB
  have hAprod :
      (pairTensorMass P Q).leftAvg (fun x : X₁ × X₂ => A x.2) = 0 := by
    rw [pairTensorMass_leftAvg_snd P Q A]
    exact hA
  have hBprod :
      (pairTensorMass P Q).rightAvg (fun y : Y₁ × Y₂ => B y.2) = 0 := by
    rw [pairTensorMass_rightAvg_snd P Q B]
    exact hB
  have h := hR
    (fun x : X₁ × X₂ => A x.2)
    (fun y : Y₁ × Y₂ => B y.2)
    hAprod hBprod
  rw [pairTensorMass_pairProductAvg_snd P Q A B] at h
  rw [pairTensorMass_leftSecondMoment_snd P Q A] at h
  rw [pairTensorMass_rightSecondMoment_snd P Q B] at h
  exact h

theorem prod_avg_fst_mul_snd_eq_zero
    (P : FiniteProbabilityMass X₁) (Q : FiniteProbabilityMass X₂)
    (f : X₁ → ℝ) (g : X₂ → ℝ)
    (hf : P.avg f = 0) (hg : Q.avg g = 0) :
    (P.prod Q).avg (fun x : X₁ × X₂ => f x.1 * g x.2) = 0 := by
  rw [prod_avg_mul]
  rw [hf, hg]
  ring

theorem prod_avg_fst_mul_fiberCentered_snd_eq_zero
    (P : FiniteProbabilityMass X₁) (Q : FiniteProbabilityMass X₂)
    (f : X₁ → ℝ) (I : X₁ × X₂ → ℝ)
    (hI : ∀ x₁ : X₁, Q.avg (fun x₂ : X₂ => I (x₁, x₂)) = 0) :
    (P.prod Q).avg (fun x : X₁ × X₂ => f x.1 * I x) = 0 := by
  calc
    (P.prod Q).avg (fun x : X₁ × X₂ => f x.1 * I x)
        =
      P.avg (fun x₁ : X₁ =>
        Q.avg (fun x₂ : X₂ => f x₁ * I (x₁, x₂))) := by
        exact Probability.FiniteProbabilityMass.prod_avg P Q
          (fun x₁ : X₁ => fun x₂ : X₂ => f x₁ * I (x₁, x₂))
    _ = P.avg (fun _x₁ : X₁ => 0) := by
        refine congrArg P.avg ?_
        funext x₁
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ x₂ : X₂, Q.weight x₂ * (f x₁ * I (x₁, x₂)))
              =
            f x₁ * (∑ x₂ : X₂, Q.weight x₂ * I (x₁, x₂)) := by
            calc
              (∑ x₂ : X₂, Q.weight x₂ * (f x₁ * I (x₁, x₂)))
                  =
                ∑ x₂ : X₂, f x₁ * (Q.weight x₂ * I (x₁, x₂)) := by
                refine Finset.sum_congr rfl ?_
                intro x₂ _hx₂
                ring
              _ =
                f x₁ * (∑ x₂ : X₂, Q.weight x₂ * I (x₁, x₂)) := by
                rw [Finset.mul_sum]
          _ = 0 := by
              rw [show (∑ x₂ : X₂, Q.weight x₂ * I (x₁, x₂)) =
                  Q.avg (fun x₂ : X₂ => I (x₁, x₂)) by rfl]
              rw [hI x₁]
              ring
    _ = 0 := by
        rw [Probability.FiniteProbabilityMass.avg_const]

theorem prod_avg_snd_mul_fiberCentered_fst_eq_zero
    (P : FiniteProbabilityMass X₁) (Q : FiniteProbabilityMass X₂)
    (g : X₂ → ℝ) (I : X₁ × X₂ → ℝ)
    (hI : ∀ x₂ : X₂, P.avg (fun x₁ : X₁ => I (x₁, x₂)) = 0) :
    (P.prod Q).avg (fun x : X₁ × X₂ => g x.2 * I x) = 0 := by
  calc
    (P.prod Q).avg (fun x : X₁ × X₂ => g x.2 * I x)
        =
      Q.avg (fun x₂ : X₂ =>
        P.avg (fun x₁ : X₁ => g x₂ * I (x₁, x₂))) := by
        exact Probability.FiniteProbabilityMass.prod_avg_swap P Q
          (fun x₁ : X₁ => fun x₂ : X₂ => g x₂ * I (x₁, x₂))
    _ = Q.avg (fun _x₂ : X₂ => 0) := by
        refine congrArg Q.avg ?_
        funext x₂
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ x₁ : X₁, P.weight x₁ * (g x₂ * I (x₁, x₂)))
              =
            g x₂ * (∑ x₁ : X₁, P.weight x₁ * I (x₁, x₂)) := by
            calc
              (∑ x₁ : X₁, P.weight x₁ * (g x₂ * I (x₁, x₂)))
                  =
                ∑ x₁ : X₁, g x₂ * (P.weight x₁ * I (x₁, x₂)) := by
                refine Finset.sum_congr rfl ?_
                intro x₁ _hx₁
                ring
              _ =
                g x₂ * (∑ x₁ : X₁, P.weight x₁ * I (x₁, x₂)) := by
                rw [Finset.mul_sum]
          _ = 0 := by
              rw [show (∑ x₁ : X₁, P.weight x₁ * I (x₁, x₂)) =
                  P.avg (fun x₁ : X₁ => I (x₁, x₂)) by rfl]
              rw [hI x₂]
              ring
    _ = 0 := by
        rw [Probability.FiniteProbabilityMass.avg_const]

theorem prod_secondMoment_fst_snd_interaction_of_fiberCentered
    (P : FiniteProbabilityMass X₁) (Q : FiniteProbabilityMass X₂)
    (f : X₁ → ℝ) (g : X₂ → ℝ) (I : X₁ × X₂ → ℝ)
    (hf : P.avg f = 0)
    (hg : Q.avg g = 0)
    (hI_snd : ∀ x₁ : X₁, Q.avg (fun x₂ : X₂ => I (x₁, x₂)) = 0)
    (hI_fst : ∀ x₂ : X₂, P.avg (fun x₁ : X₁ => I (x₁, x₂)) = 0) :
    (P.prod Q).secondMoment (fun x : X₁ × X₂ => f x.1 + g x.2 + I x)
      =
    P.secondMoment f + Q.secondMoment g + (P.prod Q).secondMoment I := by
  let F : X₁ × X₂ → ℝ := fun x => f x.1
  let G : X₁ × X₂ → ℝ := fun x => g x.2
  have hFG :
      (P.prod Q).avg (fun x : X₁ × X₂ => F x * G x) = 0 := by
    simpa [F, G] using prod_avg_fst_mul_snd_eq_zero P Q f g hf hg
  have hFI :
      (P.prod Q).avg (fun x : X₁ × X₂ => F x * I x) = 0 := by
    simpa [F] using prod_avg_fst_mul_fiberCentered_snd_eq_zero P Q f I hI_snd
  have hGI :
      (P.prod Q).avg (fun x : X₁ × X₂ => G x * I x) = 0 := by
    simpa [G] using prod_avg_snd_mul_fiberCentered_fst_eq_zero P Q g I hI_fst
  have hsumI :
      (P.prod Q).avg (fun x : X₁ × X₂ => (F x + G x) * I x) = 0 := by
    calc
      (P.prod Q).avg (fun x : X₁ × X₂ => (F x + G x) * I x)
          =
        (P.prod Q).avg (fun x : X₁ × X₂ => F x * I x + G x * I x) := by
          refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
          funext x
          ring
      _ =
        (P.prod Q).avg (fun x : X₁ × X₂ => F x * I x) +
          (P.prod Q).avg (fun x : X₁ × X₂ => G x * I x) := by
          rw [Probability.FiniteProbabilityMass.avg_add]
      _ = 0 := by
          rw [hFI, hGI]
          ring
  calc
    (P.prod Q).secondMoment (fun x : X₁ × X₂ => f x.1 + g x.2 + I x)
        =
      (P.prod Q).secondMoment (fun x : X₁ × X₂ => (F x + G x) + I x) := by
        refine congrArg (Probability.FiniteProbabilityMass.secondMoment (P.prod Q)) ?_
        funext x
        ring
    _ =
      (P.prod Q).secondMoment (fun x : X₁ × X₂ => F x + G x) +
        (P.prod Q).secondMoment I := by
        rw [secondMoment_add_of_avg_mul_eq_zero (P.prod Q)
          (fun x : X₁ × X₂ => F x + G x) I hsumI]
    _ =
      ((P.prod Q).secondMoment F + (P.prod Q).secondMoment G) +
        (P.prod Q).secondMoment I := by
        rw [secondMoment_add_of_avg_mul_eq_zero (P.prod Q) F G hFG]
    _ =
      P.secondMoment f + Q.secondMoment g + (P.prod Q).secondMoment I := by
        rw [show (P.prod Q).secondMoment F = P.secondMoment f by
          simpa [F] using prod_secondMoment_fst P Q f]
        rw [show (P.prod Q).secondMoment G = Q.secondMoment g by
          simpa [G] using prod_secondMoment_snd P Q g]

/-- Apply the first-coordinate Markov operator, leaving the second right coordinate fixed. -/
def partialMarkovFst
    (P : FiniteProbabilityMass (X₁ × Y₁)) (H : Y₁ × Y₂ → ℝ) :
    X₁ × Y₂ → ℝ :=
  fun z : X₁ × Y₂ => markovRightToLeft P (fun y₁ : Y₁ => H (y₁, z.2)) z.1

/-- Apply the second-coordinate Markov operator after the first coordinate has been changed. -/
def partialMarkovSnd
    (Q : FiniteProbabilityMass (X₂ × Y₂)) (K : X₁ × Y₂ → ℝ) :
    X₁ × X₂ → ℝ :=
  fun z : X₁ × X₂ => markovRightToLeft Q (fun y₂ : Y₂ => K (z.1, y₂)) z.2

/-- With full left support in both factors, the Markov operator of the product law is the
composition `partialMarkovSnd Q ∘ partialMarkovFst P`. -/
theorem pairTensorMass_markovRightToLeft_eq_partialMarkovSnd_partialMarkovFst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (H : Y₁ × Y₂ → ℝ) :
    markovRightToLeft (pairTensorMass P Q) H =
      partialMarkovSnd Q (partialMarkovFst P H) := by
  funext x
  unfold partialMarkovSnd partialMarkovFst markovRightToLeft
  rw [pairTensorMass_marginalLeft_weight]
  have hdenP : (marginalLeft P).weight x.1 ≠ 0 := hPleft x.1
  have hdenQ : (marginalLeft Q).weight x.2 ≠ 0 := hQleft x.2
  have hdenPQ : (marginalLeft P).weight x.1 * (marginalLeft Q).weight x.2 ≠ 0 :=
    mul_ne_zero hdenP hdenQ
  have hnum :
      (∑ y : Y₁ × Y₂, (pairTensorMass P Q).weight (x, y) * H y)
        =
      ∑ y₂ : Y₂,
        Q.weight (x.2, y₂) *
          (∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂)) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y₂ _hy₂
    calc
      (∑ y₁ : Y₁, (pairTensorMass P Q).weight (x, (y₁, y₂)) * H (y₁, y₂))
          =
        ∑ y₁ : Y₁,
          Q.weight (x.2, y₂) * (P.weight (x.1, y₁) * H (y₁, y₂)) := by
          refine Finset.sum_congr rfl ?_
          intro y₁ _hy₁
          rw [pairTensorMass_weight]
          ring
      _ =
        Q.weight (x.2, y₂) *
          (∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂)) := by
          rw [Finset.mul_sum]
  rw [hnum]
  have hsumdiv :
      (∑ y₂ : Y₂,
          Q.weight (x.2, y₂) *
            ((∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂)) /
              (marginalLeft P).weight x.1))
        =
      (∑ y₂ : Y₂,
          Q.weight (x.2, y₂) *
            (∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂))) /
        (marginalLeft P).weight x.1 := by
    calc
      (∑ y₂ : Y₂,
          Q.weight (x.2, y₂) *
            ((∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂)) /
              (marginalLeft P).weight x.1))
          =
        ∑ y₂ : Y₂,
          (Q.weight (x.2, y₂) *
            (∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂))) /
            (marginalLeft P).weight x.1 := by
          refine Finset.sum_congr rfl ?_
          intro y₂ _hy₂
          field_simp [hdenP]
      _ =
        (∑ y₂ : Y₂,
          Q.weight (x.2, y₂) *
            (∑ y₁ : Y₁, P.weight (x.1, y₁) * H (y₁, y₂))) /
        (marginalLeft P).weight x.1 := by
          simp [div_eq_mul_inv, Finset.sum_mul]
  rw [hsumdiv]
  field_simp [hdenP, hdenQ, hdenPQ]

theorem partialMarkovFst_secondMoment_eq_avg
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Qright : FiniteProbabilityMass Y₂)
    (H : Y₁ × Y₂ → ℝ) :
    ((marginalLeft P).prod Qright).secondMoment (partialMarkovFst P H)
      =
    Qright.avg (fun y₂ : Y₂ =>
      (marginalLeft P).secondMoment
        (markovRightToLeft P (fun y₁ : Y₁ => H (y₁, y₂)))) := by
  unfold Probability.FiniteProbabilityMass.secondMoment partialMarkovFst
  exact Probability.FiniteProbabilityMass.prod_avg_swap
    (marginalLeft P) Qright
    (fun x₁ : X₁ => fun y₂ : Y₂ =>
      (markovRightToLeft P (fun y₁ : Y₁ => H (y₁, y₂)) x₁) ^ (2 : ℕ))

theorem productRight_secondMoment_eq_avg
    (Pright : FiniteProbabilityMass Y₁)
    (Qright : FiniteProbabilityMass Y₂)
    (H : Y₁ × Y₂ → ℝ) :
    (Pright.prod Qright).secondMoment H =
      Qright.avg (fun y₂ : Y₂ =>
        Pright.secondMoment (fun y₁ : Y₁ => H (y₁, y₂))) := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  exact Probability.FiniteProbabilityMass.prod_avg_swap
    Pright Qright
    (fun y₁ : Y₁ => fun y₂ : Y₂ => H (y₁, y₂) ^ (2 : ℕ))

theorem partialMarkovFst_secondMoment_le
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Qright : FiniteProbabilityMass Y₂)
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    {ρ : ℝ} (hP : P.PairMaximalCorrelationAtMost ρ)
    (H : Y₁ × Y₂ → ℝ)
    (hcenter : ∀ y₂ : Y₂,
      (marginalRight P).avg (fun y₁ : Y₁ => H (y₁, y₂)) = 0) :
    ((marginalLeft P).prod Qright).secondMoment (partialMarkovFst P H)
      ≤
    ρ ^ (2 : ℕ) * ((marginalRight P).prod Qright).secondMoment H := by
  rw [partialMarkovFst_secondMoment_eq_avg]
  rw [productRight_secondMoment_eq_avg]
  have hpoint :
      ∀ y₂ : Y₂,
        (marginalLeft P).secondMoment
            (markovRightToLeft P (fun y₁ : Y₁ => H (y₁, y₂)))
          ≤
        ρ ^ (2 : ℕ) *
          (marginalRight P).secondMoment (fun y₁ : Y₁ => H (y₁, y₂)) := by
    intro y₂
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      P hPleft hP (fun y₁ : Y₁ => H (y₁, y₂)) (hcenter y₂)
  calc
    Qright.avg (fun y₂ : Y₂ =>
      (marginalLeft P).secondMoment
        (markovRightToLeft P (fun y₁ : Y₁ => H (y₁, y₂))))
        ≤
      Qright.avg (fun y₂ : Y₂ =>
        ρ ^ (2 : ℕ) *
          (marginalRight P).secondMoment (fun y₁ : Y₁ => H (y₁, y₂))) :=
        Qright.avg_le_of_pointwise hpoint
    _ =
      ρ ^ (2 : ℕ) *
        Qright.avg (fun y₂ : Y₂ =>
          (marginalRight P).secondMoment (fun y₁ : Y₁ => H (y₁, y₂))) := by
        unfold Probability.FiniteProbabilityMass.avg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y₂ _hy₂
        ring

theorem partialMarkovFst_fiberAvg_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Qright : FiniteProbabilityMass Y₂)
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (H : Y₁ × Y₂ → ℝ)
    (hcenter : ∀ y₁ : Y₁,
      Qright.avg (fun y₂ : Y₂ => H (y₁, y₂)) = 0)
    (x₁ : X₁) :
    Qright.avg (fun y₂ : Y₂ => partialMarkovFst P H (x₁, y₂)) = 0 := by
  unfold partialMarkovFst markovRightToLeft
  have hden : (marginalLeft P).weight x₁ ≠ 0 := hPleft x₁
  calc
    Qright.avg
        (fun y₂ : Y₂ =>
          (∑ y₁ : Y₁, P.weight (x₁, y₁) * H (y₁, y₂)) /
            (marginalLeft P).weight x₁)
        =
      (Qright.avg
        (fun y₂ : Y₂ =>
          ∑ y₁ : Y₁, P.weight (x₁, y₁) * H (y₁, y₂))) /
        (marginalLeft P).weight x₁ := by
        exact avg_div_const Qright
          (fun y₂ : Y₂ =>
            ∑ y₁ : Y₁, P.weight (x₁, y₁) * H (y₁, y₂)) hden
    _ =
      0 / (marginalLeft P).weight x₁ := by
        congr 1
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ y₂ : Y₂,
              Qright.weight y₂ *
                (∑ y₁ : Y₁, P.weight (x₁, y₁) * H (y₁, y₂)))
              =
            ∑ y₁ : Y₁,
              P.weight (x₁, y₁) *
                (∑ y₂ : Y₂, Qright.weight y₂ * H (y₁, y₂)) := by
              calc
                (∑ y₂ : Y₂,
                    Qright.weight y₂ *
                      (∑ y₁ : Y₁, P.weight (x₁, y₁) * H (y₁, y₂)))
                    =
                  ∑ y₂ : Y₂, ∑ y₁ : Y₁,
                    Qright.weight y₂ * (P.weight (x₁, y₁) * H (y₁, y₂)) := by
                    refine Finset.sum_congr rfl ?_
                    intro y₂ _hy₂
                    rw [Finset.mul_sum]
                _ =
                  ∑ y₁ : Y₁, ∑ y₂ : Y₂,
                    Qright.weight y₂ * (P.weight (x₁, y₁) * H (y₁, y₂)) := by
                    rw [Finset.sum_comm]
                _ =
                  ∑ y₁ : Y₁,
                    P.weight (x₁, y₁) *
                      (∑ y₂ : Y₂, Qright.weight y₂ * H (y₁, y₂)) := by
                    refine Finset.sum_congr rfl ?_
                    intro y₁ _hy₁
                    calc
                      (∑ y₂ : Y₂,
                          Qright.weight y₂ * (P.weight (x₁, y₁) * H (y₁, y₂)))
                          =
                        ∑ y₂ : Y₂,
                          P.weight (x₁, y₁) *
                            (Qright.weight y₂ * H (y₁, y₂)) := by
                          refine Finset.sum_congr rfl ?_
                          intro y₂ _hy₂
                          ring
                      _ =
                        P.weight (x₁, y₁) *
                          (∑ y₂ : Y₂, Qright.weight y₂ * H (y₁, y₂)) := by
                          rw [Finset.mul_sum]
          _ = ∑ y₁ : Y₁, P.weight (x₁, y₁) * 0 := by
              refine Finset.sum_congr rfl ?_
              intro y₁ _hy₁
              rw [show (∑ y₂ : Y₂, Qright.weight y₂ * H (y₁, y₂)) =
                  Qright.avg (fun y₂ : Y₂ => H (y₁, y₂)) by rfl]
              rw [hcenter y₁]
          _ = 0 := by simp
    _ = 0 := by simp

theorem markovRightToLeft_head_fiberAvg_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Qright : FiniteProbabilityMass Y₂)
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (H : Y₁ × Y₂ → ℝ)
    (hcenter : ∀ y₁ : Y₁,
      Qright.avg (fun y₂ : Y₂ => H (y₁, y₂)) = 0)
    (x₁ : X₁) :
    Qright.avg
        (fun y₂ : Y₂ => markovRightToLeft P (fun y₁ : Y₁ => H (y₁, y₂)) x₁)
      =
    0 := by
  exact partialMarkovFst_fiberAvg_snd P Qright hPleft H hcenter x₁

omit [Fintype Y₂] in
theorem partialMarkovFst_fiberAvg_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (H : Y₁ × Y₂ → ℝ)
    (y₂ : Y₂) :
    (marginalLeft P).avg (fun x₁ : X₁ => partialMarkovFst P H (x₁, y₂))
      =
    (marginalRight P).avg (fun y₁ : Y₁ => H (y₁, y₂)) := by
  exact marginalLeft_avg_markovRightToLeft P hPleft
    (fun y₁ : Y₁ => H (y₁, y₂))

theorem partialMarkovSnd_secondMoment_eq_avg
    (Pleft : FiniteProbabilityMass X₁)
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (K : X₁ × Y₂ → ℝ) :
    (Pleft.prod (marginalLeft Q)).secondMoment (partialMarkovSnd Q K)
      =
    Pleft.avg (fun x₁ : X₁ =>
      (marginalLeft Q).secondMoment
        (markovRightToLeft Q (fun y₂ : Y₂ => K (x₁, y₂)))) := by
  unfold Probability.FiniteProbabilityMass.secondMoment partialMarkovSnd
  exact Probability.FiniteProbabilityMass.prod_avg
    Pleft (marginalLeft Q)
    (fun x₁ : X₁ => fun x₂ : X₂ =>
      (markovRightToLeft Q (fun y₂ : Y₂ => K (x₁, y₂)) x₂) ^ (2 : ℕ))

theorem productLeftRight_secondMoment_eq_avg
    (Pleft : FiniteProbabilityMass X₁)
    (Qright : FiniteProbabilityMass Y₂)
    (K : X₁ × Y₂ → ℝ) :
    (Pleft.prod Qright).secondMoment K =
      Pleft.avg (fun x₁ : X₁ =>
        Qright.secondMoment (fun y₂ : Y₂ => K (x₁, y₂))) := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  exact Probability.FiniteProbabilityMass.prod_avg
    Pleft Qright
    (fun x₁ : X₁ => fun y₂ : Y₂ => K (x₁, y₂) ^ (2 : ℕ))

theorem partialMarkovSnd_secondMoment_le
    (Pleft : FiniteProbabilityMass X₁)
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {σ : ℝ} (hQ : Q.PairMaximalCorrelationAtMost σ)
    (K : X₁ × Y₂ → ℝ)
    (hcenter : ∀ x₁ : X₁,
      (marginalRight Q).avg (fun y₂ : Y₂ => K (x₁, y₂)) = 0) :
    (Pleft.prod (marginalLeft Q)).secondMoment (partialMarkovSnd Q K)
      ≤
    σ ^ (2 : ℕ) * (Pleft.prod (marginalRight Q)).secondMoment K := by
  rw [partialMarkovSnd_secondMoment_eq_avg]
  rw [productLeftRight_secondMoment_eq_avg]
  have hpoint :
      ∀ x₁ : X₁,
        (marginalLeft Q).secondMoment
            (markovRightToLeft Q (fun y₂ : Y₂ => K (x₁, y₂)))
          ≤
        σ ^ (2 : ℕ) *
          (marginalRight Q).secondMoment (fun y₂ : Y₂ => K (x₁, y₂)) := by
    intro x₁
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      Q hQleft hQ (fun y₂ : Y₂ => K (x₁, y₂)) (hcenter x₁)
  calc
    Pleft.avg (fun x₁ : X₁ =>
      (marginalLeft Q).secondMoment
        (markovRightToLeft Q (fun y₂ : Y₂ => K (x₁, y₂))))
        ≤
      Pleft.avg (fun x₁ : X₁ =>
        σ ^ (2 : ℕ) *
          (marginalRight Q).secondMoment (fun y₂ : Y₂ => K (x₁, y₂))) :=
        Pleft.avg_le_of_pointwise hpoint
    _ =
      σ ^ (2 : ℕ) *
        Pleft.avg (fun x₁ : X₁ =>
          (marginalRight Q).secondMoment (fun y₂ : Y₂ => K (x₁, y₂))) := by
        unfold Probability.FiniteProbabilityMass.avg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x₁ _hx₁
        ring

omit [Fintype X₁] in
theorem partialMarkovSnd_fiberAvg_snd
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (K : X₁ × Y₂ → ℝ)
    (x₁ : X₁) :
    (marginalLeft Q).avg (fun x₂ : X₂ => partialMarkovSnd Q K (x₁, x₂))
      =
    (marginalRight Q).avg (fun y₂ : Y₂ => K (x₁, y₂)) := by
  exact marginalLeft_avg_markovRightToLeft Q hQleft
    (fun y₂ : Y₂ => K (x₁, y₂))

theorem partialMarkovSnd_fiberAvg_fst_eq_markov
    (Pleft : FiniteProbabilityMass X₁)
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (K : X₁ × Y₂ → ℝ)
    (x₂ : X₂) :
    Pleft.avg (fun x₁ : X₁ => partialMarkovSnd Q K (x₁, x₂))
      =
    markovRightToLeft Q (fun y₂ : Y₂ => Pleft.avg (fun x₁ : X₁ => K (x₁, y₂))) x₂ := by
  unfold partialMarkovSnd markovRightToLeft
  have hden : (marginalLeft Q).weight x₂ ≠ 0 := hQleft x₂
  calc
    Pleft.avg
        (fun x₁ : X₁ =>
          (∑ y₂ : Y₂, Q.weight (x₂, y₂) * K (x₁, y₂)) /
            (marginalLeft Q).weight x₂)
        =
      (Pleft.avg
        (fun x₁ : X₁ =>
          ∑ y₂ : Y₂, Q.weight (x₂, y₂) * K (x₁, y₂))) /
        (marginalLeft Q).weight x₂ := by
        exact avg_div_const Pleft
          (fun x₁ : X₁ =>
            ∑ y₂ : Y₂, Q.weight (x₂, y₂) * K (x₁, y₂)) hden
    _ =
      (∑ y₂ : Y₂,
          Q.weight (x₂, y₂) * Pleft.avg (fun x₁ : X₁ => K (x₁, y₂))) /
        (marginalLeft Q).weight x₂ := by
        congr 1
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ x₁ : X₁,
              Pleft.weight x₁ *
                (∑ y₂ : Y₂, Q.weight (x₂, y₂) * K (x₁, y₂)))
              =
            ∑ y₂ : Y₂,
              Q.weight (x₂, y₂) *
                (∑ x₁ : X₁, Pleft.weight x₁ * K (x₁, y₂)) := by
              calc
                (∑ x₁ : X₁,
                    Pleft.weight x₁ *
                      (∑ y₂ : Y₂, Q.weight (x₂, y₂) * K (x₁, y₂)))
                    =
                  ∑ x₁ : X₁, ∑ y₂ : Y₂,
                    Pleft.weight x₁ * (Q.weight (x₂, y₂) * K (x₁, y₂)) := by
                    refine Finset.sum_congr rfl ?_
                    intro x₁ _hx₁
                    rw [Finset.mul_sum]
                _ =
                  ∑ y₂ : Y₂, ∑ x₁ : X₁,
                    Pleft.weight x₁ * (Q.weight (x₂, y₂) * K (x₁, y₂)) := by
                    rw [Finset.sum_comm]
                _ =
                  ∑ y₂ : Y₂,
                    Q.weight (x₂, y₂) *
                      (∑ x₁ : X₁, Pleft.weight x₁ * K (x₁, y₂)) := by
                    refine Finset.sum_congr rfl ?_
                    intro y₂ _hy₂
                    calc
                      (∑ x₁ : X₁,
                          Pleft.weight x₁ * (Q.weight (x₂, y₂) * K (x₁, y₂)))
                          =
                        ∑ x₁ : X₁,
                          Q.weight (x₂, y₂) *
                            (Pleft.weight x₁ * K (x₁, y₂)) := by
                          refine Finset.sum_congr rfl ?_
                          intro x₁ _hx₁
                          ring
                      _ =
                        Q.weight (x₂, y₂) *
                          (∑ x₁ : X₁, Pleft.weight x₁ * K (x₁, y₂)) := by
                          rw [Finset.mul_sum]

theorem partialMarkovSnd_fiberAvg_fst
    (Pleft : FiniteProbabilityMass X₁)
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (K : X₁ × Y₂ → ℝ)
    (hcenter : ∀ y₂ : Y₂, Pleft.avg (fun x₁ : X₁ => K (x₁, y₂)) = 0)
    (x₂ : X₂) :
    Pleft.avg (fun x₁ : X₁ => partialMarkovSnd Q K (x₁, x₂)) = 0 := by
  rw [partialMarkovSnd_fiberAvg_fst_eq_markov Pleft Q hQleft K x₂]
  unfold markovRightToLeft
  rw [show (∑ y₂ : Y₂,
      Q.weight (x₂, y₂) * Pleft.avg (fun x₁ : X₁ => K (x₁, y₂))) = 0 by
    calc
      (∑ y₂ : Y₂,
          Q.weight (x₂, y₂) * Pleft.avg (fun x₁ : X₁ => K (x₁, y₂)))
          =
        ∑ y₂ : Y₂, Q.weight (x₂, y₂) * 0 := by
          refine Finset.sum_congr rfl ?_
          intro y₂ _hy₂
          rw [hcenter y₂]
      _ = 0 := by simp]
  simp

/-- Interaction contraction: if both factor laws have full left support and maximal-correlation
bounds `ρ` and `σ`, and `H` has zero mean in each right coordinate separately (with the other
fixed), the product Markov operator shrinks the second moment of `H` by `(ρσ)²`. -/
theorem pairTensorMass_interaction_markovSecondMoment_le
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {ρ σ : ℝ}
    (hP : P.PairMaximalCorrelationAtMost ρ)
    (hQ : Q.PairMaximalCorrelationAtMost σ)
    (H : Y₁ × Y₂ → ℝ)
    (hcenterFst : ∀ y₂ : Y₂,
      (marginalRight P).avg (fun y₁ : Y₁ => H (y₁, y₂)) = 0)
    (hcenterSnd : ∀ y₁ : Y₁,
      (marginalRight Q).avg (fun y₂ : Y₂ => H (y₁, y₂)) = 0) :
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (markovRightToLeft (pairTensorMass P Q) H)
      ≤
    (ρ * σ) ^ (2 : ℕ) *
      (marginalRight (pairTensorMass P Q)).secondMoment H := by
  have hmarkov :
      markovRightToLeft (pairTensorMass P Q) H =
        partialMarkovSnd Q (partialMarkovFst P H) :=
    pairTensorMass_markovRightToLeft_eq_partialMarkovSnd_partialMarkovFst
      P Q hPleft hQleft H
  rw [hmarkov]
  have hleft :
      (marginalLeft (pairTensorMass P Q)).secondMoment
          (partialMarkovSnd Q (partialMarkovFst P H))
        =
      ((marginalLeft P).prod (marginalLeft Q)).secondMoment
          (partialMarkovSnd Q (partialMarkovFst P H)) := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    rw [pairTensorMass_marginalLeft_avg]
  rw [hleft]
  have hsecond :
      ((marginalLeft P).prod (marginalLeft Q)).secondMoment
          (partialMarkovSnd Q (partialMarkovFst P H))
        ≤
      σ ^ (2 : ℕ) *
        ((marginalLeft P).prod (marginalRight Q)).secondMoment
          (partialMarkovFst P H) := by
    exact partialMarkovSnd_secondMoment_le
      (marginalLeft P) Q hQleft hQ (partialMarkovFst P H)
      (fun x₁ : X₁ =>
        partialMarkovFst_fiberAvg_snd P (marginalRight Q) hPleft H
          hcenterSnd x₁)
  have hfirst :
      ((marginalLeft P).prod (marginalRight Q)).secondMoment
          (partialMarkovFst P H)
        ≤
      ρ ^ (2 : ℕ) *
        ((marginalRight P).prod (marginalRight Q)).secondMoment H :=
    partialMarkovFst_secondMoment_le
      P (marginalRight Q) hPleft hP H hcenterFst
  have hright :
      (marginalRight (pairTensorMass P Q)).secondMoment H =
        ((marginalRight P).prod (marginalRight Q)).secondMoment H := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    rw [pairTensorMass_marginalRight_avg]
  calc
    ((marginalLeft P).prod (marginalLeft Q)).secondMoment
        (partialMarkovSnd Q (partialMarkovFst P H))
        ≤
      σ ^ (2 : ℕ) *
        ((marginalLeft P).prod (marginalRight Q)).secondMoment
          (partialMarkovFst P H) := hsecond
    _ ≤
      σ ^ (2 : ℕ) *
        (ρ ^ (2 : ℕ) *
          ((marginalRight P).prod (marginalRight Q)).secondMoment H) := by
        exact mul_le_mul_of_nonneg_left hfirst (sq_nonneg σ)
    _ =
      (ρ * σ) ^ (2 : ℕ) *
        (marginalRight (pairTensorMass P Q)).secondMoment H := by
        rw [hright]
        ring

/-- Scalar step combining the three ANOVA components: for `ρ, σ ∈ [0, 1]` and `a, b, c ≥ 0`, the
bounds `A ≤ ρ² a`, `B ≤ σ² b`, `C ≤ (ρσ)² c` give `A + B + C ≤ (max ρ σ)² (a + b + c)`. -/
theorem three_component_contraction_le_max_sq_sum
    {ρ σ a b c A B C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : A ≤ ρ ^ (2 : ℕ) * a)
    (hB : B ≤ σ ^ (2 : ℕ) * b)
    (hC : C ≤ (ρ * σ) ^ (2 : ℕ) * c) :
    A + B + C ≤ (max ρ σ) ^ (2 : ℕ) * (a + b + c) := by
  let M : ℝ := max ρ σ
  have hρM : ρ ≤ M := by
    exact le_max_left ρ σ
  have hσM : σ ≤ M := by
    exact le_max_right ρ σ
  have hρσ0 : 0 ≤ ρ * σ := mul_nonneg hρ0 hσ0
  have hρσM : ρ * σ ≤ M := by
    have hρσ_le_ρ : ρ * σ ≤ ρ := by
      calc
        ρ * σ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hσ1 hρ0
        _ = ρ := by ring
    have hρσ_le_σ : ρ * σ ≤ σ := by
      calc
        ρ * σ ≤ 1 * σ := mul_le_mul_of_nonneg_right hρ1 hσ0
        _ = σ := by ring
    exact hρσ_le_ρ.trans hρM
  have hρsqM : ρ ^ (2 : ℕ) ≤ M ^ (2 : ℕ) :=
    pow_le_pow_left₀ hρ0 hρM 2
  have hσsqM : σ ^ (2 : ℕ) ≤ M ^ (2 : ℕ) :=
    pow_le_pow_left₀ hσ0 hσM 2
  have hρσsqM : (ρ * σ) ^ (2 : ℕ) ≤ M ^ (2 : ℕ) :=
    pow_le_pow_left₀ hρσ0 hρσM 2
  have hAmax : ρ ^ (2 : ℕ) * a ≤ M ^ (2 : ℕ) * a :=
    mul_le_mul_of_nonneg_right hρsqM ha
  have hBmax : σ ^ (2 : ℕ) * b ≤ M ^ (2 : ℕ) * b :=
    mul_le_mul_of_nonneg_right hσsqM hb
  have hCmax : (ρ * σ) ^ (2 : ℕ) * c ≤ M ^ (2 : ℕ) * c :=
    mul_le_mul_of_nonneg_right hρσsqM hc
  calc
    A + B + C
        ≤ ρ ^ (2 : ℕ) * a + σ ^ (2 : ℕ) * b +
          (ρ * σ) ^ (2 : ℕ) * c := by
        nlinarith
    _ ≤ M ^ (2 : ℕ) * a + M ^ (2 : ℕ) * b + M ^ (2 : ℕ) * c := by
        nlinarith
    _ = M ^ (2 : ℕ) * (a + b + c) := by
        ring

/--
Two-coordinate form of Mossel's Proposition 2.13, in conditional expectation form: if both factor
laws have full left support and maximal-correlation bounds `ρ, σ ∈ [0, 1]`, then for every
observable `H` with mean zero on the product right marginal, the product Markov operator
satisfies `E[(TH)²] ≤ (max ρ σ)² E[H²]`.
-/
theorem pairTensorMass_markovSecondMoment_le_max
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {ρ σ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hP : P.PairMaximalCorrelationAtMost ρ)
    (hQ : Q.PairMaximalCorrelationAtMost σ)
    (H : Y₁ × Y₂ → ℝ)
    (hH : (marginalRight (pairTensorMass P Q)).avg H = 0) :
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (markovRightToLeft (pairTensorMass P Q) H)
      ≤
    (max ρ σ) ^ (2 : ℕ) *
      (marginalRight (pairTensorMass P Q)).secondMoment H := by
  let R : FiniteProbabilityMass ((X₁ × X₂) × (Y₁ × Y₂)) := pairTensorMass P Q
  let Pl : FiniteProbabilityMass X₁ := marginalLeft P
  let Ql : FiniteProbabilityMass X₂ := marginalLeft Q
  let Pr : FiniteProbabilityMass Y₁ := marginalRight P
  let Qr : FiniteProbabilityMass Y₂ := marginalRight Q
  let g₁ : Y₁ → ℝ := prodMainFst Pr Qr H
  let g₂ : Y₂ → ℝ := prodMainSnd Pr Qr H
  let I : Y₁ × Y₂ → ℝ := prodInteraction Pr Qr H
  let A : X₁ → ℝ := markovRightToLeft P g₁
  let B : X₂ → ℝ := markovRightToLeft Q g₂
  let C : X₁ × X₂ → ℝ := markovRightToLeft R I
  have hmean : prodMean Pr Qr H = 0 := by
    unfold prodMean Pr Qr
    rw [← pairTensorMass_marginalRight_avg P Q H]
    exact hH
  have hH_decomp : H = fun y : Y₁ × Y₂ => g₁ y.1 + (g₂ y.2 + I y) := by
    funext y
    have h := prodAnova_decompose Pr Qr H y
    simp [hmean] at h
    linarith
  have hg₁ : Pr.avg g₁ = 0 := by
    exact prodMainFst_avg Pr Qr H
  have hg₂ : Qr.avg g₂ = 0 := by
    exact prodMainSnd_avg Pr Qr H
  have hAavg : Pl.avg A = 0 := by
    exact marginalLeft_avg_markovRightToLeft_eq_zero P hPleft hg₁
  have hBavg : Ql.avg B = 0 := by
    exact marginalLeft_avg_markovRightToLeft_eq_zero Q hQleft hg₂
  have hI_fst : ∀ y₂ : Y₂, Pr.avg (fun y₁ : Y₁ => I (y₁, y₂)) = 0 := by
    intro y₂
    exact prodInteraction_fiberAvg_fst Pr Qr H y₂
  have hI_snd : ∀ y₁ : Y₁, Qr.avg (fun y₂ : Y₂ => I (y₁, y₂)) = 0 := by
    intro y₁
    exact prodInteraction_fiberAvg_snd Pr Qr H y₁
  have hCpartial :
      C = partialMarkovSnd Q (partialMarkovFst P I) := by
    unfold C R
    exact pairTensorMass_markovRightToLeft_eq_partialMarkovSnd_partialMarkovFst
      P Q hPleft hQleft I
  have hK_fst :
      ∀ y₂ : Y₂,
        Pl.avg (fun x₁ : X₁ => partialMarkovFst P I (x₁, y₂)) = 0 := by
    intro y₂
    unfold Pl
    rw [partialMarkovFst_fiberAvg_fst P hPleft I y₂]
    exact hI_fst y₂
  have hK_snd :
      ∀ x₁ : X₁,
        Qr.avg (fun y₂ : Y₂ => partialMarkovFst P I (x₁, y₂)) = 0 := by
    intro x₁
    exact partialMarkovFst_fiberAvg_snd P Qr hPleft I hI_snd x₁
  have hC_snd :
      ∀ x₁ : X₁, Ql.avg (fun x₂ : X₂ => C (x₁, x₂)) = 0 := by
    intro x₁
    rw [hCpartial]
    unfold Ql
    rw [partialMarkovSnd_fiberAvg_snd Q hQleft (partialMarkovFst P I) x₁]
    exact hK_snd x₁
  have hC_fst :
      ∀ x₂ : X₂, Pl.avg (fun x₁ : X₁ => C (x₁, x₂)) = 0 := by
    intro x₂
    rw [hCpartial]
    exact partialMarkovSnd_fiberAvg_fst Pl Q hQleft
      (partialMarkovFst P I) hK_fst x₂
  have hTdecomp :
      markovRightToLeft R H = fun x : X₁ × X₂ => A x.1 + B x.2 + C x := by
    have hadd₁ :
        markovRightToLeft R (fun y : Y₁ × Y₂ => g₁ y.1 + (g₂ y.2 + I y))
          =
        fun x : X₁ × X₂ =>
          markovRightToLeft R (fun y : Y₁ × Y₂ => g₁ y.1) x +
            markovRightToLeft R (fun y : Y₁ × Y₂ => g₂ y.2 + I y) x :=
      markovRightToLeft_add R
        (fun y : Y₁ × Y₂ => g₁ y.1)
        (fun y : Y₁ × Y₂ => g₂ y.2 + I y)
    have hadd₂ :
        markovRightToLeft R (fun y : Y₁ × Y₂ => g₂ y.2 + I y)
          =
        fun x : X₁ × X₂ =>
          markovRightToLeft R (fun y : Y₁ × Y₂ => g₂ y.2) x +
            markovRightToLeft R I x :=
      markovRightToLeft_add R
        (fun y : Y₁ × Y₂ => g₂ y.2) I
    funext x
    calc
      markovRightToLeft R H x
          =
        markovRightToLeft R
          (fun y : Y₁ × Y₂ => g₁ y.1 + (g₂ y.2 + I y)) x := by
          rw [hH_decomp]
      _ =
        markovRightToLeft R (fun y : Y₁ × Y₂ => g₁ y.1) x +
          markovRightToLeft R (fun y : Y₁ × Y₂ => g₂ y.2 + I y) x := by
          rw [hadd₁]
      _ =
        markovRightToLeft R (fun y : Y₁ × Y₂ => g₁ y.1) x +
          (markovRightToLeft R (fun y : Y₁ × Y₂ => g₂ y.2) x +
            markovRightToLeft R I x) := by
          rw [hadd₂]
      _ = A x.1 + B x.2 + C x := by
          unfold A B C R
          rw [pairTensorMass_markovRightToLeft_fst P Q hPleft hQleft g₁ x]
          rw [pairTensorMass_markovRightToLeft_snd P Q hPleft hQleft g₂ x]
          ring
  have hleft_decomp :
      (marginalLeft R).secondMoment (markovRightToLeft R H)
        =
      Pl.secondMoment A + Ql.secondMoment B + (Pl.prod Ql).secondMoment C := by
    calc
      (marginalLeft R).secondMoment (markovRightToLeft R H)
          =
        (Pl.prod Ql).secondMoment (markovRightToLeft R H) := by
          unfold Probability.FiniteProbabilityMass.secondMoment Pl Ql R
          rw [pairTensorMass_marginalLeft_avg]
      _ =
        (Pl.prod Ql).secondMoment (fun x : X₁ × X₂ => A x.1 + B x.2 + C x) := by
          rw [hTdecomp]
      _ =
        Pl.secondMoment A + Ql.secondMoment B + (Pl.prod Ql).secondMoment C := by
          exact prod_secondMoment_fst_snd_interaction_of_fiberCentered
            Pl Ql A B C hAavg hBavg hC_snd hC_fst
  have hA_le :
      Pl.secondMoment A ≤ ρ ^ (2 : ℕ) * Pr.secondMoment g₁ := by
    unfold A Pl Pr
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      P hPleft hP g₁ hg₁
  have hB_le :
      Ql.secondMoment B ≤ σ ^ (2 : ℕ) * Qr.secondMoment g₂ := by
    unfold B Ql Qr
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      Q hQleft hQ g₂ hg₂
  have hC_le :
      (Pl.prod Ql).secondMoment C
        ≤
      (ρ * σ) ^ (2 : ℕ) * (Pr.prod Qr).secondMoment I := by
    have hCpair :
        (marginalLeft R).secondMoment (markovRightToLeft R I)
          ≤
        (ρ * σ) ^ (2 : ℕ) * (marginalRight R).secondMoment I := by
      unfold R
      exact pairTensorMass_interaction_markovSecondMoment_le
        P Q hPleft hQleft hP hQ I hI_fst hI_snd
    have hleftC :
        (marginalLeft R).secondMoment C = (Pl.prod Ql).secondMoment C := by
      unfold Probability.FiniteProbabilityMass.secondMoment Pl Ql R
      rw [pairTensorMass_marginalLeft_avg]
    have hrightI :
        (marginalRight R).secondMoment I = (Pr.prod Qr).secondMoment I := by
      unfold Probability.FiniteProbabilityMass.secondMoment Pr Qr R
      rw [pairTensorMass_marginalRight_avg]
    rw [← hleftC, ← hrightI]
    unfold C
    exact hCpair
  have hright_decomp :
      (marginalRight R).secondMoment H
        =
      Pr.secondMoment g₁ + Qr.secondMoment g₂ + (Pr.prod Qr).secondMoment I := by
    calc
      (marginalRight R).secondMoment H
          =
        (Pr.prod Qr).secondMoment H := by
          unfold Probability.FiniteProbabilityMass.secondMoment Pr Qr R
          rw [pairTensorMass_marginalRight_avg]
      _ =
        Pr.secondMoment g₁ + Qr.secondMoment g₂ + (Pr.prod Qr).secondMoment I := by
          simpa [g₁, g₂, I] using prodSecondMoment_anova_of_centered Pr Qr H hmean
  have hsum_le :
      Pl.secondMoment A + Ql.secondMoment B + (Pl.prod Ql).secondMoment C
        ≤
      (max ρ σ) ^ (2 : ℕ) *
        (Pr.secondMoment g₁ + Qr.secondMoment g₂ + (Pr.prod Qr).secondMoment I) := by
    exact three_component_contraction_le_max_sq_sum
      hρ0 hρ1 hσ0 hσ1
      (Pr.secondMoment_nonneg g₁)
      (Qr.secondMoment_nonneg g₂)
      ((Pr.prod Qr).secondMoment_nonneg I)
      hA_le hB_le hC_le
  calc
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (markovRightToLeft (pairTensorMass P Q) H)
        =
      (marginalLeft R).secondMoment (markovRightToLeft R H) := by
        rfl
    _ =
      Pl.secondMoment A + Ql.secondMoment B + (Pl.prod Ql).secondMoment C :=
        hleft_decomp
    _ ≤
      (max ρ σ) ^ (2 : ℕ) *
        (Pr.secondMoment g₁ + Qr.secondMoment g₂ + (Pr.prod Qr).secondMoment I) :=
        hsum_le
    _ =
      (max ρ σ) ^ (2 : ℕ) *
        (marginalRight (pairTensorMass P Q)).secondMoment H := by
        rw [← hright_decomp]

/-- Two-coordinate case of Mossel's Proposition 2.13: if both factor laws have full left support
and maximal-correlation bounds `ρ, σ ∈ [0, 1]`, the tensor product law has maximal-correlation
bound `max ρ σ`. -/
theorem pairTensorMass_pairMaximalCorrelationAtMost_max
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {ρ σ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hP : P.PairMaximalCorrelationAtMost ρ)
    (hQ : Q.PairMaximalCorrelationAtMost σ) :
    (pairTensorMass P Q).PairMaximalCorrelationAtMost (max ρ σ) := by
  refine pairMaximalCorrelationAtMost_of_markovSecondMoment_le
    (pairTensorMass P Q)
    (pairTensorMass_left_weight_ne P Q hPleft hQleft)
    ?hmax_nonneg
    ?hmarkov
  · exact hρ0.trans (le_max_left ρ σ)
  · intro H hH
    exact pairTensorMass_markovSecondMoment_le_max
      P Q hPleft hQleft hρ0 hρ1 hσ0 hσ1 hP hQ H hH

end FiniteProbabilityMass

end

end Invariance.Mossel
