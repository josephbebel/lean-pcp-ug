import Invariance.Mossel.Tensorization.ProductAlgebra
import Invariance.Mossel.Regularization.ProductFiber

/-!
# Two-coordinate product ANOVA

This file formalizes the finite two-coordinate Efron-Stein decomposition used
in Mossel's Proposition 2.13.  For a function on a product
space, we split it into its global mean, two one-coordinate main effects, and
the interaction term.  The interaction has zero conditional mean in each
coordinate, the three non-constant terms are orthogonal, and for a centered function the
second moment is the sum of the second moments of the three terms
(`prodSecondMoment_anova_of_centered`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Global mean of a function on a product finite probability space. -/
def prodMean (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) : ℝ :=
  (P.prod Q).avg F

/-- First-coordinate main effect in the two-coordinate ANOVA decomposition. -/
def prodMainFst (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (a : A) : ℝ :=
  Q.avg (fun b : B => F (a, b)) - prodMean P Q F

/-- Second-coordinate main effect in the two-coordinate ANOVA decomposition. -/
def prodMainSnd (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (b : B) : ℝ :=
  P.avg (fun a : A => F (a, b)) - prodMean P Q F

/-- The interaction term in the two-coordinate ANOVA decomposition. -/
def prodInteraction (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (x : A × B) : ℝ :=
  F x - prodMean P Q F - prodMainFst P Q F x.1 - prodMainSnd P Q F x.2

theorem prod_avg_eq_avg_fst
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    prodMean P Q F =
      P.avg (fun a : A => Q.avg (fun b : B => F (a, b))) := by
  unfold prodMean
  exact Probability.FiniteProbabilityMass.prod_avg P Q
    (fun a : A => fun b : B => F (a, b))

theorem prod_avg_eq_avg_snd
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    prodMean P Q F =
      Q.avg (fun b : B => P.avg (fun a : A => F (a, b))) := by
  unfold prodMean
  exact Probability.FiniteProbabilityMass.prod_avg_swap P Q
    (fun a : A => fun b : B => F (a, b))

theorem prodMainFst_avg
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    P.avg (prodMainFst P Q F) = 0 := by
  unfold prodMainFst
  rw [Probability.FiniteProbabilityMass.avg_sub_const]
  rw [← prod_avg_eq_avg_fst P Q F]
  ring

theorem prodMainSnd_avg
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    Q.avg (prodMainSnd P Q F) = 0 := by
  unfold prodMainSnd
  rw [Probability.FiniteProbabilityMass.avg_sub_const]
  rw [← prod_avg_eq_avg_snd P Q F]
  ring

theorem prodInteraction_fiberAvg_snd
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (a : A) :
    Q.avg (fun b : B => prodInteraction P Q F (a, b)) = 0 := by
  unfold prodInteraction prodMainFst prodMainSnd
  have hrewrite :
      (fun b : B =>
        F (a, b) - prodMean P Q F -
            (Q.avg (fun b' : B => F (a, b')) - prodMean P Q F) -
          (P.avg (fun a' : A => F (a', b)) - prodMean P Q F))
        =
      fun b : B =>
        (F (a, b) - Q.avg (fun b' : B => F (a, b'))) -
          (P.avg (fun a' : A => F (a', b)) - prodMean P Q F) := by
    funext b
    ring
  rw [hrewrite]
  rw [avg_sub]
  rw [Probability.FiniteProbabilityMass.avg_sub_const]
  have hright :
      Q.avg (fun b : B => P.avg (fun a' : A => F (a', b)) - prodMean P Q F) = 0 :=
    prodMainSnd_avg P Q F
  rw [hright]
  ring

theorem prodInteraction_fiberAvg_fst
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (b : B) :
    P.avg (fun a : A => prodInteraction P Q F (a, b)) = 0 := by
  unfold prodInteraction prodMainFst prodMainSnd
  have hrewrite :
      (fun a : A =>
        F (a, b) - prodMean P Q F -
            (Q.avg (fun b' : B => F (a, b')) - prodMean P Q F) -
          (P.avg (fun a' : A => F (a', b)) - prodMean P Q F))
        =
      fun a : A =>
        (F (a, b) - P.avg (fun a' : A => F (a', b))) -
          (Q.avg (fun b' : B => F (a, b')) - prodMean P Q F) := by
    funext a
    ring
  rw [hrewrite]
  rw [avg_sub]
  rw [Probability.FiniteProbabilityMass.avg_sub_const]
  have hright :
      P.avg (fun a : A => Q.avg (fun b' : B => F (a, b')) - prodMean P Q F) = 0 :=
    prodMainFst_avg P Q F
  rw [hright]
  ring

/-- The ANOVA terms sum back to the function: `F = mean + main₁ + main₂ + interaction`. -/
theorem prodAnova_decompose
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (x : A × B) :
    prodMean P Q F + prodMainFst P Q F x.1 +
        prodMainSnd P Q F x.2 + prodInteraction P Q F x =
      F x := by
  unfold prodInteraction
  ring

theorem prod_avg_mainFst_mul_mainSnd
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    (P.prod Q).avg
        (fun x : A × B => prodMainFst P Q F x.1 * prodMainSnd P Q F x.2)
      = 0 := by
  rw [prod_avg_mul]
  rw [prodMainFst_avg, prodMainSnd_avg]
  ring

theorem prod_secondMoment_fst
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (f : A → ℝ) :
    (P.prod Q).secondMoment (fun x : A × B => f x.1) =
      P.secondMoment f := by
  calc
    (P.prod Q).secondMoment (fun x : A × B => f x.1)
        =
      (P.prod Q).secondMoment (fun x : A × B => f x.1 * (1 : ℝ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.secondMoment (P.prod Q)) ?_
        funext x
        ring
    _ = P.secondMoment f * Q.secondMoment (fun _ : B => (1 : ℝ)) := by
        exact prod_secondMoment_mul P Q f (fun _ : B => (1 : ℝ))
    _ = P.secondMoment f := by
        rw [secondMoment_const_one]
        ring

theorem prod_secondMoment_snd
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (g : B → ℝ) :
    (P.prod Q).secondMoment (fun x : A × B => g x.2) =
      Q.secondMoment g := by
  calc
    (P.prod Q).secondMoment (fun x : A × B => g x.2)
        =
      (P.prod Q).secondMoment (fun x : A × B => (1 : ℝ) * g x.2) := by
        refine congrArg (Probability.FiniteProbabilityMass.secondMoment (P.prod Q)) ?_
        funext x
        ring
    _ = P.secondMoment (fun _ : A => (1 : ℝ)) * Q.secondMoment g := by
        exact prod_secondMoment_mul P Q (fun _ : A => (1 : ℝ)) g
    _ = Q.secondMoment g := by
        rw [secondMoment_const_one]
        ring

theorem prod_avg_mainFst_mul_interaction
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    (P.prod Q).avg
        (fun x : A × B => prodMainFst P Q F x.1 * prodInteraction P Q F x)
      = 0 := by
  calc
    (P.prod Q).avg
        (fun x : A × B => prodMainFst P Q F x.1 * prodInteraction P Q F x)
        =
      P.avg (fun a : A =>
        Q.avg (fun b : B => prodMainFst P Q F a * prodInteraction P Q F (a, b))) := by
        exact Probability.FiniteProbabilityMass.prod_avg P Q
          (fun a : A => fun b : B =>
            prodMainFst P Q F a * prodInteraction P Q F (a, b))
    _ =
      P.avg (fun _a : A => 0) := by
        refine congrArg P.avg ?_
        funext a
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ b : B, Q.weight b *
              (prodMainFst P Q F a * prodInteraction P Q F (a, b)))
              =
            prodMainFst P Q F a *
              (∑ b : B, Q.weight b * prodInteraction P Q F (a, b)) := by
              calc
                (∑ b : B, Q.weight b *
                    (prodMainFst P Q F a * prodInteraction P Q F (a, b)))
                    =
                  ∑ b : B, prodMainFst P Q F a *
                    (Q.weight b * prodInteraction P Q F (a, b)) := by
                    refine Finset.sum_congr rfl ?_
                    intro b _hb
                    ring
                _ =
                  prodMainFst P Q F a *
                    (∑ b : B, Q.weight b * prodInteraction P Q F (a, b)) := by
                    rw [Finset.mul_sum]
          _ = 0 := by
              rw [show (∑ b : B, Q.weight b * prodInteraction P Q F (a, b)) =
                  Q.avg (fun b : B => prodInteraction P Q F (a, b)) by rfl]
              rw [prodInteraction_fiberAvg_snd]
              ring
    _ = 0 := by
        rw [Probability.FiniteProbabilityMass.avg_const]

theorem prod_avg_mainSnd_mul_interaction
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) :
    (P.prod Q).avg
        (fun x : A × B => prodMainSnd P Q F x.2 * prodInteraction P Q F x)
      = 0 := by
  calc
    (P.prod Q).avg
        (fun x : A × B => prodMainSnd P Q F x.2 * prodInteraction P Q F x)
        =
      Q.avg (fun b : B =>
        P.avg (fun a : A => prodMainSnd P Q F b * prodInteraction P Q F (a, b))) := by
        exact Probability.FiniteProbabilityMass.prod_avg_swap P Q
          (fun a : A => fun b : B =>
            prodMainSnd P Q F b * prodInteraction P Q F (a, b))
    _ =
      Q.avg (fun _b : B => 0) := by
        refine congrArg Q.avg ?_
        funext b
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ a : A, P.weight a *
              (prodMainSnd P Q F b * prodInteraction P Q F (a, b)))
              =
            prodMainSnd P Q F b *
              (∑ a : A, P.weight a * prodInteraction P Q F (a, b)) := by
              calc
                (∑ a : A, P.weight a *
                    (prodMainSnd P Q F b * prodInteraction P Q F (a, b)))
                    =
                  ∑ a : A, prodMainSnd P Q F b *
                    (P.weight a * prodInteraction P Q F (a, b)) := by
                    refine Finset.sum_congr rfl ?_
                    intro a _ha
                    ring
                _ =
                  prodMainSnd P Q F b *
                    (∑ a : A, P.weight a * prodInteraction P Q F (a, b)) := by
                    rw [Finset.mul_sum]
          _ = 0 := by
              rw [show (∑ a : A, P.weight a * prodInteraction P Q F (a, b)) =
                  P.avg (fun a : A => prodInteraction P Q F (a, b)) by rfl]
              rw [prodInteraction_fiberAvg_fst]
              ring
    _ = 0 := by
        rw [Probability.FiniteProbabilityMass.avg_const]

theorem avg_mul_const
    (P : FiniteProbabilityMass A) (f : A → ℝ) (c : ℝ) :
    P.avg (fun a : A => f a * c) = P.avg f * c := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ a : A, P.weight a * (f a * c))
        = ∑ a : A, (P.weight a * f a) * c := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring
    _ = (∑ a : A, P.weight a * f a) * c := by
        rw [Finset.sum_mul]

theorem secondMoment_add_of_avg_mul_eq_zero
    (P : FiniteProbabilityMass A) (f g : A → ℝ)
    (hfg : P.avg (fun a : A => f a * g a) = 0) :
    P.secondMoment (fun a : A => f a + g a) =
      P.secondMoment f + P.secondMoment g := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  have hsquare :
      (fun a : A => (f a + g a) ^ (2 : ℕ))
        =
      fun a : A => f a ^ (2 : ℕ) + g a ^ (2 : ℕ) + 2 * (f a * g a) := by
    funext a
    ring
  rw [hsquare]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_add]
  have htwo :
      P.avg (fun a : A => 2 * (f a * g a)) =
        P.avg (fun a : A => f a * g a) * 2 := by
    calc
      P.avg (fun a : A => 2 * (f a * g a))
          = P.avg (fun a : A => (f a * g a) * 2) := by
          refine congrArg P.avg ?_
          funext a
          ring
      _ = P.avg (fun a : A => f a * g a) * 2 :=
          avg_mul_const P (fun a : A => f a * g a) 2
  rw [htwo]
  rw [hfg]
  ring

/-- Second-moment ANOVA identity: if `F` has mean zero under `P × Q`, then
`E[F²] = E_P[main₁²] + E_Q[main₂²] + E[interaction²]`. -/
theorem prodSecondMoment_anova_of_centered
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A × B → ℝ) (hmean : prodMean P Q F = 0) :
    (P.prod Q).secondMoment F =
      P.secondMoment (prodMainFst P Q F) +
        Q.secondMoment (prodMainSnd P Q F) +
          (P.prod Q).secondMoment (prodInteraction P Q F) := by
  let m₁ : A × B → ℝ := fun x => prodMainFst P Q F x.1
  let m₂ : A × B → ℝ := fun x => prodMainSnd P Q F x.2
  let I : A × B → ℝ := prodInteraction P Q F
  have hF :
      F = fun x : A × B => (m₁ x + m₂ x) + I x := by
    funext x
    have h := prodAnova_decompose P Q F x
    simp [hmean] at h
    linarith
  have hm₁m₂ :
      (P.prod Q).avg (fun x : A × B => m₁ x * m₂ x) = 0 := by
    simpa [m₁, m₂] using prod_avg_mainFst_mul_mainSnd P Q F
  have hm₁I :
      (P.prod Q).avg (fun x : A × B => m₁ x * I x) = 0 := by
    simpa [m₁, I] using prod_avg_mainFst_mul_interaction P Q F
  have hm₂I :
      (P.prod Q).avg (fun x : A × B => m₂ x * I x) = 0 := by
    simpa [m₂, I] using prod_avg_mainSnd_mul_interaction P Q F
  have hsumI :
      (P.prod Q).avg (fun x : A × B => (m₁ x + m₂ x) * I x) = 0 := by
    calc
      (P.prod Q).avg (fun x : A × B => (m₁ x + m₂ x) * I x)
          =
        (P.prod Q).avg (fun x : A × B => m₁ x * I x + m₂ x * I x) := by
          refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
          funext x
          ring
      _ =
        (P.prod Q).avg (fun x : A × B => m₁ x * I x) +
          (P.prod Q).avg (fun x : A × B => m₂ x * I x) := by
          rw [Probability.FiniteProbabilityMass.avg_add]
      _ = 0 := by
          rw [hm₁I, hm₂I]
          ring
  calc
    (P.prod Q).secondMoment F
        =
      (P.prod Q).secondMoment (fun x : A × B => (m₁ x + m₂ x) + I x) := by
        rw [hF]
    _ =
      P.secondMoment (prodMainFst P Q F) +
        Q.secondMoment (prodMainSnd P Q F) +
          (P.prod Q).secondMoment (prodInteraction P Q F) := by
        rw [secondMoment_add_of_avg_mul_eq_zero (P.prod Q)
          (fun x : A × B => m₁ x + m₂ x) I hsumI]
        rw [secondMoment_add_of_avg_mul_eq_zero (P.prod Q) m₁ m₂ hm₁m₂]
        rw [show (P.prod Q).secondMoment m₁ =
            P.secondMoment (prodMainFst P Q F) by
              simpa [m₁] using prod_secondMoment_fst P Q (prodMainFst P Q F)]
        rw [show (P.prod Q).secondMoment m₂ =
            Q.secondMoment (prodMainSnd P Q F) by
              simpa [m₂] using prod_secondMoment_snd P Q (prodMainSnd P Q F)]

end FiniteProbabilityMass

end

end Invariance.Mossel
