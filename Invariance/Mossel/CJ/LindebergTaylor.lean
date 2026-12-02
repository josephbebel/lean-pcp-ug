import Invariance.Mossel.CJ.LindebergStep

/-!
# Taylor cancellation in the one-coordinate Lindeberg step

In the proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions* (the
invariance principle, called CJ in Lean names), the Taylor polynomials of degree `< 3` agree
after taking expectations, because the `X_i` and `Y_i` ensembles match moments up to degree
two. Therefore the difference of expectations is bounded by the sum of the two Taylor
remainders. This file formalizes that algebraic cancellation and combines it with the
hypercontractive third-moment bound from `Invariance.Mossel.CJ.LindebergStep`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/--
Taylor cancellation: if the low-degree Taylor terms agree term by term, the difference of the
two expectations is bounded by the sum of the two remainders.
-/
theorem abs_expectation_diff_le_of_taylor_remainders
    (ER ES : ℝ) (lowR lowS : ι → ℝ) {remR remS : ℝ}
    (hlow : ∀ a : ι, lowR a = lowS a)
    (hR : |ER - ∑ a : ι, lowR a| ≤ remR)
    (hS : |ES - ∑ a : ι, lowS a| ≤ remS) :
    |ER - ES| ≤ remR + remS := by
  have hlow_sum :
      (∑ a : ι, lowR a) = ∑ a : ι, lowS a := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    exact hlow a
  have htri :
      |ER - ES|
        ≤ |ER - ∑ a : ι, lowR a| +
          |ES - ∑ a : ι, lowS a| := by
    calc
      |ER - ES|
          =
        |(ER - ∑ a : ι, lowR a) -
          (ES - ∑ a : ι, lowS a)| := by
          rw [hlow_sum]
          ring_nf
      _ =
        |(ER - ∑ a : ι, lowR a) +
          - (ES - ∑ a : ι, lowS a)| := by
          ring_nf
      _ ≤ |ER - ∑ a : ι, lowR a| +
          |- (ES - ∑ a : ι, lowS a)| :=
          abs_add_le _ _
      _ =
        |ER - ∑ a : ι, lowR a| +
          |ES - ∑ a : ι, lowS a| := by
          rw [abs_neg]
  linarith

/--
One-coordinate Lindeberg estimate from Taylor expansion, cancellation of the
degree-`< 3` terms, and the paper's hypercontractive `eta^{-d}` bound.
-/
theorem cjOneCoordinateExpectationDifference_le_eta_of_taylor
    (P : FiniteProbabilityMass Ω) {k d : ℕ}
    (R S : Fin k → Ω → ℝ)
    (ER ES : ℝ) (lowR lowS : ι → ℝ)
    {B η I : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η)
    (hI : 0 ≤ I)
    (hlow : ∀ a : ι, lowR a = lowS a)
    (hR_taylor :
      |ER - ∑ a : ι, lowR a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|)))
    (hS_taylor :
      |ES - ∑ a : ι, lowS a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|)))
    (hR_l3_l2 : ∀ j : Fin k,
      (P.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (P.secondMoment (R j)))
    (hS_l3_l2 : ∀ j : Fin k,
      (P.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (P.secondMoment (S j)))
    (hR_second : ∀ j : Fin k, P.secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, P.secondMoment (S j) ≤ I) :
    |ER - ES| ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
  let sumR : ℝ :=
    ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
      P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|)
  let sumS : ℝ :=
    ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
      P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|)
  have hTaylor :
      |ER - ES| ≤ B * (sumR + sumS) := by
    have hcancel :=
      abs_expectation_diff_le_of_taylor_remainders
        ER ES lowR lowS hlow hR_taylor hS_taylor
    calc
      |ER - ES| ≤ B * sumR + B * sumS := by
        simpa [sumR, sumS] using hcancel
      _ = B * (sumR + sumS) := by
        ring
  exact cjOneCoordinateTaylorError_le_eta
    P R S hB hη hI
    (by simpa [sumR, sumS] using hTaylor)
    hR_l3_l2 hS_l3_l2 hR_second hS_second

end FiniteProbabilityMass

end

end Invariance.Mossel
