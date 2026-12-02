import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.FourierProjection
import Grassmann.BilinearForms.Fiber.RankOneConvolution
import Grassmann.BilinearForms.Fiber.RankTwoCount

/-!
# The dimension-independent rank-one fourth moment

The proof combines signed convolution estimates at ranks zero, one, and two.
-/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- The literal nonzero rank-one matrix Fourier layer. -/
def rankOneFrequencies (p q : ℕ) : Finset (MatrixSpace p q) :=
  Finset.univ.filter (fun A => A ≠ 0 ∧ A.rank ≤ 1)

/-- Unique binary factorization reindexes the literal rank-one layer. -/
theorem sum_rankOneFrequencies_eq {p q : ℕ} (g : MatrixSpace p q → ℝ) :
    (∑ A ∈ rankOneFrequencies p q, g A) =
      ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, g (outerProduct a.1 b.1) := by
  classical
  calc
    (∑ A ∈ rankOneFrequencies p q, g A) =
        ∑ A : NonzeroRankOneMatrix p q, g A.1 :=
      Finset.sum_subtype _ (fun A => by simp [rankOneFrequencies]) g
    _ = ∑ z : NonzeroVector p × NonzeroVector q,
        g (nonzeroOuterEquivRankOne p q z).1 :=
      (Equiv.sum_comp (nonzeroOuterEquivRankOne p q)
        (fun A : NonzeroRankOneMatrix p q => g A.1)).symm
    _ = ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        g (outerProduct a.1 b.1) := by
      simp [Fintype.sum_prod_type]

/-- Theorem 1.1: the fourth moment of the actual rank-one Fourier projection
is bounded using the genuine row and column conditional densities. -/
theorem rankOneProjection_fourth_moment_le {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hf : ∀ T, 0 ≤ f T) (Delta : ℝ)
    (hmean : Probability.avg f ≤ Delta)
    (hrow : ∀ (a : NonzeroVector p) z, conditionalRowAverage a.1 f z ≤ Delta)
    (hcol : ∀ (b : NonzeroVector q) z,
      conditionalRowAverage b.1 (fun T : MatrixSpace q p => f T.transpose) z ≤ Delta) :
    Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) ≤
      7 * projectionEnergy (rankOneFrequencies p q) f ^ 2 +
        4 * Delta ^ 2 * projectionEnergy (rankOneFrequencies p q) f := by
  classical
  let c (a : NonzeroVector p) (b : NonzeroVector q) :=
    matrixFourierCoeff f (outerProduct a.1 b.1)
  let E := ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, c a b ^ 2
  let S (X : MatrixSpace p q) :=
    ∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
      ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
        if outerProduct u.1 v.1 + outerProduct x.1 y.1 = X
        then c u v * c x y else 0
  have henergy : projectionEnergy (rankOneFrequencies p q) f = E := by
    unfold projectionEnergy
    exact sum_rankOneFrequencies_eq (fun A => matrixFourierCoeff f A ^ 2)
  have hmoment : Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) =
      ∑ X : MatrixSpace p q, S X ^ 2 := by
    rw [projection_fourth_moment]
    simp_rw [sum_rankOneFrequencies_eq]
    rfl
  have hzero : S 0 = E := rankZero_convolution_eq_energy c
  have hone : (∑ X ∈ rankOneFrequencies p q, S X ^ 2) ≤ 4 * Delta ^ 2 * E := by
    rw [sum_rankOneFrequencies_eq]
    exact sum_rankOne_convolution_sq_le_four_delta_sq_energy f hf Delta hmean hrow hcol
  have htwo : (∑ X : MatrixSpace p q, if 2 ≤ X.rank then S X ^ 2 else 0) ≤
      6 * E ^ 2 := sum_rankTwo_convolution_sq_le_six_energy_sq c
  have hsplit : (∑ X : MatrixSpace p q, S X ^ 2) =
      S 0 ^ 2 + (∑ X ∈ rankOneFrequencies p q, S X ^ 2) +
        ∑ X : MatrixSpace p q, if 2 ≤ X.rank then S X ^ 2 else 0 := by
    calc
      (∑ X : MatrixSpace p q, S X ^ 2) =
          ∑ X : MatrixSpace p q,
            ((if X = 0 then S 0 ^ 2 else 0) +
              (if X ∈ rankOneFrequencies p q then S X ^ 2 else 0) +
              (if 2 ≤ X.rank then S X ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro X _
        by_cases hX : X = 0
        · subst X
          simp [rankOneFrequencies]
        · by_cases hrank : 2 ≤ X.rank
          · have hnot : ¬X.rank ≤ 1 := by omega
            simp [rankOneFrequencies, hX, hrank, hnot]
          · have hle : X.rank ≤ 1 := by omega
            simp [rankOneFrequencies, hX, hrank, hle]
      _ = S 0 ^ 2 + (∑ X ∈ rankOneFrequencies p q, S X ^ 2) +
          ∑ X : MatrixSpace p q, if 2 ≤ X.rank then S X ^ 2 else 0 := by
        simp [Finset.sum_add_distrib]
  rw [hmoment, henergy, hsplit, hzero]
  nlinarith only [hone, htwo]

end Grassmann.BilinearForms
