import Invariance.Mossel.Regularization.ProductExpectation

/-!
# Independent product expectation identities

This file formalizes the finite product-expectation step in the proof of Theorem 6.6 of Mossel,
"Gaussian bounds for noise correlation of functions": under a product law, the expectation of the
pointwise product is the product of the expectations, and perturbing each factor's mean by at most
`δ` perturbs the product of means by at most `kδ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {J A Ω : Type*} [Fintype J]

/-- Scalar product perturbation for `[0,1]`-valued finite families. -/
theorem abs_prod_sub_prod_le_sum_abs_of_mem_Icc
    (u v : J → ℝ)
    (hu : ∀ j : J, 0 ≤ u j ∧ u j ≤ 1)
    (hv : ∀ j : J, 0 ≤ v j ∧ v j ≤ 1) :
    |(∏ j : J, u j) - ∏ j : J, v j|
      ≤ ∑ j : J, |u j - v j| := by
  classical
  exact abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
    (s := (Finset.univ : Finset J)) u v
    (fun j _hj => hu j) (fun j _hj => hv j)

/-- A `[0,1]`-valued observable has mean in `[0,1]`. -/
theorem avg_mem_Icc [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    0 ≤ P.avg f ∧ P.avg f ≤ 1 := by
  constructor
  · exact P.avg_nonneg fun ω => (hf ω).1
  · exact avg_le_const_of_pointwise P fun ω => (hf ω).2

/--
Product of means is `1`-Lipschitz in the coordinatewise `ℓ¹` distance on
`[0,1]^J`.
-/
theorem abs_product_avg_sub_product_avg_le_sum_abs_avg_sub
    [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (F G : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1)
    (hG : ∀ j : J, ∀ ω : Ω, 0 ≤ G j ω ∧ G j ω ≤ 1) :
    |(∏ j : J, P.avg (F j)) - ∏ j : J, P.avg (G j)|
      ≤ ∑ j : J, |P.avg (F j) - P.avg (G j)| := by
  exact abs_prod_sub_prod_le_sum_abs_of_mem_Icc
    (fun j : J => P.avg (F j))
    (fun j : J => P.avg (G j))
    (fun j => avg_mem_Icc P (F j) (hF j))
    (fun j => avg_mem_Icc P (G j) (hG j))

/-- Uniform version of the product-of-means perturbation bound. -/
theorem abs_product_avg_sub_product_avg_le_card_mul
    [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (F G : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1)
    (hG : ∀ j : J, ∀ ω : Ω, 0 ≤ G j ω ∧ G j ω ≤ 1)
    {δ : ℝ}
    (hδ : ∀ j : J, |P.avg (F j) - P.avg (G j)| ≤ δ) :
    |(∏ j : J, P.avg (F j)) - ∏ j : J, P.avg (G j)|
      ≤ (Fintype.card J : ℝ) * δ := by
  calc
    |(∏ j : J, P.avg (F j)) - ∏ j : J, P.avg (G j)|
        ≤ ∑ j : J, |P.avg (F j) - P.avg (G j)| :=
          abs_product_avg_sub_product_avg_le_sum_abs_avg_sub P F G hF hG
    _ ≤ ∑ _j : J, δ := by
          exact Finset.sum_le_sum fun j _hj => hδ j
    _ = (Fintype.card J : ℝ) * δ := by
          simp [Finset.sum_const, nsmul_eq_mul]

variable [Fintype A]

/--
Expectation of a pointwise product under the product mass is the product of the
coordinate expectations.
-/
theorem avg_indexedPointwiseProduct_piProductMass
    [DecidableEq J]
    (P : J → FiniteProbabilityMass A) (F : J → A → ℝ) :
    (piProductMass P).avg
        (indexedPointwiseProduct (fun j : J => fun x : J → A => F j (x j)))
      = ∏ j : J, (P j).avg (F j) := by
  classical
  have hwise := rWiseIndependentUpTo_piProductMass (J := J) (A := A) P (Fintype.card J)
  have hfactor := hwise (Finset.univ : Finset J) (by simp) F
  calc
    (piProductMass P).avg
        (indexedPointwiseProduct (fun j : J => fun x : J → A => F j (x j)))
        =
      (piProductMass P).avg
        (fun x : J → A => ∏ j ∈ (Finset.univ : Finset J), F j (x j)) := by
        refine congrArg (fun H => (piProductMass P).avg H) ?_
        funext x
        simp [indexedPointwiseProduct]
    _ = ∏ j ∈ (Finset.univ : Finset J),
        coordinateAvg (piProductMass P) j (F j) := hfactor
    _ = ∏ j : J, (P j).avg (F j) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        rw [coordinateAvg_piProductMass]

/-- Product-of-means perturbation for coordinate-dependent product masses. -/
theorem abs_pi_product_avg_sub_pi_product_avg_le_sum_abs
    (P : J → FiniteProbabilityMass A)
    (F G : J → A → ℝ)
    (hF : ∀ j : J, ∀ a : A, 0 ≤ F j a ∧ F j a ≤ 1)
    (hG : ∀ j : J, ∀ a : A, 0 ≤ G j a ∧ G j a ≤ 1) :
    |(∏ j : J, (P j).avg (F j)) - ∏ j : J, (P j).avg (G j)|
      ≤ ∑ j : J, |(P j).avg (F j) - (P j).avg (G j)| := by
  exact abs_prod_sub_prod_le_sum_abs_of_mem_Icc
    (fun j : J => (P j).avg (F j))
    (fun j : J => (P j).avg (G j))
    (fun j => avg_mem_Icc (P j) (F j) (hF j))
    (fun j => avg_mem_Icc (P j) (G j) (hG j))

/-- Uniform product-of-means perturbation for coordinate-dependent product masses. -/
theorem abs_pi_product_avg_sub_pi_product_avg_le_card_mul
    (P : J → FiniteProbabilityMass A)
    (F G : J → A → ℝ)
    (hF : ∀ j : J, ∀ a : A, 0 ≤ F j a ∧ F j a ≤ 1)
    (hG : ∀ j : J, ∀ a : A, 0 ≤ G j a ∧ G j a ≤ 1)
    {δ : ℝ}
    (hδ : ∀ j : J, |(P j).avg (F j) - (P j).avg (G j)| ≤ δ) :
    |(∏ j : J, (P j).avg (F j)) - ∏ j : J, (P j).avg (G j)|
      ≤ (Fintype.card J : ℝ) * δ := by
  calc
    |(∏ j : J, (P j).avg (F j)) - ∏ j : J, (P j).avg (G j)|
        ≤ ∑ j : J, |(P j).avg (F j) - (P j).avg (G j)| :=
          abs_pi_product_avg_sub_pi_product_avg_le_sum_abs P F G hF hG
    _ ≤ ∑ _j : J, δ := by
          exact Finset.sum_le_sum fun j _hj => hδ j
    _ = (Fintype.card J : ℝ) * δ := by
          simp [Finset.sum_const, nsmul_eq_mul]

/--
The product-law estimate of Mossel's Theorem 6.6: if `F j` and `G j` are `[0,1]`-valued and their
means under `P j` differ by at most `δ` for every `j`, then the expectation of `∏ⱼ F j (x j)`
under the product law differs from `∏ⱼ E[G j]` by at most `|J| δ`.
-/
theorem abs_avg_indexedPointwiseProduct_piProductMass_sub_product_avg_le_card_mul
    [DecidableEq J]
    (P : J → FiniteProbabilityMass A)
    (F G : J → A → ℝ)
    (hF : ∀ j : J, ∀ a : A, 0 ≤ F j a ∧ F j a ≤ 1)
    (hG : ∀ j : J, ∀ a : A, 0 ≤ G j a ∧ G j a ≤ 1)
    {δ : ℝ}
    (hδ : ∀ j : J, |(P j).avg (F j) - (P j).avg (G j)| ≤ δ) :
    |(piProductMass P).avg
        (indexedPointwiseProduct (fun j : J => fun x : J → A => F j (x j))) -
        ∏ j : J, (P j).avg (G j)|
      ≤ (Fintype.card J : ℝ) * δ := by
  rw [avg_indexedPointwiseProduct_piProductMass]
  exact abs_pi_product_avg_sub_pi_product_avg_le_card_mul P F G hF hG hδ

end FiniteProbabilityMass

end

end Invariance.Mossel
