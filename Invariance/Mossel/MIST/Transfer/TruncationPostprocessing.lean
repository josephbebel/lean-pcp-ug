import Invariance.Mossel.Truncation.Closeness

/-!
# Consequences of the truncation estimates

After the smoothed invariance theorem (Theorem 4.2 of Mossel, "Gaussian bounds for noise
correlation of functions"), the proof of Theorem 6.3 uses two deterministic consequences of the
truncation functionals:

* a small expectation of `ζ = trunc` (squared distance to `[0, 1]^k`) makes each coordinate close
  in mean to its `[0, 1]` clamp, with error `√ζ`;
* a `χ = truncProd` estimate compares the product of a `[0, 1]^k`-valued source with the product
  of the clamped replacement coordinates.

This file proves these finite Cauchy–Schwarz and algebraic consequences.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
The expectation of the vector truncation functional `ζ` is the sum over coordinates of the second
moments of the clamp errors `F i - clamp01 (F i)`.
-/
theorem avg_trunc_eq_sum_secondMoment_clamp_error
    (P : FiniteProbabilityMass Ω) {k : ℕ} (F : Ω → Fin k → ℝ) :
    P.avg (fun ω : Ω => trunc (F ω)) =
      ∑ i : Fin k,
        P.secondMoment (fun ω : Ω => F ω i - clamp01 (F ω i)) := by
  simp only [trunc, truncScalar, Probability.FiniteProbabilityMass.secondMoment]
  rw [avg_finset_sum]

/--
Each coordinate clamp-error second moment is bounded by the expected vector
truncation error.
-/
theorem secondMoment_clamp_error_le_avg_trunc
    (P : FiniteProbabilityMass Ω) {k : ℕ} (F : Ω → Fin k → ℝ) (i : Fin k) :
    P.secondMoment (fun ω : Ω => F ω i - clamp01 (F ω i))
      ≤ P.avg (fun ω : Ω => trunc (F ω)) := by
  rw [avg_trunc_eq_sum_secondMoment_clamp_error]
  exact Finset.single_le_sum
    (fun j _hj =>
      P.secondMoment_nonneg (fun ω : Ω => F ω j - clamp01 (F ω j)))
    (Finset.mem_univ i)

/--
Clamping coordinate `i` changes its mean by at most `√(E ζ(F))`.
-/
theorem abs_avg_coord_sub_avg_clamp01_le_sqrt_avg_trunc
    (P : FiniteProbabilityMass Ω) {k : ℕ} (F : Ω → Fin k → ℝ) (i : Fin k) :
    |P.avg (fun ω : Ω => F ω i) -
        P.avg (fun ω : Ω => clamp01 (F ω i))|
      ≤ Real.sqrt (P.avg (fun ω : Ω => trunc (F ω))) := by
  exact
    (abs_avg_sub_avg_clamp01_le_sqrt_secondMoment_clamp_error P
      (fun ω : Ω => F ω i)).trans
      (Real.sqrt_le_sqrt (secondMoment_clamp_error_le_avg_trunc P F i))

/--
If `E ζ(F) ≤ ζ`, clamping coordinate `i` changes its mean by at most `√ζ`.
-/
theorem abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
    (P : FiniteProbabilityMass Ω) {k : ℕ} (F : Ω → Fin k → ℝ) (i : Fin k)
    {ζ : ℝ} (hζ : P.avg (fun ω : Ω => trunc (F ω)) ≤ ζ) :
    |P.avg (fun ω : Ω => F ω i) -
        P.avg (fun ω : Ω => clamp01 (F ω i))|
      ≤ Real.sqrt ζ := by
  exact (abs_avg_coord_sub_avg_clamp01_le_sqrt_avg_trunc P F i).trans
    (Real.sqrt_le_sqrt hζ)

/--
If all coordinates already lie in `[0,1]`, the clamped product `χ` is the
ordinary product.
-/
theorem truncProd_eq_product_of_mem_Icc
    {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i : Fin k, 0 ≤ x i ∧ x i ≤ 1) :
    truncProd x = ∏ i : Fin k, x i := by
  unfold truncProd
  refine Finset.prod_congr rfl ?_
  intro i _hi
  exact clamp01_of_mem_Icc (hx i).1 (hx i).2

/--
A `[0,1]`-valued vector has expected `χ` equal to the expected ordinary
coordinate product.
-/
theorem avg_truncProd_eq_avg_product_of_mem_Icc
    (P : FiniteProbabilityMass Ω) {k : ℕ} (F : Ω → Fin k → ℝ)
    (hF : ∀ ω : Ω, ∀ i : Fin k, 0 ≤ F ω i ∧ F ω i ≤ 1) :
    P.avg (fun ω : Ω => truncProd (F ω)) =
      P.avg (fun ω : Ω => ∏ i : Fin k, F ω i) := by
  congr 1
  funext ω
  exact truncProd_eq_product_of_mem_Icc (F ω) (hF ω)

/--
If `F` is `[0, 1]^k`-valued and the `χ = truncProd` expectations of `F` and `G` differ by at most
`η`, then the expected product of the coordinates of `F` is within `η` of the expected product of
the clamped coordinates of `G`.
-/
theorem abs_avg_product_sub_avg_clamped_product_le_of_truncProd
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (F G : Ω → Fin k → ℝ)
    (hF : ∀ ω : Ω, ∀ i : Fin k, 0 ≤ F ω i ∧ F ω i ≤ 1)
    {η : ℝ}
    (hχ :
      |P.avg (fun ω : Ω => truncProd (F ω)) -
          P.avg (fun ω : Ω => truncProd (G ω))| ≤ η) :
    |P.avg (fun ω : Ω => ∏ i : Fin k, F ω i) -
        P.avg (fun ω : Ω => ∏ i : Fin k, clamp01 (G ω i))|
      ≤ η := by
  have hFprod := avg_truncProd_eq_avg_product_of_mem_Icc P F hF
  rw [hFprod] at hχ
  simpa [truncProd] using hχ

/--
The two consequences together: for `[0, 1]^k`-valued `F`, a `χ` estimate `η` and a bound
`E ζ(G) ≤ ζ`, the source product is within `η` of the clamped replacement product, and every
replacement coordinate mean is within `√ζ` of the corresponding clamped mean.
-/
theorem mistPostprocess_product_and_means_of_truncBounds
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (F G : Ω → Fin k → ℝ)
    (hF : ∀ ω : Ω, ∀ i : Fin k, 0 ≤ F ω i ∧ F ω i ≤ 1)
    {η ζ : ℝ}
    (hχ :
      |P.avg (fun ω : Ω => truncProd (F ω)) -
          P.avg (fun ω : Ω => truncProd (G ω))| ≤ η)
    (hζ : P.avg (fun ω : Ω => trunc (G ω)) ≤ ζ) :
    |P.avg (fun ω : Ω => ∏ i : Fin k, F ω i) -
        P.avg (fun ω : Ω => ∏ i : Fin k, clamp01 (G ω i))|
      ≤ η ∧
    ∀ i : Fin k,
      |P.avg (fun ω : Ω => G ω i) -
          P.avg (fun ω : Ω => clamp01 (G ω i))|
        ≤ Real.sqrt ζ := by
  constructor
  · exact abs_avg_product_sub_avg_clamped_product_le_of_truncProd
      P F G hF hχ
  · intro i
    exact abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le P G i hζ

end FiniteProbabilityMass

end

end Invariance.Mossel
