import UniqueGames.EldanMoshkovitz.Polynomial.QuadraticSqrt
import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalDoublePolynomial

/-!
# Degree-bounded quadratic decomposition for the canonical `h₁` polynomial

The two-slab term `h₁` in Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique
Games To Boolean Unique Games*) carries an external factor `δ⁻¹`, where `δ² = 1 - ρ²`. After
the substitution `(a, b, c) ↦ (a, bρ, bδ)`, the canonical polynomial splits as `Pe + δ · Po`
with `Pe, Po` polynomials in `(a, b, ρ)`, so the numerator divided by `δ` becomes
`δ⁻¹ · Pe + Po`. This file proves the paper's degree bound `3k` for that split
(`exists_canonicalH1_quadratic_sqrt_decomposition_degree_le`), and shows that replacing `δ⁻¹` by
a polynomial `q(ρ)` of degree at most `2(k + 2)` gives a polynomial of total degree at most
`5k + 4`, hence at most `8k` when `k ≥ 2`.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators
open BigOperators Finset MeasureTheory Matrix

noncomputable section

open MvPolynomial

/-- Every monomial of `canonicalH1Polynomial` has `quadraticSqrtWeight` at most `3k`, the same
weighted degree bound as for the `h₂` polynomial. -/
lemma quadraticSqrtWeight_canonicalH1Polynomial_le {N k : ℕ}
    {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (canonicalH1Polynomial (N := N) (k := k)).support) :
    quadraticSqrtWeight d ≤ 3 * k := by
  apply quadraticSqrtWeight_finsetSum_le
    (Finset.univ : Finset (Fin k → Fin (N + 2)))
    (fun I => ∑ J : Fin k → Fin (N + 2), ∑ K : Fin k → Fin (N + 2),
      C (∫ θ : Fin (N + 2) → ℝ,
        (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
        ∂(equatorialLaw2 N)) *
      canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J) *
      canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
        (canonicalDoublePlaneIndex N) (multIdx K))
    (3 * k)
  · intro I hI dI hdI
    apply quadraticSqrtWeight_finsetSum_le
      (Finset.univ : Finset (Fin k → Fin (N + 2)))
      (fun J => ∑ K : Fin k → Fin (N + 2),
        C (∫ θ : Fin (N + 2) → ℝ,
          (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
            ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
          ∂(equatorialLaw2 N)) *
        canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J) *
        canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
          (canonicalDoublePlaneIndex N) (multIdx K))
      (3 * k)
    · intro J hJ dJ hdJ
      apply quadraticSqrtWeight_finsetSum_le
        (Finset.univ : Finset (Fin k → Fin (N + 2)))
        (fun K =>
          C (∫ θ : Fin (N + 2) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw2 N)) *
          canonicalAxisHermitePolynomial (canonicalDoubleAxisIndex N) (multIdx J) *
          canonicalPlaneHermitePolynomial (canonicalDoubleAxisIndex N)
            (canonicalDoublePlaneIndex N) (multIdx K))
        (3 * k)
      · intro K hK dK hdK
        have hterm := quadraticSqrtWeight_canonicalHermiteProduct_le
          (∫ θ : Fin (N + 2) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw2 N))
          (canonicalDoubleAxisIndex N) (canonicalDoublePlaneIndex N)
          (multIdx J) (multIdx K) hdK
        have hJsum : ∑ i : Fin (N + 2), multIdx J i = k := by
          simpa [multiDegree] using multiDegree_multIdx J
        have hKsum : ∑ i : Fin (N + 2), multIdx K i = k := by
          simpa [multiDegree] using multiDegree_multIdx K
        rw [hJsum, hKsum] at hterm
        omega
      · exact hdJ
    · exact hdI
  · exact hd

/-- The canonical `h₁` polynomial splits as `Pe + δ · Po`: there are `pe, po` with
`canonicalH1Polynomial (a, bρ, bδ) = pe (a, b, ρ) + δ · po (a, b, ρ)` whenever `δ² = 1 - ρ²`,
`deg pe ≤ 3k`, and either `po = 0` or `deg po + 1 ≤ 3k` (the paper's degree bound `3k`). -/
theorem exists_canonicalH1_quadratic_sqrt_decomposition_degree_le
    {N k : ℕ} :
    ∃ pe po : MvPolynomial (Fin 3) ℝ,
      (∀ a b ρ δ : ℝ, δ ^ 2 = 1 - ρ ^ 2 →
        eval (canonicalCoordinates a (b * ρ) (b * δ))
            (canonicalH1Polynomial (N := N) (k := k)) =
          eval (canonicalCoordinates a b ρ) pe +
            δ * eval (canonicalCoordinates a b ρ) po) ∧
      pe.totalDegree ≤ 3 * k ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) := by
  exact exists_quadratic_sqrt_decomposition_of_weight_le
    (canonicalH1Polynomial (N := N) (k := k)) (3 * k)
    (fun d hd => quadraticSqrtWeight_canonicalH1Polynomial_le hd)

/-- The polynomial `q(X₂) · pe + po`, which is `δ⁻¹ · Pe + Po` with `δ⁻¹` replaced by `q(ρ)`
(the third coordinate is `ρ`). -/
def inverseSqrtPolynomializedPart
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  Polynomial.aeval (X 2) q * pe + po

lemma eval_inverseSqrtPolynomializedPart
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ) (a b ρ : ℝ) :
    eval (canonicalCoordinates a b ρ) (inverseSqrtPolynomializedPart pe po q) =
      q.eval ρ * eval (canonicalCoordinates a b ρ) pe +
        eval (canonicalCoordinates a b ρ) po := by
  rw [inverseSqrtPolynomializedPart, map_add, map_mul,
    eval_polynomial_aeval_X_real, canonicalCoordinates_two]

lemma totalDegree_inverseSqrtPolynomializedPart_le_five_mul_add_four
    {k : ℕ}
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ)
    (hpe : pe.totalDegree ≤ 3 * k)
    (hpo : po = 0 ∨ po.totalDegree + 1 ≤ 3 * k)
    (hq : q.natDegree ≤ 2 * (k + 2)) :
    (inverseSqrtPolynomializedPart pe po q).totalDegree ≤ 5 * k + 4 := by
  have hpo' : po.totalDegree ≤ 3 * k := by
    rcases hpo with hzero | hdeg
    · rw [hzero]
      simp
    · omega
  have hq' :
      (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        2 * (k + 2) :=
    le_trans (totalDegree_polynomial_aeval_X_real_le q 2) hq
  have hprod :
      (Polynomial.aeval (X 2) q * pe : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        5 * k + 4 := by
    calc
      _ ≤ (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree +
          pe.totalDegree := totalDegree_mul _ _
      _ ≤ 2 * (k + 2) + 3 * k := Nat.add_le_add hq' hpe
      _ ≤ 5 * k + 4 := by omega
  have hpo'' : po.totalDegree ≤ 5 * k + 4 := le_trans hpo' (by omega)
  exact le_trans (totalDegree_add _ _) (max_le hprod hpo'')

lemma totalDegree_inverseSqrtPolynomializedPart_le_eight_mul
    {k : ℕ} (hk : 2 ≤ k)
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ)
    (hpe : pe.totalDegree ≤ 3 * k)
    (hpo : po = 0 ∨ po.totalDegree + 1 ≤ 3 * k)
    (hq : q.natDegree ≤ 2 * (k + 2)) :
    (inverseSqrtPolynomializedPart pe po q).totalDegree ≤ 8 * k := by
  have hpo' : po.totalDegree ≤ 3 * k := by
    rcases hpo with hzero | hdeg
    · rw [hzero]
      simp
    · omega
  have hq' :
      (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        2 * (k + 2) :=
    le_trans (totalDegree_polynomial_aeval_X_real_le q 2) hq
  have hprod :
      (Polynomial.aeval (X 2) q * pe : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        8 * k := by
    calc
      _ ≤ (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree +
          pe.totalDegree := totalDegree_mul _ _
      _ ≤ 2 * (k + 2) + 3 * k := Nat.add_le_add hq' hpe
      _ ≤ 8 * k := by omega
  have hpo'' : po.totalDegree ≤ 8 * k := le_trans hpo' (by omega)
  exact le_trans (totalDegree_add _ _) (max_le hprod hpo'')

end

end UniqueGames.EldanMoshkovitz
