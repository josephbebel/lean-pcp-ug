import UniqueGames.EldanMoshkovitz.ProjectedHermite.GaussianZonal

/-!
# Combining the `h₁`, `h₂`, `h₃` terms into one zonal quadratic form

Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*
(ECCC TR20-093), expresses a quadratic form as a signed combination of three terms `h₁`, `h₂`,
`h₃`.  After `h₁` and `h₂` have been replaced by polynomials `p₁, p₂` in the three canonical
coordinates `(|x|, |y|, ⟨x/|x|, y/|y|⟩)`, integrating out the two Gaussian radii turns each into a
one-variable polynomial in `⟨x, y⟩` (`radialCollapseDivBoth`, `radialCollapseDivFirst`), and the
`h₃` term is already zonal (`exists_projectedHermiteKernel_gaussian_zonal`).  This file adds the
three with the paper's signs and constants: `exists_signedPostLimitPolynomial_quadraticForm` shows
that the combination equals a single sphere integral `∫∫ G(x, y) q(⟨x, y⟩) dσ dσ` for one
polynomial `q` of degree `≤ D`, valid for every integrable weight `G`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## Polynomial quadratic forms on the sphere -/

/-- For an integrable weight `G` on `σ ⊗ σ` and any polynomial `q`, the integrand
`G(x, y) q(⟨y, x⟩)` is integrable. -/
lemma integrable_mul_polynomial_eval_dotProduct_sphere
    {n : ℕ} (hn : 0 < n)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      ((sphereLaw n).prod (sphereLaw n)))
    (q : Polynomial ℝ) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      G z.1 z.2 * q.eval (z.2 ⬝ᵥ z.1))
      ((sphereLaw n).prod (sphereLaw n)) := by
  rw [show (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      G z.1 z.2 * q.eval (z.2 ⬝ᵥ z.1)) =
    fun z => ∑ d ∈ Finset.range (q.natDegree + 1),
      G z.1 z.2 * q.coeff d * (z.2 ⬝ᵥ z.1) ^ d by
    funext z
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring]
  apply integrable_finsetSum
  intro d hd
  have hbase := integrable_mul_dotProduct_pow_sphere
    (j := d) hn hG hGint
  apply (hbase.const_mul (q.coeff d)).congr
  filter_upwards [] with z
  ring

/-! ## The signed one-variable kernel -/

/-- The one-variable polynomial `N · C_both(p₁) − 2 E|u| · C_first(p₂) + q₃`, where `C_both` and
`C_first` are the radial collapses `radialCollapseDivBoth (N + 2)` and
`radialCollapseDivFirst (N + 2)` and `meanR` stands for the Gaussian mean `E|u|` of the norm in
`ℝ^{N+1}`: the signed combination of the collapsed `h₁` and `h₂` polynomials with the zonal `h₃`
polynomial `q₃`. -/
def signedPostLimitPolynomial
    (N : ℕ) (meanR : ℝ) (p1 p2 : MvPolynomial (Fin 3) ℝ)
    (q3 : Polynomial ℝ) : Polynomial ℝ :=
  (N : ℝ) • radialCollapseDivBoth (N + 2) p1 -
    (2 * meanR) • radialCollapseDivFirst (N + 2) p2 + q3

lemma eval_signedPostLimitPolynomial
    (N : ℕ) (meanR : ℝ) (p1 p2 : MvPolynomial (Fin 3) ℝ)
    (q3 : Polynomial ℝ) (ρ : ℝ) :
    (signedPostLimitPolynomial N meanR p1 p2 q3).eval ρ =
      (N : ℝ) * (radialCollapseDivBoth (N + 2) p1).eval ρ -
        (2 * meanR) * (radialCollapseDivFirst (N + 2) p2).eval ρ +
          q3.eval ρ := by
  simp only [signedPostLimitPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_smul, smul_eq_mul]

lemma degree_signedPostLimitPolynomial_le
    {N k D : ℕ} (meanR : ℝ) (p1 p2 : MvPolynomial (Fin 3) ℝ)
    (q3 : Polynomial ℝ)
    (hp1 : p1.totalDegree ≤ D) (hp2 : p2.totalDegree ≤ D)
    (hq3 : q3.degree ≤ (k : WithBot ℕ)) (hkD : k ≤ D) :
    (signedPostLimitPolynomial N meanR p1 p2 q3).degree ≤
      (D : WithBot ℕ) := by
  have hq1 : ((N : ℝ) • radialCollapseDivBoth (N + 2) p1).natDegree ≤ D :=
    (Polynomial.natDegree_smul_le _ _).trans
      ((natDegree_radialCollapseDivBoth_le (N + 2) p1).trans hp1)
  have hq2 : ((2 * meanR) • radialCollapseDivFirst (N + 2) p2).natDegree ≤
      D :=
    (Polynomial.natDegree_smul_le _ _).trans
      ((natDegree_radialCollapseDivFirst_le (N + 2) p2).trans hp2)
  have hq3nat : q3.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_degree_le]
    have hcoe : (k : WithBot ℕ) ≤ (D : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr hkD
    exact hq3.trans hcoe
  apply Polynomial.degree_le_of_natDegree_le
  unfold signedPostLimitPolynomial
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hq1 hq2))
      hq3nat)

/-! ## Exact signed assembly -/

/-- **The signed `h₁`–`h₂`–`h₃` combination of Proposition 6.2.1 is one zonal quadratic form.**
For polynomials `p₁, p₂` in three variables of total degree `≤ D` and `k ≤ D`, there is a
polynomial `q` of degree `≤ D` such that for every measurable weight `G` integrable on `σ ⊗ σ`
(in dimension `N + 2`), `N` times the `h₁`-type Gaussian integral of `p₁` (divided by `|x||y|`),
minus `2 E|u|` times the `h₂`-type integral of `p₂` (divided by `|x|`), plus the Gaussian integral
of `G` against `projectedHermiteKernel` (level `k`), equals `∫∫ G(x, y) q(⟨y, x⟩) dσ dσ`.  The
degree bound `D` is a separate parameter from the Hermite level `k`, so the statement also covers
low levels. -/
theorem exists_signedPostLimitPolynomial_quadraticForm
    {N k D : ℕ}
    (p1 p2 : MvPolynomial (Fin 3) ℝ)
    (hkD : k ≤ D)
    (hp1 : p1.totalDegree ≤ D) (hp2 : p2.totalDegree ≤ D) :
    ∃ q : Polynomial ℝ, q.degree ≤ (D : WithBot ℕ) ∧
      ∀ (G : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ),
      Measurable
        (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => G z.1 z.2) →
      Integrable
        (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => G z.1 z.2)
        ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) →
      (N : ℝ) *
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            G (normalizePi z.1) (normalizePi z.2) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                  (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 /
                (radialNorm z.1 * radialNorm z.2)
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) -
        (2 * (∫ u : Fin (N + 1) → ℝ,
            radialNorm u ∂(gaussianPi (N + 1)))) *
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            G (normalizePi z.1) (normalizePi z.2) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                  (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p2 /
                radialNorm z.1
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) +
        ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          G (normalizePi z.1) (normalizePi z.2) *
            projectedHermiteKernel (k := k) z.1 z.2
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) =
      ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
        G z.1 z.2 * q.eval (z.2 ⬝ᵥ z.1)
        ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
  let i : Fin (N + 2) := ⟨0, by omega⟩
  let j : Fin (N + 2) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  obtain ⟨q3, hq3, h3⟩ := exists_projectedHermiteKernel_gaussian_zonal
    (k := k) (by omega : 0 < N + 2) hij
  let meanR : ℝ := ∫ u : Fin (N + 1) → ℝ,
    radialNorm u ∂(gaussianPi (N + 1))
  let q := signedPostLimitPolynomial N meanR p1 p2 q3
  refine ⟨q, degree_signedPostLimitPolynomial_le
    meanR p1 p2 q3 hp1 hp2 hq3 hkD, ?_⟩
  intro G hG hGint
  have h1 := integral_eval_canonical_divBoth_eq_radialCollapse
    (N := N + 2) (by omega : 2 ≤ N + 2) hG hGint p1
  have h2 := integral_eval_canonical_divFirst_eq_radialCollapse
    (N := N + 2) (by omega : 2 ≤ N + 2) hG hGint p2
  have h3' :
      ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          G (normalizePi z.1) (normalizePi z.2) *
            projectedHermiteKernel (k := k) z.1 z.2
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) =
        ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          G z.1 z.2 * q3.eval (z.2 ⬝ᵥ z.1)
          ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
    calc
      _ = ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          G z.1 z.2 * q3.eval (z.1 ⬝ᵥ z.2)
          ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := h3 G hG hGint
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [dotProduct_comm]
  let A : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    G z.1 z.2 * (radialCollapseDivBoth (N + 2) p1).eval (z.2 ⬝ᵥ z.1)
  let B : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    G z.1 z.2 * (radialCollapseDivFirst (N + 2) p2).eval (z.2 ⬝ᵥ z.1)
  let C : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    G z.1 z.2 * q3.eval (z.2 ⬝ᵥ z.1)
  have hA : Integrable A ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
    exact integrable_mul_polynomial_eval_dotProduct_sphere
      (by omega : 0 < N + 2) hG hGint _
  have hB : Integrable B ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
    exact integrable_mul_polynomial_eval_dotProduct_sphere
      (by omega : 0 < N + 2) hG hGint _
  have hC : Integrable C ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
    exact integrable_mul_polynomial_eval_dotProduct_sphere
      (by omega : 0 < N + 2) hG hGint _
  rw [h1, h2, h3']
  change (N : ℝ) * ∫ z, A z ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) -
      (2 * meanR) * ∫ z, B z ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) +
      ∫ z, C z ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) = _
  have hNA : Integrable (fun z => (N : ℝ) * A z)
      ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := hA.const_mul _
  have hMB : Integrable (fun z => (2 * meanR) * B z)
      ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := hB.const_mul _
  calc
    _ = (∫ z, (N : ℝ) * A z
          ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2)))) -
        (∫ z, (2 * meanR) * B z
          ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2)))) +
        ∫ z, C z ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
      rw [integral_const_mul, integral_const_mul]
    _ = (∫ z, (N : ℝ) * A z - (2 * meanR) * B z
          ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2)))) +
        ∫ z, C z ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
      rw [integral_sub hNA hMB]
    _ = ∫ z,
        (N : ℝ) * A z - (2 * meanR) * B z + C z
        ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
      exact (integral_add (hNA.sub hMB) hC).symm
    _ = ∫ z,
        G z.1 z.2 * q.eval (z.2 ⬝ᵥ z.1)
        ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [A, B, C, q]
      rw [eval_signedPostLimitPolynomial]
      ring

end

end UniqueGames.EldanMoshkovitz
