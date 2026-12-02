import UniqueGames.EldanMoshkovitz.H2.PointwiseBound
import UniqueGames.EldanMoshkovitz.H2.RadialMoment
import UniqueGames.EldanMoshkovitz.Polynomial.QuadraticSqrt
import UniqueGames.EldanMoshkovitz.Taylor.SphereSqrt
import Mathlib.Probability.Moments.Variance

/-!
# Source-integrated remainder for the canonical `h₂` term

In the `h₂` term of Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique Games To
Boolean Unique Games*), the two Gaussian sources carry different rotation-invariant radial
weights: one carries the slab denominator `1/‖x‖` and the other does not. This file proves the
radial/angular factorization for two such weights, with the geometric mean of their `L²` bounds
(`lintegral_prod_normalizePi_mul_asymmetricInvariantWeights_le`); the pointwise error of
replacing `δ = (1 - ρ²)^{1/2}` by a polynomial `q(ρ)` in the odd part of the canonical `h₂`
polynomial (`exists_canonicalH2_polynomialized_pointwise_error_le`); and the bound
`O_k(‖f‖²_{L²(σ)} / (N + 2)²)` for the canonical `h₂` polynomial times the square-root Taylor
remainder `|δ - q(ρ)|`, at `M = k + 2` (`exists_canonicalH2_sqrt_remainder_lintegral_le_nsq`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- On a probability space, if `R ≥ 0` has `∫ R² ≤ B`, then `∫⁻ R ≤ √B`. -/
lemma lintegral_ofReal_le_sqrt_sqIntegralBound
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {R : α → ℝ} (hR : Measurable R) (hRnonneg : ∀ x, 0 ≤ R x)
    (hRsq : Integrable (fun x => R x ^ 2) μ)
    {B : ℝ} (hB : 0 ≤ B) (hRle : (∫ x, R x ^ 2 ∂μ) ≤ B) :
    ∫⁻ x, ENNReal.ofReal (R x) ∂μ ≤ ENNReal.ofReal (Real.sqrt B) := by
  have hRmem : MemLp R 2 μ :=
    (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).2 hRsq
  have hRint : Integrable R μ :=
    hRmem.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmeanSq : (∫ x, R x ∂μ) ^ 2 ≤ ∫ x, R x ^ 2 ∂μ := by
    have hvar := ProbabilityTheory.variance_nonneg (X := R) (μ := μ)
    rw [ProbabilityTheory.variance_eq_sub hRmem] at hvar
    have hvar' :
        0 ≤ (∫ x, R x ^ 2 ∂μ) - (∫ x, R x ∂μ) ^ 2 := by
      simpa [Pi.pow_apply] using hvar
    linarith
  have hmean_nonneg : 0 ≤ ∫ x, R x ∂μ :=
    integral_nonneg (fun x => hRnonneg x)
  have hmean_le : (∫ x, R x ∂μ) ≤ Real.sqrt B := by
    nlinarith [Real.sq_sqrt hB, le_trans hmeanSq hRle, Real.sqrt_nonneg B]
  rw [← ofReal_integral_eq_lintegral_ofReal hRint
    (ae_of_all _ hRnonneg)]
  exact ENNReal.ofReal_le_ofReal hmean_le

/-- Let `G` be a measurable angular kernel with `∫⁻∫⁻ G dσ dσ ≤ A`, and let `Ra, Rb ≥ 0` be
rotation-invariant weights with `∫ Ra² dγ ≤ Ba` and `∫ Rb² dγ ≤ Bb`. Then
`∫⁻∫⁻ G(x/‖x‖, y/‖y‖) Ra(x) Rb(y) dγ(x) dγ(y) ≤ √Ba · √Bb · A`. -/
theorem lintegral_prod_normalizePi_mul_asymmetricInvariantWeights_le
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    {A : ℝ≥0∞}
    (hGle : (∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N)) ≤ A)
    {Ra Rb : (Fin N → ℝ) → ℝ}
    (hRa : Measurable Ra) (hRb : Measurable Rb)
    (hRai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x)
    (hRbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y)
    (hRan : ∀ x, 0 ≤ Ra x) (hRbn : ∀ y, 0 ≤ Rb y)
    (hRasq : Integrable (fun x => Ra x ^ 2) (gaussianPi N))
    (hRbsq : Integrable (fun y => Rb y ^ 2) (gaussianPi N))
    {Ba Bb : ℝ} (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb)
    (hRale : (∫ x, Ra x ^ 2 ∂(gaussianPi N)) ≤ Ba)
    (hRble : (∫ y, Rb y ^ 2 ∂(gaussianPi N)) ≤ Bb) :
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) *
          ENNReal.ofReal (Ra x) * ENNReal.ofReal (Rb y)
        ∂(gaussianPi N) ∂(gaussianPi N) ≤
      ENNReal.ofReal (Real.sqrt Ba) * ENNReal.ofReal (Real.sqrt Bb) * A := by
  let REa : (Fin N → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (Ra x)
  let REb : (Fin N → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (Rb y)
  have hREa : Measurable REa := ENNReal.measurable_ofReal.comp hRa
  have hREb : Measurable REb := ENNReal.measurable_ofReal.comp hRb
  have hREai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      REa ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = REa x := by
    intro Q x
    simp only [REa, hRai Q x]
  have hREbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      REb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = REb y := by
    intro Q y
    simp only [REb, hRbi Q y]
  have hfactor := lintegral_prod_normalizePi_mul_invariantWeights_eq
    hN hG hREa hREb hREai hREbi
  have hRamean := lintegral_ofReal_le_sqrt_sqIntegralBound
    hRa hRan hRasq hBa hRale
  have hRbmean := lintegral_ofReal_le_sqrt_sqIntegralBound
    hRb hRbn hRbsq hBb hRble
  rw [show gaussianPi N = gaussianPi N by rfl, hfactor]
  exact mul_le_mul (mul_le_mul hRamean hRbmean (by positivity) (by positivity))
    hGle (by positivity) (by positivity)

/-- The Gaussian mean radius is at most the square root of the dimension. -/
lemma lintegral_radialNorm_gaussianPi_le_sqrt (N : ℕ) :
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (radialNorm x) ∂(gaussianPi N) ≤
      ENNReal.ofReal (Real.sqrt (N : ℝ)) := by
  apply lintegral_ofReal_le_sqrt_sqIntegralBound
  · exact measurable_radialNorm
  · exact fun x => Real.sqrt_nonneg _
  · exact integrable_radialNorm_pow_gaussianPi
  · positivity
  · rw [integral_radialNorm_sq_gaussianPi_eq_nat]

/-- Pointwise error of polynomializing the odd part of the canonical `h₂` polynomial. There is
`C > 0`, uniform in the dimension, such that for `N > 0` and distinct axes `l ≠ m` there are
`pe, po` (the split `Pe + δ · Po`, with the degree bounds `3k`) and `q` of degree at most
`2M + 2` with
`|canonicalH2Polynomial (a, bρ, bδ) - (Pe + q(ρ) Po)(a, b, ρ)|
  ≤ C |ρ|^(2M) ((a² + N + 1)^k)^{1/2} ((b² + N + 1)^k)^{1/2}`
for `ρ² ≤ 1`, `δ = (1 - ρ²)^{1/2}`. The odd part `Po` is bounded through reflection in the
third coordinate by two evaluations of the canonical polynomial. -/
theorem exists_canonicalH2_polynomialized_pointwise_error_le
    (k M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (l m : Fin (N + 1)), l ≠ m →
        ∃ pe po : MvPolynomial (Fin 3) ℝ, ∃ q : Polynomial ℝ,
          pe.totalDegree ≤ 3 * k ∧
          (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) ∧
          q.natDegree ≤ 2 * M + 2 ∧
          ∀ a b ρ : ℝ, ρ ^ 2 ≤ 1 →
            let δ := Real.sqrt (max (1 - ρ ^ 2) 0)
            |MvPolynomial.eval
                (canonicalCoordinates a (b * ρ) (b * δ))
                (canonicalH2Polynomial (k := k) l m) -
              (MvPolynomial.eval (canonicalCoordinates a b ρ) pe +
                q.eval ρ * MvPolynomial.eval (canonicalCoordinates a b ρ) po)| ≤
              C * |ρ| ^ (2 * M) *
                Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
                Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) := by
  obtain ⟨Cp, hCp, hpoly⟩ := exists_abs_eval_canonicalH2Polynomial_le k
  obtain ⟨q, D, hD, hqdeg, hrelative⟩ :=
    exists_sqrtMaxOneSubSq_polynomial_relative_remainder M
  refine ⟨D * Cp, mul_pos hD hCp, ?_⟩
  intro N hN l m hlm
  obtain ⟨pe, po, hdecomp, hpe, hpo⟩ :=
    exists_canonicalH2_quadratic_sqrt_decomposition_degree_le l m
  refine ⟨pe, po, q, hpe, hpo, hqdeg, ?_⟩
  intro a b ρ hρ
  let δ : ℝ := Real.sqrt (max (1 - ρ ^ 2) 0)
  change
    |MvPolynomial.eval
        (canonicalCoordinates a (b * ρ) (b * δ))
        (canonicalH2Polynomial (k := k) l m) -
      (MvPolynomial.eval (canonicalCoordinates a b ρ) pe +
        q.eval ρ * MvPolynomial.eval (canonicalCoordinates a b ρ) po)| ≤
      D * Cp * |ρ| ^ (2 * M) *
        Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
        Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k)
  have hbase : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr hρ
  have hmax : max (1 - ρ ^ 2) 0 = 1 - ρ ^ 2 := max_eq_left hbase
  have hδnonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have hδsq : δ ^ 2 = 1 - ρ ^ 2 := by
    dsimp [δ]
    rw [hmax, Real.sq_sqrt hbase]
  let evalPe : ℝ := MvPolynomial.eval (canonicalCoordinates a b ρ) pe
  let evalPo : ℝ := MvPolynomial.eval (canonicalCoordinates a b ρ) po
  let evalPlus : ℝ :=
    MvPolynomial.eval
      (canonicalCoordinates a (b * ρ) (b * δ))
      (canonicalH2Polynomial (k := k) l m)
  let evalMinus : ℝ :=
    MvPolynomial.eval
      (canonicalCoordinates a (b * ρ) (b * (-δ)))
      (canonicalH2Polynomial (k := k) l m)
  have hplus : evalPlus = evalPe + δ * evalPo := by
    exact hdecomp a b ρ δ hδsq
  have hminus : evalMinus = evalPe - δ * evalPo := by
    have h := hdecomp a b ρ (-δ) (by simpa using hδsq)
    change
      MvPolynomial.eval
          (canonicalCoordinates a (b * ρ) (b * (-δ)))
          (canonicalH2Polynomial (k := k) l m) =
        MvPolynomial.eval (canonicalCoordinates a b ρ) pe -
          δ * MvPolynomial.eval (canonicalCoordinates a b ρ) po
    rw [h]
    ring
  have hreflect : δ * evalPo = (evalPlus - evalMinus) / 2 := by
    rw [hplus, hminus]
    ring
  have hnormPlus : (b * ρ) ^ 2 + (b * δ) ^ 2 = b ^ 2 := by
    rw [mul_pow, mul_pow, hδsq]
    ring
  have hplusBound :
      |evalPlus| ≤ Cp *
          Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) := by
    simpa [evalPlus, hnormPlus] using
      hpoly N hN l m hlm a (b * ρ) (b * δ)
  have hminusBound :
      |evalMinus| ≤ Cp *
          Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) := by
    simpa [evalMinus, hnormPlus] using
      hpoly N hN l m hlm a (b * ρ) (b * (-δ))
  have hodd :
      δ * |evalPo| ≤ Cp *
          Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) := by
    rw [← abs_of_nonneg hδnonneg, ← abs_mul, hreflect, abs_div]
    have htwo : |(2 : ℝ)| = 2 := by norm_num
    rw [htwo]
    calc
      |evalPlus - evalMinus| / 2 ≤ (|evalPlus| + |evalMinus|) / 2 := by
        gcongr
        exact abs_sub evalPlus evalMinus
      _ ≤
          (Cp * Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
              Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) +
            Cp * Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
              Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k)) / 2 := by
        gcongr
      _ = Cp * Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) := by ring
  have herr :
      evalPlus - (evalPe + q.eval ρ * evalPo) =
        (δ - q.eval ρ) * evalPo := by
    rw [hplus]
    ring
  rw [show
    MvPolynomial.eval
        (canonicalCoordinates a (b * ρ) (b * δ))
        (canonicalH2Polynomial (k := k) l m) = evalPlus by rfl,
    show MvPolynomial.eval (canonicalCoordinates a b ρ) pe = evalPe by rfl,
    show MvPolynomial.eval (canonicalCoordinates a b ρ) po = evalPo by rfl,
    herr, abs_mul]
  calc
    |δ - q.eval ρ| * |evalPo| ≤
        (D * |ρ| ^ (2 * M) * δ) * |evalPo| := by
      gcongr
      exact hrelative ρ hρ
    _ = D * |ρ| ^ (2 * M) * (δ * |evalPo|) := by ring
    _ ≤ D * |ρ| ^ (2 * M) *
        (Cp * Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k)) := by
      gcongr
    _ = D * Cp * |ρ| ^ (2 * M) *
        Real.sqrt ((a ^ 2 + (N + 1 : ℕ)) ^ k) *
        Real.sqrt ((b ^ 2 + (N + 1 : ℕ)) ^ k) := by ring

/-- For `N > 0`, `16M ≤ N + 1` and measurable `f ∈ L²(σ)`, there are a polynomial `q` of degree
at most `2M + 2` and constants `Cp, C` bounding the source integral of
`|f(x/‖x‖)| |f(y/‖y‖)| · 2 E‖z‖ · |canonicalH2Polynomial (‖x‖, ‖y‖ρ, ‖y‖δ)| / ‖x‖ · |δ - q(ρ)|`
by an explicit product of the two radial moments, `‖f‖²_{L²(σ)}` and the angular Taylor
remainder. -/
theorem exists_canonicalH2_sqrt_remainder_lintegral_le
    {N k M : ℕ} (hN : 0 < N) (hk : 1 ≤ k) (hM : 2 ≤ M)
    (hdim : 16 * M ≤ N + 1)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hfmeas : Measurable f) (hf : MemLp f 2 (sphereLaw (N + 2))) :
    ∃ q : Polynomial ℝ, ∃ Cp C : ℝ,
      0 < Cp ∧ 0 ≤ C ∧ q.natDegree ≤ 2 * M + 2 ∧
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              (2 * (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
                |MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x)
                    (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                    (radialNorm y * Real.sqrt (max
                      (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                  (canonicalH2Polynomial (N := N + 1) (k := k)
                    (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))| /
                  radialNorm x *
                |Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0) -
                  q.eval (normalizePi y ⬝ᵥ normalizePi x)|))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          ((2 * (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) * Cp) *
            (Real.sqrt
                ((2 : ℝ) ^ (k - 1) *
                  (((N + 2 : ℕ) : ℝ) ^ k * (2 / ((N + 2 : ℕ) : ℝ)) +
                    ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
                      (4 * ((2 * k - 2).factorial : ℝ)))) *
              Real.sqrt
                ((2 : ℝ) ^ (k - 1) *
                  (((N + 2 : ℕ) : ℝ) ^ k * (4 * ((2 * k).factorial : ℝ)) +
                    ((N + 2 : ℕ) : ℝ) ^ k)) *
              ((2 * C) *
                ((∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
                    ∂(sphereLaw (N + 2))) *
                  (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                    Real.sqrt
                      ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
                      (1 / (2 : ℝ)))))) := by
  obtain ⟨Cp, hCp, hpoly⟩ :=
    exists_abs_eval_canonicalH2Polynomial_le k
  obtain ⟨q, C, hC, hqdeg, hangular⟩ :=
    exists_sphere_sqrt_polynomial_remainder_lintegral_le M
  refine ⟨q, Cp, C, hCp, hC, hqdeg, ?_⟩
  let n : ℕ := N + 2
  let σ : Measure (Fin n → ℝ) := sphereLaw n
  let γ : Measure (Fin n → ℝ) := gaussianPi n
  let ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => y ⬝ᵥ x
  let δ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    Real.sqrt (max (1 - (ρ x y) ^ 2) 0)
  let polyVal : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    MvPolynomial.eval
      (canonicalCoordinates (radialNorm x)
        (radialNorm y * ρ (normalizePi x) (normalizePi y))
        (radialNorm y * δ (normalizePi x) (normalizePi y)))
      (canonicalH2Polynomial (N := N + 1) (k := k)
        (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun θ φ =>
    ENNReal.ofReal
      (|f θ| * |f φ| * |δ θ φ - q.eval (ρ θ φ)|)
  let Ra : (Fin n → ℝ) → ℝ := fun x =>
    Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) / radialNorm x
  let Rb : (Fin n → ℝ) → ℝ := fun y =>
    Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k)
  let meanR : ℝ :=
    ∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))
  let I : ℝ := ∫ θ : Fin n → ℝ, |f θ| ^ 2 ∂σ
  let T : ℝ :=
    (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
      Real.sqrt ((2 / (n : ℝ)) ^ (4 * M))) ^ (1 / (2 : ℝ))
  let Ba : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      ((n : ℝ) ^ k * (2 / (n : ℝ)) +
        (n : ℝ) ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  let Bb : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      ((n : ℝ) ^ k * (4 * ((2 * k).factorial : ℝ)) + (n : ℝ) ^ k)
  have hGmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2) := by
    dsimp [G, δ, ρ]
    fun_prop
  have hGle :
      (∫⁻ θ, ∫⁻ φ, G θ φ ∂σ ∂σ) ≤
        ENNReal.ofReal (2 * C) * ENNReal.ofReal (I * T) := by
    simpa [G, δ, ρ, n, σ, I, T] using
      (hangular (n := N + 2) (by omega) f hfmeas hf)
  have hRameas : Measurable Ra := by
    dsimp [Ra]
    exact
      ((((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k).sqrt.div
        measurable_radialNorm)
  have hRbmeas : Measurable Rb := by
    dsimp [Rb]
    exact (((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k).sqrt
  have hRainv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = Ra x := by
    intro Q x
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ).transpose :=
      isCoIsometry_transpose hQ
    dsimp [Ra]
    rw [radialNorm_mulVec hQT]
  have hRbinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ y) = Rb y := by
    intro Q y
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ).transpose :=
      isCoIsometry_transpose hQ
    dsimp [Rb]
    rw [radialNorm_mulVec hQT]
  have hRanon : ∀ x, 0 ≤ Ra x := by
    intro x
    dsimp [Ra]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRbnon : ∀ y, 0 ≤ Rb y := by
    intro y
    dsimp [Rb]
    exact Real.sqrt_nonneg _
  have hRasq_eq (x : Fin n → ℝ) :
      Ra x ^ 2 =
        (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2 := by
    dsimp [Ra]
    rw [div_pow, Real.sq_sqrt]
    positivity
  have hRbsq_eq (y : Fin n → ℝ) :
      Rb y ^ 2 = (radialNorm y ^ 2 + (n : ℝ)) ^ k := by
    dsimp [Rb]
    rw [Real.sq_sqrt]
    positivity
  have hRasq : Integrable (fun x => Ra x ^ 2) γ := by
    have hbase := integrable_pow_sq_add_dim_div_radialNorm_sq
      (n := n) (k := k) hk (by dsimp [n]; omega)
    convert hbase using 1
    funext x
    exact hRasq_eq x
  have hRbsq : Integrable (fun y => Rb y ^ 2) γ := by
    have hbase := integrable_pow_sq_add_dim (n := n) (k := k)
    convert hbase using 1
    funext y
    exact hRbsq_eq y
  have hRale : (∫ x, Ra x ^ 2 ∂γ) ≤ Ba := by
    calc
      (∫ x, Ra x ^ 2 ∂γ) =
          ∫ x, (radialNorm x ^ 2 + (n : ℝ)) ^ k /
            radialNorm x ^ 2 ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              exact hRasq_eq x
      _ ≤ Ba := by
        simpa [Ba] using
          (integral_pow_sq_add_dim_div_radialNorm_sq_le
            (n := n) (k := k) hk (by dsimp [n]; omega))
  have hRble : (∫ y, Rb y ^ 2 ∂γ) ≤ Bb := by
    calc
      (∫ y, Rb y ^ 2 ∂γ) =
          ∫ y, (radialNorm y ^ 2 + (n : ℝ)) ^ k
            ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with y
              exact hRbsq_eq y
      _ ≤ Bb := by
        simpa [Bb] using integral_pow_sq_add_dim_le (n := n) (k := k) (by omega)
  have hBa : 0 ≤ Ba := by dsimp [Ba]; positivity
  have hBb : 0 ≤ Bb := by dsimp [Bb]; positivity
  have hfactor :=
    lintegral_prod_normalizePi_mul_asymmetricInvariantWeights_le
      (N := n) (G := G)
      (A := ENNReal.ofReal (2 * C) * ENNReal.ofReal (I * T))
      (Ra := Ra) (Rb := Rb) (Ba := Ba) (Bb := Bb)
      (by dsimp [n]; omega) hGmeas hGle hRameas hRbmeas hRainv hRbinv
      hRanon hRbnon hRasq hRbsq hBa hBb hRale hRble
  have hmeanR : 0 ≤ meanR := by
    dsimp [meanR]
    exact integral_nonneg (fun z => Real.sqrt_nonneg _)
  have hsource_le (x y : Fin n → ℝ) :
      |f (normalizePi x)| * |f (normalizePi y)| *
          (2 * meanR * |polyVal x y| / radialNorm x *
            |δ (normalizePi x) (normalizePi y) -
              q.eval (ρ (normalizePi x) (normalizePi y))|) ≤
        (2 * meanR * Cp) *
          (ENNReal.toReal (G (normalizePi x) (normalizePi y)) * Ra x * Rb y) := by
    by_cases hx : x = 0
    · subst x
      simp only [radialNorm, dotProduct_zero, Real.sqrt_zero, div_zero, zero_mul,
        mul_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hRanon 0)) (hRbnon y))
    have hrx : 0 < radialNorm x :=
      Real.sqrt_pos.2 (dotProduct_self_pos hx)
    have hbc :
        (radialNorm y * ρ (normalizePi x) (normalizePi y)) ^ 2 +
            (radialNorm y * δ (normalizePi x) (normalizePi y)) ^ 2 =
          radialNorm y ^ 2 := by
      by_cases hy : y = 0
      · subst y
        simp [ρ, δ, radialNorm]
      · have hux : normalizePi x ⬝ᵥ normalizePi x = 1 :=
          dotProduct_self_normalizePi hx
        have huy : normalizePi y ⬝ᵥ normalizePi y = 1 :=
          dotProduct_self_normalizePi hy
        have hρsq :
            (ρ (normalizePi x) (normalizePi y)) ^ 2 ≤ 1 := by
          dsimp [ρ]
          exact Gaussian.sq_dotProduct_le_one_of_unit huy hux
        have hδsq :
            (δ (normalizePi x) (normalizePi y)) ^ 2 =
              1 - (ρ (normalizePi x) (normalizePi y)) ^ 2 := by
          dsimp [δ]
          rw [Real.sq_sqrt (le_max_right _ _),
            max_eq_left (sub_nonneg.mpr hρsq)]
        rw [mul_pow, mul_pow, hδsq]
        ring
    have hPbound := hpoly (N + 1) (by omega)
      (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))
      (Fin.castSucc_ne_last (Fin.last N)).symm
      (radialNorm x)
      (radialNorm y * ρ (normalizePi x) (normalizePi y))
      (radialNorm y * δ (normalizePi x) (normalizePi y))
    rw [hbc] at hPbound
    have hdimCast : (((N + 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by
      norm_num [n, Nat.cast_add]
      ring
    rw [hdimCast] at hPbound
    have hdiv : |polyVal x y| / radialNorm x ≤
        (Cp * Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
          Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k)) /
          radialNorm x := by
      apply div_le_div_of_nonneg_right
      · simpa [polyVal] using hPbound
      · exact hrx.le
    have hcoeff : 0 ≤
        2 * meanR *
          (|f (normalizePi x)| * |f (normalizePi y)| *
            |δ (normalizePi x) (normalizePi y) -
              q.eval (ρ (normalizePi x) (normalizePi y))|) := by
      positivity
    have hGreal : ENNReal.toReal (G (normalizePi x) (normalizePi y)) =
        |f (normalizePi x)| * |f (normalizePi y)| *
          |δ (normalizePi x) (normalizePi y) -
            q.eval (ρ (normalizePi x) (normalizePi y))| := by
      dsimp [G]
      rw [ENNReal.toReal_ofReal]
      positivity
    calc
      |f (normalizePi x)| * |f (normalizePi y)| *
          (2 * meanR * |polyVal x y| / radialNorm x *
            |δ (normalizePi x) (normalizePi y) -
              q.eval (ρ (normalizePi x) (normalizePi y))|) =
        (2 * meanR *
          (|f (normalizePi x)| * |f (normalizePi y)| *
            |δ (normalizePi x) (normalizePi y) -
              q.eval (ρ (normalizePi x) (normalizePi y))|)) *
          (|polyVal x y| / radialNorm x) := by ring
      _ ≤ (2 * meanR *
          (|f (normalizePi x)| * |f (normalizePi y)| *
            |δ (normalizePi x) (normalizePi y) -
              q.eval (ρ (normalizePi x) (normalizePi y))|)) *
          ((Cp * Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
            Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k)) /
            radialNorm x) := mul_le_mul_of_nonneg_left hdiv hcoeff
      _ = (2 * meanR * Cp) *
          (ENNReal.toReal (G (normalizePi x) (normalizePi y)) * Ra x * Rb y) := by
        rw [hGreal]
        dsimp [Ra, Rb]
        field_simp [ne_of_gt hrx]
  let H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun x y =>
    G (normalizePi x) (normalizePi y) *
      ENNReal.ofReal (Ra x) * ENNReal.ofReal (Rb y)
  have hHmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => H z.1 z.2) := by
    exact (((hGmeas.comp
      ((measurable_normalizePi.comp measurable_fst).prodMk
        (measurable_normalizePi.comp measurable_snd))).mul
      (ENNReal.measurable_ofReal.comp (hRameas.comp measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (hRbmeas.comp measurable_snd)))
  have hscale_nonneg : 0 ≤ 2 * meanR * Cp := by positivity
  have hHreal (x y : Fin n → ℝ) :
      ENNReal.ofReal
          (ENNReal.toReal (G (normalizePi x) (normalizePi y)) * Ra x * Rb y) =
        H x y := by
    dsimp [H]
    rw [ENNReal.ofReal_mul
        (mul_nonneg ENNReal.toReal_nonneg (hRanon x)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (by dsimp [G]; simp)]
  have hscale :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (2 * meanR * Cp) * H x y ∂γ ∂γ) =
        ENNReal.ofReal (2 * meanR * Cp) * ∫⁻ x, ∫⁻ y, H x y ∂γ ∂γ := by
    exact lintegral_prod_const_mul γ γ _ H hHmeas
  calc
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f (normalizePi x)| * |f (normalizePi y)| *
            (2 * meanR * |polyVal x y| / radialNorm x *
              |δ (normalizePi x) (normalizePi y) -
                q.eval (ρ (normalizePi x) (normalizePi y))|)) ∂γ ∂γ ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (2 * meanR * Cp) * H x y ∂γ ∂γ := by
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro y
        change ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              (2 * meanR * |polyVal x y| / radialNorm x *
                |δ (normalizePi x) (normalizePi y) -
                  q.eval (ρ (normalizePi x) (normalizePi y))|)) ≤
          ENNReal.ofReal (2 * meanR * Cp) * H x y
        rw [← hHreal, ← ENNReal.ofReal_mul hscale_nonneg]
        exact ENNReal.ofReal_le_ofReal (hsource_le x y)
    _ = ENNReal.ofReal (2 * meanR * Cp) *
        ∫⁻ x, ∫⁻ y, H x y ∂γ ∂γ := hscale
    _ ≤ ENNReal.ofReal (2 * meanR * Cp) *
        (ENNReal.ofReal (Real.sqrt Ba) * ENNReal.ofReal (Real.sqrt Bb) *
          (ENNReal.ofReal (2 * C) * ENNReal.ofReal (I * T))) := by
      gcongr
    _ = ENNReal.ofReal
        ((2 * meanR * Cp) *
          (Real.sqrt Ba * Real.sqrt Bb * ((2 * C) * (I * T)))) := by
      rw [ENNReal.ofReal_mul hscale_nonneg,
        ENNReal.ofReal_mul
          (mul_nonneg (Real.sqrt_nonneg Ba) (Real.sqrt_nonneg Bb)),
        ENNReal.ofReal_mul (Real.sqrt_nonneg Ba),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C)]
    _ = _ := by
      simp only [meanR, Ba, Bb, I, T, n, σ]

/-- With `M = k + 2`, the explicit bound of `exists_canonicalH2_sqrt_remainder_lintegral_le` is
at most `4 Cp C √(Da Db) E · I / (N + 2)²`: the mean-radius factor and the two radial square
moments combine at scale `(N + 2)^k`, and the angular remainder supplies `(N + 2)^(-k-2)`. -/
lemma canonicalH2_explicit_remainder_le_nsq
    {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {Cp C I : ℝ} (hCp : 0 ≤ Cp) (hC : 0 ≤ C) (hI : 0 ≤ I) :
    let n : ℝ := ((N + 2 : ℕ) : ℝ)
    let meanR : ℝ :=
      ∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))
    let Da : ℝ := (2 : ℝ) ^ (k - 1) *
      (2 + 4 * ((2 * k - 2).factorial : ℝ))
    let Db : ℝ := (2 : ℝ) ^ (k - 1) *
      (4 * ((2 * k).factorial : ℝ) + 1)
    let E : ℝ :=
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
        (2 : ℝ) ^ (k + 2)
    let Ba : ℝ := (2 : ℝ) ^ (k - 1) *
      (n ^ k * (2 / n) +
        n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
    let Bb : ℝ := (2 : ℝ) ^ (k - 1) *
      (n ^ k * (4 * ((2 * k).factorial : ℝ)) + n ^ k)
    let T : ℝ :=
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
        Real.sqrt ((2 / n) ^ (4 * (k + 2)))) ^ (1 / (2 : ℝ))
    (2 * meanR * Cp) *
        (Real.sqrt Ba * Real.sqrt Bb * ((2 * C) * (I * T))) ≤
      (4 * Cp * C * Real.sqrt (Da * Db) * E) * I / n ^ 2 := by
  dsimp only
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  let meanR : ℝ :=
    ∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))
  let Da : ℝ := (2 : ℝ) ^ (k - 1) *
    (2 + 4 * ((2 * k - 2).factorial : ℝ))
  let Db : ℝ := (2 : ℝ) ^ (k - 1) *
    (4 * ((2 * k).factorial : ℝ) + 1)
  let E : ℝ :=
    (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
      (2 : ℝ) ^ (k + 2)
  let Ba : ℝ := (2 : ℝ) ^ (k - 1) *
    (n ^ k * (2 / n) +
      n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  let Bb : ℝ := (2 : ℝ) ^ (k - 1) *
    (n ^ k * (4 * ((2 * k).factorial : ℝ)) + n ^ k)
  let T : ℝ :=
    (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
      Real.sqrt ((2 / n) ^ (4 * (k + 2)))) ^ (1 / (2 : ℝ))
  change (2 * meanR * Cp) *
      (Real.sqrt Ba * Real.sqrt Bb * ((2 * C) * (I * T))) ≤
    (4 * Cp * C * Real.sqrt (Da * Db) * E) * I / n ^ 2
  have hn : 0 < n := by dsimp [n]; positivity
  have hDa : 0 ≤ Da := by dsimp [Da]; positivity
  have hDb : 0 ≤ Db := by dsimp [Db]; positivity
  have hBa : 0 ≤ Ba := by dsimp [Ba]; positivity
  have hBb : 0 ≤ Bb := by dsimp [Bb]; positivity
  have hmean : 0 ≤ meanR := by
    dsimp [meanR]
    exact integral_nonneg (fun z => Real.sqrt_nonneg _)
  have hradSqInt : Integrable
      (fun z : Fin (N + 1) → ℝ => radialNorm z ^ 2)
      (gaussianPi (N + 1)) := integrable_radialNorm_pow_gaussianPi
  have hradMem : MemLp (radialNorm : (Fin (N + 1) → ℝ) → ℝ) 2
      (gaussianPi (N + 1)) :=
    (memLp_two_iff_integrable_sq measurable_radialNorm.aestronglyMeasurable).2
      hradSqInt
  have hmeanSqBase : meanR ^ 2 ≤ ((N + 1 : ℕ) : ℝ) := by
    have hvar := ProbabilityTheory.variance_nonneg
      (X := (radialNorm : (Fin (N + 1) → ℝ) → ℝ))
      (μ := gaussianPi (N + 1))
    rw [ProbabilityTheory.variance_eq_sub hradMem] at hvar
    have hvar' :
        0 ≤ (∫ z : Fin (N + 1) → ℝ, radialNorm z ^ 2
              ∂(gaussianPi (N + 1))) - meanR ^ 2 := by
      simpa [Pi.pow_apply, meanR] using hvar
    rw [integral_radialNorm_sq_gaussianPi_eq_nat] at hvar'
    linarith
  have hmeanSq : meanR ^ 2 ≤ n := by
    have hcast : (((N + 1 : ℕ) : ℝ)) ≤ n := by
      dsimp [n]
      norm_num [Nat.cast_add]
    exact hmeanSqBase.trans hcast
  have hBaEq : Ba = Da * n ^ (k - 1) := by
    have hpow : n ^ k = n ^ (k - 1) * n := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    dsimp [Ba, Da]
    rw [hpow]
    field_simp
  have hBbEq : Bb = Db * n ^ k := by
    dsimp [Bb, Db]
    ring
  have hradSq :
      (meanR * Real.sqrt Ba * Real.sqrt Bb) ^ 2 ≤
        (Real.sqrt (Da * Db) * n ^ k) ^ 2 := by
    calc
      (meanR * Real.sqrt Ba * Real.sqrt Bb) ^ 2 =
          meanR ^ 2 * Ba * Bb := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hBa, Real.sq_sqrt hBb]
      _ ≤ n * Ba * Bb := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmeanSq hBa) hBb
      _ = Da * Db * n ^ (2 * k) := by
        have hpred : n ^ (k - 1) * n = n ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        rw [hBaEq, hBbEq]
        calc
          n * (Da * n ^ (k - 1)) * (Db * n ^ k) =
              Da * Db * ((n ^ (k - 1) * n) * n ^ k) := by ring
          _ = Da * Db * (n ^ k * n ^ k) := by rw [hpred]
          _ = Da * Db * n ^ (2 * k) := by
            rw [← pow_add]
            congr 2
            omega
      _ = (Real.sqrt (Da * Db) * n ^ k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hDa hDb)]
        rw [← pow_mul]
        congr 2
        omega
  have hrad :
      meanR * Real.sqrt Ba * Real.sqrt Bb ≤
        Real.sqrt (Da * Db) * n ^ k := by
    have hleft : 0 ≤ meanR * Real.sqrt Ba * Real.sqrt Bb := by positivity
    have hright : 0 ≤ Real.sqrt (Da * Db) * n ^ k := by positivity
    nlinarith
  have hT : T = E / n ^ (k + 2) := by
    dsimp [T, E]
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
    have ha :
        Real.sqrt (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) =
          (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^
            (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
    have hb :
        Real.sqrt (Real.sqrt ((2 / n) ^ (4 * (k + 2)))) =
          (2 : ℝ) ^ (k + 2) / n ^ (k + 2) := by
      rw [show Real.sqrt ((2 / n) ^ (4 * (k + 2))) =
          (2 / n) ^ (2 * (k + 2)) by
        have hpow' : 4 * (k + 2) = (2 * (k + 2)) * 2 := by omega
        rw [hpow', pow_mul]
        apply Real.sqrt_sq
        positivity]
      have hpow' : 2 * (k + 2) = (k + 2) * 2 := by omega
      rw [hpow', pow_mul]
      rw [Real.sqrt_sq (by positivity)]
      rw [div_pow]
    rw [ha, hb]
    ring
  rw [hT]
  calc
    (2 * meanR * Cp) *
        (Real.sqrt Ba * Real.sqrt Bb *
          (2 * C * (I * (E / n ^ (k + 2))))) =
      (4 * Cp * C * I) *
        (meanR * Real.sqrt Ba * Real.sqrt Bb) *
          (E / n ^ (k + 2)) := by ring
    _ ≤ (4 * Cp * C * I) *
        (Real.sqrt (Da * Db) * n ^ k) *
          (E / n ^ (k + 2)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrad (by positivity)) (by positivity)
    _ = (4 * Cp * C * Real.sqrt (Da * Db) * E) * I / n ^ 2 := by
      have hpow : n ^ (k + 2) = n ^ k * n ^ 2 := by rw [pow_add]
      rw [hpow]
      field_simp

/-- The canonical `h₂` polynomial times the square-root Taylor remainder, at `M = k + 2`: for
`N > 0` with `16(k + 2) ≤ N + 1` and measurable `f ∈ L²(σ)`, there are `q` of degree at most
`2(k + 2) + 2` and `K > 0` with source integral at most `K ‖f‖²_{L²(σ)} / (N + 2)²`. -/
theorem exists_canonicalH2_sqrt_remainder_lintegral_le_nsq
    {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    (hdim : 16 * (k + 2) ≤ N + 1)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hfmeas : Measurable f) (hf : MemLp f 2 (sphereLaw (N + 2))) :
    ∃ q : Polynomial ℝ, ∃ K : ℝ,
      0 < K ∧ q.natDegree ≤ 2 * (k + 2) + 2 ∧
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              (2 * (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
                |MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x)
                    (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                    (radialNorm y * Real.sqrt (max
                      (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                  (canonicalH2Polynomial (N := N + 1) (k := k)
                    (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))| /
                  radialNorm x *
                |Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0) -
                  q.eval (normalizePi y ⬝ᵥ normalizePi x)|))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          (K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
            ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨q, Cp, C, hCp, hC, hqdeg, hsource⟩ :=
    exists_canonicalH2_sqrt_remainder_lintegral_le
      hN hk (by omega : 2 ≤ k + 2) hdim f hfmeas hf
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  let meanR : ℝ :=
    ∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))
  let I : ℝ :=
    ∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2 ∂(sphereLaw (N + 2))
  let Da : ℝ := (2 : ℝ) ^ (k - 1) *
    (2 + 4 * ((2 * k - 2).factorial : ℝ))
  let Db : ℝ := (2 : ℝ) ^ (k - 1) *
    (4 * ((2 * k).factorial : ℝ) + 1)
  let E : ℝ :=
    (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
      (2 : ℝ) ^ (k + 2)
  let Ba : ℝ := (2 : ℝ) ^ (k - 1) *
    (n ^ k * (2 / n) +
      n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  let Bb : ℝ := (2 : ℝ) ^ (k - 1) *
    (n ^ k * (4 * ((2 * k).factorial : ℝ)) + n ^ k)
  let T : ℝ :=
    (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
      Real.sqrt ((2 / n) ^ (4 * (k + 2)))) ^ (1 / (2 : ℝ))
  let K0 : ℝ := 4 * Cp * C * Real.sqrt (Da * Db) * E
  let K : ℝ := K0 + 1
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun θ => sq_nonneg _)
  have hDa : 0 ≤ Da := by dsimp [Da]; positivity
  have hDb : 0 ≤ Db := by dsimp [Db]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨q, K, hK, hqdeg, ?_⟩
  calc
    _ ≤ ENNReal.ofReal
        ((2 * meanR * Cp) *
          (Real.sqrt Ba * Real.sqrt Bb * ((2 * C) * (I * T)))) := hsource
    _ ≤ ENNReal.ofReal (K * I / n ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have hend :
          (2 * meanR * Cp) *
              (Real.sqrt Ba * Real.sqrt Bb * ((2 * C) * (I * T))) ≤
            K0 * I / n ^ 2 := by
        exact canonicalH2_explicit_remainder_le_nsq hN hk hCp.le hC hI
      calc
        _ ≤ K0 * I / n ^ 2 := hend
        _ ≤ K * I / n ^ 2 := by
          have hK0K : K0 ≤ K := by dsimp [K]; linarith
          gcongr
    _ = _ := by rfl

end

end UniqueGames.EldanMoshkovitz
