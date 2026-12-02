import UniqueGames.EldanMoshkovitz.H1.RadialMoment
import UniqueGames.EldanMoshkovitz.H1.QuadraticDecomposition
import UniqueGames.EldanMoshkovitz.GaussianPairNondegeneracy
import UniqueGames.EldanMoshkovitz.Taylor.SphereSingular
import UniqueGames.EldanMoshkovitz.Slab.RadialFactorization
import Mathlib.Probability.Moments.Variance

/-!
# Source-integrated remainder for the canonical `h₁` term

In the `h₁` term of Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique Games To
Boolean Unique Games*), the factor `δ⁻¹ = (1 - ρ²)^{-1/2}` in the angle `ρ` between two Gaussian
sources `x, y` is replaced by a polynomial `q(ρ)`. This file bounds the resulting error,
integrated against `|f(x/‖x‖)| |f(y/‖y‖)|` over two independent Gaussians in `ℝ^(N+2)`.

The integrand separates into an angular quadratic form in `x/‖x‖, y/‖y‖` times the same
rotation-invariant radial weight in each source; `lintegral_prod_normalizePi_mul_invariantWeight_le`
performs this factorization and applies Cauchy–Schwarz to the radial factor. The main result,
`exists_canonicalH1_polynomialized_remainder_lintegral_le_nsq`, gives a polynomial of degree at
most `5k + 4` in `(‖x‖, ‖y‖, ρ)` approximating the `h₁` integrand with error
`O_k(‖f‖²_{L²(σ)} / (N + 2)²)`. The file also proves a variant
(`exists_canonicalH1_invSqrt_remainder_lintegral_le_nsq`) that bounds the whole canonical
polynomial times `|δ⁻¹ - p(ρ)|`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- A constant `c : ℝ≥0∞` factors out of an iterated lower integral:
`∫⁻ x, ∫⁻ y, c * F x y = c * ∫⁻ x, ∫⁻ y, F x y` for jointly measurable `F`. -/
lemma lintegral_prod_const_mul
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (c : ℝ≥0∞) (F : α → β → ℝ≥0∞)
    (hF : Measurable (fun z : α × β => F z.1 z.2)) :
    (∫⁻ x, ∫⁻ y, c * F x y ∂ν ∂μ) =
      c * ∫⁻ x, ∫⁻ y, F x y ∂ν ∂μ := by
  have hinner (x : α) :
      (∫⁻ y, c * F x y ∂ν) = c * ∫⁻ y, F x y ∂ν :=
    lintegral_const_mul _
      (hF.comp (show Measurable (fun y : β => (x, y)) from
        measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  exact lintegral_const_mul _ hF.lintegral_prod_right'

/-- Scalar bound for the two angular Taylor-remainder terms: both are `O_M((N + 2)^(-M))`. The
first uses `2/(N + 1) ≤ 4/(N + 2)`; the second simplifies the nested square root exactly. -/
lemma invSqrt_remainder_scalar_le
    {N M : ℕ} (hN : 0 < N) :
    (2 / ((N + 1 : ℕ) : ℝ)) ^ M *
          (4 * ((2 * M).factorial : ℝ)) +
        (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
          Real.sqrt ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
            (1 / (2 : ℝ)) ≤
      (4 : ℝ) ^ M / ((N + 2 : ℕ) : ℝ) ^ M *
          (4 * ((2 * M).factorial : ℝ)) +
        (Real.sqrt (4 * ((8 * M).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          ((2 : ℝ) ^ M / ((N + 2 : ℕ) : ℝ) ^ M) := by
  have hnpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  have hmpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hratio :
      2 / ((N + 1 : ℕ) : ℝ) ≤ 4 / ((N + 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hmpos hnpos]
    norm_num [Nat.cast_add]
    norm_cast
    omega
  have hfirst :
      (2 / ((N + 1 : ℕ) : ℝ)) ^ M ≤
        (4 : ℝ) ^ M / ((N + 2 : ℕ) : ℝ) ^ M := by
    calc
      _ ≤ (4 / ((N + 2 : ℕ) : ℝ)) ^ M :=
        pow_le_pow_left₀ (by positivity) hratio M
      _ = _ := by rw [div_pow]
  have hhalf :
      (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
          Real.sqrt ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
            (1 / (2 : ℝ)) =
        (Real.sqrt (4 * ((8 * M).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          ((2 : ℝ) ^ M / ((N + 2 : ℕ) : ℝ) ^ M) := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
    have ha :
        Real.sqrt (Real.sqrt (4 * ((8 * M).factorial : ℝ))) =
          (Real.sqrt (4 * ((8 * M).factorial : ℝ))) ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
    have hb :
        Real.sqrt (Real.sqrt ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) =
          (2 : ℝ) ^ M / ((N + 2 : ℕ) : ℝ) ^ M := by
      rw [show Real.sqrt ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M)) =
          (2 / ((N + 2 : ℕ) : ℝ)) ^ (2 * M) by
        have hpow' : 4 * M = (2 * M) * 2 := by omega
        rw [hpow', pow_mul]
        apply Real.sqrt_sq
        positivity]
      have hpow' : 2 * M = M * 2 := by omega
      rw [hpow', pow_mul]
      rw [Real.sqrt_sq (by positivity)]
      rw [div_pow]
    rw [ha, hb]
  rw [hhalf]
  gcongr

/-- The factor `N` in front of the `h₁` term, times the squared radial moment bound of
`integral_pow_sq_add_dim_div_radialNorm_sq_le`, is at most `2^(k-1) (2 + 4 (2k-2)!) (N + 2)^k`. -/
lemma canonicalH1_radial_prefactor_le
    {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k) :
    (N : ℝ) *
        ((2 : ℝ) ^ (k - 1) *
          (((N + 2 : ℕ) : ℝ) ^ k * (2 / ((N + 2 : ℕ) : ℝ)) +
            ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
              (4 * ((2 * k - 2).factorial : ℝ)))) ≤
      ((2 : ℝ) ^ (k - 1) *
        (2 + 4 * ((2 * k - 2).factorial : ℝ))) *
        ((N + 2 : ℕ) : ℝ) ^ k := by
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hNk : (N : ℝ) ≤ n := by
    dsimp [n]
    norm_num [Nat.cast_add]
  have hpow : n ^ k = n ^ (k - 1) * n := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  have hrad :
      n ^ k * (2 / n) +
          n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)) =
        n ^ (k - 1) * (2 + 4 * ((2 * k - 2).factorial : ℝ)) := by
    rw [hpow]
    field_simp
  rw [show ((N + 2 : ℕ) : ℝ) = n by rfl, hrad]
  have hcoef : 0 ≤
      (2 : ℝ) ^ (k - 1) *
        (2 + 4 * ((2 * k - 2).factorial : ℝ)) * n ^ (k - 1) := by
    positivity
  calc
    (N : ℝ) *
        ((2 : ℝ) ^ (k - 1) *
          (n ^ (k - 1) * (2 + 4 * ((2 * k - 2).factorial : ℝ)))) =
      ((2 : ℝ) ^ (k - 1) *
        (2 + 4 * ((2 * k - 2).factorial : ℝ)) * n ^ (k - 1)) *
          (N : ℝ) := by ring
    _ ≤ ((2 : ℝ) ^ (k - 1) *
        (2 + 4 * ((2 * k - 2).factorial : ℝ)) * n ^ (k - 1)) * n :=
      mul_le_mul_of_nonneg_left hNk hcoef
    _ = ((2 : ℝ) ^ (k - 1) *
        (2 + 4 * ((2 * k - 2).factorial : ℝ))) * n ^ k := by
      rw [hpow]
      ring

/-- Let `G ≥ 0` be integrable on the product of two uniform sphere laws with integral at most
`A`, and let `R ≥ 0` be a rotation-invariant weight with `∫ R² dγ ≤ B`. Then
`∫⁻∫⁻ G(x/‖x‖, y/‖y‖) R(x) R(y) dγ(x) dγ(y) ≤ B · A`. The proof factors the integral as
`(∫ R dγ)² · ∫∫ G dσ dσ` and uses `(∫ R)² ≤ ∫ R²`. -/
theorem lintegral_prod_normalizePi_mul_invariantWeight_le
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (hGnonneg : ∀ x y, 0 ≤ G x y)
    {R : (Fin N → ℝ) → ℝ}
    (hR : Measurable R)
    (hRinv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = R x)
    (hRnonneg : ∀ x, 0 ≤ R x)
    (hRsq : Integrable (fun x => R x ^ 2) (gaussianPi N))
    {A B : ℝ} (hB : 0 ≤ B)
    (hGle : (∫ z, G z.1 z.2 ∂((sphereLaw N).prod (sphereLaw N))) ≤ A)
    (hRle : (∫ x, R x ^ 2 ∂(gaussianPi N)) ≤ B) :
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (G (normalizePi x) (normalizePi y) * R x * R y)
        ∂(gaussianPi N) ∂(gaussianPi N) ≤
      ENNReal.ofReal (B * A) := by
  let γ : Measure (Fin N → ℝ) := gaussianPi N
  let σ : Measure (Fin N → ℝ) := sphereLaw N
  let GE : (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞ :=
    fun x y => ENNReal.ofReal (G x y)
  let RE : (Fin N → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (R x)
  have hGE : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => GE p.1 p.2) := by
    exact ENNReal.measurable_ofReal.comp hG
  have hRE : Measurable RE := ENNReal.measurable_ofReal.comp hR
  have hREinv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      RE ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = RE x := by
    intro Q x
    simp only [RE]
    rw [hRinv Q x]
  have hfactor := lintegral_prod_normalizePi_mul_invariantWeights_eq
    (N := N) hN (G := GE) hGE (Ra := RE) (Rb := RE)
    hRE hRE hREinv hREinv
  have hRmem : MemLp R 2 γ :=
    (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).2
      (by simpa [γ] using hRsq)
  have hRint : Integrable R γ :=
    hRmem.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmean :
      (∫ x, R x ∂γ) ^ 2 ≤ ∫ x, R x ^ 2 ∂γ := by
    have hvar := ProbabilityTheory.variance_nonneg (X := R) (μ := γ)
    rw [ProbabilityTheory.variance_eq_sub hRmem] at hvar
    have hvar' :
        0 ≤ (∫ x, R x ^ 2 ∂γ) - (∫ x, R x ∂γ) ^ 2 := by
      simpa [Pi.pow_apply] using hvar
    linarith
  have hRmean_nonneg : 0 ≤ ∫ x, R x ∂γ :=
    integral_nonneg (fun x => hRnonneg x)
  have hGmean_nonneg :
      0 ≤ ∫ z, G z.1 z.2 ∂(σ.prod σ) :=
    integral_nonneg (fun z => hGnonneg z.1 z.2)
  have hRE_of :
      (∫⁻ x, RE x ∂γ) = ENNReal.ofReal (∫ x, R x ∂γ) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hRint
      (ae_of_all _ hRnonneg)
  have hGE_of :
      (∫⁻ x, ∫⁻ y, GE x y ∂σ ∂σ) =
        ENNReal.ofReal (∫ z, G z.1 z.2 ∂(σ.prod σ)) := by
    have hprod :
        (∫⁻ z, ENNReal.ofReal (G z.1 z.2) ∂(σ.prod σ)) =
          ENNReal.ofReal (∫ z, G z.1 z.2 ∂(σ.prod σ)) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hGint
        (ae_of_all _ (fun z => hGnonneg z.1 z.2))
    rw [← hprod]
    exact (MeasureTheory.lintegral_prod
      (f := fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal (G z.1 z.2)) hGE.aemeasurable).symm
  have hsource :
      (∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (G (normalizePi x) (normalizePi y) * R x * R y)
          ∂γ ∂γ) =
        ENNReal.ofReal
          (((∫ x, R x ∂γ) ^ 2) *
            ∫ z, G z.1 z.2 ∂(σ.prod σ)) := by
    calc
      (∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (G (normalizePi x) (normalizePi y) * R x * R y)
          ∂γ ∂γ) =
        ∫⁻ x, ∫⁻ y,
          GE (normalizePi x) (normalizePi y) * RE x * RE y ∂γ ∂γ := by
            apply lintegral_congr
            intro x
            apply lintegral_congr
            intro y
            simp only [GE, RE]
            rw [ENNReal.ofReal_mul
                (mul_nonneg (hGnonneg _ _) (hRnonneg _)),
              ENNReal.ofReal_mul (hGnonneg _ _)]
      _ = (∫⁻ x, RE x ∂γ) * (∫⁻ y, RE y ∂γ) *
          ∫⁻ θ, ∫⁻ φ, GE θ φ ∂σ ∂σ := by
            simpa [γ, σ] using hfactor
      _ = ENNReal.ofReal (∫ x, R x ∂γ) *
          ENNReal.ofReal (∫ x, R x ∂γ) *
          ENNReal.ofReal (∫ z, G z.1 z.2 ∂(σ.prod σ)) := by
            rw [hRE_of, hGE_of]
      _ = ENNReal.ofReal
          (((∫ x, R x ∂γ) ^ 2) *
            ∫ z, G z.1 z.2 ∂(σ.prod σ)) := by
            rw [← ENNReal.ofReal_mul hRmean_nonneg,
              ← ENNReal.ofReal_mul (mul_nonneg hRmean_nonneg hRmean_nonneg)]
            congr 1
            ring
  rw [show gaussianPi N = γ by rfl, hsource]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∫ x, R x ∂γ) ^ 2 * ∫ z, G z.1 z.2 ∂(σ.prod σ) ≤
        (∫ x, R x ^ 2 ∂γ) * ∫ z, G z.1 z.2 ∂(σ.prod σ) := by
      exact mul_le_mul_of_nonneg_right hmean hGmean_nonneg
    _ ≤ B * A := by
      exact mul_le_mul hRle hGle hGmean_nonneg hB

/-- Pointwise error of replacing `δ⁻¹` by `q(ρ)`, uniformly in the dimension. There is `Cp > 0`
such that for every `N > 0` the split `Pe + δ · Po` of
`exists_canonicalH1_quadratic_sqrt_decomposition_degree_le` satisfies, for every polynomial `q`
and `ρ² < 1` with `δ = (1 - ρ²)^{1/2}`,
`|δ⁻¹ · canonicalH1Polynomial (a, bρ, bδ) - (q(ρ) · Pe + Po)(a, b, ρ)|
  ≤ Cp ((a² + N + 2)^k)^{1/2} ((b² + N + 2)^k)^{1/2} |δ⁻¹ - q(ρ)|`.
The error is `(δ⁻¹ - q(ρ)) · Pe`, and `Pe` is bounded by averaging the evaluations at `δ` and
`-δ`, each bounded by `exists_abs_eval_canonicalH1Polynomial_le`. -/
theorem exists_canonicalH1_polynomialized_pointwise_error_le (k : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (N : ℕ), 0 < N →
      ∃ pe po : MvPolynomial (Fin 3) ℝ,
        pe.totalDegree ≤ 3 * k ∧
        (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) ∧
        ∀ (q : Polynomial ℝ) (a b ρ : ℝ), ρ ^ 2 < 1 →
          let δ := Real.sqrt (max (1 - ρ ^ 2) 0)
          |δ⁻¹ * MvPolynomial.eval
                (canonicalCoordinates a (b * ρ) (b * δ))
                (canonicalH1Polynomial (N := N) (k := k)) -
              MvPolynomial.eval (canonicalCoordinates a b ρ)
                (inverseSqrtPolynomializedPart pe po q)| ≤
            Cp * Real.sqrt ((a ^ 2 + (N + 2 : ℕ)) ^ k) *
                Real.sqrt ((b ^ 2 + (N + 2 : ℕ)) ^ k) *
              |δ⁻¹ - q.eval ρ| := by
  obtain ⟨Cp, hCp, hpoly⟩ := exists_abs_eval_canonicalH1Polynomial_le k
  refine ⟨Cp, hCp, ?_⟩
  intro N hN
  obtain ⟨pe, po, hdecomp, hpe, hpo⟩ :=
    exists_canonicalH1_quadratic_sqrt_decomposition_degree_le (N := N) (k := k)
  refine ⟨pe, po, hpe, hpo, ?_⟩
  intro q a b ρ hρ
  let δ : ℝ := Real.sqrt (max (1 - ρ ^ 2) 0)
  change
    |δ⁻¹ * MvPolynomial.eval
          (canonicalCoordinates a (b * ρ) (b * δ))
          (canonicalH1Polynomial (N := N) (k := k)) -
        MvPolynomial.eval (canonicalCoordinates a b ρ)
          (inverseSqrtPolynomializedPart pe po q)| ≤
      Cp * Real.sqrt ((a ^ 2 + (N + 2 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 2 : ℕ)) ^ k) *
        |δ⁻¹ - q.eval ρ|
  have hbase : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ
  have hmax : max (1 - ρ ^ 2) 0 = 1 - ρ ^ 2 := max_eq_left hbase.le
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by simpa [hmax] using hbase)
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  have hδsq : δ ^ 2 = 1 - ρ ^ 2 := by
    dsimp [δ]
    rw [hmax, Real.sq_sqrt hbase.le]
  let evalPe : ℝ := MvPolynomial.eval (canonicalCoordinates a b ρ) pe
  let evalPo : ℝ := MvPolynomial.eval (canonicalCoordinates a b ρ) po
  let evalPlus : ℝ :=
    MvPolynomial.eval
      (canonicalCoordinates a (b * ρ) (b * δ))
      (canonicalH1Polynomial (N := N) (k := k))
  let evalMinus : ℝ :=
    MvPolynomial.eval
      (canonicalCoordinates a (b * ρ) (b * (-δ)))
      (canonicalH1Polynomial (N := N) (k := k))
  have hplus : evalPlus = evalPe + δ * evalPo :=
    hdecomp a b ρ δ hδsq
  have hminus : evalMinus = evalPe - δ * evalPo := by
    have h := hdecomp a b ρ (-δ) (by simpa using hδsq)
    change
      MvPolynomial.eval
          (canonicalCoordinates a (b * ρ) (b * (-δ)))
          (canonicalH1Polynomial (N := N) (k := k)) =
        MvPolynomial.eval (canonicalCoordinates a b ρ) pe -
          δ * MvPolynomial.eval (canonicalCoordinates a b ρ) po
    rw [h]
    ring
  have hreflect : evalPe = (evalPlus + evalMinus) / 2 := by
    rw [hplus, hminus]
    ring
  have hnorm : (b * ρ) ^ 2 + (b * δ) ^ 2 = b ^ 2 := by
    rw [mul_pow, mul_pow, hδsq]
    ring
  let B : ℝ :=
    Cp * Real.sqrt ((a ^ 2 + (N + 2 : ℕ)) ^ k) *
      Real.sqrt ((b ^ 2 + (N + 2 : ℕ)) ^ k)
  have hplusBound : |evalPlus| ≤ B := by
    simpa [evalPlus, B, hnorm] using hpoly N hN a (b * ρ) (b * δ)
  have hminusBound : |evalMinus| ≤ B := by
    simpa [evalMinus, B, hnorm] using hpoly N hN a (b * ρ) (b * (-δ))
  have heven : |evalPe| ≤ B := by
    rw [hreflect, abs_div]
    have htwo : |(2 : ℝ)| = 2 := by norm_num
    rw [htwo]
    calc
      |evalPlus + evalMinus| / 2 ≤ (|evalPlus| + |evalMinus|) / 2 := by
        gcongr
        exact abs_add_le evalPlus evalMinus
      _ ≤ (B + B) / 2 := by gcongr
      _ = B := by ring
  have herr :
      δ⁻¹ * evalPlus - (q.eval ρ * evalPe + evalPo) =
        (δ⁻¹ - q.eval ρ) * evalPe := by
    rw [hplus]
    field_simp
    ring
  rw [show MvPolynomial.eval
      (canonicalCoordinates a (b * ρ) (b * δ))
      (canonicalH1Polynomial (N := N) (k := k)) = evalPlus by rfl,
    eval_inverseSqrtPolynomializedPart,
    show MvPolynomial.eval (canonicalCoordinates a b ρ) pe = evalPe by rfl,
    show MvPolynomial.eval (canonicalCoordinates a b ρ) po = evalPo by rfl,
    herr, abs_mul]
  calc
    |δ⁻¹ - q.eval ρ| * |evalPe| ≤ |δ⁻¹ - q.eval ρ| * B := by
      gcongr
    _ = Cp * Real.sqrt ((a ^ 2 + (N + 2 : ℕ)) ^ k) *
          Real.sqrt ((b ^ 2 + (N + 2 : ℕ)) ^ k) *
        |δ⁻¹ - q.eval ρ| := by
      dsimp [B]
      ring

/-- Integrated error of replacing `δ⁻¹` by `q(ρ)` at Taylor order `M ≥ 2`. There are a
polynomial `q` of degree at most `2M` and constants `Cp, C` such that for `N > 0` with
`16M ≤ N + 1`, and `f` measurable and in `L²` of the sphere, the integral over two independent
Gaussians of `|f(x/‖x‖)| |f(y/‖y‖)| · N · |δ⁻¹ · canonicalH1Polynomial − (q(ρ) Pe + Po)| /
(‖x‖‖y‖)` is bounded by the explicit product of the radial moment, `‖f‖²_{L²(σ)}` and the
angular Taylor remainder. The two inverse radii stay outside the polynomial, and the sources
with `ρ² = 1` form a Gaussian null set. -/
theorem exists_canonicalH1_polynomialized_remainder_lintegral_le
    (k M : ℕ) (hk : 1 ≤ k) (hM : 2 ≤ M) :
    ∃ q : Polynomial ℝ, ∃ Cp C : ℝ,
      0 < Cp ∧ 0 ≤ C ∧ q.natDegree ≤ 2 * M ∧
      ∀ {N : ℕ}, 0 < N → 16 * M ≤ N + 1 →
      ∃ pe po : MvPolynomial (Fin 3) ℝ,
      pe.totalDegree ≤ 3 * k ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              ((N : ℝ) *
                |(Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ *
                    MvPolynomial.eval
                      (canonicalCoordinates (radialNorm x)
                        (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                        (radialNorm y * Real.sqrt (max
                          (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                      (canonicalH1Polynomial (N := N) (k := k)) -
                  MvPolynomial.eval
                    (canonicalCoordinates (radialNorm x) (radialNorm y)
                      (normalizePi y ⬝ᵥ normalizePi x))
                    (inverseSqrtPolynomializedPart pe po q)| /
                  (radialNorm x * radialNorm y)))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          (((N : ℝ) * Cp) *
            ((2 : ℝ) ^ (k - 1) *
              (((N + 2 : ℕ) : ℝ) ^ k *
                  (2 / ((N + 2 : ℕ) : ℝ)) +
                ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
                  (4 * ((2 * k - 2).factorial : ℝ))) *
              ((∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
                  ∂(sphereLaw (N + 2))) *
                (C *
                  ((2 / ((N + 1 : ℕ) : ℝ)) ^ M *
                      (4 * ((2 * M).factorial : ℝ)) +
                    (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                      Real.sqrt
                        ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
                        (1 / (2 : ℝ))))))) := by
  obtain ⟨Cp, hCp, hsplit⟩ :=
    exists_canonicalH1_polynomialized_pointwise_error_le k
  obtain ⟨q, C, hC, hqdeg, hangular⟩ :=
    exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le
      M hM
  refine ⟨q, Cp, C, hCp, hC, hqdeg, ?_⟩
  intro N hN hdim
  obtain ⟨pe, po, hpe, hpo, herror⟩ := hsplit N hN
  refine ⟨pe, po, hpe, hpo, ?_⟩
  intro f hfmeas hf
  obtain ⟨hangularInt, hangularLe⟩ := hangular hdim hfmeas hf
  let n : ℕ := N + 2
  let σ : Measure (Fin n → ℝ) := sphereLaw n
  let γ : Measure (Fin n → ℝ) := gaussianPi n
  let ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => y ⬝ᵥ x
  let δ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    Real.sqrt (max (1 - (ρ x y) ^ 2) 0)
  let polyVal : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    (δ (normalizePi x) (normalizePi y))⁻¹ *
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm x)
          (radialNorm y * ρ (normalizePi x) (normalizePi y))
          (radialNorm y * δ (normalizePi x) (normalizePi y)))
        (canonicalH1Polynomial (N := N) (k := k))
  let approxVal : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    MvPolynomial.eval
      (canonicalCoordinates (radialNorm x) (radialNorm y)
        (ρ (normalizePi x) (normalizePi y)))
      (inverseSqrtPolynomializedPart pe po q)
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ φ =>
    |f θ| * |f φ| * |(δ θ φ)⁻¹ - q.eval (ρ θ φ)|
  let R : (Fin n → ℝ) → ℝ := fun x =>
    Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) / radialNorm x
  let A : ℝ :=
    (∫ θ : Fin n → ℝ, |f θ| ^ 2 ∂σ) *
      (C *
        ((2 / ((N + 1 : ℕ) : ℝ)) ^ M *
            (4 * ((2 * M).factorial : ℝ)) +
          (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
            Real.sqrt ((2 / (n : ℝ)) ^ (4 * M))) ^ (1 / (2 : ℝ))))
  let B : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      ((n : ℝ) ^ k * (2 / (n : ℝ)) +
        (n : ℝ) ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  have hGmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2) := by
    dsimp [G, δ, ρ]
    fun_prop
  have hGint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      (σ.prod σ) := by
    simpa [G, δ, ρ, n, σ] using hangularInt
  have hGnonneg : ∀ x y, 0 ≤ G x y := by
    intro x y
    dsimp [G]
    positivity
  have hAle : (∫ z, G z.1 z.2 ∂(σ.prod σ)) ≤ A := by
    have hn_dim : N + 1 + 1 = N + 2 := by omega
    simpa [G, δ, ρ, n, σ, A, hn_dim] using hangularLe
  have hRmeas : Measurable R := by
    dsimp [R]
    exact
      ((((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k).sqrt.div
        measurable_radialNorm)
  have hRnonneg : ∀ x, 0 ≤ R x := by
    intro x
    dsimp [R]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      R ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = R x := by
    intro Q x
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ).transpose :=
      isCoIsometry_transpose hQ
    dsimp [R]
    rw [radialNorm_mulVec hQT]
  have hRsq_eq (x : Fin n → ℝ) :
      R x ^ 2 =
        (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2 := by
    dsimp [R]
    rw [div_pow, Real.sq_sqrt]
    positivity
  have hRsq : Integrable (fun x => R x ^ 2) γ := by
    have hbase := integrable_pow_sq_add_dim_div_radialNorm_sq
      (n := n) (k := k) hk (by dsimp [n]; omega)
    convert hbase using 1
    funext x
    exact hRsq_eq x
  have hRle : (∫ x, R x ^ 2 ∂γ) ≤ B := by
    calc
      (∫ x, R x ^ 2 ∂γ) =
          ∫ x, (radialNorm x ^ 2 + (n : ℝ)) ^ k /
            radialNorm x ^ 2 ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              exact hRsq_eq x
      _ ≤ B := by
        simpa [B] using
          (integral_pow_sq_add_dim_div_radialNorm_sq_le
            (n := n) (k := k) hk (by dsimp [n]; omega))
  have hB : 0 ≤ B := by
    dsimp [B, n]
    positivity
  have hmajor :=
    lintegral_prod_normalizePi_mul_invariantWeight_le
      (N := n) (G := G) (R := R) (A := A) (B := B)
      (by dsimp [n]; omega) hGmeas hGint hGnonneg hRmeas hRinv hRnonneg
      hRsq hB hAle hRle
  have hsource_le {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
      (hρsq : (ρ (normalizePi x) (normalizePi y)) ^ 2 < 1) :
      |f (normalizePi x)| * |f (normalizePi y)| *
          ((N : ℝ) * |polyVal x y - approxVal x y| /
            (radialNorm x * radialNorm y)) ≤
        ((N : ℝ) * Cp) *
          (G (normalizePi x) (normalizePi y) * R x * R y) := by
    have hrx : 0 < radialNorm x :=
      Real.sqrt_pos.2 (dotProduct_self_pos hx)
    have hry : 0 < radialNorm y :=
      Real.sqrt_pos.2 (dotProduct_self_pos hy)
    have herr := herror q (radialNorm x) (radialNorm y)
      (ρ (normalizePi x) (normalizePi y)) hρsq
    have hdiv :
        |polyVal x y - approxVal x y| /
            (radialNorm x * radialNorm y) ≤
          (Cp * Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
              Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k) *
              |(δ (normalizePi x) (normalizePi y))⁻¹ -
                q.eval (ρ (normalizePi x) (normalizePi y))|) /
            (radialNorm x * radialNorm y) := by
      apply div_le_div_of_nonneg_right
      · simpa [polyVal, approxVal, δ, n] using herr
      · exact (mul_pos hrx hry).le
    have hcoeff : 0 ≤
        (N : ℝ) * (|f (normalizePi x)| * |f (normalizePi y)|) := by
      positivity
    calc
      |f (normalizePi x)| * |f (normalizePi y)| *
          ((N : ℝ) * |polyVal x y - approxVal x y| /
            (radialNorm x * radialNorm y)) =
        ((N : ℝ) * (|f (normalizePi x)| * |f (normalizePi y)|)) *
          (|polyVal x y - approxVal x y| /
            (radialNorm x * radialNorm y)) := by ring
      _ ≤ ((N : ℝ) * (|f (normalizePi x)| * |f (normalizePi y)|)) *
          ((Cp * Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
              Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k) *
              |(δ (normalizePi x) (normalizePi y))⁻¹ -
                q.eval (ρ (normalizePi x) (normalizePi y))|) /
            (radialNorm x * radialNorm y)) :=
        mul_le_mul_of_nonneg_left hdiv hcoeff
      _ = ((N : ℝ) * Cp) *
          (G (normalizePi x) (normalizePi y) * R x * R y) := by
        dsimp [G, R]
        field_simp [ne_of_gt hrx, ne_of_gt hry]
  let H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (G (normalizePi x) (normalizePi y) * R x * R y)
  have hHmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => H z.1 z.2) := by
    exact ENNReal.measurable_ofReal.comp
      (((hGmeas.comp
        ((measurable_normalizePi.comp measurable_fst).prodMk
          (measurable_normalizePi.comp measurable_snd))).mul
        (hRmeas.comp measurable_fst)).mul
        (hRmeas.comp measurable_snd))
  have hNCp : 0 ≤ (N : ℝ) * Cp := by positivity
  have hscale :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((N : ℝ) * Cp) * H x y ∂γ ∂γ) =
        ENNReal.ofReal ((N : ℝ) * Cp) * ∫⁻ x, ∫⁻ y, H x y ∂γ ∂γ :=
    lintegral_prod_const_mul γ γ _ H hHmeas
  calc
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f (normalizePi x)| * |f (normalizePi y)| *
            ((N : ℝ) * |polyVal x y - approxVal x y| /
              (radialNorm x * radialNorm y))) ∂γ ∂γ ≤
      ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (((N : ℝ) * Cp) *
          (G (normalizePi x) (normalizePi y) * R x * R y)) ∂γ ∂γ := by
            apply lintegral_mono_ae
            filter_upwards [ae_ne_zero_gaussianPi (n := n)
              (by dsimp [n]; omega)] with x hx
            apply lintegral_mono_ae
            filter_upwards [ae_ne_zero_gaussianPi (n := n)
                (by dsimp [n]; omega),
              ae_normalized_pair_sq_lt_one (n := n)
                (by dsimp [n]; omega) hx] with y hy hxy
            apply ENNReal.ofReal_le_ofReal
            apply hsource_le hx hy
            simpa [ρ, dotProduct_comm] using hxy
    _ = ENNReal.ofReal ((N : ℝ) * Cp) *
        ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (G (normalizePi x) (normalizePi y) * R x * R y) ∂γ ∂γ := by
      simpa only [H, ENNReal.ofReal_mul hNCp] using hscale
    _ ≤ ENNReal.ofReal ((N : ℝ) * Cp) * ENNReal.ofReal (B * A) := by
      gcongr
    _ = ENNReal.ofReal (((N : ℝ) * Cp) * (B * A)) := by
      rw [ENNReal.ofReal_mul hNCp]
    _ = ENNReal.ofReal
          (((N : ℝ) * Cp) *
            ((2 : ℝ) ^ (k - 1) *
              (((N + 2 : ℕ) : ℝ) ^ k *
                  (2 / ((N + 2 : ℕ) : ℝ)) +
                ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
                  (4 * ((2 * k - 2).factorial : ℝ))) *
              ((∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
                  ∂(sphereLaw (N + 2))) *
                (C *
                  ((2 / ((N + 1 : ℕ) : ℝ)) ^ M *
                      (4 * ((2 * M).factorial : ℝ)) +
                    (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                      Real.sqrt
                        ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
                        (1 / (2 : ℝ))))))) := by
      simp only [A, B, n, σ]
    _ = _ := by
      rfl

/-- Variant of `exists_canonicalH1_polynomialized_remainder_lintegral_le` that bounds the whole
canonical polynomial times `|δ⁻¹ - p(ρ)|`, instead of the error of the split `q(ρ) Pe + Po`. For
`N > 0`, `16M ≤ N + 1` and `f ∈ L²(σ)` measurable, it gives a polynomial `p` of degree at most
`2M` and the same explicit bound. -/
theorem exists_canonicalH1_invSqrt_remainder_lintegral_le
    {N k M : ℕ} (hN : 0 < N) (hk : 1 ≤ k) (hM : 2 ≤ M)
    (hdim : 16 * M ≤ N + 1)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hfmeas : Measurable f) (hf : MemLp f 2 (sphereLaw (N + 2))) :
    ∃ p : Polynomial ℝ, ∃ Cp C : ℝ,
      0 < Cp ∧ 0 ≤ C ∧ p.natDegree ≤ 2 * M ∧
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              ((N : ℝ) *
                |MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x)
                    (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                    (radialNorm y * Real.sqrt (max
                      (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                  (canonicalH1Polynomial (N := N) (k := k))| /
                  (radialNorm x * radialNorm y) *
                |(Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ -
                  p.eval (normalizePi y ⬝ᵥ normalizePi x)|))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          (((N : ℝ) * Cp) *
            ((2 : ℝ) ^ (k - 1) *
              (((N + 2 : ℕ) : ℝ) ^ k *
                  (2 / ((N + 2 : ℕ) : ℝ)) +
                ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
                  (4 * ((2 * k - 2).factorial : ℝ))) *
              ((∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
                  ∂(sphereLaw (N + 2))) *
                (C *
                  ((2 / ((N + 1 : ℕ) : ℝ)) ^ M *
                      (4 * ((2 * M).factorial : ℝ)) +
                    (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                      Real.sqrt
                        ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
                        (1 / (2 : ℝ))))))) := by
  obtain ⟨Cp, hCp, hpoly⟩ :=
    exists_abs_eval_canonicalH1Polynomial_le k
  obtain ⟨p, C, hC, hpdeg, hangular⟩ :=
    exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le
      M hM
  obtain ⟨hangularInt, hangularLe⟩ := hangular hdim hfmeas hf
  refine ⟨p, Cp, C, hCp, hC, hpdeg, ?_⟩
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
      (canonicalH1Polynomial (N := N) (k := k))
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ φ =>
    |f θ| * |f φ| *
      |(δ θ φ)⁻¹ - p.eval (ρ θ φ)|
  let R : (Fin n → ℝ) → ℝ := fun x =>
    Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) / radialNorm x
  let A : ℝ :=
    (∫ θ : Fin n → ℝ, |f θ| ^ 2 ∂σ) *
      (C *
        ((2 / ((N + 1 : ℕ) : ℝ)) ^ M *
            (4 * ((2 * M).factorial : ℝ)) +
          (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
            Real.sqrt ((2 / (n : ℝ)) ^ (4 * M))) ^ (1 / (2 : ℝ))))
  let B : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      ((n : ℝ) ^ k * (2 / (n : ℝ)) +
        (n : ℝ) ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  have hGmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2) := by
    dsimp [G, δ, ρ]
    fun_prop
  have hGint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      (σ.prod σ) := by
    simpa [G, δ, ρ, n, σ] using hangularInt
  have hGnonneg : ∀ x y, 0 ≤ G x y := by
    intro x y
    dsimp [G]
    positivity
  have hAle :
      (∫ z, G z.1 z.2 ∂(σ.prod σ)) ≤ A := by
    have hn_dim : N + 1 + 1 = N + 2 := by omega
    simpa [G, δ, ρ, n, σ, A, hn_dim] using hangularLe
  have hRmeas : Measurable R := by
    dsimp [R]
    exact
      ((((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k).sqrt.div
        measurable_radialNorm)
  have hRnonneg : ∀ x, 0 ≤ R x := by
    intro x
    dsimp [R]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      R ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = R x := by
    intro Q x
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ).transpose :=
      isCoIsometry_transpose hQ
    dsimp [R]
    rw [radialNorm_mulVec hQT]
  have hRsq_eq (x : Fin n → ℝ) :
      R x ^ 2 =
        (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2 := by
    dsimp [R]
    rw [div_pow, Real.sq_sqrt]
    positivity
  have hRsq : Integrable (fun x => R x ^ 2) γ := by
    have hbase := integrable_pow_sq_add_dim_div_radialNorm_sq
      (n := n) (k := k) hk (by dsimp [n]; omega)
    convert hbase using 1
    · funext x
      exact hRsq_eq x
  have hRle : (∫ x, R x ^ 2 ∂γ) ≤ B := by
    calc
      (∫ x, R x ^ 2 ∂γ) =
          ∫ x, (radialNorm x ^ 2 + (n : ℝ)) ^ k /
            radialNorm x ^ 2 ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              exact hRsq_eq x
      _ ≤ B := by
        simpa [B] using
          (integral_pow_sq_add_dim_div_radialNorm_sq_le
            (n := n) (k := k) hk (by dsimp [n]; omega))
  have hB : 0 ≤ B := by
    dsimp [B, n]
    positivity
  have hmajor :=
    lintegral_prod_normalizePi_mul_invariantWeight_le
      (N := n) (G := G) (R := R) (A := A) (B := B)
      (by dsimp [n]; omega) hGmeas hGint hGnonneg hRmeas hRinv hRnonneg
      hRsq hB hAle hRle
  have hsource_le (x y : Fin n → ℝ) :
      |f (normalizePi x)| * |f (normalizePi y)| *
          ((N : ℝ) * |polyVal x y| / (radialNorm x * radialNorm y) *
            |(δ (normalizePi x) (normalizePi y))⁻¹ -
              p.eval (ρ (normalizePi x) (normalizePi y))|) ≤
        ((N : ℝ) * Cp) *
          (G (normalizePi x) (normalizePi y) * R x * R y) := by
    by_cases hx : x = 0
    · subst x
      simp [R, radialNorm]
    by_cases hy : y = 0
    · subst y
      simp [R, radialNorm]
    have hrx : 0 < radialNorm x :=
      Real.sqrt_pos.2 (dotProduct_self_pos hx)
    have hry : 0 < radialNorm y :=
      Real.sqrt_pos.2 (dotProduct_self_pos hy)
    have hux : normalizePi x ⬝ᵥ normalizePi x = 1 :=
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
    have hbc :
        (radialNorm y * ρ (normalizePi x) (normalizePi y)) ^ 2 +
            (radialNorm y * δ (normalizePi x) (normalizePi y)) ^ 2 =
          radialNorm y ^ 2 := by
      rw [mul_pow, mul_pow, hδsq]
      ring
    have hPbound := hpoly N hN (radialNorm x)
      (radialNorm y * ρ (normalizePi x) (normalizePi y))
      (radialNorm y * δ (normalizePi x) (normalizePi y))
    rw [hbc] at hPbound
    have hdiv :
        |polyVal x y| / (radialNorm x * radialNorm y) ≤
          (Cp *
              Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
              Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k)) /
            (radialNorm x * radialNorm y) := by
      apply div_le_div_of_nonneg_right
      · simpa [polyVal, n] using hPbound
      · exact (mul_pos hrx hry).le
    have hcoeff : 0 ≤
        (N : ℝ) * (|f (normalizePi x)| * |f (normalizePi y)| *
          |(δ (normalizePi x) (normalizePi y))⁻¹ -
            p.eval (ρ (normalizePi x) (normalizePi y))|) := by
      positivity
    calc
      |f (normalizePi x)| * |f (normalizePi y)| *
          ((N : ℝ) * |polyVal x y| / (radialNorm x * radialNorm y) *
            |(δ (normalizePi x) (normalizePi y))⁻¹ -
              p.eval (ρ (normalizePi x) (normalizePi y))|) =
        ((N : ℝ) * (|f (normalizePi x)| * |f (normalizePi y)| *
          |(δ (normalizePi x) (normalizePi y))⁻¹ -
            p.eval (ρ (normalizePi x) (normalizePi y))|)) *
          (|polyVal x y| / (radialNorm x * radialNorm y)) := by ring
      _ ≤ ((N : ℝ) * (|f (normalizePi x)| * |f (normalizePi y)| *
          |(δ (normalizePi x) (normalizePi y))⁻¹ -
            p.eval (ρ (normalizePi x) (normalizePi y))|)) *
          ((Cp *
              Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
              Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k)) /
            (radialNorm x * radialNorm y)) :=
        mul_le_mul_of_nonneg_left hdiv hcoeff
      _ = ((N : ℝ) * Cp) *
          (G (normalizePi x) (normalizePi y) * R x * R y) := by
        dsimp [G, R]
        field_simp [ne_of_gt hrx, ne_of_gt hry]
  let H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal
      (G (normalizePi x) (normalizePi y) * R x * R y)
  have hHmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => H z.1 z.2) := by
    exact ENNReal.measurable_ofReal.comp
      (((hGmeas.comp
        ((measurable_normalizePi.comp measurable_fst).prodMk
          (measurable_normalizePi.comp measurable_snd))).mul
        (hRmeas.comp measurable_fst)).mul
        (hRmeas.comp measurable_snd))
  have hNCp : 0 ≤ (N : ℝ) * Cp := by positivity
  have hscale :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((N : ℝ) * Cp) * H x y ∂γ ∂γ) =
        ENNReal.ofReal ((N : ℝ) * Cp) * ∫⁻ x, ∫⁻ y, H x y ∂γ ∂γ := by
    exact lintegral_prod_const_mul γ γ _ H hHmeas
  calc
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f (normalizePi x)| * |f (normalizePi y)| *
            ((N : ℝ) * |polyVal x y| / (radialNorm x * radialNorm y) *
              |(δ (normalizePi x) (normalizePi y))⁻¹ -
                p.eval (ρ (normalizePi x) (normalizePi y))|))
        ∂γ ∂γ ≤
      ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (((N : ℝ) * Cp) *
          (G (normalizePi x) (normalizePi y) * R x * R y)) ∂γ ∂γ := by
            apply lintegral_mono
            intro x
            apply lintegral_mono
            intro y
            exact ENNReal.ofReal_le_ofReal (hsource_le x y)
    _ = ENNReal.ofReal ((N : ℝ) * Cp) *
        ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (G (normalizePi x) (normalizePi y) * R x * R y) ∂γ ∂γ := by
      simpa only [H, ENNReal.ofReal_mul hNCp] using hscale
    _ ≤ ENNReal.ofReal ((N : ℝ) * Cp) * ENNReal.ofReal (B * A) := by
      gcongr
    _ = ENNReal.ofReal (((N : ℝ) * Cp) * (B * A)) := by
      rw [ENNReal.ofReal_mul hNCp]
    _ = ENNReal.ofReal
          (((N : ℝ) * Cp) *
            ((2 : ℝ) ^ (k - 1) *
              (((N + 2 : ℕ) : ℝ) ^ k *
                  (2 / ((N + 2 : ℕ) : ℝ)) +
                ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
                  (4 * ((2 * k - 2).factorial : ℝ))) *
              ((∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
                  ∂(sphereLaw (N + 2))) *
                (C *
                  ((2 / ((N + 1 : ℕ) : ℝ)) ^ M *
                      (4 * ((2 * M).factorial : ℝ)) +
                    (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                      Real.sqrt
                        ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
                        (1 / (2 : ℝ))))))) := by
      simp only [A, B, n, σ]
    _ = _ := by
      rfl

/-- With Taylor order `M = k + 2`, the explicit bound of
`exists_canonicalH1_polynomialized_remainder_lintegral_le` is at most `Cp · C · D · E · I /
(N + 2)²`, where `D` and `E` depend only on `k` and `I ≥ 0` stands for `‖f‖²_{L²(σ)}`. -/
lemma canonicalH1_explicit_remainder_le_nsq
    {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {Cp C I : ℝ} (hCp : 0 ≤ Cp) (hC : 0 ≤ C) (hI : 0 ≤ I) :
    let n : ℝ := ((N + 2 : ℕ) : ℝ)
    let D : ℝ := (2 : ℝ) ^ (k - 1) *
      (2 + 4 * ((2 * k - 2).factorial : ℝ))
    let E : ℝ :=
      (4 : ℝ) ^ (k + 2) * (4 * ((2 * (k + 2)).factorial : ℝ)) +
        (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ (k + 2)
    let B : ℝ :=
      (2 : ℝ) ^ (k - 1) *
        (n ^ k * (2 / n) +
          n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
    let T : ℝ :=
      (2 / ((N + 1 : ℕ) : ℝ)) ^ (k + 2) *
          (4 * ((2 * (k + 2)).factorial : ℝ)) +
        (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
          Real.sqrt ((2 / n) ^ (4 * (k + 2)))) ^ (1 / (2 : ℝ))
    ((N : ℝ) * Cp) * B * (I * (C * T)) ≤
      Cp * C * D * E * I / n ^ 2 := by
  dsimp only
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  let D : ℝ := (2 : ℝ) ^ (k - 1) *
    (2 + 4 * ((2 * k - 2).factorial : ℝ))
  let E : ℝ :=
    (4 : ℝ) ^ (k + 2) * (4 * ((2 * (k + 2)).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
        (2 : ℝ) ^ (k + 2)
  let B : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      (n ^ k * (2 / n) +
        n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  let T : ℝ :=
    (2 / ((N + 1 : ℕ) : ℝ)) ^ (k + 2) *
        (4 * ((2 * (k + 2)).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
        Real.sqrt ((2 / n) ^ (4 * (k + 2)))) ^ (1 / (2 : ℝ))
  change ((N : ℝ) * Cp) * B * (I * (C * T)) ≤
    Cp * C * D * E * I / n ^ 2
  have hn : 0 < n := by dsimp [n]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hrad : (N : ℝ) * B ≤ D * n ^ k := by
    simpa [B, D, n] using canonicalH1_radial_prefactor_le hN hk
  have hangBase := invSqrt_remainder_scalar_le (N := N) (M := k + 2) hN
  have hang : T ≤ E / n ^ (k + 2) := by
    change
      (2 / ((N + 1 : ℕ) : ℝ)) ^ (k + 2) *
            (4 * ((2 * (k + 2)).factorial : ℝ)) +
          (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
            Real.sqrt
              ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * (k + 2)))) ^
              (1 / (2 : ℝ)) ≤
        ((4 : ℝ) ^ (k + 2) * (4 * ((2 * (k + 2)).factorial : ℝ)) +
            (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
              (2 : ℝ) ^ (k + 2)) /
          ((N + 2 : ℕ) : ℝ) ^ (k + 2)
    calc
      _ ≤ (4 : ℝ) ^ (k + 2) / ((N + 2 : ℕ) : ℝ) ^ (k + 2) *
              (4 * ((2 * (k + 2)).factorial : ℝ)) +
            (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
              ((2 : ℝ) ^ (k + 2) /
                ((N + 2 : ℕ) : ℝ) ^ (k + 2)) := hangBase
      _ = _ := by ring
  calc
    ((N : ℝ) * Cp) * B * (I * (C * T)) =
        (Cp * C * I) * ((N : ℝ) * B) * T := by ring
    _ ≤ (Cp * C * I) * (D * n ^ k) * (E / n ^ (k + 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hrad (by positivity)
      · exact hang
      · exact hT
      · positivity
    _ = Cp * C * D * E * I / n ^ 2 := by
      have hpow : n ^ (k + 2) = n ^ k * n ^ 2 := by rw [pow_add]
      rw [hpow]
      field_simp

/-- `exists_canonicalH1_invSqrt_remainder_lintegral_le` at `M = k + 2`: for `N > 0` with
`16(k + 2) ≤ N + 1`, the bound is `K ‖f‖²_{L²(σ)} / (N + 2)²` with `K > 0`. -/
theorem exists_canonicalH1_invSqrt_remainder_lintegral_le_nsq
    {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    (hdim : 16 * (k + 2) ≤ N + 1)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hfmeas : Measurable f) (hf : MemLp f 2 (sphereLaw (N + 2))) :
    ∃ p : Polynomial ℝ, ∃ K : ℝ,
      0 < K ∧ p.natDegree ≤ 2 * (k + 2) ∧
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              ((N : ℝ) *
                |MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x)
                    (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                    (radialNorm y * Real.sqrt (max
                      (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                  (canonicalH1Polynomial (N := N) (k := k))| /
                  (radialNorm x * radialNorm y) *
                |(Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ -
                  p.eval (normalizePi y ⬝ᵥ normalizePi x)|))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          (K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
            ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨p, Cp, C, hCp, hC, hpdeg, hsource⟩ :=
    exists_canonicalH1_invSqrt_remainder_lintegral_le
      hN hk (by omega : 2 ≤ k + 2) hdim f hfmeas hf
  let I : ℝ := ∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2 ∂(sphereLaw (N + 2))
  let D : ℝ := (2 : ℝ) ^ (k - 1) *
    (2 + 4 * ((2 * k - 2).factorial : ℝ))
  let E : ℝ :=
    (4 : ℝ) ^ (k + 2) * (4 * ((2 * (k + 2)).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
        (2 : ℝ) ^ (k + 2)
  let B : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      (((N + 2 : ℕ) : ℝ) ^ k * (2 / ((N + 2 : ℕ) : ℝ)) +
        ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
          (4 * ((2 * k - 2).factorial : ℝ)))
  let T : ℝ :=
    (2 / ((N + 1 : ℕ) : ℝ)) ^ (k + 2) *
        (4 * ((2 * (k + 2)).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
        Real.sqrt
          ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * (k + 2)))) ^
          (1 / (2 : ℝ))
  let K0 : ℝ := Cp * C * D * E
  let K : ℝ := K0 + 1
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun θ => sq_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨p, K, hK, hpdeg, hsource.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  change ((N : ℝ) * Cp) * (B * (I * (C * T))) ≤
    K * I / ((N + 2 : ℕ) : ℝ) ^ 2
  have hend := canonicalH1_explicit_remainder_le_nsq
    hN hk hCp.le hC hI
  dsimp only at hend
  calc
    _ = (((N : ℝ) * Cp) * B) * (I * (C * T)) := by ring
    _ ≤ K0 * I / ((N + 2 : ℕ) : ℝ) ^ 2 := by
      exact hend
    _ ≤ K * I / ((N + 2 : ℕ) : ℝ) ^ 2 := by
      have hK0K : K0 ≤ K := by dsimp [K]; linarith
      gcongr

/-- The `h₁` integrand of Proposition 6.2.1 is approximated by a polynomial in
`(‖x‖, ‖y‖, ρ)`. There is `K > 0`, depending only on `k ≥ 1`, such that for every `N > 0` with
`16(k + 2) ≤ N + 1` some polynomial `pApprox` of total degree at most `5k + 4` satisfies, for
every measurable `f ∈ L²(σ)`, the bound `K ‖f‖²_{L²(σ)} / (N + 2)²` on the source-integrated
error. -/
theorem exists_canonicalH1_polynomialized_remainder_lintegral_le_nsq
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ}, 0 < N → 16 * (k + 2) ≤ N + 1 →
      ∃ pApprox : MvPolynomial (Fin 3) ℝ,
      pApprox.totalDegree ≤ 5 * k + 4 ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              ((N : ℝ) *
                |(Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ *
                    MvPolynomial.eval
                      (canonicalCoordinates (radialNorm x)
                        (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                        (radialNorm y * Real.sqrt (max
                          (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                      (canonicalH1Polynomial (N := N) (k := k)) -
                  MvPolynomial.eval
                    (canonicalCoordinates (radialNorm x) (radialNorm y)
                    (normalizePi y ⬝ᵥ normalizePi x)) pApprox| /
                  (radialNorm x * radialNorm y)))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          (K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
            ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨q, Cp, C, hCp, hC, hqdeg, hsourceAll⟩ :=
    exists_canonicalH1_polynomialized_remainder_lintegral_le
      k (k + 2) hk (by omega)
  let D : ℝ := (2 : ℝ) ^ (k - 1) *
    (2 + 4 * ((2 * k - 2).factorial : ℝ))
  let E : ℝ :=
    (4 : ℝ) ^ (k + 2) * (4 * ((2 * (k + 2)).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
        (2 : ℝ) ^ (k + 2)
  let K0 : ℝ := Cp * C * D * E
  let K : ℝ := K0 + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro N hN hdim
  obtain ⟨pe, po, hpe, hpo, hsource⟩ := hsourceAll hN hdim
  let pApprox : MvPolynomial (Fin 3) ℝ := inverseSqrtPolynomializedPart pe po q
  have hPdeg : pApprox.totalDegree ≤ 5 * k + 4 := by
    dsimp [pApprox]
    exact totalDegree_inverseSqrtPolynomializedPart_le_five_mul_add_four
      pe po q hpe hpo hqdeg
  refine ⟨pApprox, hPdeg, ?_⟩
  let B : ℝ :=
    (2 : ℝ) ^ (k - 1) *
      (((N + 2 : ℕ) : ℝ) ^ k * (2 / ((N + 2 : ℕ) : ℝ)) +
        ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
          (4 * ((2 * k - 2).factorial : ℝ)))
  let T : ℝ :=
    (2 / ((N + 1 : ℕ) : ℝ)) ^ (k + 2) *
        (4 * ((2 * (k + 2)).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
        Real.sqrt
          ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * (k + 2)))) ^
          (1 / (2 : ℝ))
  intro f hfmeas hf
  let I : ℝ := ∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2 ∂(sphereLaw (N + 2))
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun θ => sq_nonneg _)
  change
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f (normalizePi x)| * |f (normalizePi y)| *
            ((N : ℝ) *
              |(Real.sqrt (max
                  (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ *
                  MvPolynomial.eval
                    (canonicalCoordinates (radialNorm x)
                      (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                      (radialNorm y * Real.sqrt (max
                        (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                    (canonicalH1Polynomial (N := N) (k := k)) -
                MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x) (radialNorm y)
                    (normalizePi y ⬝ᵥ normalizePi x))
                  (inverseSqrtPolynomializedPart pe po q)| /
                (radialNorm x * radialNorm y)))
          ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
      ENNReal.ofReal (K * I / ((N + 2 : ℕ) : ℝ) ^ 2)
  refine (hsource f hfmeas hf).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change ((N : ℝ) * Cp) * (B * (I * (C * T))) ≤
    K * I / ((N + 2 : ℕ) : ℝ) ^ 2
  have hend := canonicalH1_explicit_remainder_le_nsq
    hN hk hCp.le hC hI
  dsimp only at hend
  calc
    _ = (((N : ℝ) * Cp) * B) * (I * (C * T)) := by ring
    _ ≤ K0 * I / ((N + 2 : ℕ) : ℝ) ^ 2 := hend
    _ ≤ K * I / ((N + 2 : ℕ) : ℝ) ^ 2 := by
      have hK0K : K0 ≤ K := by dsimp [K]; linarith
      gcongr

end

end UniqueGames.EldanMoshkovitz
