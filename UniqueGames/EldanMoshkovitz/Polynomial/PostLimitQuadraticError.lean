import UniqueGames.EldanMoshkovitz.H1.SourceRemainder
import UniqueGames.EldanMoshkovitz.H2.PolynomializedRemainder
import UniqueGames.EldanMoshkovitz.Polynomial.PostLimitAssembly

/-!
# The quadratic form of Proposition 6.2.1 is zonal up to `O(N⁻²)`

Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*
(ECCC TR20-093), writes a quadratic form in `f` as a signed combination of three terms `h₁`, `h₂`,
`h₃` (`canonicalPostLimitQuadraticForm`).  The `h₁` and `h₂` integrands can be replaced by
polynomials in the canonical coordinates at a cost of `O_k(‖f‖²/N²)`
(`exists_canonicalH1_polynomialized_remainder_lintegral_le_nsq` and its `h₂` analogue);
`exists_signedPostLimitPolynomial_quadraticForm` turns the resulting polynomial combination,
together with the exact `h₃` term, into a single zonal form `∫∫ f(x) f(y) q(⟨x, y⟩) dσ dσ`.  This
file combines the two: `exists_canonicalPostLimitPolynomial_quadraticForm_remainder_le_nsq`.  The
`h₃` term is handled exactly and contributes no error.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## Measure-theoretic error comparison -/

/-- If the iterated lower integral of `|e|` is at most `B`, i.e. `∫⁻∫⁻ |e(x, y)| dν dμ ≤ B`,
then `e` is integrable for `μ ⊗ ν` and `|∫ e d(μ ⊗ ν)| ≤ B`. -/
lemma integrable_and_abs_integral_prod_le_of_lintegral_abs_le_ofReal
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {e : α × β → ℝ} (he : Measurable e) {B : ℝ} (hB : 0 ≤ B)
    (hbound : (∫⁻ x, ∫⁻ y, ENNReal.ofReal |e (x, y)| ∂ν ∂μ) ≤
      ENNReal.ofReal B) :
    Integrable e (μ.prod ν) ∧ |∫ z, e z ∂(μ.prod ν)| ≤ B := by
  have hprod : (∫⁻ z, ENNReal.ofReal |e z| ∂(μ.prod ν)) ≤ ENNReal.ofReal B := by
    rw [MeasureTheory.lintegral_prod
      (fun z => ENNReal.ofReal |e z|)
      (ENNReal.measurable_ofReal.comp he.abs).aemeasurable]
    exact hbound
  have hfinite : (∫⁻ z, ENNReal.ofReal |e z| ∂(μ.prod ν)) < ∞ :=
    lt_of_le_of_lt hprod ENNReal.ofReal_lt_top
  have heint : Integrable e (μ.prod ν) := by
    refine ⟨he.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa [Real.norm_eq_abs] using hfinite
  have habsint : Integrable (fun z => |e z|) (μ.prod ν) := by
    simpa [Real.norm_eq_abs] using heint.norm
  have hconv :
      ENNReal.ofReal (∫ z, |e z| ∂(μ.prod ν)) =
        ∫⁻ z, ENNReal.ofReal |e z| ∂(μ.prod ν) :=
    ofReal_integral_eq_lintegral_ofReal habsint
      (ae_of_all _ fun z => abs_nonneg (e z))
  have habsle : (∫ z, |e z| ∂(μ.prod ν)) ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB]
    exact hconv.trans_le hprod
  have hnorm := norm_integral_le_integral_norm (μ := μ.prod ν) e
  exact ⟨heint, by simpa [Real.norm_eq_abs] using hnorm.trans habsle⟩

lemma measurable_canonicalCoordinates_comp
    {α : Type} [MeasurableSpace α] {a b c : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun x => canonicalCoordinates (a x) (b x) (c x)) := by
  rw [measurable_pi_iff]
  intro i
  exact Fin.cases ha (fun i =>
    Fin.cases hb (fun i =>
      Fin.cases hc (fun i => i.elim0) i) i) i

/-! ## Integrability supplied by the two radial collapses -/

/-- For a measurable weight `G` integrable on `σ ⊗ σ` and a polynomial `p` in three variables,
`G(x/|x|, y/|y|) p(|x|, |y|, ⟨y/|y|, x/|x|⟩) / (|x| |y|)` is integrable for `γ ⊗ γ` when
`2 ≤ N` (the form of the `h₁` term). -/
lemma integrable_eval_canonical_divBoth
    {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (p : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
            (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
          (radialNorm z.1 * radialNorm z.2))
      ((gaussianPi N).prod (gaussianPi N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let U : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    G z.1 z.2 * p.coeff d * (z.2 ⬝ᵥ z.1) ^ d 2
  let S : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    U d (normalizePi z.1, normalizePi z.2) *
      (radialNorm z.1 ^ d 0 / radialNorm z.1) *
      (radialNorm z.2 ^ d 1 / radialNorm z.2)
  have hUmeas (d : Fin 3 →₀ ℕ) : Measurable (U d) := by
    dsimp [U]
    fun_prop
  have hUint (d : Fin 3 →₀ ℕ) : Integrable (U d) (σ.prod σ) := by
    have hbase := integrable_mul_dotProduct_pow_sphere
      (j := d 2) (by omega : 0 < N) hG hGint
    apply (hbase.const_mul (p.coeff d)).congr
    filter_upwards [] with z
    dsimp [U]
    ring
  have hSint (d : Fin 3 →₀ ℕ) : Integrable (S d) (γ.prod γ) := by
    let Ra : (Fin N → ℝ) → ℝ := fun x => radialNorm x ^ d 0 / radialNorm x
    let Rb : (Fin N → ℝ) → ℝ := fun y => radialNorm y ^ d 1 / radialNorm y
    have hRameas : Measurable Ra := by
      dsimp [Ra]
      exact (measurable_radialNorm.pow_const (d 0)).div measurable_radialNorm
    have hRbmeas : Measurable Rb := by
      dsimp [Rb]
      exact (measurable_radialNorm.pow_const (d 1)).div measurable_radialNorm
    have hRainv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
        Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x := by
      intro Q x
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      dsimp [Ra]
      rw [radialNorm_mulVec (isCoIsometry_transpose hQ)]
    have hRbinv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
        Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y := by
      intro Q y
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      dsimp [Rb]
      rw [radialNorm_mulVec (isCoIsometry_transpose hQ)]
    have hRann : ∀ x, 0 ≤ Ra x := fun x =>
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
    have hRbnn : ∀ y, 0 ≤ Rb y := fun y =>
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
    have hfactor := integrable_prod_normalizePi_mul_invariantWeights
      (N := N) (G := fun θ φ => U d (θ, φ)) (Ra := Ra) (Rb := Rb)
      (by omega : 0 < N) (hUmeas d) (hUint d) hRameas hRbmeas hRainv hRbinv
      (by simpa [Ra] using integrable_radialNorm_pow_div (N := N) (d := d 0) hN)
      (by simpa [Rb] using integrable_radialNorm_pow_div (N := N) (d := d 1) hN)
      hRann hRbnn
    simpa [S, Ra, Rb] using hfactor
  apply (integrable_finsetSum (s := p.support) fun d _ => hSint d).congr
  filter_upwards [] with z
  rw [eval_canonicalCoordinates_eq_support_sum]
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp [S, U]
  ring

/-- For a measurable weight `G` integrable on `σ ⊗ σ` and a polynomial `p` in three variables,
`G(x/|x|, y/|y|) p(|x|, |y|, ⟨y/|y|, x/|x|⟩) / |x|` is integrable for `γ ⊗ γ` when `2 ≤ N`
(the form of the `h₂` term). -/
lemma integrable_eval_canonical_divFirst
    {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (p : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
            (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
          radialNorm z.1)
      ((gaussianPi N).prod (gaussianPi N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let U : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    G z.1 z.2 * p.coeff d * (z.2 ⬝ᵥ z.1) ^ d 2
  let S : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    U d (normalizePi z.1, normalizePi z.2) *
      (radialNorm z.1 ^ d 0 / radialNorm z.1) * radialNorm z.2 ^ d 1
  have hUmeas (d : Fin 3 →₀ ℕ) : Measurable (U d) := by
    dsimp [U]
    fun_prop
  have hUint (d : Fin 3 →₀ ℕ) : Integrable (U d) (σ.prod σ) := by
    have hbase := integrable_mul_dotProduct_pow_sphere
      (j := d 2) (by omega : 0 < N) hG hGint
    apply (hbase.const_mul (p.coeff d)).congr
    filter_upwards [] with z
    dsimp [U]
    ring
  have hSint (d : Fin 3 →₀ ℕ) : Integrable (S d) (γ.prod γ) := by
    let Ra : (Fin N → ℝ) → ℝ := fun x => radialNorm x ^ d 0 / radialNorm x
    let Rb : (Fin N → ℝ) → ℝ := fun y => radialNorm y ^ d 1
    have hRameas : Measurable Ra := by
      dsimp [Ra]
      exact (measurable_radialNorm.pow_const (d 0)).div measurable_radialNorm
    have hRbmeas : Measurable Rb := by
      dsimp [Rb]
      exact measurable_radialNorm.pow_const (d 1)
    have hRainv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
        Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x := by
      intro Q x
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      dsimp [Ra]
      rw [radialNorm_mulVec (isCoIsometry_transpose hQ)]
    have hRbinv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
        Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y := by
      intro Q y
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      dsimp [Rb]
      rw [radialNorm_mulVec (isCoIsometry_transpose hQ)]
    have hRann : ∀ x, 0 ≤ Ra x := fun x =>
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
    have hRbnn : ∀ y, 0 ≤ Rb y := fun y =>
      pow_nonneg (Real.sqrt_nonneg _) _
    have hfactor := integrable_prod_normalizePi_mul_invariantWeights
      (N := N) (G := fun θ φ => U d (θ, φ)) (Ra := Ra) (Rb := Rb)
      (by omega : 0 < N) (hUmeas d) (hUint d) hRameas hRbmeas hRainv hRbinv
      (by simpa [Ra] using integrable_radialNorm_pow_div (N := N) (d := d 0) hN)
      (by simpa [Rb] using
        (integrable_radialNorm_pow_gaussianPi (N := N) (q := d 1)))
      hRann hRbnn
    simpa [S, Ra, Rb] using hfactor
  apply (integrable_finsetSum (s := p.support) fun d _ => hSint d).congr
  filter_upwards [] with z
  rw [eval_canonicalCoordinates_eq_support_sum]
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp [S, U]
  ring

/-! ## The quadratic form of Proposition 6.2.1 -/

/-- The signed quadratic form `N·h₁ − 2 E|u|·h₂ + h₃` of Proposition 6.2.1 in dimension `N + 2`, as
a `γ ⊗ γ` integral with weight `f(x/|x|) f(y/|y|)`.  With `ρ = ⟨y/|y|, x/|x|⟩` and
`δ = √(max(1 − ρ², 0))`, the `h₁` integrand is `δ⁻¹ · canonicalH1Polynomial(|x|, |y|ρ, |y|δ) /
(|x||y|)`, the `h₂` integrand is `canonicalH2Polynomial(|x|, |y|ρ, |y|δ) / |x|`, the `h₃`
integrand is `projectedHermiteKernel`, and `E|u|` is the Gaussian mean of the norm in
`ℝ^{N+1}`. -/
def canonicalPostLimitQuadraticForm
    (N k : ℕ) (f : (Fin (N + 2) → ℝ) → ℝ) : ℝ :=
  ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
    (N : ℝ) *
        (f (normalizePi z.1) * f (normalizePi z.2) *
          ((Real.sqrt (max
            (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm z.1)
                (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
                (radialNorm z.2 * Real.sqrt (max
                  (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)))
              (canonicalH1Polynomial (N := N) (k := k))) /
            (radialNorm z.1 * radialNorm z.2))
      -
    (2 * (∫ u : Fin (N + 1) → ℝ,
          radialNorm u ∂(gaussianPi (N + 1)))) *
        (f (normalizePi z.1) * f (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1)
              (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
              (radialNorm z.2 * Real.sqrt (max
                (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)))
            (canonicalH2Polynomial (N := N + 1) (k := k)
              (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))) /
          radialNorm z.1)
      +
      f (normalizePi z.1) * f (normalizePi z.2) *
        projectedHermiteKernel (k := k) z.1 z.2
      ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))

/-- **Proposition 6.2.1, polynomial approximation of the quadratic form.**  For every Hermite level
`k ≥ 1` there is `K > 0` such that for all `N > 0` with `16(k + 2) ≤ N + 1` there is a polynomial
`q` of degree `≤ 5k + 6` with
`|canonicalPostLimitQuadraticForm N k f − ∫∫ f(x) f(y) q(⟨y, x⟩) dσ dσ| ≤ K ‖f‖²_{L²(σ)} / (N+2)²`
for every measurable `f ∈ L²(σ)`. -/
theorem exists_canonicalPostLimitPolynomial_quadraticForm_remainder_le_nsq
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ}, 0 < N → 16 * (k + 2) ≤ N + 1 →
      ∃ q : Polynomial ℝ,
      q.degree ≤ (5 * k + 6 : WithBot ℕ) ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      |canonicalPostLimitQuadraticForm N k f -
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1)
            ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2)))| ≤
        K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
          ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨K1, hK1, hrem1All⟩ :=
    exists_canonicalH1_polynomialized_remainder_lintegral_le_nsq
      k hk
  obtain ⟨K2, hK2, hrem2All⟩ :=
    exists_canonicalH2_polynomialized_remainder_lintegral_le_nsq
      k hk
  refine ⟨K1 + K2, add_pos hK1 hK2, ?_⟩
  intro N hN hdim
  obtain ⟨p1, hp1, hrem1⟩ := hrem1All hN hdim
  obtain ⟨pe, po, q2, hpe, hpo, hq2, hrem2⟩ := hrem2All hN hdim
  let p2 : MvPolynomial (Fin 3) ℝ := quadraticPolynomializedPart pe po q2
  have hp1' : p1.totalDegree ≤ 5 * k + 6 := hp1.trans (by omega)
  have hp2 : p2.totalDegree ≤ 5 * k + 6 := by
    dsimp [p2]
    exact totalDegree_quadraticPolynomializedPart_le_five_mul_add_six
      pe po q2 hpe hpo hq2
  obtain ⟨q, hq, hassemblyAll⟩ := exists_signedPostLimitPolynomial_quadraticForm
    (N := N) (k := k) (D := 5 * k + 6) p1 p2 (by omega) hp1' hp2
  refine ⟨q, hq, ?_⟩
  intro f hfmeas hf
  let γ : Measure (Fin (N + 2) → ℝ) := gaussianPi (N + 2)
  let σ : Measure (Fin (N + 2) → ℝ) := sphereLaw (N + 2)
  let G : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
    fun θ φ => f θ * f φ
  have hfint : Integrable f σ := by
    exact hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hG : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => G z.1 z.2) := by
    dsimp [G]
    fun_prop
  have hGint : Integrable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => G z.1 z.2)
      (σ.prod σ) := by
    exact hfint.mul_prod hfint
  have hassembly := hassemblyAll G hG (by simpa [σ] using hGint)
  let meanR : ℝ := ∫ u : Fin (N + 1) → ℝ,
    radialNorm u ∂(gaussianPi (N + 1))
  let I : ℝ := ∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2 ∂σ
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  let B1 : ℝ := K1 * I / n ^ 2
  let B2 : ℝ := K2 * I / n ^ 2
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun θ => sq_nonneg _)
  have hn : 0 < n := by
    dsimp [n]
    positivity
  have hB1 : 0 ≤ B1 := by
    dsimp [B1]
    positivity
  have hB2 : 0 ≤ B2 := by
    dsimp [B2]
    positivity
  have hmeanR : 0 ≤ meanR := by
    dsimp [meanR]
    exact integral_nonneg (fun u => Real.sqrt_nonneg _)
  let A1 : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    (N : ℝ) *
      (G (normalizePi z.1) (normalizePi z.2) *
        ((Real.sqrt (max
          (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1)
              (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
              (radialNorm z.2 * Real.sqrt (max
                (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)))
            (canonicalH1Polynomial (N := N) (k := k))) /
          (radialNorm z.1 * radialNorm z.2))
  let P1 : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    (N : ℝ) *
      (G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
            (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 /
          (radialNorm z.1 * radialNorm z.2))
  let E1 := fun z => A1 z - P1 z
  let A2 : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    (2 * meanR) *
      (G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1)
            (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
            (radialNorm z.2 * Real.sqrt (max
              (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)))
          (canonicalH2Polynomial (N := N + 1) (k := k)
            (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))) /
          radialNorm z.1)
  let P2 : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    (2 * meanR) *
      (G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
            (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p2 /
          radialNorm z.1)
  let E2 := fun z => A2 z - P2 z
  let H3 : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun z =>
    G (normalizePi z.1) (normalizePi z.2) *
      projectedHermiteKernel (k := k) z.1 z.2
  have hnormalizeFirst : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => normalizePi z.1) :=
    measurable_normalizePi.comp measurable_fst
  have hnormalizeSecond : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => normalizePi z.2) :=
    measurable_normalizePi.comp measurable_snd
  have hρ : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        normalizePi z.2 ⬝ᵥ normalizePi z.1) := by
    rw [show (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        normalizePi z.2 ⬝ᵥ normalizePi z.1) =
      fun z => ∑ i, normalizePi z.2 i * normalizePi z.1 i by rfl]
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp hnormalizeSecond).mul
      ((measurable_pi_apply i).comp hnormalizeFirst)
  have hδ : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        Real.sqrt (max (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)) := by
    fun_prop
  have hactualCoordinates : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        canonicalCoordinates (radialNorm z.1)
          (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
          (radialNorm z.2 * Real.sqrt (max
            (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))) :=
    measurable_canonicalCoordinates_comp
      (measurable_radialNorm.comp measurable_fst)
      ((measurable_radialNorm.comp measurable_snd).mul hρ)
      ((measurable_radialNorm.comp measurable_snd).mul hδ)
  have hradialCoordinates : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
          (normalizePi z.2 ⬝ᵥ normalizePi z.1)) :=
    measurable_canonicalCoordinates_comp
      (measurable_radialNorm.comp measurable_fst)
      (measurable_radialNorm.comp measurable_snd) hρ
  have hH1eval : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1)
            (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
            (radialNorm z.2 * Real.sqrt (max
              (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)))
          (canonicalH1Polynomial (N := N) (k := k))) :=
    (MvPolynomial.continuous_eval
      (canonicalH1Polynomial (N := N) (k := k))).measurable.comp hactualCoordinates
  have hH2eval : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1)
            (radialNorm z.2 * (normalizePi z.2 ⬝ᵥ normalizePi z.1))
            (radialNorm z.2 * Real.sqrt (max
              (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0)))
          (canonicalH2Polynomial (N := N + 1) (k := k)
            (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) :=
    (MvPolynomial.continuous_eval
      (canonicalH2Polynomial (N := N + 1) (k := k)
        (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))).measurable.comp
      hactualCoordinates
  have hp1eval : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
            (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1) :=
    (MvPolynomial.continuous_eval p1).measurable.comp hradialCoordinates
  have hp2eval : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
            (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p2) :=
    (MvPolynomial.continuous_eval p2).measurable.comp hradialCoordinates
  have hfFirst : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        f (normalizePi z.1)) := hfmeas.comp hnormalizeFirst
  have hfSecond : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        f (normalizePi z.2)) := hfmeas.comp hnormalizeSecond
  have hrFirst : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => radialNorm z.1) :=
    measurable_radialNorm.comp measurable_fst
  have hrSecond : Measurable
      (fun z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => radialNorm z.2) :=
    measurable_radialNorm.comp measurable_snd
  have hE1meas : Measurable E1 := by
    dsimp [E1, A1, P1, G]
    exact (measurable_const.mul
      (((hfFirst.mul hfSecond).mul (hδ.inv.mul hH1eval)).div
        (hrFirst.mul hrSecond))).sub
      (measurable_const.mul
        (((hfFirst.mul hfSecond).mul hp1eval).div (hrFirst.mul hrSecond)))
  have hE2meas : Measurable E2 := by
    dsimp [E2, A2, P2, G, meanR, p2]
    exact (measurable_const.mul
      (((hfFirst.mul hfSecond).mul hH2eval).div hrFirst)).sub
      (measurable_const.mul
        (((hfFirst.mul hfSecond).mul hp2eval).div hrFirst))
  have hE1abs (x y : Fin (N + 2) → ℝ) :
      |E1 (x, y)| =
        |f (normalizePi x)| * |f (normalizePi y)| *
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
                  (normalizePi y ⬝ᵥ normalizePi x)) p1| /
            (radialNorm x * radialNorm y)) := by
    have hx : 0 ≤ radialNorm x := Real.sqrt_nonneg _
    have hy : 0 ≤ radialNorm y := Real.sqrt_nonneg _
    have hNr : (0 : ℝ) ≤ (N : ℝ) := by positivity
    dsimp [E1, A1, P1, G]
    rw [show (N : ℝ) *
          (f (normalizePi x) * f (normalizePi y) *
            ((Real.sqrt (max
              (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm x)
                  (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                  (radialNorm y * Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                (canonicalH1Polynomial (N := N) (k := k))) /
              (radialNorm x * radialNorm y)) -
          (N : ℝ) *
            (f (normalizePi x) * f (normalizePi y) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm x) (radialNorm y)
                  (normalizePi y ⬝ᵥ normalizePi x)) p1 /
                (radialNorm x * radialNorm y)) =
        f (normalizePi x) * f (normalizePi y) *
          ((N : ℝ) *
            ((Real.sqrt (max
              (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹ *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm x)
                  (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                  (radialNorm y * Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                (canonicalH1Polynomial (N := N) (k := k)) -
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm x) (radialNorm y)
                  (normalizePi y ⬝ᵥ normalizePi x)) p1) /
            (radialNorm x * radialNorm y)) by ring]
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul]
    simp only [abs_of_nonneg hNr, abs_of_nonneg hx, abs_of_nonneg hy]
  have hE2abs (x y : Fin (N + 2) → ℝ) :
      |E2 (x, y)| =
        |f (normalizePi x)| * |f (normalizePi y)| *
          ((2 * meanR) *
            |MvPolynomial.eval
                (canonicalCoordinates (radialNorm x)
                  (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                  (radialNorm y * Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                (canonicalH2Polynomial (N := N + 1) (k := k)
                  (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))) -
              (MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x) (radialNorm y)
                    (normalizePi y ⬝ᵥ normalizePi x)) pe +
                q2.eval (normalizePi y ⬝ᵥ normalizePi x) *
                  MvPolynomial.eval
                    (canonicalCoordinates (radialNorm x) (radialNorm y)
                      (normalizePi y ⬝ᵥ normalizePi x)) po)| /
            radialNorm x) := by
    have hx : 0 ≤ radialNorm x := Real.sqrt_nonneg _
    dsimp [E2, A2, P2, G]
    rw [eval_quadraticPolynomializedPart]
    rw [show (2 * meanR) *
          (f (normalizePi x) * f (normalizePi y) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                (radialNorm y * Real.sqrt (max
                  (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
              (canonicalH2Polynomial (N := N + 1) (k := k)
                (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))) /
              radialNorm x) -
          (2 * meanR) *
            (f (normalizePi x) * f (normalizePi y) *
              (MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x) (radialNorm y)
                    (normalizePi y ⬝ᵥ normalizePi x)) pe +
                q2.eval (normalizePi y ⬝ᵥ normalizePi x) *
                  MvPolynomial.eval
                    (canonicalCoordinates (radialNorm x) (radialNorm y)
                      (normalizePi y ⬝ᵥ normalizePi x)) po) /
              radialNorm x) =
        f (normalizePi x) * f (normalizePi y) *
          ((2 * meanR) *
            (MvPolynomial.eval
                (canonicalCoordinates (radialNorm x)
                  (radialNorm y * (normalizePi y ⬝ᵥ normalizePi x))
                  (radialNorm y * Real.sqrt (max
                    (1 - (normalizePi y ⬝ᵥ normalizePi x) ^ 2) 0)))
                (canonicalH2Polynomial (N := N + 1) (k := k)
                  (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))) -
              (MvPolynomial.eval
                  (canonicalCoordinates (radialNorm x) (radialNorm y)
                    (normalizePi y ⬝ᵥ normalizePi x)) pe +
                q2.eval (normalizePi y ⬝ᵥ normalizePi x) *
                  MvPolynomial.eval
                    (canonicalCoordinates (radialNorm x) (radialNorm y)
                      (normalizePi y ⬝ᵥ normalizePi x)) po)) /
            radialNorm x) by ring]
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_mul]
    norm_num [abs_of_nonneg hmeanR, abs_of_nonneg hx]
  have hrem1' : (∫⁻ x, ∫⁻ y, ENNReal.ofReal |E1 (x, y)| ∂γ ∂γ) ≤
      ENNReal.ofReal B1 := by
    simpa only [γ, B1, I, n, hE1abs] using hrem1 f hfmeas hf
  have hrem2' : (∫⁻ x, ∫⁻ y, ENNReal.ofReal |E2 (x, y)| ∂γ ∂γ) ≤
      ENNReal.ofReal B2 := by
    simpa only [γ, B2, I, n, hE2abs, meanR] using hrem2 f hfmeas hf
  obtain ⟨hE1int, hE1le⟩ :=
    integrable_and_abs_integral_prod_le_of_lintegral_abs_le_ofReal
      hE1meas hB1 hrem1'
  obtain ⟨hE2int, hE2le⟩ :=
    integrable_and_abs_integral_prod_le_of_lintegral_abs_le_ofReal
      hE2meas hB2 hrem2'
  have hP1int : Integrable P1 (γ.prod γ) := by
    have hbase := integrable_eval_canonical_divBoth
      (N := N + 2) (by omega : 2 ≤ N + 2) hG
      (by simpa [σ] using hGint) p1
    simpa [P1, γ] using hbase.const_mul (N : ℝ)
  have hP2int : Integrable P2 (γ.prod γ) := by
    have hbase := integrable_eval_canonical_divFirst
      (N := N + 2) (by omega : 2 ≤ N + 2) hG
      (by simpa [σ] using hGint) p2
    simpa [P2, γ] using hbase.const_mul (2 * meanR)
  have hA1int : Integrable A1 (γ.prod γ) := by
    apply (hE1int.add hP1int).congr
    filter_upwards [] with z
    dsimp [E1]
    ring
  have hA2int : Integrable A2 (γ.prod γ) := by
    apply (hE2int.add hP2int).congr
    filter_upwards [] with z
    dsimp [E2]
    ring
  have hH3int : Integrable H3 (γ.prod γ) := by
    simpa [H3, G, γ, σ] using
      (integrable_projectedHermiteKernel_normalizePi
        (n := N + 2) (k := k) (by omega) hG (by simpa [σ] using hGint))
  have hdiff1 :
      (∫ z, A1 z ∂(γ.prod γ)) - (∫ z, P1 z ∂(γ.prod γ)) =
        ∫ z, E1 z ∂(γ.prod γ) := by
    rw [← integral_sub hA1int hP1int]
  have hdiff2 :
      (∫ z, A2 z ∂(γ.prod γ)) - (∫ z, P2 z ∂(γ.prod γ)) =
        ∫ z, E2 z ∂(γ.prod γ) := by
    rw [← integral_sub hA2int hP2int]
  have hassembly' :
      (∫ z, P1 z ∂(γ.prod γ)) - (∫ z, P2 z ∂(γ.prod γ)) +
          ∫ z, H3 z ∂(γ.prod γ) =
        ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1) ∂(σ.prod σ) := by
    have hP1form :
        (∫ z, P1 z ∂(γ.prod γ)) =
          (N : ℝ) * ∫ z,
            G (normalizePi z.1) (normalizePi z.2) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                  (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 /
                (radialNorm z.1 * radialNorm z.2) ∂(γ.prod γ) := by
      dsimp [P1]
      rw [integral_const_mul]
    have hP2form :
        (∫ z, P2 z ∂(γ.prod γ)) =
          (2 * meanR) * ∫ z,
            G (normalizePi z.1) (normalizePi z.2) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                  (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p2 /
                radialNorm z.1 ∂(γ.prod γ) := by
      dsimp [P2]
      rw [integral_const_mul]
    rw [hP1form, hP2form]
    simpa [γ, σ, G, H3, meanR] using hassembly
  have hsource :
      canonicalPostLimitQuadraticForm N k f =
        (∫ z, A1 z ∂(γ.prod γ)) - (∫ z, A2 z ∂(γ.prod γ)) +
          ∫ z, H3 z ∂(γ.prod γ) := by
    change (∫ z, A1 z - A2 z + H3 z ∂(γ.prod γ)) = _
    have hsum := integral_add' (hA1int.sub hA2int) hH3int
    simp only [Pi.sub_apply, Pi.add_apply] at hsum
    rw [hsum, integral_sub hA1int hA2int]
  have herror :
      canonicalPostLimitQuadraticForm N k f -
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1) ∂(σ.prod σ) =
        (∫ z, E1 z ∂(γ.prod γ)) - (∫ z, E2 z ∂(γ.prod γ)) := by
    rw [hsource, ← hassembly']
    linarith [hdiff1, hdiff2]
  rw [show sphereLaw (N + 2) = σ by rfl, herror]
  calc
    |(∫ z, E1 z ∂(γ.prod γ)) - (∫ z, E2 z ∂(γ.prod γ))| ≤
        |∫ z, E1 z ∂(γ.prod γ)| + |∫ z, E2 z ∂(γ.prod γ)| :=
      abs_sub _ _
    _ ≤ B1 + B2 := add_le_add hE1le hE2le
    _ = (K1 + K2) *
        (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2 ∂(sphereLaw (N + 2))) /
          ((N + 2 : ℕ) : ℝ) ^ 2 := by
      simp only [B1, B2, I, n, σ]
      ring

end

end UniqueGames.EldanMoshkovitz
