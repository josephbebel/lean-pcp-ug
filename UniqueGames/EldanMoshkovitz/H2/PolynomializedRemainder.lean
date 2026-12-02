import UniqueGames.EldanMoshkovitz.H2.SourceRemainder

/-!
# Source remainder for the polynomialized canonical `h₂` term

This file bounds the remainder in the `h₂` term of Proposition 6.2.1 of Eldan–Moshkovitz
(*Reduction From Non-Unique Games To Boolean Unique Games*). After the quadratic split
`Pe + δ · Po` of the canonical `h₂` polynomial, with `δ = (1 - ρ²)^{1/2}`, only the odd part is
approximated: `δ` is replaced by a polynomial `q(ρ)`. The error is controlled by reflection
`δ ↦ -δ` of the canonical projected Hermite kernel. With `M = k + 2` the source-integrated error
is `O_k(‖f‖²_{L²(σ)} / (N + 2)²)` (`exists_canonicalH2_polynomialized_remainder_lintegral_le_nsq`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- Integrated error of replacing `δ` by `q(ρ)` in the canonical `h₂` polynomial at Taylor
order `M ≥ 2`. There is `Cp > 0` such that for `N > 0` with `16M ≤ N + 1` there are `pe, po`
(of degrees at most `3k`, resp. `po = 0` or `deg po < 3k`) and `q` of degree at most `2M + 2`
with the following property: for every measurable `f ∈ L²(σ)`, the integral over two
independent Gaussians of `|f(x/‖x‖)| |f(y/‖y‖)|` times
`2 E‖z‖ · |canonicalH2Polynomial (‖x‖, ‖y‖ρ, ‖y‖δ) - (Pe + q(ρ) Po)(‖x‖, ‖y‖, ρ)| / ‖x‖`
is bounded by an explicit product of two radial moments, `‖f‖²_{L²(σ)}` and the angular Taylor
remainder. -/
theorem exists_canonicalH2_polynomialized_remainder_lintegral_le
    (k M : ℕ) (hk : 1 ≤ k) (hM : 2 ≤ M) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {N : ℕ}, 0 < N → 16 * M ≤ N + 1 →
      ∃ pe po : MvPolynomial (Fin 3) ℝ, ∃ q : Polynomial ℝ,
      pe.totalDegree ≤ 3 * k ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) ∧
      q.natDegree ≤ 2 * M + 2 ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              (2 * (∫ z : Fin (N + 1) → ℝ,
                  radialNorm z ∂(gaussianPi (N + 1))) *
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
                    q.eval (normalizePi y ⬝ᵥ normalizePi x) *
                      MvPolynomial.eval
                        (canonicalCoordinates (radialNorm x) (radialNorm y)
                          (normalizePi y ⬝ᵥ normalizePi x)) po)| /
                  radialNorm x))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          ((2 * (∫ z : Fin (N + 1) → ℝ,
              radialNorm z ∂(gaussianPi (N + 1))) * Cp) *
            (Real.sqrt
                ((2 : ℝ) ^ (k - 1) *
                  (((N + 2 : ℕ) : ℝ) ^ k * (2 / ((N + 2 : ℕ) : ℝ)) +
                    ((N + 2 : ℕ) : ℝ) ^ (k - 1) *
                      (4 * ((2 * k - 2).factorial : ℝ)))) *
              Real.sqrt
                ((2 : ℝ) ^ (k - 1) *
                  (((N + 2 : ℕ) : ℝ) ^ k * (4 * ((2 * k).factorial : ℝ)) +
                    ((N + 2 : ℕ) : ℝ) ^ k)) *
              ((∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
                  ∂(sphereLaw (N + 2))) *
                (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                  Real.sqrt ((2 / ((N + 2 : ℕ) : ℝ)) ^ (4 * M))) ^
                    (1 / (2 : ℝ))))) := by
  obtain ⟨Cp, hCp, hpoint⟩ :=
    exists_canonicalH2_polynomialized_pointwise_error_le k M
  refine ⟨Cp, hCp, ?_⟩
  intro N hN hdim
  obtain ⟨pe, po, q, hpe, hpo, hqdeg, herror⟩ :=
    hpoint (N + 1) (by omega)
      (Fin.last (N + 1)) (Fin.castSucc (Fin.last N))
      (Fin.castSucc_ne_last (Fin.last N)).symm
  refine ⟨pe, po, q, hpe, hpo, hqdeg, ?_⟩
  intro f hfmeas hf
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
  let approxVal : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    MvPolynomial.eval
        (canonicalCoordinates (radialNorm x) (radialNorm y)
          (ρ (normalizePi x) (normalizePi y))) pe +
      q.eval (ρ (normalizePi x) (normalizePi y)) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm x) (radialNorm y)
            (ρ (normalizePi x) (normalizePi y))) po
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun θ φ =>
    ENNReal.ofReal (|f θ| * |f φ| * |ρ θ φ| ^ (2 * M))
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
    dsimp [G, ρ]
    fun_prop
  have hGle :
      (∫⁻ θ, ∫⁻ φ, G θ φ ∂σ ∂σ) ≤ ENNReal.ofReal (I * T) := by
    simpa [G, ρ, n, σ, I, T, dotProduct_comm] using
      (lintegral_sphere_double_weighted_direction_even_moment_le
        (n := n) (j := M) (by dsimp [n]; omega) f hf)
  have hRameas : Measurable Ra := by
    dsimp [Ra]
    exact ((((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k).sqrt.div
      measurable_radialNorm)
  have hRbmeas : Measurable Rb := by
    dsimp [Rb]
    exact (((measurable_radialNorm.pow_const 2).add measurable_const).pow_const k).sqrt
  have hRainv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = Ra x := by
    intro Q x
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    rw [show Ra ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) =
        Real.sqrt ((radialNorm
          ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) ^ 2 + (n : ℝ)) ^ k) /
          radialNorm ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) by rfl,
      radialNorm_mulVec (isCoIsometry_transpose hQ)]
  have hRbinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ y) = Rb y := by
    intro Q y
    have hQ : IsCoIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
    rw [show Rb ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ y) =
        Real.sqrt ((radialNorm
          ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ y) ^ 2 + (n : ℝ)) ^ k) by rfl,
      radialNorm_mulVec (isCoIsometry_transpose hQ)]
  have hRanon : ∀ x, 0 ≤ Ra x := fun x =>
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRbnon : ∀ y, 0 ≤ Rb y := fun y => Real.sqrt_nonneg _
  have hRasq_eq (x : Fin n → ℝ) :
      Ra x ^ 2 = (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2 := by
    dsimp [Ra]
    rw [div_pow, Real.sq_sqrt]
    positivity
  have hRbsq_eq (y : Fin n → ℝ) :
      Rb y ^ 2 = (radialNorm y ^ 2 + (n : ℝ)) ^ k := by
    dsimp [Rb]
    rw [Real.sq_sqrt]
    positivity
  have hRasq : Integrable (fun x => Ra x ^ 2) γ := by
    convert integrable_pow_sq_add_dim_div_radialNorm_sq
      (n := n) (k := k) hk (by dsimp [n]; omega) using 1
    funext x
    exact hRasq_eq x
  have hRbsq : Integrable (fun y => Rb y ^ 2) γ := by
    convert integrable_pow_sq_add_dim (n := n) (k := k) using 1
    funext y
    exact hRbsq_eq y
  have hRale : (∫ x, Ra x ^ 2 ∂γ) ≤ Ba := by
    calc
      (∫ x, Ra x ^ 2 ∂γ) =
          ∫ x, (radialNorm x ^ 2 + (n : ℝ)) ^ k / radialNorm x ^ 2
            ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              exact hRasq_eq x
      _ ≤ Ba := by
        simpa [Ba] using integral_pow_sq_add_dim_div_radialNorm_sq_le
          (n := n) (k := k) hk (by dsimp [n]; omega)
  have hRble : (∫ y, Rb y ^ 2 ∂γ) ≤ Bb := by
    calc
      (∫ y, Rb y ^ 2 ∂γ) =
          ∫ y, (radialNorm y ^ 2 + (n : ℝ)) ^ k ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with y
              exact hRbsq_eq y
      _ ≤ Bb := by
        simpa [Bb] using integral_pow_sq_add_dim_le (n := n) (k := k) (by omega)
  have hBa : 0 ≤ Ba := by dsimp [Ba]; positivity
  have hBb : 0 ≤ Bb := by dsimp [Bb]; positivity
  have hfactor :=
    lintegral_prod_normalizePi_mul_asymmetricInvariantWeights_le
      (N := n) (G := G) (A := ENNReal.ofReal (I * T))
      (Ra := Ra) (Rb := Rb) (Ba := Ba) (Bb := Bb)
      (by dsimp [n]; omega) hGmeas hGle hRameas hRbmeas hRainv hRbinv
      hRanon hRbnon hRasq hRbsq hBa hBb hRale hRble
  have hmeanR : 0 ≤ meanR := by
    dsimp [meanR]
    exact integral_nonneg (fun z => Real.sqrt_nonneg _)
  have hsource_le (x y : Fin n → ℝ) :
      |f (normalizePi x)| * |f (normalizePi y)| *
          (2 * meanR * |polyVal x y - approxVal x y| / radialNorm x) ≤
        (2 * meanR * Cp) *
          (ENNReal.toReal (G (normalizePi x) (normalizePi y)) * Ra x * Rb y) := by
    by_cases hx : x = 0
    · subst x
      simp only [radialNorm, dotProduct_zero, Real.sqrt_zero, div_zero, mul_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hRanon 0)) (hRbnon y))
    have hrx : 0 < radialNorm x := Real.sqrt_pos.2 (dotProduct_self_pos hx)
    have hρsq :
        (ρ (normalizePi x) (normalizePi y)) ^ 2 ≤ 1 := by
      by_cases hy : y = 0
      · subst y
        simp [ρ, normalizePi]
      · exact Gaussian.sq_dotProduct_le_one_of_unit
          (dotProduct_self_normalizePi hy) (dotProduct_self_normalizePi hx)
    have herr := herror (radialNorm x) (radialNorm y)
      (ρ (normalizePi x) (normalizePi y)) hρsq
    have hdimCast : (((N + 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by
      norm_num [n, Nat.cast_add]
      ring
    rw [hdimCast] at herr
    have hdiv : |polyVal x y - approxVal x y| / radialNorm x ≤
        (Cp * |ρ (normalizePi x) (normalizePi y)| ^ (2 * M) *
          Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
          Real.sqrt ((radialNorm y ^ 2 + (n : ℝ)) ^ k)) / radialNorm x := by
      apply div_le_div_of_nonneg_right
      · simpa [polyVal, approxVal, δ] using herr
      · exact hrx.le
    have hcoeff : 0 ≤
        2 * meanR * (|f (normalizePi x)| * |f (normalizePi y)|) := by
      positivity
    have hGreal : ENNReal.toReal (G (normalizePi x) (normalizePi y)) =
        |f (normalizePi x)| * |f (normalizePi y)| *
          |ρ (normalizePi x) (normalizePi y)| ^ (2 * M) := by
      dsimp [G]
      rw [ENNReal.toReal_ofReal]
      positivity
    calc
      |f (normalizePi x)| * |f (normalizePi y)| *
          (2 * meanR * |polyVal x y - approxVal x y| / radialNorm x) =
        (2 * meanR * (|f (normalizePi x)| * |f (normalizePi y)|)) *
          (|polyVal x y - approxVal x y| / radialNorm x) := by ring
      _ ≤ (2 * meanR * (|f (normalizePi x)| * |f (normalizePi y)|)) *
          ((Cp * |ρ (normalizePi x) (normalizePi y)| ^ (2 * M) *
            Real.sqrt ((radialNorm x ^ 2 + (n : ℝ)) ^ k) *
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
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hRanon x)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (by dsimp [G]; simp)]
  have hscale :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (2 * meanR * Cp) * H x y ∂γ ∂γ) =
        ENNReal.ofReal (2 * meanR * Cp) * ∫⁻ x, ∫⁻ y, H x y ∂γ ∂γ :=
    lintegral_prod_const_mul γ γ _ H hHmeas
  calc
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f (normalizePi x)| * |f (normalizePi y)| *
            (2 * meanR * |polyVal x y - approxVal x y| / radialNorm x)) ∂γ ∂γ ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (2 * meanR * Cp) * H x y ∂γ ∂γ := by
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro y
        change ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              (2 * meanR * |polyVal x y - approxVal x y| / radialNorm x)) ≤
          ENNReal.ofReal (2 * meanR * Cp) * H x y
        rw [← hHreal, ← ENNReal.ofReal_mul hscale_nonneg]
        exact ENNReal.ofReal_le_ofReal (hsource_le x y)
    _ = ENNReal.ofReal (2 * meanR * Cp) *
        ∫⁻ x, ∫⁻ y, H x y ∂γ ∂γ := hscale
    _ ≤ ENNReal.ofReal (2 * meanR * Cp) *
        (ENNReal.ofReal (Real.sqrt Ba) * ENNReal.ofReal (Real.sqrt Bb) *
          ENNReal.ofReal (I * T)) := by
      gcongr
    _ = ENNReal.ofReal
        ((2 * meanR * Cp) * (Real.sqrt Ba * Real.sqrt Bb * (I * T))) := by
      rw [ENNReal.ofReal_mul hscale_nonneg,
        ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg Ba) (Real.sqrt_nonneg Bb)),
        ENNReal.ofReal_mul (Real.sqrt_nonneg Ba)]
    _ = _ := by
      simp only [meanR, Ba, Bb, I, T, n, σ]

/-- `exists_canonicalH2_polynomialized_remainder_lintegral_le` at `M = k + 2`: there is `K > 0`,
depending only on `k ≥ 1`, such that for `N > 0` with `16(k + 2) ≤ N + 1` the source-integrated `h₂` polynomialization error is at most
`K ‖f‖²_{L²(σ)} / (N + 2)²` for every measurable `f ∈ L²(σ)`. -/
theorem exists_canonicalH2_polynomialized_remainder_lintegral_le_nsq
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ}, 0 < N → 16 * (k + 2) ≤ N + 1 →
      ∃ pe po : MvPolynomial (Fin 3) ℝ, ∃ q : Polynomial ℝ,
      pe.totalDegree ≤ 3 * k ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) ∧
      q.natDegree ≤ 2 * (k + 2) + 2 ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (|f (normalizePi x)| * |f (normalizePi y)| *
              (2 * (∫ z : Fin (N + 1) → ℝ,
                  radialNorm z ∂(gaussianPi (N + 1))) *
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
                    q.eval (normalizePi y ⬝ᵥ normalizePi x) *
                      MvPolynomial.eval
                        (canonicalCoordinates (radialNorm x) (radialNorm y)
                          (normalizePi y ⬝ᵥ normalizePi x)) po)| /
                  radialNorm x))
            ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) ≤
        ENNReal.ofReal
          (K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
            ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨Cp, hCp, hsourceAll⟩ :=
    exists_canonicalH2_polynomialized_remainder_lintegral_le
      k (k + 2) hk (by omega)
  let Da : ℝ := (2 : ℝ) ^ (k - 1) *
    (2 + 4 * ((2 * k - 2).factorial : ℝ))
  let Db : ℝ := (2 : ℝ) ^ (k - 1) *
    (4 * ((2 * k).factorial : ℝ) + 1)
  let E : ℝ :=
    (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
      (2 : ℝ) ^ (k + 2)
  let K0 : ℝ := 2 * Cp * Real.sqrt (Da * Db) * E
  let K : ℝ := K0 + 1
  have hDa : 0 ≤ Da := by dsimp [Da]; positivity
  have hDb : 0 ≤ Db := by dsimp [Db]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro N hN hdim
  obtain ⟨pe, po, q, hpe, hpo, hqdeg, hsource⟩ :=
    hsourceAll hN hdim
  refine ⟨pe, po, q, hpe, hpo, hqdeg, ?_⟩
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  let meanR : ℝ :=
    ∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))
  let Ba : ℝ := (2 : ℝ) ^ (k - 1) *
    (n ^ k * (2 / n) +
      n ^ (k - 1) * (4 * ((2 * k - 2).factorial : ℝ)))
  let Bb : ℝ := (2 : ℝ) ^ (k - 1) *
    (n ^ k * (4 * ((2 * k).factorial : ℝ)) + n ^ k)
  let T : ℝ :=
    (Real.sqrt (4 * ((8 * (k + 2)).factorial : ℝ)) *
      Real.sqrt ((2 / n) ^ (4 * (k + 2)))) ^ (1 / (2 : ℝ))
  intro f hfmeas hf
  let I : ℝ :=
    ∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2 ∂(sphereLaw (N + 2))
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun θ => sq_nonneg _)
  calc
    _ ≤ ENNReal.ofReal
        ((2 * meanR * Cp) *
          (Real.sqrt Ba * Real.sqrt Bb * (I * T))) := hsource f hfmeas hf
    _ ≤ ENNReal.ofReal (K * I / n ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have hend := canonicalH2_explicit_remainder_le_nsq
        (N := N) (k := k) hN hk
        (Cp := Cp / 2) (C := 1) (I := I) (by positivity) (by norm_num) hI
      have hendRaw :
          (2 * meanR * (Cp / 2)) *
              (Real.sqrt Ba * Real.sqrt Bb * ((2 * 1) * (I * T))) ≤
            (4 * (Cp / 2) * 1 * Real.sqrt (Da * Db) * E) * I / n ^ 2 := by
        change
          (2 * meanR * (Cp / 2)) *
              (Real.sqrt Ba * Real.sqrt Bb * ((2 * 1) * (I * T))) ≤
            (4 * (Cp / 2) * 1 * Real.sqrt (Da * Db) * E) * I / n ^ 2 at hend
        exact hend
      have hend' :
          (2 * meanR * Cp) *
              (Real.sqrt Ba * Real.sqrt Bb * (I * T)) ≤
            K0 * I / n ^ 2 := by
        have hleft :
            (2 * meanR * (Cp / 2)) *
                (Real.sqrt Ba * Real.sqrt Bb * ((2 * 1) * (I * T))) =
              (2 * meanR * Cp) *
                (Real.sqrt Ba * Real.sqrt Bb * (I * T)) := by ring
        have hright :
            (4 * (Cp / 2) * 1 * Real.sqrt (Da * Db) * E) * I / n ^ 2 =
              K0 * I / n ^ 2 := by
          dsimp [K0]
          ring
        rw [hleft, hright] at hendRaw
        exact hendRaw
      calc
        _ ≤ K0 * I / n ^ 2 := hend'
        _ ≤ K * I / n ^ 2 := by
          have hK0K : K0 ≤ K := by dsimp [K]; linarith
          gcongr
    _ = _ := by rfl

end

end UniqueGames.EldanMoshkovitz
