import UniqueGames.EldanMoshkovitz.Taylor.GaussianSource
import UniqueGames.EldanMoshkovitz.Radial.InverseEven
import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalPolynomial

/-!
# Radial collapse of canonical source polynomials

This file formalizes the polar-integration step in the proof of Proposition 6.2.1 of
Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*. For independent
standard Gaussian vectors `x, y` in `ℝᴺ`, write `x = |x| θ` and `y = |y| φ`; the radii are
independent of the directions, which are uniform on the sphere. Hence for a signed kernel `G` on
pairs of directions and nonnegative rotation-invariant weights `Ra, Rb`,
`𝔼 G(θ, φ) Ra(x) Rb(y) = 𝔼 Ra · 𝔼 Rb · 𝔼_{σ×σ} G`
(`integral_prod_normalizePi_mul_invariantWeights`).

Applied monomial by monomial, this collapses a three-variable polynomial `p(|x|, |y|, ⟨φ, θ⟩)`
divided by `|x| |y|` (the `h₁` term) or by `|x|` (the `h₂` term) to a one-variable polynomial
in `⟨φ, θ⟩`, `radialCollapseDivBoth` or `radialCollapseDivFirst`, whose coefficients are
Gaussian radial moments. The last section does the same for a general multivariate polynomial
in `x` and `y` (the `h₃` term), via `radializeMvPolynomial`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- A radial monomial divided by one radius is integrable in dimension at least two. -/
lemma integrable_radialNorm_pow_div
    {N d : ℕ} (hN : 2 ≤ N) :
    Integrable
      (fun x : Fin N → ℝ => radialNorm x ^ d / radialNorm x)
      (gaussianPi N) := by
  cases d with
  | zero =>
      have h := integrable_inv_natPow_gaussianPi (n := N) (q := 1) (by omega)
      convert h using 1
      funext x
      rw [norm_toLp_eq_sqrt_dotProduct]
      simp [radialNorm, Real.rpow_neg_one]
  | succ d =>
      have hpow : Integrable
          (fun x : Fin N → ℝ => radialNorm x ^ d)
          (gaussianPi N) :=
        integrable_radialNorm_pow_gaussianPi
      apply hpow.congr
      filter_upwards [ae_ne_zero_gaussianPi (n := N) (by omega)] with x hx
      have hr : radialNorm x ≠ 0 := by
        rw [radialNorm, Real.sqrt_ne_zero']
        exact dotProduct_self_pos hx
      simp [pow_succ, hr]

/-- Integrability of a signed angular kernel `G(θ, φ)` multiplied by two integrable nonnegative
rotation-invariant weights `Ra(x) Rb(y)` under the product Gaussian; used for
`integral_prod_normalizePi_mul_invariantWeights`. -/
lemma integrable_prod_normalizePi_mul_invariantWeights
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    {Ra Rb : (Fin N → ℝ) → ℝ}
    (hRa : Measurable Ra) (hRb : Measurable Rb)
    (hRai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x)
    (hRbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y)
    (hRaint : Integrable Ra (gaussianPi N))
    (hRbint : Integrable Rb (gaussianPi N))
    (hRan : ∀ x, 0 ≤ Ra x) (hRbn : ∀ x, 0 ≤ Rb x) :
    Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2) * Ra p.1 * Rb p.2)
      ((gaussianPi N).prod (gaussianPi N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |G (normalizePi p.1) (normalizePi p.2)| *
      ENNReal.ofReal (Ra p.1) * ENNReal.ofReal (Rb p.2)
  have hGsource : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2)) := by
    exact hG.comp ((measurable_normalizePi.comp measurable_fst).prodMk
      (measurable_normalizePi.comp measurable_snd))
  have hF : Measurable F := by
    exact ((ENNReal.measurable_ofReal.comp (measurable_abs.comp hGsource)).mul
      (ENNReal.measurable_ofReal.comp (hRa.comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp (hRb.comp measurable_snd))
  have hGenn : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ENNReal.ofReal |G p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hG)
  have hRaE : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (Ra x)) :=
    ENNReal.measurable_ofReal.comp hRa
  have hRbE : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (Rb x)) :=
    ENNReal.measurable_ofReal.comp hRb
  have hfactor := lintegral_prod_normalizePi_mul_invariantWeights_eq
    (N := N) (G := fun θ φ => ENNReal.ofReal |G θ φ|)
    (Ra := fun x => ENNReal.ofReal (Ra x))
    (Rb := fun y => ENNReal.ofReal (Rb y))
    hN hGenn hRaE hRbE
    (fun Q x => by rw [hRai Q x])
    (fun Q y => by rw [hRbi Q y])
  have hRa_lt : (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ) < (⊤ : ℝ≥0∞) :=
    hRaint.lintegral_lt_top
  have hRb_lt : (∫⁻ x, ENNReal.ofReal (Rb x) ∂γ) < (⊤ : ℝ≥0∞) :=
    hRbint.lintegral_lt_top
  have hangle_iter :
      (∫⁻ θ, ∫⁻ φ, ENNReal.ofReal |G θ φ| ∂σ ∂σ) < (⊤ : ℝ≥0∞) := by
    rw [← MeasureTheory.lintegral_prod
      (μ := σ) (ν := σ)
      (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal |G p.1 p.2|)
      hGenn.aemeasurable]
    simpa [σ, Real.norm_eq_abs] using hGint.norm.lintegral_lt_top
  have hFprod :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) <
        (⊤ : ℝ≥0∞) := by
    have hfactor' :
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
          (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ) *
            (∫⁻ y, ENNReal.ofReal (Rb y) ∂γ) *
              ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal |G θ φ| ∂σ ∂σ := by
      calc
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
            ∫⁻ x, ∫⁻ y, F (x, y) ∂γ ∂γ :=
          MeasureTheory.lintegral_prod F hF.aemeasurable
        _ = _ := by simpa [F, γ, σ] using hfactor
    rw [hfactor']
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hRa_lt hRb_lt) hangle_iter
  let W : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    G (normalizePi p.1) (normalizePi p.2) * Ra p.1 * Rb p.2
  have hWmeas : Measurable W :=
    (hGsource.mul (hRa.comp measurable_fst)).mul
      (hRb.comp measurable_snd)
  refine ⟨hWmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), ‖W p‖ₑ ∂(γ.prod γ)) =
        ∫⁻ p, F p ∂(γ.prod γ) := by
      apply lintegral_congr
      intro p
      dsimp [W, F]
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul,
        ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        ENNReal.ofReal_mul (abs_nonneg _),
        abs_of_nonneg (hRan p.1), abs_of_nonneg (hRbn p.2)]
    _ < (⊤ : ℝ≥0∞) := hFprod

/-- Signed polar factorization: if `G` is integrable on the product of sphere laws and `Ra, Rb`
are measurable, integrable, nonnegative and rotation-invariant, then
`𝔼_{x,y} G(x/|x|, y/|y|) Ra(x) Rb(y) = 𝔼 Ra · 𝔼 Rb · 𝔼_{θ,φ ∼ σ} G(θ, φ)`. -/
theorem integral_prod_normalizePi_mul_invariantWeights
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    {Ra Rb : (Fin N → ℝ) → ℝ}
    (hRa : Measurable Ra) (hRb : Measurable Rb)
    (hRai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x)
    (hRbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y)
    (hRaint : Integrable Ra (gaussianPi N))
    (hRbint : Integrable Rb (gaussianPi N))
    (hRan : ∀ x, 0 ≤ Ra x) (hRbn : ∀ x, 0 ≤ Rb x) :
    ∫ x, ∫ y,
        G (normalizePi x) (normalizePi y) * Ra x * Rb y
        ∂(gaussianPi N) ∂(gaussianPi N) =
      (∫ x, Ra x ∂(gaussianPi N)) *
        (∫ y, Rb y ∂(gaussianPi N)) *
          ∫ θ, ∫ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let W : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    G (normalizePi p.1) (normalizePi p.2) * Ra p.1 * Rb p.2
  have hW : Integrable W (γ.prod γ) := by
    simpa [W, γ] using integrable_prod_normalizePi_mul_invariantWeights
      hN hG hGint hRa hRb hRai hRbi hRaint hRbint hRan hRbn
  have hWmeas : Measurable W := by
    dsimp [W]
    exact ((hG.comp ((measurable_normalizePi.comp measurable_fst).prodMk
      (measurable_normalizePi.comp measurable_snd))).mul
        (hRa.comp measurable_fst)).mul (hRb.comp measurable_snd)
  have hpos :
      (∫⁻ p, ENNReal.ofReal (W p) ∂(γ.prod γ)) =
        (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ) *
          (∫⁻ y, ENNReal.ofReal (Rb y) ∂γ) *
            ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ := by
    calc
      (∫⁻ p, ENNReal.ofReal (W p) ∂(γ.prod γ)) =
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W (x, y)) ∂γ ∂γ :=
        MeasureTheory.lintegral_prod (fun p => ENNReal.ofReal (W p))
          (ENNReal.measurable_ofReal.comp hWmeas).aemeasurable
      _ = ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (G (normalizePi x) (normalizePi y)) *
            ENNReal.ofReal (Ra x) * ENNReal.ofReal (Rb y) ∂γ ∂γ := by
        apply lintegral_congr
        intro x
        apply lintegral_congr
        intro y
        dsimp [W]
        calc
          ENNReal.ofReal
              (G (normalizePi x) (normalizePi y) * Ra x * Rb y) =
              ENNReal.ofReal (Ra x * Rb y) *
                ENNReal.ofReal (G (normalizePi x) (normalizePi y)) := by
            rw [show G (normalizePi x) (normalizePi y) * Ra x * Rb y =
              (Ra x * Rb y) * G (normalizePi x) (normalizePi y) by ring,
              ENNReal.ofReal_mul (mul_nonneg (hRan x) (hRbn y))]
          _ = ENNReal.ofReal (G (normalizePi x) (normalizePi y)) *
              ENNReal.ofReal (Ra x) * ENNReal.ofReal (Rb y) := by
            rw [ENNReal.ofReal_mul (hRan x)]
            ring
      _ = _ := lintegral_prod_normalizePi_mul_invariantWeights_eq
        (N := N) (G := fun θ φ => ENNReal.ofReal (G θ φ))
        (Ra := fun x => ENNReal.ofReal (Ra x))
        (Rb := fun y => ENNReal.ofReal (Rb y))
        hN (ENNReal.measurable_ofReal.comp hG)
        (ENNReal.measurable_ofReal.comp hRa)
        (ENNReal.measurable_ofReal.comp hRb)
        (fun Q x => by rw [hRai Q x])
        (fun Q y => by rw [hRbi Q y])
  have hneg :
      (∫⁻ p, ENNReal.ofReal (-W p) ∂(γ.prod γ)) =
        (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ) *
          (∫⁻ y, ENNReal.ofReal (Rb y) ∂γ) *
            ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (-G θ φ) ∂σ ∂σ := by
    have hnegmeas : Measurable (fun p => ENNReal.ofReal (-W p)) :=
      ENNReal.measurable_ofReal.comp hWmeas.neg
    calc
      (∫⁻ p, ENNReal.ofReal (-W p) ∂(γ.prod γ)) =
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (-W (x, y)) ∂γ ∂γ :=
        MeasureTheory.lintegral_prod (fun p => ENNReal.ofReal (-W p))
          hnegmeas.aemeasurable
      _ = ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (-G (normalizePi x) (normalizePi y)) *
            ENNReal.ofReal (Ra x) * ENNReal.ofReal (Rb y) ∂γ ∂γ := by
        apply lintegral_congr
        intro x
        apply lintegral_congr
        intro y
        dsimp [W]
        calc
          ENNReal.ofReal
              (-(G (normalizePi x) (normalizePi y) * Ra x * Rb y)) =
              ENNReal.ofReal (Ra x * Rb y) *
                ENNReal.ofReal (-G (normalizePi x) (normalizePi y)) := by
            rw [show -(G (normalizePi x) (normalizePi y) * Ra x * Rb y) =
              (Ra x * Rb y) * (-G (normalizePi x) (normalizePi y)) by ring,
              ENNReal.ofReal_mul (mul_nonneg (hRan x) (hRbn y))]
          _ = ENNReal.ofReal (-G (normalizePi x) (normalizePi y)) *
              ENNReal.ofReal (Ra x) * ENNReal.ofReal (Rb y) := by
            rw [ENNReal.ofReal_mul (hRan x)]
            ring
      _ = _ := lintegral_prod_normalizePi_mul_invariantWeights_eq
        (N := N) (G := fun θ φ => ENNReal.ofReal (-G θ φ))
        (Ra := fun x => ENNReal.ofReal (Ra x))
        (Rb := fun y => ENNReal.ofReal (Rb y))
        hN (ENNReal.measurable_ofReal.comp hG.neg)
        (ENNReal.measurable_ofReal.comp hRa)
        (ENNReal.measurable_ofReal.comp hRb)
        (fun Q x => by rw [hRai Q x])
        (fun Q y => by rw [hRbi Q y])
  have hRaReal : (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ).toReal = ∫ x, Ra x ∂γ := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ hRan) hRa.aestronglyMeasurable]
  have hRbReal : (∫⁻ x, ENNReal.ofReal (Rb x) ∂γ).toReal = ∫ x, Rb x ∂γ := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ hRbn) hRb.aestronglyMeasurable]
  have hGposprod :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (G p.1 p.2) ∂(σ.prod σ)) =
        ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ :=
    MeasureTheory.lintegral_prod
      (μ := σ) (ν := σ)
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ENNReal.ofReal (G p.1 p.2))
      (ENNReal.measurable_ofReal.comp hG).aemeasurable
  have hGnegprod :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (-G p.1 p.2) ∂(σ.prod σ)) =
        ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (-G θ φ) ∂σ ∂σ :=
    MeasureTheory.lintegral_prod
      (μ := σ) (ν := σ)
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ENNReal.ofReal (-G p.1 p.2))
      (ENNReal.measurable_ofReal.comp hG.neg).aemeasurable
  have hGReal :
      (∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ).toReal -
          (∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (-G θ φ) ∂σ ∂σ).toReal =
        ∫ θ, ∫ φ, G θ φ ∂σ ∂σ := by
    calc
      _ = (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
            ENNReal.ofReal (G p.1 p.2) ∂(σ.prod σ)).toReal -
          (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
            ENNReal.ofReal (-G p.1 p.2) ∂(σ.prod σ)).toReal := by
        rw [hGposprod, hGnegprod]
      _ = ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          G p.1 p.2 ∂(σ.prod σ) :=
        (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGint).symm
      _ = ∫ θ, ∫ φ, G θ φ ∂σ ∂σ :=
        MeasureTheory.integral_prod _ hGint
  rw [← MeasureTheory.integral_prod W hW,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hW,
    hpos, hneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, hRaReal, hRbReal]
  rw [← hGReal]
  ring

/-- Multiplication by a power of the spherical correlation preserves integrability. -/
lemma integrable_mul_dotProduct_pow_sphere
    {N j : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N))) :
    Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G p.1 p.2 * (p.2 ⬝ᵥ p.1) ^ j)
      ((sphereLaw N).prod (sphereLaw N)) := by
  let σ := sphereLaw N
  have hunit : ∀ᵐ x ∂σ, x ⬝ᵥ x = 1 := by
    simpa [σ] using ae_dotProduct_self_sphereLaw (n := N) hN
  have hdot : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 ⬝ᵥ p.1) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G p.1 p.2 * (p.2 ⬝ᵥ p.1) ^ j) (σ.prod σ) :=
    (hG.mul (hdot.pow_const j)).aestronglyMeasurable
  refine hGint.norm.mono' hmeas ?_
  have hset : MeasurableSet
      {p : (Fin N → ℝ) × (Fin N → ℝ) |
        ‖G p.1 p.2 * (p.2 ⬝ᵥ p.1) ^ j‖ ≤ ‖G p.1 p.2‖} := by
    exact measurableSet_le
      (hG.mul (hdot.pow_const j)).norm hG.norm
  apply (Measure.ae_prod_iff_ae_ae hset).2
  filter_upwards [hunit] with x hx
  filter_upwards [hunit] with y hy
  have hsq := Gaussian.sq_dotProduct_le_one_of_unit hy hx
  have habs : |y ⬝ᵥ x| ≤ 1 := by
    nlinarith [sq_abs (y ⬝ᵥ x), abs_nonneg (y ⬝ᵥ x)]
  have hp : |y ⬝ᵥ x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
  calc
    ‖G x y * (y ⬝ᵥ x) ^ j‖ =
        |G x y| * |y ⬝ᵥ x| ^ j := by simp [Real.norm_eq_abs]
    _ ≤ |G x y| * 1 :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = ‖G x y‖ := by simp [Real.norm_eq_abs]

/-- The Gaussian radial moment `𝔼_{γᴺ} |x|^d / |x|`, the coefficient attached to a monomial
`|x|^d` carrying one inverse radius. -/
def singularRadialMoment (N d : ℕ) : ℝ :=
  ∫ x : Fin N → ℝ, radialNorm x ^ d / radialNorm x ∂(gaussianPi N)

/-- The Gaussian radial moment `𝔼_{γᴺ} |x|^d`. -/
def radialMoment (N d : ℕ) : ℝ :=
  ∫ x : Fin N → ℝ, radialNorm x ^ d ∂(gaussianPi N)

/-- The radial collapse of a polynomial `p(r, s, ρ)` divided by `r s`: the one-variable
polynomial `∑_d p_d · singularRadialMoment N (d 0) · singularRadialMoment N (d 1) · X^(d 2)`. -/
def radialCollapseDivBoth (N : ℕ) (p : MvPolynomial (Fin 3) ℝ) : Polynomial ℝ :=
  ∑ d ∈ p.support,
    Polynomial.C
      (p.coeff d * singularRadialMoment N (d 0) * singularRadialMoment N (d 1)) *
      Polynomial.X ^ d 2

/-- The radial collapse of a polynomial `p(r, s, ρ)` divided by `r`: the one-variable polynomial
`∑_d p_d · singularRadialMoment N (d 0) · radialMoment N (d 1) · X^(d 2)`. -/
def radialCollapseDivFirst (N : ℕ) (p : MvPolynomial (Fin 3) ℝ) : Polynomial ℝ :=
  ∑ d ∈ p.support,
    Polynomial.C
      (p.coeff d * singularRadialMoment N (d 0) * radialMoment N (d 1)) *
      Polynomial.X ^ d 2

lemma eval_canonicalCoordinates_eq_support_sum
    (p : MvPolynomial (Fin 3) ℝ) (r s ρ : ℝ) :
    MvPolynomial.eval (canonicalCoordinates r s ρ) p =
      ∑ d ∈ p.support, p.coeff d * r ^ d 0 * s ^ d 1 * ρ ^ d 2 := by
  calc
    MvPolynomial.eval (canonicalCoordinates r s ρ) p =
        MvPolynomial.eval (canonicalCoordinates r s ρ)
          (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) :=
      congrArg (MvPolynomial.eval (canonicalCoordinates r s ρ)) p.as_sum
    _ = _ := by
      simp only [map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finsupp.prod_fintype]
      · rw [Fin.prod_univ_three]
        simp
        ring
      · intro i
        simp

lemma eval_radialCollapseDivBoth
    (N : ℕ) (p : MvPolynomial (Fin 3) ℝ) (ρ : ℝ) :
    (radialCollapseDivBoth N p).eval ρ =
      ∑ d ∈ p.support,
        (p.coeff d * singularRadialMoment N (d 0) * singularRadialMoment N (d 1)) *
          ρ ^ d 2 := by
  rw [radialCollapseDivBoth]
  change (Polynomial.evalRingHom ρ)
      (∑ d ∈ p.support,
        Polynomial.C
          (p.coeff d * singularRadialMoment N (d 0) * singularRadialMoment N (d 1)) *
          Polynomial.X ^ d 2) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp

lemma eval_radialCollapseDivFirst
    (N : ℕ) (p : MvPolynomial (Fin 3) ℝ) (ρ : ℝ) :
    (radialCollapseDivFirst N p).eval ρ =
      ∑ d ∈ p.support,
        (p.coeff d * singularRadialMoment N (d 0) * radialMoment N (d 1)) *
          ρ ^ d 2 := by
  rw [radialCollapseDivFirst]
  change (Polynomial.evalRingHom ρ)
      (∑ d ∈ p.support,
        Polynomial.C
          (p.coeff d * singularRadialMoment N (d 0) * radialMoment N (d 1)) *
          Polynomial.X ^ d 2) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp

lemma natDegree_radialCollapseDivBoth_le
    (N : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    (radialCollapseDivBoth N p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  let c : ℝ :=
    p.coeff d * singularRadialMoment N (d 0) * singularRadialMoment N (d 1)
  calc
    (Polynomial.C
        (p.coeff d * singularRadialMoment N (d 0) * singularRadialMoment N (d 1)) *
        Polynomial.X ^ d 2).natDegree ≤ d 2 := by
      change (Polynomial.C c * Polynomial.X ^ d 2).natDegree ≤ d 2
      by_cases hc : c = 0
      · simp [hc]
      · exact (Polynomial.natDegree_C_mul_X_pow (d 2) c hc).le
    _ ≤ d.sum (fun _ e => e) :=
      by
        simpa using
          (Finsupp.single_le_sum d (g := fun _ e => e)
            (by simp) (2 : Fin 3))
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

lemma natDegree_radialCollapseDivFirst_le
    (N : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    (radialCollapseDivFirst N p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  let c : ℝ := p.coeff d * singularRadialMoment N (d 0) * radialMoment N (d 1)
  calc
    (Polynomial.C
        (p.coeff d * singularRadialMoment N (d 0) * radialMoment N (d 1)) *
        Polynomial.X ^ d 2).natDegree ≤ d 2 := by
      change (Polynomial.C c * Polynomial.X ^ d 2).natDegree ≤ d 2
      by_cases hc : c = 0
      · simp [hc]
      · exact (Polynomial.natDegree_C_mul_X_pow (d 2) c hc).le
    _ ≤ d.sum (fun _ e => e) :=
      by
        simpa using
          (Finsupp.single_le_sum d (g := fun _ e => e)
            (by simp) (2 : Fin 3))
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

/-- Polar factorization of one monomial `c · ρ^(d 2) · (|x|^(d 0) / |x|) · (|y|^(d 1) / |y|)`,
with `ρ = ⟨φ, θ⟩`, against a signed angular kernel `G`. -/
theorem integral_prod_monomial_divBoth_eq
    {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (d : Fin 3 →₀ ℕ) (c : ℝ) :
    ∫ x, ∫ y,
        (G (normalizePi x) (normalizePi y) * c *
            (normalizePi y ⬝ᵥ normalizePi x) ^ d 2) *
          (radialNorm x ^ d 0 / radialNorm x) *
          (radialNorm y ^ d 1 / radialNorm y)
        ∂(gaussianPi N) ∂(gaussianPi N) =
      singularRadialMoment N (d 0) * singularRadialMoment N (d 1) *
        ∫ θ, ∫ φ, G θ φ * c * (φ ⬝ᵥ θ) ^ d 2
          ∂(sphereLaw N) ∂(sphereLaw N) := by
  let Gd : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun θ φ => G θ φ * c * (φ ⬝ᵥ θ) ^ d 2
  let Ra : (Fin N → ℝ) → ℝ :=
    fun x => radialNorm x ^ d 0 / radialNorm x
  let Rb : (Fin N → ℝ) → ℝ :=
    fun y => radialNorm y ^ d 1 / radialNorm y
  have hGd : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gd p.1 p.2) := by
    dsimp [Gd]
    fun_prop
  have hGdint : Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gd p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)) := by
    have hbase := integrable_mul_dotProduct_pow_sphere
      (j := d 2) (by omega : 0 < N) hG hGint
    apply (hbase.const_mul c).congr
    filter_upwards [] with p
    dsimp [Gd]
    ring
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
  have hRann : ∀ x, 0 ≤ Ra x := by
    intro x
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
  have hRbnn : ∀ y, 0 ≤ Rb y := by
    intro y
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
  have hfactor := integral_prod_normalizePi_mul_invariantWeights
    (N := N) (G := Gd) (Ra := Ra) (Rb := Rb)
    (by omega : 0 < N) hGd hGdint hRameas hRbmeas hRainv hRbinv
    (by simpa [Ra] using integrable_radialNorm_pow_div (N := N) (d := d 0) hN)
    (by simpa [Rb] using integrable_radialNorm_pow_div (N := N) (d := d 1) hN)
    hRann hRbnn
  simpa [Gd, Ra, Rb, singularRadialMoment] using hfactor

/-- Polar factorization of one monomial `c · ρ^(d 2) · (|x|^(d 0) / |x|) · |y|^(d 1)`, with
`ρ = ⟨φ, θ⟩`, against a signed angular kernel `G`. -/
theorem integral_prod_monomial_divFirst_eq
    {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (d : Fin 3 →₀ ℕ) (c : ℝ) :
    ∫ x, ∫ y,
        (G (normalizePi x) (normalizePi y) * c *
            (normalizePi y ⬝ᵥ normalizePi x) ^ d 2) *
          (radialNorm x ^ d 0 / radialNorm x) * radialNorm y ^ d 1
        ∂(gaussianPi N) ∂(gaussianPi N) =
      singularRadialMoment N (d 0) * radialMoment N (d 1) *
        ∫ θ, ∫ φ, G θ φ * c * (φ ⬝ᵥ θ) ^ d 2
          ∂(sphereLaw N) ∂(sphereLaw N) := by
  let Gd : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun θ φ => G θ φ * c * (φ ⬝ᵥ θ) ^ d 2
  let Ra : (Fin N → ℝ) → ℝ :=
    fun x => radialNorm x ^ d 0 / radialNorm x
  let Rb : (Fin N → ℝ) → ℝ := fun y => radialNorm y ^ d 1
  have hGd : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gd p.1 p.2) := by
    dsimp [Gd]
    fun_prop
  have hGdint : Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gd p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)) := by
    have hbase := integrable_mul_dotProduct_pow_sphere
      (j := d 2) (by omega : 0 < N) hG hGint
    apply (hbase.const_mul c).congr
    filter_upwards [] with p
    dsimp [Gd]
    ring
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
  have hRann : ∀ x, 0 ≤ Ra x := by
    intro x
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
  have hRbnn : ∀ y, 0 ≤ Rb y := by
    intro y
    exact pow_nonneg (Real.sqrt_nonneg _) _
  have hfactor := integral_prod_normalizePi_mul_invariantWeights
    (N := N) (G := Gd) (Ra := Ra) (Rb := Rb)
    (by omega : 0 < N) hGd hGdint hRameas hRbmeas hRainv hRbinv
    (by simpa [Ra] using integrable_radialNorm_pow_div (N := N) (d := d 0) hN)
    (by simpa [Rb] using
      (integrable_radialNorm_pow_gaussianPi (N := N) (q := d 1)))
    hRann hRbnn
  simpa [Gd, Ra, Rb, singularRadialMoment, radialMoment] using hfactor

/-- The polar step for the `h₁` term: for `N ≥ 2`, a measurable kernel `G` integrable on the
product of sphere laws and any `p : MvPolynomial (Fin 3) ℝ`, the Gaussian integral of
`G(θ, φ) p(|x|, |y|, ⟨φ, θ⟩) / (|x| |y|)` equals the sphere integral of
`G(θ, φ) · (radialCollapseDivBoth N p)(⟨φ, θ⟩)`. -/
theorem integral_eval_canonical_divBoth_eq_radialCollapse
    {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (p : MvPolynomial (Fin 3) ℝ) :
    ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
              (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
            (radialNorm z.1 * radialNorm z.2)
        ∂((gaussianPi N).prod (gaussianPi N)) =
      ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G z.1 z.2 *
          (radialCollapseDivBoth N p).eval (z.2 ⬝ᵥ z.1)
        ∂((sphereLaw N).prod (sphereLaw N)) := by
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
  let T : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    (singularRadialMoment N (d 0) * singularRadialMoment N (d 1)) * U d z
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
  have hTint (d : Fin 3 →₀ ℕ) : Integrable (T d) (σ.prod σ) := by
    simpa [T] using
      (hUint d).const_mul
        (singularRadialMoment N (d 0) * singularRadialMoment N (d 1))
  have hterm (d : Fin 3 →₀ ℕ) :
      ∫ z, S d z ∂(γ.prod γ) = ∫ z, T d z ∂(σ.prod σ) := by
    have hsource := MeasureTheory.integral_prod (S d) (hSint d)
    have hangular := MeasureTheory.integral_prod (U d) (hUint d)
    have hmono := integral_prod_monomial_divBoth_eq
      hN hG hGint d (p.coeff d)
    calc
      ∫ z, S d z ∂(γ.prod γ) =
          ∫ x, ∫ y, S d (x, y) ∂γ ∂γ := hsource
      _ = singularRadialMoment N (d 0) * singularRadialMoment N (d 1) *
          ∫ θ, ∫ φ, U d (θ, φ) ∂σ ∂σ := by
        simpa [S, U, γ, σ] using hmono
      _ = (singularRadialMoment N (d 0) * singularRadialMoment N (d 1)) *
          ∫ z, U d z ∂(σ.prod σ) := by rw [hangular]
      _ = ∫ z, T d z ∂(σ.prod σ) := by
        rw [integral_const_mul]
  have hsourcePoint (z : (Fin N → ℝ) × (Fin N → ℝ)) :
      G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
              (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
            (radialNorm z.1 * radialNorm z.2) =
        ∑ d ∈ p.support, S d z := by
    rw [eval_canonicalCoordinates_eq_support_sum]
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [S, U]
    ring
  have htargetPoint (z : (Fin N → ℝ) × (Fin N → ℝ)) :
      G z.1 z.2 * (radialCollapseDivBoth N p).eval (z.2 ⬝ᵥ z.1) =
        ∑ d ∈ p.support, T d z := by
    rw [eval_radialCollapseDivBoth]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [T, U]
    ring
  calc
    ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
              (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
            (radialNorm z.1 * radialNorm z.2) ∂(γ.prod γ) =
        ∫ z, ∑ d ∈ p.support, S d z ∂(γ.prod γ) := by
      apply integral_congr_ae
      exact ae_of_all _ hsourcePoint
    _ = ∑ d ∈ p.support, ∫ z, S d z ∂(γ.prod γ) :=
      MeasureTheory.integral_finsetSum p.support (fun d _ => hSint d)
    _ = ∑ d ∈ p.support, ∫ z, T d z ∂(σ.prod σ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hterm d
    _ = ∫ z, ∑ d ∈ p.support, T d z ∂(σ.prod σ) :=
      (MeasureTheory.integral_finsetSum p.support (fun d _ => hTint d)).symm
    _ = ∫ z, G z.1 z.2 *
          (radialCollapseDivBoth N p).eval (z.2 ⬝ᵥ z.1) ∂(σ.prod σ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => (htargetPoint z).symm)

/-- The polar step for the `h₂` term: for `N ≥ 2`, a measurable kernel `G` integrable on the
product of sphere laws and any `p : MvPolynomial (Fin 3) ℝ`, the Gaussian integral of
`G(θ, φ) p(|x|, |y|, ⟨φ, θ⟩) / |x|` equals the sphere integral of
`G(θ, φ) · (radialCollapseDivFirst N p)(⟨φ, θ⟩)`. -/
theorem integral_eval_canonical_divFirst_eq_radialCollapse
    {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (p : MvPolynomial (Fin 3) ℝ) :
    ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
              (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
            radialNorm z.1
        ∂((gaussianPi N).prod (gaussianPi N)) =
      ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G z.1 z.2 *
          (radialCollapseDivFirst N p).eval (z.2 ⬝ᵥ z.1)
        ∂((sphereLaw N).prod (sphereLaw N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let U : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    G z.1 z.2 * p.coeff d * (z.2 ⬝ᵥ z.1) ^ d 2
  let S : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    U d (normalizePi z.1, normalizePi z.2) *
      (radialNorm z.1 ^ d 0 / radialNorm z.1) * radialNorm z.2 ^ d 1
  let T : (Fin 3 →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d z =>
    (singularRadialMoment N (d 0) * radialMoment N (d 1)) * U d z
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
  have hTint (d : Fin 3 →₀ ℕ) : Integrable (T d) (σ.prod σ) := by
    simpa [T] using
      (hUint d).const_mul
        (singularRadialMoment N (d 0) * radialMoment N (d 1))
  have hterm (d : Fin 3 →₀ ℕ) :
      ∫ z, S d z ∂(γ.prod γ) = ∫ z, T d z ∂(σ.prod σ) := by
    have hsource := MeasureTheory.integral_prod (S d) (hSint d)
    have hangular := MeasureTheory.integral_prod (U d) (hUint d)
    have hmono := integral_prod_monomial_divFirst_eq
      hN hG hGint d (p.coeff d)
    calc
      ∫ z, S d z ∂(γ.prod γ) =
          ∫ x, ∫ y, S d (x, y) ∂γ ∂γ := hsource
      _ = singularRadialMoment N (d 0) * radialMoment N (d 1) *
          ∫ θ, ∫ φ, U d (θ, φ) ∂σ ∂σ := by
        simpa [S, U, γ, σ] using hmono
      _ = (singularRadialMoment N (d 0) * radialMoment N (d 1)) *
          ∫ z, U d z ∂(σ.prod σ) := by rw [hangular]
      _ = ∫ z, T d z ∂(σ.prod σ) := by
        rw [integral_const_mul]
  have hsourcePoint (z : (Fin N → ℝ) × (Fin N → ℝ)) :
      G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
              (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
            radialNorm z.1 =
        ∑ d ∈ p.support, S d z := by
    rw [eval_canonicalCoordinates_eq_support_sum]
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [S, U]
    ring
  have htargetPoint (z : (Fin N → ℝ) × (Fin N → ℝ)) :
      G z.1 z.2 * (radialCollapseDivFirst N p).eval (z.2 ⬝ᵥ z.1) =
        ∑ d ∈ p.support, T d z := by
    rw [eval_radialCollapseDivFirst]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [T, U]
    ring
  calc
    ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
              (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p /
            radialNorm z.1 ∂(γ.prod γ) =
        ∫ z, ∑ d ∈ p.support, S d z ∂(γ.prod γ) := by
      apply integral_congr_ae
      exact ae_of_all _ hsourcePoint
    _ = ∑ d ∈ p.support, ∫ z, S d z ∂(γ.prod γ) :=
      MeasureTheory.integral_finsetSum p.support (fun d _ => hSint d)
    _ = ∑ d ∈ p.support, ∫ z, T d z ∂(σ.prod σ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hterm d
    _ = ∫ z, ∑ d ∈ p.support, T d z ∂(σ.prod σ) :=
      (MeasureTheory.integral_finsetSum p.support (fun d _ => hTint d)).symm
    _ = ∫ z, G z.1 z.2 *
          (radialCollapseDivFirst N p).eval (z.2 ⬝ᵥ z.1) ∂(σ.prod σ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => (htargetPoint z).symm)

/-! ## Radialization of a multivariate source polynomial

For the `h₃` term no inverse radius appears. Each monomial `x^d` keeps its angular part and
acquires the Gaussian radial moment `𝔼 |x|^{|d|}` of its total degree. -/

/-- The radialization of `p`: each monomial `p_d x^d` is replaced by
`p_d · radialMoment N |d| · x^d`, where `|d|` is the total degree of the monomial. -/
def radializeMvPolynomial {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ d ∈ p.support,
    MvPolynomial.monomial d
      (p.coeff d * radialMoment N (d.sum fun _ e => e))

lemma eval_radializeMvPolynomial {N : ℕ}
    (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (radializeMvPolynomial p) =
      ∑ d ∈ p.support,
        (p.coeff d * radialMoment N (d.sum fun _ e => e)) *
          ∏ i : Fin N, x i ^ d i := by
  simp only [radializeMvPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finsupp.prod_fintype]
  exact fun i => pow_zero (x i)

lemma totalDegree_radializeMvPolynomial_le {N : ℕ}
    (p : MvPolynomial (Fin N) ℝ) :
    (radializeMvPolynomial p).totalDegree ≤ p.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  exact (MvPolynomial.totalDegree_monomial_le d _).trans
    (MvPolynomial.le_totalDegree hd)

/-- On a nonzero source, evaluation of a polynomial separates into its radial powers and its
angular monomials. -/
lemma eval_eq_radial_support_sum {N : ℕ}
    (p : MvPolynomial (Fin N) ℝ) {x : Fin N → ℝ} (hx : x ≠ 0) :
    MvPolynomial.eval x p =
      ∑ d ∈ p.support,
        p.coeff d * radialNorm x ^ (d.sum fun _ e => e) *
          ∏ i : Fin N, normalizePi x i ^ d i := by
  have hxrad : ∀ i, x i = radialNorm x * normalizePi x i := by
    intro i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  calc
    MvPolynomial.eval x p =
        MvPolynomial.eval x
          (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) :=
      congrArg (MvPolynomial.eval x) p.as_sum
    _ = ∑ d ∈ p.support,
        p.coeff d * radialNorm x ^ (d.sum fun _ e => e) *
          ∏ i : Fin N, normalizePi x i ^ d i := by
      simp only [map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finsupp.prod_fintype]
      · simp_rw [hxrad, mul_pow]
        rw [Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum Finset.univ (fun i => d i)]
        rw [← Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]
        ring
      · intro i
        exact pow_zero (x i)

/-- Multiplying an integrable spherical kernel by two coordinate monomials preserves
integrability. -/
lemma integrable_mul_coordinateMonomials_sphere
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (d e : Fin N →₀ ℕ) :
    Integrable
      (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        G z.1 z.2 * (∏ i : Fin N, z.1 i ^ d i) *
          ∏ i : Fin N, z.2 i ^ e i)
      ((sphereLaw N).prod (sphereLaw N)) := by
  have hmeas : Measurable
      (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        G z.1 z.2 * (∏ i : Fin N, z.1 i ^ d i) *
          ∏ i : Fin N, z.2 i ^ e i) := by
    fun_prop
  apply hGint.norm.mono' hmeas.aestronglyMeasurable
  have hset : MeasurableSet
      {z : (Fin N → ℝ) × (Fin N → ℝ) |
        ‖G z.1 z.2 * (∏ i : Fin N, z.1 i ^ d i) *
          ∏ i : Fin N, z.2 i ^ e i‖ ≤ ‖G z.1 z.2‖} :=
    measurableSet_le hmeas.norm hG.norm
  apply (Measure.ae_prod_iff_ae_ae hset).2
  filter_upwards [ae_abs_le_one_sphereLaw hN] with x hx
  filter_upwards [ae_abs_le_one_sphereLaw hN] with y hy
  have hprod (u : Fin N → ℝ) (hu : ∀ i, |u i| ≤ 1)
      (a : Fin N →₀ ℕ) :
      ‖∏ i : Fin N, u i ^ a i‖ ≤ 1 := by
    rw [norm_prod]
    calc
      ∏ i : Fin N, ‖u i ^ a i‖ ≤ ∏ _i : Fin N, (1 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          positivity
        · intro i hi
          simpa [Real.norm_eq_abs] using
            (pow_le_one₀ (abs_nonneg (u i)) (hu i) : |u i| ^ a i ≤ 1)
      _ = 1 := by simp
  rw [norm_mul, norm_mul]
  calc
    ‖G x y‖ * ‖∏ i : Fin N, x i ^ d i‖ *
        ‖∏ i : Fin N, y i ^ e i‖ ≤ ‖G x y‖ * 1 * 1 := by
      gcongr
      · exact hprod x hx d
      · exact hprod y hy e
    _ = ‖G x y‖ := by ring

/-- Polar radialization for two multivariate polynomials: for a measurable kernel `G`
integrable on the product of sphere laws, the Gaussian integral of
`G(x/|x|, y/|y|) p(x) q(y)` equals the sphere integral of
`G(θ, φ) · (radializeMvPolynomial p)(θ) · (radializeMvPolynomial q)(φ)`. -/
theorem integral_prod_eval_eq_radializeMvPolynomial
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (p q : MvPolynomial (Fin N) ℝ) :
    ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval z.1 p * MvPolynomial.eval z.2 q
        ∂((gaussianPi N).prod (gaussianPi N)) =
      ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G z.1 z.2 * MvPolynomial.eval z.1 (radializeMvPolynomial p) *
          MvPolynomial.eval z.2 (radializeMvPolynomial q)
        ∂((sphereLaw N).prod (sphereLaw N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let U : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d e z =>
    G z.1 z.2 * p.coeff d * q.coeff e *
      (∏ i : Fin N, z.1 i ^ d i) * (∏ i : Fin N, z.2 i ^ e i)
  let S : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d e z =>
    U d e (normalizePi z.1, normalizePi z.2) *
      radialNorm z.1 ^ (d.sum fun _ a => a) *
      radialNorm z.2 ^ (e.sum fun _ a => a)
  let T : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d e z =>
    (radialMoment N (d.sum fun _ a => a) *
      radialMoment N (e.sum fun _ a => a)) * U d e z
  have hUmeas (d e : Fin N →₀ ℕ) : Measurable (U d e) := by
    dsimp [U]
    fun_prop
  have hUint (d e : Fin N →₀ ℕ) : Integrable (U d e) (σ.prod σ) := by
    have hbase := integrable_mul_coordinateMonomials_sphere hN hG hGint d e
    apply (hbase.const_mul (p.coeff d * q.coeff e)).congr
    filter_upwards [] with z
    dsimp [U]
    ring
  have hSint (d e : Fin N →₀ ℕ) : Integrable (S d e) (γ.prod γ) := by
    simpa [S, γ, σ] using
      (integrable_prod_normalizePi_mul_radialNorm_pow hN
        (G := fun x y => U d e (x, y)) (hUmeas d e)
        (by simpa [σ] using hUint d e))
  have hTint (d e : Fin N →₀ ℕ) : Integrable (T d e) (σ.prod σ) := by
    simpa [T] using (hUint d e).const_mul
      (radialMoment N (d.sum fun _ a => a) *
        radialMoment N (e.sum fun _ a => a))
  have hterm (d e : Fin N →₀ ℕ) :
      ∫ z, S d e z ∂(γ.prod γ) = ∫ z, T d e z ∂(σ.prod σ) := by
    have hsource := MeasureTheory.integral_prod (S d e) (hSint d e)
    have hangular := MeasureTheory.integral_prod (U d e) (hUint d e)
    have hfactor := integral_prod_normalizePi_mul_radialNorm_pow
      (a := d.sum fun _ a => a) (b := e.sum fun _ a => a) hN
      (G := fun x y => U d e (x, y)) (hUmeas d e)
      (by simpa [σ] using hUint d e)
    calc
      ∫ z, S d e z ∂(γ.prod γ) =
          ∫ x, ∫ y, S d e (x, y) ∂γ ∂γ := hsource
      _ = radialMoment N (d.sum fun _ a => a) *
          radialMoment N (e.sum fun _ a => a) *
            ∫ θ, ∫ φ, U d e (θ, φ) ∂σ ∂σ := by
        simpa [S, radialMoment, γ, σ] using hfactor
      _ = (radialMoment N (d.sum fun _ a => a) *
          radialMoment N (e.sum fun _ a => a)) *
            ∫ z, U d e z ∂(σ.prod σ) := by rw [hangular]
      _ = ∫ z, T d e z ∂(σ.prod σ) := by
        rw [integral_const_mul]
  have hsourcePoint : ∀ᵐ z ∂(γ.prod γ),
      G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval z.1 p * MvPolynomial.eval z.2 q =
        ∑ d ∈ p.support, ∑ e ∈ q.support, S d e z := by
    have hne : MeasurableSet
        {z : (Fin N → ℝ) × (Fin N → ℝ) | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
      exact ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
        ((measurableSet_eq_fun measurable_snd measurable_const).compl)
    have hpair : ∀ᵐ z ∂(γ.prod γ), z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae hne).2
      filter_upwards [ae_ne_zero_gaussianPi hN] with x hx
      filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
      exact ⟨hx, hy⟩
    filter_upwards [hpair] with z hz
    rw [eval_eq_radial_support_sum p hz.1,
      eval_eq_radial_support_sum q hz.2]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    dsimp [S, U]
    ring
  have htargetPoint (z : (Fin N → ℝ) × (Fin N → ℝ)) :
      G z.1 z.2 * MvPolynomial.eval z.1 (radializeMvPolynomial p) *
          MvPolynomial.eval z.2 (radializeMvPolynomial q) =
        ∑ d ∈ p.support, ∑ e ∈ q.support, T d e z := by
    rw [eval_radializeMvPolynomial, eval_radializeMvPolynomial]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    dsimp [T, U]
    ring
  calc
    ∫ z : (Fin N → ℝ) × (Fin N → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval z.1 p * MvPolynomial.eval z.2 q
        ∂(γ.prod γ) =
      ∫ z, ∑ d ∈ p.support, ∑ e ∈ q.support, S d e z ∂(γ.prod γ) := by
        exact integral_congr_ae hsourcePoint
    _ = ∑ d ∈ p.support, ∑ e ∈ q.support,
        ∫ z, S d e z ∂(γ.prod γ) := by
      rw [MeasureTheory.integral_finsetSum p.support]
      · apply Finset.sum_congr rfl
        intro d hd
        exact MeasureTheory.integral_finsetSum q.support (fun e _ => hSint d e)
      · intro d hd
        exact integrable_finsetSum q.support (fun e _ => hSint d e)
    _ = ∑ d ∈ p.support, ∑ e ∈ q.support,
        ∫ z, T d e z ∂(σ.prod σ) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      exact hterm d e
    _ = ∫ z, ∑ d ∈ p.support, ∑ e ∈ q.support, T d e z ∂(σ.prod σ) := by
      rw [MeasureTheory.integral_finsetSum p.support]
      · apply Finset.sum_congr rfl
        intro d hd
        exact (MeasureTheory.integral_finsetSum q.support
          (fun e _ => hTint d e)).symm
      · intro d hd
        exact integrable_finsetSum q.support (fun e _ => hTint d e)
    _ = ∫ z, G z.1 z.2 * MvPolynomial.eval z.1 (radializeMvPolynomial p) *
          MvPolynomial.eval z.2 (radializeMvPolynomial q) ∂(σ.prod σ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => (htargetPoint z).symm)

end

end UniqueGames.EldanMoshkovitz
