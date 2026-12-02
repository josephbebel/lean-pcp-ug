import UniqueGames.EldanMoshkovitz.ProjectedHermite.Radial
import UniqueGames.EldanMoshkovitz.Taylor.GaussianSource
import UniqueGames.EldanMoshkovitz.Polynomial.GaussianCoefficient
import UniqueGames.EldanMoshkovitz.Radial.Weighted

/-!
# Gaussian and spherical norms of bounded-degree polynomials of one coordinate

Equation (22) and Lemma 6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean
Unique Games* (ECCC TR20-093), compare the law of the scaled sphere coordinate `√n θ_i` with the
standard one-dimensional Gaussian.  This file proves the bounded-degree consequence used in the
one-variable reduction of Proposition 6.2.1: for each degree bound `D` there is `n₀` such that for
`n ≥ n₀` and every polynomial `p` of degree `≤ D`, `E_{z∼γ} p(z)² ≤ 2 E_θ p(√n θ_i)²`
(`exists_integral_eval_sq_gaussian_le_two_mul_scaledSphere_of_natDegree_le`), and the corresponding
norm comparison for zonal polynomials
(`exists_norm_sq_polynomialGaussianL2_radialSection_le_spherePolynomialL2_zonal`).

The proof compares moments.  Gaussian polar factorization gives the even moments of `√n θ_i`
exactly, as the Gaussian moment times a correction factor `∏_{j<q} n/(n+2j)` that tends to one;
odd moments vanish on both sides.  The square of a degree-`≤ D` polynomial involves only
moments of order `≤ 2D`, so the convergence is uniform.
-/

open scoped BigOperators InnerProductSpace ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Function WithLp
open Gaussian

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## Exact positive radial moments -/

/-- The radial integral recurrence behind the even moments of a standard Gaussian vector:
raising the even radial exponent from `2q` to `2(q+1)` multiplies the integral by `n+2q`. -/
lemma integral_volumeIoiPow_gaussian_even_moment_succ
    {n q : ℕ} (hn : 0 < n) :
    (∫ r : Set.Ioi (0 : ℝ),
        r.1 ^ (2 * (q + 1)) * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1)) =
      ((n : ℝ) + 2 * q) *
        ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ (2 * q) * Real.exp (-(r.1 ^ 2 / 2))
            ∂Measure.volumeIoiPow (n - 1) := by
  calc
    _ = ∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) *
          (x ^ (2 * (q + 1)) * Real.exp (-(x ^ 2 / 2))) :=
      integral_volumeIoiPow (n - 1)
        (fun x : ℝ => x ^ (2 * (q + 1)) * Real.exp (-(x ^ 2 / 2)))
    _ = ∫ x in Set.Ioi (0 : ℝ),
        x ^ (n + 2 * q + 1) * Real.exp (-(x ^ 2 / 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only
      calc
        x ^ (n - 1) * (x ^ (2 * (q + 1)) * Real.exp (-(x ^ 2 / 2))) =
            (x ^ (n - 1) * x ^ (2 * (q + 1))) * Real.exp (-(x ^ 2 / 2)) := by
          ring
        _ = x ^ (n + 2 * q + 1) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← pow_add]
          congr 2
          omega
    _ = ((n : ℝ) + 2 * q) *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n + 2 * q - 1) * Real.exp (-(x ^ 2 / 2)) := by
      rw [integral_gaussianRadial (n + 2 * q + 1),
        integral_gaussianRadial (n + 2 * q - 1)]
      have hcastPrev : ((n + 2 * q - 1 : ℕ) : ℝ) =
          (n : ℝ) + 2 * q - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n + 2 * q)]
        push_cast
        ring
      have hcastSucc : ((n + 2 * q + 1 : ℕ) : ℝ) =
          (n : ℝ) + 2 * q + 1 := by
        push_cast
        ring
      rw [hcastPrev, hcastSucc]
      have ha : 0 < ((n : ℝ) + 2 * q) / 2 := by positivity
      have hrec := gaussianRadial_gamma_step (((n : ℝ) + 2 * q) / 2) ha
      convert hrec using 1 <;> ring_nf
    _ = ((n : ℝ) + 2 * q) *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * (x ^ (2 * q) * Real.exp (-(x ^ 2 / 2))) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only
      calc
        x ^ (n + 2 * q - 1) * Real.exp (-(x ^ 2 / 2)) =
            (x ^ (n - 1) * x ^ (2 * q)) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← pow_add]
          congr 2
          omega
        _ = x ^ (n - 1) * (x ^ (2 * q) * Real.exp (-(x ^ 2 / 2))) := by
          ring
    _ = _ := by
      congr 1
      exact (integral_volumeIoiPow (n - 1)
        (fun x : ℝ => x ^ (2 * q) * Real.exp (-(x ^ 2 / 2)))).symm

/-- Polar form of a Gaussian radial moment `E ‖Γ‖^q`, with the surface factor
`n · vol(B₁) · (2π)^{-n/2}` written explicitly; it cancels in the recurrence below. -/
lemma integral_radialNorm_pow_eq_polar
    {n q : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → ℝ, radialNorm x ^ q ∂(_root_.gaussianPi n)) =
      ((n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          (Real.sqrt (2 * Real.pi))⁻¹ ^ n) *
        ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ q * Real.exp (-(r.1 ^ 2 / 2))
            ∂Measure.volumeIoiPow (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : (Fin n → ℝ) → ℝ := fun x => radialNorm x ^ q
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hg : Integrable g (_root_.gaussianPi n) := by
    simpa [g] using (integrable_radialNorm_pow_gaussianPi (N := n) (q := q))
  have hgd := integrable_gaussian_density_of_integrable hg
  have hgauss :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g) hgd
  have hG_radial :
      G = fun y : EuclideanSpace ℝ (Fin n) =>
        ‖y‖ ^ q * (C * Real.exp (-(‖y‖ ^ 2 / 2))) := by
    funext y
    dsimp [G, g]
    congr 2
    rw [radialNorm, norm_toLp_eq_sqrt_dotProduct]
  have hpolar :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        (n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ q * (C * Real.exp (-(x ^ 2 / 2)))) := by
    rw [hG_radial]
    calc
      _ = (n : ℝ) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (x ^ q * (C * Real.exp (-(x ^ 2 / 2))))) := by
        simpa [finrank_euclideanSpace_fin, smul_eq_mul] using
          (integral_fun_norm_addHaar
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (fun r : ℝ => r ^ q * (C * Real.exp (-(r ^ 2 / 2)))))
      _ = _ := by ring
  have hradial :
      (∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * (x ^ q * (C * Real.exp (-(x ^ 2 / 2))))) =
        C * ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ q * Real.exp (-(r.1 ^ 2 / 2))
            ∂Measure.volumeIoiPow (n - 1) := by
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ),
          C * (x ^ (n - 1) * (x ^ q * Real.exp (-(x ^ 2 / 2)))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        ring
      _ = C * ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * (x ^ q * Real.exp (-(x ^ 2 / 2))) := by
        rw [integral_const_mul]
      _ = _ := by
        congr 1
        exact (integral_volumeIoiPow (n - 1)
          (fun x : ℝ => x ^ q * Real.exp (-(x ^ 2 / 2)))).symm
  calc
    (∫ x : Fin n → ℝ, radialNorm x ^ q ∂(_root_.gaussianPi n)) =
        ∫ x, g x ∂(_root_.gaussianPi n) := by rfl
    _ = ∫ x, g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
      integral_gaussian_density g
    _ = ∫ y : EuclideanSpace ℝ (Fin n), G y := hgauss.symm
    _ = (n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (x ^ q * (C * Real.exp (-(x ^ 2 / 2)))) := hpolar
    _ = ((n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) *
        ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ q * Real.exp (-(r.1 ^ 2 / 2))
            ∂Measure.volumeIoiPow (n - 1) := by
      rw [hradial]
      ring
    _ = _ := by rfl

/-- Even radial moments of a standard `n`-dimensional Gaussian satisfy
`E ‖Γ‖^{2(q+1)} = (n + 2q) E ‖Γ‖^{2q}`. -/
lemma integral_radialNorm_even_pow_succ
    {n q : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → ℝ, radialNorm x ^ (2 * (q + 1)) ∂(_root_.gaussianPi n)) =
      ((n : ℝ) + 2 * q) *
        ∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂(_root_.gaussianPi n) := by
  let A : ℝ :=
    (n : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let I : ℕ → ℝ := fun j =>
    ∫ r : Set.Ioi (0 : ℝ),
      r.1 ^ (2 * j) * Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow (n - 1)
  have hhigh :=
    integral_radialNorm_pow_eq_polar (n := n) (q := 2 * (q + 1)) hn
  have hlow :=
    integral_radialNorm_pow_eq_polar (n := n) (q := 2 * q) hn
  have hrec :=
    integral_volumeIoiPow_gaussian_even_moment_succ (n := n) (q := q) hn
  change (∫ x : Fin n → ℝ, radialNorm x ^ (2 * (q + 1)) ∂
      (_root_.gaussianPi n)) = A * I (q + 1) at hhigh
  change (∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂
      (_root_.gaussianPi n)) = A * I q at hlow
  change I (q + 1) = ((n : ℝ) + 2 * q) * I q at hrec
  rw [hhigh, hlow, hrec]
  ring

/-! ## Exact coordinate moments -/

/-- Gaussian polar factorization: `E ‖Γ‖^{2q} · E_θ θ_i^{2q} = E_{z∼γ} z^{2q}`.  This is the
finite-dimensional identity underlying equation (22). -/
lemma integral_radialNorm_even_pow_mul_integral_coord_even_pow
    {n q : ℕ} (hn : 0 < n) (i : Fin n) :
    (∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂(_root_.gaussianPi n)) *
        (∫ θ : Fin n → ℝ, θ i ^ (2 * q) ∂sphereLaw n) =
      ∫ z : ℝ, z ^ (2 * q) ∂gaussianReal 0 1 := by
  have hsphere : Integrable (fun θ : Fin n → ℝ => θ i ^ (2 * q)) (sphereLaw n) :=
    integrable_coord_pow hn i (2 * q)
  have hfactor := integral_normalizePi_mul_radialNorm_pow
    (N := n) (q := 2 * q) hn
    (hG := (measurable_pi_apply i).pow_const (2 * q)) hsphere
  have hpoint :
      (fun x : Fin n → ℝ =>
        normalizePi x i ^ (2 * q) * radialNorm x ^ (2 * q)) =ᵐ[
          _root_.gaussianPi n]
        fun x => x i ^ (2 * q) := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) hn] with x hx
    have hdecomp : radialNorm x • normalizePi x = x := by
      funext j
      simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
    have hi := congrFun hdecomp i
    rw [← hi, Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  have hcoordInt : Integrable (fun z : ℝ => z ^ (2 * q)) (gaussianReal 0 1) :=
    (gaussianReal_integrable_pow_one_add_abs (2 * q)).mono' (by fun_prop) (by
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg z) (by linarith [abs_nonneg z]) _)
  have hcoord :
      (∫ x : Fin n → ℝ, x i ^ (2 * q) ∂(_root_.gaussianPi n)) =
        ∫ z : ℝ, z ^ (2 * q) ∂gaussianReal 0 1 := by
    simpa [_root_.gaussianPi] using
      (MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
        (f := fun z : ℝ => z ^ (2 * q)) hcoordInt.aestronglyMeasurable)
  rw [← hfactor]
  rw [integral_congr_ae hpoint, hcoord]

/-- The finite product occurring in the `2q`-th radial moment of an `n`-dimensional standard
Gaussian. -/
def gaussianRadialEvenFactor (n q : ℕ) : ℝ :=
  ∏ j ∈ Finset.range q, ((n : ℝ) + 2 * j)

/-- The dimension correction relating a scaled spherical even moment to its Gaussian limit. -/
def gaussianRadialCorrection (n q : ℕ) : ℝ :=
  ∏ j ∈ Finset.range q, (n : ℝ) / ((n : ℝ) + 2 * j)

lemma gaussianRadialCorrection_eq_div {n q : ℕ} :
    gaussianRadialCorrection n q =
      (n : ℝ) ^ q / gaussianRadialEvenFactor n q := by
  simp only [gaussianRadialCorrection, gaussianRadialEvenFactor,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

/-- For each fixed moment order, the radial correction tends to one with the dimension. -/
lemma tendsto_gaussianRadialCorrection (q : ℕ) :
    Filter.Tendsto (fun n : ℕ => gaussianRadialCorrection n q)
      Filter.atTop (nhds 1) := by
  have hprod := tendsto_finsetProd (Finset.range q)
    (f := fun (j : ℕ) (n : ℕ) => (n : ℝ) / ((n : ℝ) + 2 * j))
    (a := fun _ : ℕ => (1 : ℝ))
    (fun j hj => by
      simpa using
        (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (2 * (j : ℝ))))
  simpa [gaussianRadialCorrection] using hprod

lemma gaussianRadialEvenFactor_pos {n q : ℕ} (hn : 0 < n) :
    0 < gaussianRadialEvenFactor n q := by
  apply Finset.prod_pos
  intro j hj
  simp only [Finset.mem_range] at hj
  positivity

/-- The exact positive radial moment formula
`E ‖Γ‖^(2q) = n (n+2) ... (n+2(q-1))`. -/
lemma integral_radialNorm_even_pow_eq_factor
    {n q : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂(_root_.gaussianPi n)) =
      gaussianRadialEvenFactor n q := by
  induction q with
  | zero =>
      simp [gaussianRadialEvenFactor]
  | succ q ih =>
      rw [integral_radialNorm_even_pow_succ hn, ih]
      simp only [gaussianRadialEvenFactor, Finset.prod_range_succ]
      ring

/-- The moment of the scaled spherical coordinate `√n θ_i`. -/
def scaledSphereCoordinateMoment (n : ℕ) (i : Fin n) (m : ℕ) : ℝ :=
  ∫ θ : Fin n → ℝ, (Real.sqrt n * θ i) ^ m ∂sphereLaw n

/-- The corresponding standard one-dimensional Gaussian moment. -/
def gaussianCoordinateMoment (m : ℕ) : ℝ :=
  ∫ z : ℝ, z ^ m ∂gaussianReal 0 1

/-- Exact even-moment formula for `√n θ_i`: the Gaussian moment times the correction factor
`gaussianRadialCorrection n q`, which tends to one for each fixed `q`. -/
lemma scaledSphereCoordinateMoment_even
    {n q : ℕ} (hn : 0 < n) (i : Fin n) :
    scaledSphereCoordinateMoment n i (2 * q) =
      ((n : ℝ) ^ q / gaussianRadialEvenFactor n q) *
        gaussianCoordinateMoment (2 * q) := by
  have hfactor :=
    integral_radialNorm_even_pow_mul_integral_coord_even_pow (q := q) hn i
  rw [integral_radialNorm_even_pow_eq_factor hn] at hfactor
  have hfactor_ne : gaussianRadialEvenFactor n q ≠ 0 :=
    ne_of_gt (gaussianRadialEvenFactor_pos hn)
  have hsqrt : Real.sqrt (n : ℝ) ^ (2 * q) = (n : ℝ) ^ q := by
    rw [pow_mul, Real.sq_sqrt]
    positivity
  rw [scaledSphereCoordinateMoment, gaussianCoordinateMoment]
  simp_rw [mul_pow]
  rw [integral_const_mul, hsqrt]
  calc
    (n : ℝ) ^ q * ∫ θ : Fin n → ℝ, θ i ^ (2 * q) ∂sphereLaw n =
        ((n : ℝ) ^ q / gaussianRadialEvenFactor n q) *
          (gaussianRadialEvenFactor n q *
            ∫ θ : Fin n → ℝ, θ i ^ (2 * q) ∂sphereLaw n) := by
      field_simp
    _ = ((n : ℝ) ^ q / gaussianRadialEvenFactor n q) *
        ∫ z : ℝ, z ^ (2 * q) ∂gaussianReal 0 1 := by rw [hfactor]

lemma scaledSphereCoordinateMoment_even_eq_correction
    {n q : ℕ} (hn : 0 < n) (i : Fin n) :
    scaledSphereCoordinateMoment n i (2 * q) =
      gaussianRadialCorrection n q * gaussianCoordinateMoment (2 * q) := by
  rw [scaledSphereCoordinateMoment_even hn i, gaussianRadialCorrection_eq_div]

/-- For fixed `q` and `ε > 0`, eventually in `n` the product
`gaussianRadialCorrection n q · E z^{2q}` is within `ε` of `E z^{2q}`. -/
lemma eventually_abs_correction_mul_gaussianMoment_sub_lt
    (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      |gaussianRadialCorrection n q * gaussianCoordinateMoment (2 * q) -
          gaussianCoordinateMoment (2 * q)| < ε := by
  have hlim := (tendsto_gaussianRadialCorrection q).mul_const
    (gaussianCoordinateMoment (2 * q))
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact Filter.eventually_atTop.2 ⟨n₀, fun n hn => by
    simpa [Real.dist_eq] using hn₀ n hn⟩

/-! ## Odd coordinate moments -/

/-- Odd coordinate moments of the uniform sphere law vanish. -/
lemma integral_coord_odd_pow_sphereLaw
    {n q : ℕ} (i : Fin n) :
    (∫ θ : Fin n → ℝ, θ i ^ (2 * q + 1) ∂sphereLaw n) = 0 := by
  classical
  let G : (Fin n → ℝ) → ℝ := fun θ => θ i ^ (2 * q + 1)
  have hGmeas : Measurable G := (measurable_pi_apply i).pow_const _
  have hflip := integral_comp_mulVec_sphereLaw
    (isCoIsometry_signFlipMatrix i) hGmeas
  have hpoint : ∀ θ : Fin n → ℝ, G (signFlipMatrix i *ᵥ θ) = -G θ := by
    intro θ
    have hi : (signFlipMatrix i *ᵥ θ) i = -θ i := by
      rw [signFlipMatrix_mulVec]
      simp
    dsimp [G]
    rw [hi, (show Odd (2 * q + 1) from ⟨q, rfl⟩).neg_pow]
  rw [show (fun θ : Fin n → ℝ => G (signFlipMatrix i *ᵥ θ)) = fun θ => -G θ from
    funext hpoint, integral_neg] at hflip
  linarith [hflip]

lemma gaussianCoordinateMoment_odd (q : ℕ) :
    gaussianCoordinateMoment (2 * q + 1) = 0 := by
  let μ : Measure ℝ := gaussianReal 0 1
  have hmap : μ.map (fun z : ℝ => -z) = μ := by
    dsimp [μ]
    simpa using (ProbabilityTheory.gaussianReal_map_neg
      (μ := (0 : ℝ)) (v := (1 : NNReal)))
  have hmp : MeasurePreserving (fun z : ℝ => -z) μ μ :=
    ⟨measurable_neg, hmap⟩
  have hflip :
      (∫ z : ℝ, (-z) ^ (2 * q + 1) ∂μ) =
        ∫ z : ℝ, z ^ (2 * q + 1) ∂μ :=
    hmp.integral_comp measurableEmbedding_neg (fun z : ℝ => z ^ (2 * q + 1))
  have hpoint : (fun z : ℝ => (-z) ^ (2 * q + 1)) =
      fun z => -(z ^ (2 * q + 1)) := by
    funext z
    rw [(show Odd (2 * q + 1) from ⟨q, rfl⟩).neg_pow]
  rw [hpoint, integral_neg] at hflip
  dsimp [gaussianCoordinateMoment, μ]
  linarith [hflip]

lemma scaledSphereCoordinateMoment_odd
    {n q : ℕ} (i : Fin n) :
    scaledSphereCoordinateMoment n i (2 * q + 1) = 0 := by
  rw [scaledSphereCoordinateMoment]
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_coord_odd_pow_sphereLaw i, mul_zero]

/-- For each `D` and `ε > 0` there is `n₀` such that for `n ≥ n₀`, every coordinate `i` and every
`m ≤ 2D`, the `m`-th moment of `√n θ_i` is within `ε` of the Gaussian moment.  Odd moments agree
exactly by symmetry. -/
lemma exists_uniform_scaledSphereCoordinateMoment_close
    (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n → ∀ i : Fin n, ∀ m ≤ 2 * D,
      |scaledSphereCoordinateMoment n i m - gaussianCoordinateMoment m| < ε := by
  have hall : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ q ∈ Finset.range (D + 1),
        |gaussianRadialCorrection n q * gaussianCoordinateMoment (2 * q) -
            gaussianCoordinateMoment (2 * q)| < ε := by
    rw [Finset.eventually_all]
    intro q hq
    exact eventually_abs_correction_mul_gaussianMoment_sub_lt q hε
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hall
  refine ⟨max n₁ 1, ?_⟩
  intro n hn i m hm
  have hn₁n : n₁ ≤ n := (le_max_left n₁ 1).trans hn
  have hnpos : 0 < n := (lt_of_lt_of_le (by omega : 0 < max n₁ 1) hn)
  rcases Nat.even_or_odd m with heven | hodd
  · obtain ⟨q, rfl⟩ := heven
    have hqD : q < D + 1 := by omega
    rw [show q + q = 2 * q by omega]
    rw [scaledSphereCoordinateMoment_even_eq_correction hnpos i]
    exact hn₁ n hn₁n q (Finset.mem_range.2 hqD)
  · obtain ⟨q, rfl⟩ := hodd
    rw [scaledSphereCoordinateMoment_odd i, gaussianCoordinateMoment_odd]
    simpa using hε

/-! ## Finite moment expansion of polynomial squares -/

/-- Every ordinary monomial is integrable under the one-dimensional standard Gaussian. -/
lemma integrable_pow_gaussianReal (m : ℕ) :
    Integrable (fun z : ℝ => z ^ m) (gaussianReal 0 1) := by
  apply (gaussianReal_integrable_pow_one_add_abs m).mono'
  · fun_prop
  · filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) (by linarith [abs_nonneg z]) _

/-- The square of a polynomial as a double sum over coefficient indices:
`p(x)² = ∑_{a,b} p_a p_b x^{a+b}`. -/
lemma polynomial_eval_sq_eq_double_sum (p : Polynomial ℝ) (x : ℝ) :
    (p.eval x) ^ 2 =
      ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          p.coeff a * p.coeff b * x ^ (a + b) := by
  rw [Polynomial.eval_eq_sum_range]
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- `E_θ p(√n θ_i)²` as the quadratic form `∑_{a,b} p_a p_b M_{a+b}` in the moments of `√n θ_i`. -/
lemma integral_eval_sq_scaledSphere_eq_sum_moments
    {n : ℕ} (hn : 0 < n) (i : Fin n) (p : Polynomial ℝ) :
    (∫ θ : Fin n → ℝ, (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n) =
      ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          p.coeff a * p.coeff b * scaledSphereCoordinateMoment n i (a + b) := by
  have hterm : ∀ a b : ℕ,
      Integrable (fun θ : Fin n → ℝ =>
        p.coeff a * p.coeff b * (Real.sqrt n * θ i) ^ (a + b)) (sphereLaw n) := by
    intro a b
    rw [show (fun θ : Fin n → ℝ =>
        p.coeff a * p.coeff b * (Real.sqrt n * θ i) ^ (a + b)) =
      fun θ => (p.coeff a * p.coeff b * Real.sqrt n ^ (a + b)) * θ i ^ (a + b) by
        funext θ
        rw [mul_pow]
        ring]
    exact (integrable_coord_pow hn i (a + b)).const_mul _
  rw [show (fun θ : Fin n → ℝ => (p.eval (Real.sqrt n * θ i)) ^ 2) =
      fun θ => ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          p.coeff a * p.coeff b * (Real.sqrt n * θ i) ^ (a + b) by
    funext θ
    exact polynomial_eval_sq_eq_double_sum p _]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [integral_const_mul]
      rfl
    · intro b hb
      exact hterm a b
  · intro a ha
    exact integrable_finsetSum _ (fun b hb => hterm a b)

/-- `E_{z∼γ} p(z)²` as the same quadratic form with Gaussian moments. -/
lemma integral_eval_sq_gaussianReal_eq_sum_moments (p : Polynomial ℝ) :
    (∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1) =
      ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          p.coeff a * p.coeff b * gaussianCoordinateMoment (a + b) := by
  have hterm : ∀ a b : ℕ,
      Integrable (fun z : ℝ => p.coeff a * p.coeff b * z ^ (a + b))
        (gaussianReal 0 1) := by
    intro a b
    exact (integrable_pow_gaussianReal (a + b)).const_mul _
  rw [show (fun z : ℝ => (p.eval z) ^ 2) =
      fun z => ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          p.coeff a * p.coeff b * z ^ (a + b) by
    funext z
    exact polynomial_eval_sq_eq_double_sum p z]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [integral_const_mul]
      rfl
    · intro b hb
      exact hterm a b
  · intro a ha
    exact integrable_finsetSum _ (fun b hb => hterm a b)

/-- The squared `L²(γ)` norm of `polynomialGaussianL2 p` is `E_{z∼γ} p(z)²`. -/
lemma norm_polynomialGaussianL2_sq (p : Polynomial ℝ) :
    ‖polynomialGaussianL2 p‖ ^ 2 =
      ∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1 := by
  let hp := memLp_two_eval_polynomial_gaussianReal p
  have hinner :
      ‖hp.toLp (fun z : ℝ => p.eval z)‖ ^ 2 =
        ⟪hp.toLp (fun z : ℝ => p.eval z), hp.toLp (fun z : ℝ => p.eval z)⟫_ℝ :=
    (real_inner_self_eq_norm_sq _).symm
  change ‖hp.toLp (fun z : ℝ => p.eval z)‖ ^ 2 = _
  rw [hinner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hp.coeFn_toLp] with z hz
  simp [hz, sq]

/-- The analogous squared-norm formula for a polynomial restricted to the sphere. -/
lemma norm_spherePolynomialL2_sq {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    ‖spherePolynomialL2 hn p‖ ^ 2 =
      ∫ θ : Fin n → ℝ, (MvPolynomial.eval θ p) ^ 2 ∂sphereLaw n := by
  let hp := memLp_two_eval_sphereLaw hn p
  have hinner :
      ‖hp.toLp (fun θ : Fin n → ℝ => MvPolynomial.eval θ p)‖ ^ 2 =
        ⟪hp.toLp (fun θ : Fin n → ℝ => MvPolynomial.eval θ p),
          hp.toLp (fun θ : Fin n → ℝ => MvPolynomial.eval θ p)⟫_ℝ :=
    (real_inner_self_eq_norm_sq _).symm
  change ‖hp.toLp (fun θ : Fin n → ℝ => MvPolynomial.eval θ p)‖ ^ 2 = _
  rw [hinner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hp.coeFn_toLp] with θ hθ
  simp [hθ, sq]

/-- If every moment of `√n θ_i` of order `≤ 2D` is within `ε` of the Gaussian moment, then for
`deg p ≤ D`, `|E_θ p(√n θ_i)² − E_γ p²| ≤ ε · (∑ |p_a|)²`. -/
lemma abs_integral_eval_sq_scaledSphere_sub_gaussian_le
    (D : ℕ) {ε : ℝ} {n : ℕ} (hn : 0 < n)
    (i : Fin n) (p : Polynomial ℝ) (hpD : p.natDegree ≤ D)
    (hmoment : ∀ m ≤ 2 * D,
      |scaledSphereCoordinateMoment n i m - gaussianCoordinateMoment m| ≤ ε) :
    |(∫ θ : Fin n → ℝ, (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n) -
        ∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1| ≤
      ε * (absCoeffSum p) ^ 2 := by
  rw [integral_eval_sq_scaledSphere_eq_sum_moments hn i p,
    integral_eval_sq_gaussianReal_eq_sum_moments p]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ Finset.range (p.natDegree + 1),
        ((∑ b ∈ Finset.range (p.natDegree + 1),
            p.coeff a * p.coeff b * scaledSphereCoordinateMoment n i (a + b)) -
          ∑ b ∈ Finset.range (p.natDegree + 1),
            p.coeff a * p.coeff b * gaussianCoordinateMoment (a + b))| ≤
        ∑ a ∈ Finset.range (p.natDegree + 1),
          |(∑ b ∈ Finset.range (p.natDegree + 1),
              p.coeff a * p.coeff b * scaledSphereCoordinateMoment n i (a + b)) -
            ∑ b ∈ Finset.range (p.natDegree + 1),
              p.coeff a * p.coeff b * gaussianCoordinateMoment (a + b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          |p.coeff a * p.coeff b * scaledSphereCoordinateMoment n i (a + b) -
            p.coeff a * p.coeff b * gaussianCoordinateMoment (a + b)| := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (p.natDegree + 1),
        ∑ b ∈ Finset.range (p.natDegree + 1),
          ε * (|p.coeff a| * |p.coeff b|) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have hab : a + b ≤ 2 * D := by
        have haD : a ≤ D := (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)).trans hpD
        have hbD : b ≤ D := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)).trans hpD
        omega
      rw [← mul_sub, abs_mul, abs_mul]
      calc
        |p.coeff a| * |p.coeff b| *
            |scaledSphereCoordinateMoment n i (a + b) -
              gaussianCoordinateMoment (a + b)| ≤
            (|p.coeff a| * |p.coeff b|) * ε :=
          mul_le_mul_of_nonneg_left (hmoment (a + b) hab)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = ε * (|p.coeff a| * |p.coeff b|) := by ring
    _ = ε * (absCoeffSum p) ^ 2 := by
      simp only [absCoeffSum, sq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

/-- For each `D` there is `n₀` such that for `n ≥ n₀`, every coordinate `i` and every polynomial
`p` of degree `≤ D`, `E_{z∼γ} p(z)² ≤ 2 E_θ p(√n θ_i)²`.  This is the bounded-degree norm
comparison extracted from equation (22) and Lemma 6.3. -/
theorem exists_integral_eval_sq_gaussian_le_two_mul_scaledSphere_of_natDegree_le
    (D : ℕ) :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n → ∀ i : Fin n, ∀ p : Polynomial ℝ,
      p.natDegree ≤ D →
        (∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1) ≤
          2 * ∫ θ : Fin n → ℝ,
            (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n := by
  obtain ⟨A, hApos, hA⟩ := exists_absCoeffSum_le_of_natDegree_le D
  let δ : ℝ := (2 * A ^ 2)⁻¹
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨n₀, hn₀⟩ := exists_uniform_scaledSphereCoordinateMoment_close D hδ
  refine ⟨n₀, ?_⟩
  intro n hn i p hpD
  have hnpos : 0 < n := by
    have := hn₀ hn i 0 (by omega)
    by_contra hnzero
    have : n = 0 := Nat.eq_zero_of_not_pos hnzero
    subst n
    exact Fin.elim0 i
  have hmoment : ∀ m ≤ 2 * D,
      |scaledSphereCoordinateMoment n i m - gaussianCoordinateMoment m| ≤ δ :=
    fun m hm => (hn₀ hn i m hm).le
  have hdiff :=
    abs_integral_eval_sq_scaledSphere_sub_gaussian_le
      D hnpos i p hpD hmoment
  have habs := hA p hpD
  have hcoeffSq :
      (absCoeffSum p) ^ 2 ≤
        A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 := by
    calc
      (absCoeffSum p) ^ 2 ≤
          (A * ‖polynomialGaussianL2 p‖) ^ 2 := by
        exact (sq_le_sq₀ (absCoeffSum_nonneg p)
          (mul_nonneg hApos.le (norm_nonneg _))).2 habs
      _ = A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 := by ring
  have herror :
      δ * (absCoeffSum p) ^ 2 ≤
        (1 / 2 : ℝ) * ‖polynomialGaussianL2 p‖ ^ 2 := by
    calc
      δ * (absCoeffSum p) ^ 2 ≤
          δ * (A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcoeffSq hδ.le
      _ = (1 / 2 : ℝ) * ‖polynomialGaussianL2 p‖ ^ 2 := by
        dsimp [δ]
        field_simp [ne_of_gt hApos]
  have hGS :
      (∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1) -
          (∫ θ : Fin n → ℝ,
            (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n) ≤
        δ * (absCoeffSum p) ^ 2 := by
    calc
      _ ≤ |(∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1) -
          (∫ θ : Fin n → ℝ,
            (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n)| :=
        le_abs_self _
      _ = |(∫ θ : Fin n → ℝ,
            (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n) -
          ∫ z : ℝ, (p.eval z) ^ 2 ∂gaussianReal 0 1| := abs_sub_comm _ _
      _ ≤ _ := hdiff
  have hnorm := norm_polynomialGaussianL2_sq p
  rw [← hnorm] at hGS
  linarith

/-- For each `D` there are `n₀` and `C > 0` such that for `n ≥ n₀` and `deg h ≤ D`, the Gaussian
norm of `radialSectionPolynomial h` (that is, `z ↦ h(z/√n)`) is at most `C` times the
`L²(σ)` norm of the zonal polynomial `θ ↦ h(θ_i)` on the sphere; the proof gives `C = 2`. -/
theorem exists_norm_sq_polynomialGaussianL2_radialSection_le_spherePolynomialL2_zonal
    (D : ℕ) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, n₀ ≤ n → ∀ (hn : 0 < n), ∀ i : Fin n,
        ∀ h : Polynomial ℝ, h.natDegree ≤ D →
          ‖polynomialGaussianL2 (radialSectionPolynomial (n := n) h)‖ ^ 2 ≤
            C * ‖spherePolynomialL2 hn
              (spherePolynomialZonalSection h (Pi.single i 1))‖ ^ 2 := by
  obtain ⟨n₀, hcompare⟩ :=
    exists_integral_eval_sq_gaussian_le_two_mul_scaledSphere_of_natDegree_le D
  refine ⟨n₀, 2, by norm_num, ?_⟩
  intro n hn₀ hn i h hhD
  let p := radialSectionPolynomial (n := n) h
  have hpD : p.natDegree ≤ D :=
    (radialSectionPolynomial_natDegree_le h).trans hhD
  have hbound := hcompare hn₀ i p hpD
  have hsphere :
      (∫ θ : Fin n → ℝ, (p.eval (Real.sqrt n * θ i)) ^ 2 ∂sphereLaw n) =
        ∫ θ : Fin n → ℝ,
          (MvPolynomial.eval θ
            (spherePolynomialZonalSection h (Pi.single i 1))) ^ 2 ∂sphereLaw n := by
    apply integral_congr_ae
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    have hrad :=
      radialPolynomialFunction_zonalSection_on_unit hn h i hθ
    have heval := radialPolynomialFunction_on_unit p i hθ
    dsimp [p] at heval
    rw [heval] at hrad
    rw [show Real.sqrt (n : ℝ) * θ i = θ i * Real.sqrt (n : ℝ) by ring]
    rw [hrad]
  rw [norm_polynomialGaussianL2_sq, norm_spherePolynomialL2_sq hn]
  rw [← hsphere]
  simpa [p] using hbound

/-- `radialPolynomialFunction (radialSectionPolynomial h) i x` is the zonal polynomial
`θ ↦ h(θ_i)` evaluated at the normalized point `x/‖x‖`. -/
lemma radialPolynomialFunction_radialSection_eq_zonal_normalizePi
    {n : ℕ} (hn : 0 < n) (h : Polynomial ℝ) (i : Fin n)
    (x : Fin n → ℝ) :
    radialPolynomialFunction (radialSectionPolynomial (n := n) h) i x =
      MvPolynomial.eval (normalizePi x)
        (spherePolynomialZonalSection h (Pi.single i 1)) := by
  by_cases hx : x = 0
  · subst x
    rw [spherePolynomialZonalSection_eval]
    simp [radialPolynomialFunction, normalizePi, radialSectionPolynomial_eval hn,
      dotProduct]
  · have hsqrt : 0 < Real.sqrt (x ⬝ᵥ x) :=
      Real.sqrt_pos.2 (dotProduct_self_pos hx)
    have hscale :=
      radialPolynomialFunction_isZeroHomogeneous
        (radialSectionPolynomial (n := n) h) i
        (Real.sqrt (x ⬝ᵥ x))⁻¹ (inv_pos.2 hsqrt) x
    calc
      radialPolynomialFunction (radialSectionPolynomial (n := n) h) i x =
          radialPolynomialFunction (radialSectionPolynomial (n := n) h) i
            (normalizePi x) := by
        rw [← hscale]
        rfl
      _ = MvPolynomial.eval (normalizePi x)
          (spherePolynomialZonalSection h (Pi.single i 1)) :=
        radialPolynomialFunction_zonalSection_on_unit hn h i
          (dotProduct_self_normalizePi hx)

end

end UniqueGames.EldanMoshkovitz
