import UniqueGames.EldanMoshkovitz.Taylor.SphereSource
import UniqueGames.EldanMoshkovitz.Slab.RadialFactorization
import UniqueGames.EldanMoshkovitz.Sphere.ZeroHomogeneous
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian-source form of the angular Taylor-tail estimate

The Taylor remainder in Eldan–Moshkovitz pairs a `0`-homogeneous source `f` at two independent
Gaussian points through a power of the normalized correlation `⟨x/|x|, y/|y|⟩`.  This file
transfers the spherical even-moment estimate of `UniqueGames.EldanMoshkovitz.Taylor.SphereSource`
to Gaussian sources, with radial weights `|x|^a |y|^b`.  It proves dimension-explicit bounds on
the Gaussian moments of `|x|`, and signed one- and two-source polar factorizations
`𝔼_γ [G(x/|x|) |x|^q] = 𝔼_γ |x|^q · 𝔼_σ G` for measurable, integrable `G`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace Topology ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter
open Gaussian.Hermite

noncomputable section

/-- The angular Taylor-tail estimate for a Gaussian source: for `f ∈ L²(γ)` `0`-homogeneous,
`j ≥ 2` and `n ≥ 16j + 1`,
`𝔼_{x,y} |f(x)| |f(y)| |⟨x/|x|, y/|y|⟩|^{2j} ≤ 𝔼|f|² · (4 (8j)!)^{1/4} 2^j / n²`.  The source is
transported to the sphere only after the product integrand has been shown integrable. -/
lemma gaussian_double_normalized_direction_even_moment_nsq {n j : ℕ}
    (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| *
          |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)
          ∂(gaussianPi n) ∂(gaussianPi n) ≤
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(gaussianPi n)) *
        ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2) := by
  let μ := sphereLaw n
  let γ := gaussianPi n
  have hfSphere : MemLp f 2 μ := by
    simpa [μ] using
      (memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        (n := n) (by omega) f hf hfmeas hhom)
  have hf1 : Integrable |f| μ :=
    hfSphere.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using (ae_dotProduct_self_sphereLaw (n := n) (by omega))
  let w : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun z => |z.1 ⬝ᵥ z.2| ^ (2 * j)
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hwbound : ∀ᵐ z ∂(μ.prod μ), ‖w z‖ ≤ (1 : ℝ) := by
    have hset : MeasurableSet {z : ((Fin n → ℝ) × (Fin n → ℝ)) | ‖w z‖ ≤ (1 : ℝ)} :=
      measurableSet_le hw.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hx hy
    have habs : |x ⬝ᵥ y| ≤ 1 := by
      by_cases hpos : 0 ≤ x ⬝ᵥ y
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |x ⬝ᵥ y| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    dsimp [w]
    rw [abs_of_nonneg hp]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hbase : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f z.1| * |f z.2|)
      (μ.prod μ) :=
    hf1.mul_prod hf1
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp [F]
    exact hbase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hFbound : ∀ᵐ z ∂(μ.prod μ), ‖F z‖ ≤ |f z.1| * |f z.2| := by
    filter_upwards [hwbound] with z hz
    calc
      ‖F z‖ = ‖(|f z.1| * |f z.2|) * w z‖ := by rfl
      _ = (|f z.1| * |f z.2|) * ‖w z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ (|f z.1| * |f z.2|) * 1 := by gcongr
      _ = |f z.1| * |f z.2| := by ring
  have hFint : Integrable F (μ.prod μ) :=
    hbase.mono' hFmeas hFbound
  let φ : ((Fin n → ℝ) × (Fin n → ℝ)) →
      ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Prod.map normalizePi normalizePi
  have hφ : Measurable φ :=
    measurable_normalizePi.prodMap measurable_normalizePi
  have hmapprod :
      μ.prod μ = Measure.map φ (γ.prod γ) := by
    simpa [μ, γ, φ, sphereLaw] using
      (Measure.map_prod_map (gaussianPi n) (gaussianPi n)
        measurable_normalizePi measurable_normalizePi)
  have hFmap : Integrable F (Measure.map φ (γ.prod γ)) := by
    rw [← hmapprod]
    exact hFint
  have hmapint :
      (∫ z, F z ∂Measure.map φ (γ.prod γ)) =
        ∫ z, F (φ z) ∂(γ.prod γ) :=
    MeasureTheory.integral_map hφ.aemeasurable hFmap.aestronglyMeasurable
  have hprodmapint :
      (∫ z, F z ∂(μ.prod μ)) =
        ∫ z, F (φ z) ∂(γ.prod γ) := by
    rw [hmapprod]
    exact hmapint
  have hzero : ∀ᵐ z ∂(γ.prod γ),
      z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have hset : MeasurableSet
        {z : ((Fin n → ℝ) × (Fin n → ℝ)) | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
      measurability
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with y hy
    exact ⟨hx, hy⟩
  let G : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| *
      |normalizePi z.1 ⬝ᵥ normalizePi z.2| ^ (2 * j)
  have hnorm : F ∘ φ =ᵐ[γ.prod γ] G := by
    filter_upwards [hzero] with z hz
    dsimp [F, G, φ, w]
    rw [hhom.comp_normalizePi hz.1, hhom.comp_normalizePi hz.2]
  have hGint : Integrable G (γ.prod γ) := by
    exact (hFmap.comp_measurable hφ).congr hnorm
  have hGprod :
      (∫ z, G z ∂(γ.prod γ)) =
        ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)
            ∂γ ∂γ := by
    simpa [G] using (MeasureTheory.integral_prod G hGint)
  have hsphereprod :
      (∫ z, F z ∂(μ.prod μ)) =
        ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ := by
    simpa [F, w] using (MeasureTheory.integral_prod F hFint)
  have hnormint :
      (∫ z, F (φ z) ∂(γ.prod γ)) = ∫ z, G z ∂(γ.prod γ) := by
    apply integral_congr_ae
    exact hnorm
  have hmass :
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) =
        ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂γ := by
    simpa [μ, γ] using
      (integral_sq_sphereLaw_eq_integral_sq_gaussianPi
        (n := n) (by omega) hhom hfmeas.aestronglyMeasurable)
  have hmoment := sphere_double_weighted_direction_even_moment_nsq
    hn hj f hfSphere
  calc
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| *
          |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)
          ∂γ ∂γ =
        ∫ z, G z ∂(γ.prod γ) := hGprod.symm
    _ = ∫ z, F (φ z) ∂(γ.prod γ) := hnormint.symm
    _ = ∫ z, F z ∂(μ.prod μ) := hprodmapint.symm
    _ = ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ := hsphereprod
    _ ≤
        (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) *
          ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            (2 : ℝ) ^ j / (n : ℝ) ^ 2) := hmoment
    _ = _ := by rw [hmass]

/-- Polar factorization of the weighted angular pairing: for `0`-homogeneous measurable `f`,
the lower integral of `|f(x)| |f(y)| |x|^a |y|^b |⟨x/|x|, y/|y|⟩|^{2j}` over two independent
Gaussians is `(∫⁻ |x|^a)(∫⁻ |y|^b)` times the corresponding spherical pairing.  The angular kernel
is nonnegative, so the identity holds for lower integrals. -/
lemma gaussian_double_normalized_direction_even_moment_radial_pow_eq
    {n j a b : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f x| * |f y| *
            radialNorm x ^ a * radialNorm y ^ b *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j))
        ∂(gaussianPi n) ∂(gaussianPi n) =
      (∫⁻ x, ENNReal.ofReal (radialNorm x ^ a) ∂(gaussianPi n)) *
        (∫⁻ y, ENNReal.ofReal (radialNorm y ^ b) ∂(gaussianPi n)) *
          ∫⁻ θ, ∫⁻ φ,
            ENNReal.ofReal
              (|f θ| * |f φ| * |θ ⬝ᵥ φ| ^ (2 * j))
            ∂(sphereLaw n) ∂(sphereLaw n) := by
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun θ φ =>
    ENNReal.ofReal (|f θ| * |f φ| * |θ ⬝ᵥ φ| ^ (2 * j))
  have hdot : Measurable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have hG : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2) := by
    dsimp [G]
    apply ENNReal.measurable_ofReal.comp
    exact (((hfmeas.abs.comp measurable_fst).mul (hfmeas.abs.comp measurable_snd)).mul
      ((measurable_abs.comp hdot).pow_const (2 * j)))
  have hfactor := lintegral_prod_normalizePi_mul_radialNorm_pow_eq
    (N := n) (a := a) (b := b) hn hG
  have hpoint (x y : Fin n → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      ENNReal.ofReal
          (|f x| * |f y| *
            radialNorm x ^ a * radialNorm y ^ b *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)) =
        G (normalizePi x) (normalizePi y) *
          ENNReal.ofReal (radialNorm x ^ a) *
          ENNReal.ofReal (radialNorm y ^ b) := by
    dsimp [G]
    rw [hhom.comp_normalizePi hx, hhom.comp_normalizePi hy]
    have hradx : 0 ≤ radialNorm x := Real.sqrt_nonneg _
    have hrady : 0 ≤ radialNorm y := Real.sqrt_nonneg _
    have hang : 0 ≤ |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j) :=
      pow_nonneg (abs_nonneg _) _
    have hA : 0 ≤ |f x| * |f y| *
        |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j) := by
      positivity
    have hAx : 0 ≤
        (|f x| * |f y| * |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)) *
          radialNorm x ^ a :=
      mul_nonneg hA (pow_nonneg hradx _)
    conv_rhs =>
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hAx]
    congr 1
    ring
  calc
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f x| * |f y| *
            radialNorm x ^ a * radialNorm y ^ b *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j))
        ∂(gaussianPi n) ∂(gaussianPi n) =
      ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) *
          ENNReal.ofReal (radialNorm x ^ a) *
          ENNReal.ofReal (radialNorm y ^ b)
        ∂(gaussianPi n) ∂(gaussianPi n) := by
          apply lintegral_congr_ae
          filter_upwards [ae_ne_zero_gaussianPi (n := n) hn] with x hx
          apply lintegral_congr_ae
          filter_upwards [ae_ne_zero_gaussianPi (n := n) hn] with y hy
          exact hpoint x y hx hy
    _ = _ := hfactor

/-- The power-mean bound `|x|^{2q} ≤ n^{q-1} ∑_i |x_i|^{2q}` for `q > 0`, which reduces the
radial moment to one-dimensional Gaussian moments. -/
lemma radialNorm_even_pow_le_sum_coord_pow {n q : ℕ} (hq : 0 < q)
    (x : Fin n → ℝ) :
    radialNorm x ^ (2 * q) ≤
      (n : ℝ) ^ (q - 1) * ∑ i : Fin n, |x i| ^ (2 * q) := by
  have hdot : x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by
    simp [dotProduct, pow_two]
  have hsum : (x ⬝ᵥ x) ^ q ≤
      (n : ℝ) ^ (q - 1) * ∑ i : Fin n, (x i ^ 2) ^ q := by
    rw [hdot]
    have hpow := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun i : Fin n => x i ^ 2)
      (fun i hi => by simpa [pow_two] using sq_nonneg (x i)) (q - 1)
    simpa [Finset.card_fin,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hq))] using hpow
  have hsqrt : radialNorm x ^ 2 = x ⬝ᵥ x := by
    rw [radialNorm, Real.sq_sqrt]
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => by
      simpa [pow_two] using sq_nonneg (x i))
  have hsum_eq : (∑ i : Fin n, (x i ^ 2) ^ q) =
      ∑ i : Fin n, |x i| ^ (2 * q) := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (x i ^ 2) ^ q = (|x i| ^ 2) ^ q := by rw [sq_abs]
      _ = |x i| ^ (2 * q) := by rw [pow_mul]
  calc
    radialNorm x ^ (2 * q) = (radialNorm x ^ 2) ^ q := by rw [pow_mul]
    _ = (x ⬝ᵥ x) ^ q := by rw [hsqrt]
    _ ≤ (n : ℝ) ^ (q - 1) * ∑ i : Fin n, (x i ^ 2) ^ q := hsum
    _ = (n : ℝ) ^ (q - 1) * ∑ i : Fin n, |x i| ^ (2 * q) := by rw [hsum_eq]

lemma integral_radialNorm_even_pow_le {n q : ℕ} (hq : 0 < q) :
    ∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂(gaussianPi n) ≤
      (n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ)) := by
  have hsumIntReal : Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ ((2 * q : ℝ)))
      (gaussianPi n) := by
    simpa [gaussianPi] using
      (Gaussian.integrable_sum_coord_rpow_gaussianPi (n := n) (m := (2 * q : ℝ)) (by positivity))
  have hsumInt : Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ (2 * q))
      (gaussianPi n) := by
    have heq : (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ (2 * q)) =
        (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ ((2 * q : ℝ))) := by
      funext x
      apply Finset.sum_congr rfl
      intro i hi
      have hcast : (2 * q : ℝ) = ((2 * q : ℕ) : ℝ) := by
        norm_num [Nat.cast_mul]
      rw [hcast, Real.rpow_natCast]
    rw [heq]
    exact hsumIntReal
  have hmajor : Integrable
      (fun x : Fin n → ℝ => (n : ℝ) ^ (q - 1) * ∑ i : Fin n, |x i| ^ (2 * q))
      (gaussianPi n) := by
    simpa using hsumInt.const_mul ((n : ℝ) ^ (q - 1))
  have hradmeas : AEStronglyMeasurable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * q)) (gaussianPi n) :=
    (measurable_radialNorm.pow_const _).aestronglyMeasurable
  have hradInt : Integrable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * q))
      (gaussianPi n) := by
    apply hmajor.mono' hradmeas
    filter_upwards [] with x
    have hnon : 0 ≤ radialNorm x ^ (2 * q) := pow_nonneg (Real.sqrt_nonneg _) _
    rw [Real.norm_of_nonneg hnon]
    exact radialNorm_even_pow_le_sum_coord_pow hq x
  have hpointint :
      (∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂(gaussianPi n)) ≤
        ∫ x : Fin n → ℝ,
          (n : ℝ) ^ (q - 1) * ∑ i : Fin n, |x i| ^ (2 * q) ∂(gaussianPi n) :=
    integral_mono hradInt hmajor (fun x => radialNorm_even_pow_le_sum_coord_pow hq x)
  have hcoordInt (i : Fin n) :
      Integrable (fun x : Fin n → ℝ => |x i| ^ (2 * q)) (gaussianPi n) := by
    have h := Gaussian.integrable_abs_rpow_gaussianReal (m := (2 * q : ℝ))
      (by positivity)
    have h' := MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := i) (f := fun z : ℝ => |z| ^ (2 * q : ℝ)) h
    have heq : (fun x : Fin n → ℝ => |x i| ^ (2 * q)) =
        (fun x : Fin n → ℝ => |x i| ^ (2 * q : ℝ)) := by
      funext x
      have hcast : (2 * q : ℝ) = ((2 * q : ℕ) : ℝ) := by
        norm_num [Nat.cast_mul]
      rw [hcast, Real.rpow_natCast]
    rw [heq]
    simpa [gaussianPi] using h'
  have hsum_eval :
      (∫ x : Fin n → ℝ, ∑ i : Fin n, |x i| ^ (2 * q) ∂(gaussianPi n)) =
        ∑ i : Fin n, ∫ x : Fin n → ℝ, |x i| ^ (2 * q) ∂(gaussianPi n) := by
    simpa using
      (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
        (fun i hi => hcoordInt i))
  have hcoord_gaussian (i : Fin n) :
      (∫ x : Fin n → ℝ, |x i| ^ (2 * q) ∂(gaussianPi n)) =
        ∫ z : ℝ, |z| ^ (2 * q) ∂(gaussianReal 0 1) := by
    have h := MeasureTheory.integral_comp_eval
      (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := i) (f := fun z : ℝ => |z| ^ (2 * q : ℝ))
      (Gaussian.integrable_abs_rpow_gaussianReal (m := (2 * q : ℝ)) (by positivity)).aestronglyMeasurable
    calc
      (∫ x : Fin n → ℝ, |x i| ^ (2 * q) ∂(gaussianPi n)) =
          ∫ x : Fin n → ℝ, |x i| ^ (2 * q : ℝ) ∂(gaussianPi n) := by
            apply integral_congr_ae
            filter_upwards [] with x
            have hcast : (2 * q : ℝ) = ((2 * q : ℕ) : ℝ) := by
              norm_num [Nat.cast_mul]
            rw [hcast, Real.rpow_natCast]
      _ = ∫ z : ℝ, |z| ^ (2 * q : ℝ) ∂(gaussianReal 0 1) := by
        simpa [gaussianPi] using h
      _ = ∫ z : ℝ, |z| ^ (2 * q) ∂(gaussianReal 0 1) := by
        apply integral_congr_ae
        filter_upwards [] with z
        have hcast : (2 * q : ℝ) = ((2 * q : ℕ) : ℝ) := by
          norm_num [Nat.cast_mul]
        rw [hcast, Real.rpow_natCast]
  calc
    (∫ x : Fin n → ℝ, radialNorm x ^ (2 * q) ∂(gaussianPi n)) ≤
        ∫ x : Fin n → ℝ,
          (n : ℝ) ^ (q - 1) * ∑ i : Fin n, |x i| ^ (2 * q) ∂(gaussianPi n) := hpointint
    _ = (n : ℝ) ^ (q - 1) *
        ∫ x : Fin n → ℝ, ∑ i : Fin n, |x i| ^ (2 * q) ∂(gaussianPi n) := by
      rw [integral_const_mul]
    _ = (n : ℝ) ^ (q - 1) *
        ∑ i : Fin n, ∫ x : Fin n → ℝ, |x i| ^ (2 * q) ∂(gaussianPi n) := by
      rw [hsum_eval]
    _ = (n : ℝ) ^ (q - 1) *
        ∑ i : Fin n, ∫ z : ℝ, |z| ^ (2 * q) ∂(gaussianReal 0 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact hcoord_gaussian i
    _ ≤ (n : ℝ) ^ (q - 1) *
        ∑ i : Fin n, 4 * ((2 * q).factorial : ℝ) := by
      gcongr
      exact Gaussian.integral_abs_pow_gaussianReal_le (2 * q)
    _ = (n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ)) := by
      rw [Finset.sum_const, Finset.card_fin]
      simp only [nsmul_eq_mul]
      calc
        (n : ℝ) ^ (q - 1) * ((n : ℝ) * (4 * ((2 * q).factorial : ℝ))) =
            ((n : ℝ) ^ (q - 1) * (n : ℝ)) *
              (4 * ((2 * q).factorial : ℝ)) := by ring
        _ = (n : ℝ) ^ ((q - 1) + 1) *
              (4 * ((2 * q).factorial : ℝ)) := by rw [pow_succ]
        _ = (n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ)) := by
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hq))]

/-- The even radial moment bound `∫⁻ |x|^{2q} dγ ≤ n^q · 4 (2q)!` for `q > 0`. -/
lemma lintegral_radialNorm_even_pow_le {n q : ℕ} (hq : 0 < q) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (radialNorm x ^ (2 * q))
      ∂(gaussianPi n) ≤
      ENNReal.ofReal ((n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) := by
  have hsumIntReal : Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ ((2 * q : ℝ)))
      (gaussianPi n) := by
    simpa [gaussianPi] using
      (Gaussian.integrable_sum_coord_rpow_gaussianPi (n := n) (m := (2 * q : ℝ)) (by positivity))
  have hsumInt : Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ (2 * q))
      (gaussianPi n) := by
    have heq : (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ (2 * q)) =
        (fun x : Fin n → ℝ => ∑ i : Fin n, |x i| ^ ((2 * q : ℝ))) := by
      funext x
      apply Finset.sum_congr rfl
      intro i hi
      have hcast : (2 * q : ℝ) = ((2 * q : ℕ) : ℝ) := by
        norm_num [Nat.cast_mul]
      rw [hcast, Real.rpow_natCast]
    rw [heq]
    exact hsumIntReal
  have hmajor : Integrable
      (fun x : Fin n → ℝ => (n : ℝ) ^ (q - 1) * ∑ i : Fin n, |x i| ^ (2 * q))
      (gaussianPi n) := by
    simpa using hsumInt.const_mul ((n : ℝ) ^ (q - 1))
  have hradmeas : AEStronglyMeasurable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * q)) (gaussianPi n) :=
    (measurable_radialNorm.pow_const _).aestronglyMeasurable
  have hradInt : Integrable
      (fun x : Fin n → ℝ => radialNorm x ^ (2 * q))
      (gaussianPi n) := by
    apply hmajor.mono' hradmeas
    filter_upwards [] with x
    have hnon : 0 ≤ radialNorm x ^ (2 * q) := pow_nonneg (Real.sqrt_nonneg _) _
    rw [Real.norm_of_nonneg hnon]
    exact radialNorm_even_pow_le_sum_coord_pow hq x
  have hreal := integral_radialNorm_even_pow_le (n := n) hq
  have hnonneg : ∀ᵐ x ∂(gaussianPi n), 0 ≤ radialNorm x ^ (2 * q) :=
    ae_of_all _ (fun x => pow_nonneg (Real.sqrt_nonneg _) _)
  have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hradInt hnonneg
  calc
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (radialNorm x ^ (2 * q))
        ∂(gaussianPi n) =
        ENNReal.ofReal (∫ x : Fin n → ℝ, radialNorm x ^ (2 * q)
          ∂(gaussianPi n)) := hconv.symm
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) :=
      ENNReal.ofReal_le_ofReal hreal

/-- A finite bound for every natural radial moment: `∫⁻ |x|^q dγ ≤ 1 + n^q · 4 (2q)!`. -/
lemma lintegral_radialNorm_pow_le {n q : ℕ} :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (radialNorm x ^ q)
      ∂(gaussianPi n) ≤
      ENNReal.ofReal
        (1 + (n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) := by
  by_cases hq : q = 0
  · subst q
    simp only [pow_zero, ENNReal.ofReal_one]
    rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ]
    norm_num
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hpoint : ∀ x : Fin n → ℝ,
        ENNReal.ofReal (radialNorm x ^ q) ≤
          ENNReal.ofReal (1 + radialNorm x ^ (2 * q)) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
      by_cases hsmall : radialNorm x ≤ 1
      · have hp : radialNorm x ^ q ≤ 1 := pow_le_one₀ hr hsmall
        nlinarith [pow_nonneg hr q, pow_nonneg hr (2 * q)]
      · have hone : 1 ≤ radialNorm x := le_of_lt (lt_of_not_ge hsmall)
        have hp : radialNorm x ^ q ≤ radialNorm x ^ (2 * q) :=
          pow_le_pow_right₀ hone (by omega)
        nlinarith [pow_nonneg hr q]
    calc
      ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (radialNorm x ^ q) ∂(gaussianPi n) ≤
          ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal (1 + radialNorm x ^ (2 * q)) ∂(gaussianPi n) :=
        lintegral_mono hpoint
      _ = ∫⁻ x : Fin n → ℝ,
          (ENNReal.ofReal 1 + ENNReal.ofReal (radialNorm x ^ (2 * q)))
            ∂(gaussianPi n) := by
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_add]
        · norm_num
        · exact pow_nonneg (Real.sqrt_nonneg _) _
      _ = (∫⁻ _ : Fin n → ℝ, ENNReal.ofReal 1 ∂(gaussianPi n)) +
          ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (radialNorm x ^ (2 * q))
            ∂(gaussianPi n) := by
        rw [MeasureTheory.lintegral_add_left' measurable_const.aemeasurable]
      _ = 1 + ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (radialNorm x ^ (2 * q))
            ∂(gaussianPi n) := by
        rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ]
        simp
      _ ≤ 1 + ENNReal.ofReal ((n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) := by
        gcongr
        exact lintegral_radialNorm_even_pow_le hqpos
      _ = ENNReal.ofReal
          (1 + (n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) := by
        have hn0 : 0 ≤ (n : ℝ) ^ q := pow_nonneg (Nat.cast_nonneg n) _
        have hfac : 0 ≤ (4 * ((2 * q).factorial : ℝ)) := by positivity
        calc
          1 + ENNReal.ofReal ((n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) =
              ENNReal.ofReal 1 +
                ENNReal.ofReal ((n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) := by
                  rw [ENNReal.ofReal_one]
          _ = ENNReal.ofReal
              (1 + (n : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) :=
            (ENNReal.ofReal_add (by norm_num) (mul_nonneg hn0 hfac)).symm

/-- Every natural power `|y|^q` of the radius is Gaussian integrable. -/
lemma integrable_radialNorm_pow_gaussianPi {N q : ℕ} :
    Integrable (fun y : Fin N → ℝ => radialNorm y ^ q) (gaussianPi N) := by
  have hbound :
      (∫⁻ y : Fin N → ℝ, ENNReal.ofReal (radialNorm y ^ q)
        ∂(gaussianPi N)) ≤
        ENNReal.ofReal (1 + (N : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) :=
    lintegral_radialNorm_pow_le
  have hfinite :
      (∫⁻ y : Fin N → ℝ, ENNReal.ofReal (radialNorm y ^ q)
        ∂(gaussianPi N)) < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨(measurable_radialNorm.pow_const q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hrad (y : Fin N → ℝ) : 0 ≤ radialNorm y ^ q :=
    pow_nonneg (Real.sqrt_nonneg _) _
  calc
    (∫⁻ a : Fin N → ℝ, ‖radialNorm a ^ q‖ₑ ∂gaussianPi N) =
        ∫⁻ a : Fin N → ℝ, ENNReal.ofReal (radialNorm a ^ q) ∂gaussianPi N := by
      apply lintegral_congr
      intro a
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hrad a)]
    _ < (⊤ : ℝ≥0∞) := hfinite

lemma integrable_normalizePi_mul_radialNorm_pow
    {N q : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → ℝ} (hG : Measurable G)
    (hGint : Integrable G (sphereLaw N)) :
    Integrable (fun y : Fin N → ℝ => G (normalizePi y) * radialNorm y ^ q)
      (gaussianPi N) := by
  let W : (Fin N → ℝ) → ℝ :=
    fun y => G (normalizePi y) * radialNorm y ^ q
  have hWmeas : Measurable W :=
    (hG.comp measurable_normalizePi).mul
      (measurable_radialNorm.pow_const q)
  have hRbound :
      (∫⁻ y : Fin N → ℝ, ENNReal.ofReal (radialNorm y ^ q)
        ∂(gaussianPi N)) ≤
        ENNReal.ofReal (1 + (N : ℝ) ^ q * (4 * ((2 * q).factorial : ℝ))) :=
    lintegral_radialNorm_pow_le
  have hRfinite :
      (∫⁻ y : Fin N → ℝ, ENNReal.ofReal (radialNorm y ^ q)
        ∂(gaussianPi N)) < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt hRbound ENNReal.ofReal_lt_top
  have hGfinite :
      (∫⁻ θ : Fin N → ℝ, ENNReal.ofReal ‖G θ‖
        ∂(sphereLaw N)) < (⊤ : ℝ≥0∞) := by
    simpa using hGint.norm.lintegral_lt_top
  have hfactor := lintegral_normalizePi_mul_radialNorm_pow_eq
    (N := N) (q := q) hN
    (G := fun θ : Fin N → ℝ => ENNReal.ofReal ‖G θ‖)
    (ENNReal.measurable_ofReal.comp (hG.norm))
  have hWfinite : HasFiniteIntegral W (gaussianPi N) := by
    rw [hasFiniteIntegral_iff_enorm]
    have hprod :
        (∫⁻ y : Fin N → ℝ, ENNReal.ofReal ‖G (normalizePi y)‖ *
            ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N)) <
          (⊤ : ℝ≥0∞) := by
      rw [hfactor]
      exact ENNReal.mul_lt_top hRfinite hGfinite
    refine lt_of_eq_of_lt ?_ hprod
    apply lintegral_congr
    intro y
    simp only [W, Real.enorm_eq_ofReal_abs, abs_mul, Real.norm_eq_abs]
    rw [ENNReal.ofReal_mul (abs_nonneg (G (normalizePi y)))]
    have hrad : 0 ≤ radialNorm y ^ q :=
      pow_nonneg (Real.sqrt_nonneg _) _
    rw [abs_of_nonneg hrad]
  exact ⟨hWmeas.aestronglyMeasurable, hWfinite⟩

lemma integral_normalizePi_mul_radialNorm_pow_of_nonneg
    {N q : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → ℝ} (hG : Measurable G)
    (hGint : Integrable G (sphereLaw N))
    (hG_nonneg : ∀ θ, 0 ≤ G θ) :
    ∫ y, G (normalizePi y) * radialNorm y ^ q ∂(gaussianPi N) =
      (∫ y, radialNorm y ^ q ∂(gaussianPi N)) *
        ∫ θ, G θ ∂(sphereLaw N) := by
  have hWint := integrable_normalizePi_mul_radialNorm_pow
    (N := N) (q := q) hN hG hGint
  have hRint := integrable_radialNorm_pow_gaussianPi (N := N) (q := q)
  have hWnonneg : ∀ᵐ y ∂(gaussianPi N),
      0 ≤ G (normalizePi y) * radialNorm y ^ q :=
    ae_of_all _ (fun y =>
      mul_nonneg (hG_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
  have hRnonneg : ∀ᵐ y ∂(gaussianPi N), 0 ≤ radialNorm y ^ q :=
    ae_of_all _ (fun y => pow_nonneg (Real.sqrt_nonneg _) _)
  have hGnonneg : ∀ᵐ θ ∂(sphereLaw N), 0 ≤ G θ :=
    ae_of_all _ hG_nonneg
  have hlin := lintegral_normalizePi_mul_radialNorm_pow_eq
    (N := N) (q := q) hN
    (G := fun θ : Fin N → ℝ => ENNReal.ofReal (G θ))
    (ENNReal.measurable_ofReal.comp hG)
  have hprod : ∀ y : Fin N → ℝ,
      ENNReal.ofReal (G (normalizePi y) * radialNorm y ^ q) =
        ENNReal.ofReal (G (normalizePi y)) *
          ENNReal.ofReal (radialNorm y ^ q) := by
    intro y
    rw [ENNReal.ofReal_mul (hG_nonneg _)]
  have hW_of :
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ^ q
          ∂(gaussianPi N)) =
        ∫⁻ y, ENNReal.ofReal (G (normalizePi y) * radialNorm y ^ q)
          ∂(gaussianPi N) :=
    ofReal_integral_eq_lintegral_ofReal hWint hWnonneg
  have hR_of :
      ENNReal.ofReal (∫ y, radialNorm y ^ q ∂(gaussianPi N)) =
        ∫⁻ y, ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N) :=
    ofReal_integral_eq_lintegral_ofReal hRint hRnonneg
  have hG_of :
      ENNReal.ofReal (∫ θ, G θ ∂(sphereLaw N)) =
        ∫⁻ θ, ENNReal.ofReal (G θ) ∂(sphereLaw N) :=
    ofReal_integral_eq_lintegral_ofReal hGint hGnonneg
  have hRint_nonneg : 0 ≤ ∫ y, radialNorm y ^ q ∂(gaussianPi N) :=
    integral_nonneg_of_ae hRnonneg
  have hGint_nonneg : 0 ≤ ∫ θ, G θ ∂(sphereLaw N) :=
    integral_nonneg_of_ae hGnonneg
  have hEq :
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ^ q
          ∂(gaussianPi N)) =
        ENNReal.ofReal
          ((∫ y, radialNorm y ^ q ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(sphereLaw N)) := by
    calc
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ^ q
          ∂(gaussianPi N)) =
          ∫⁻ y, ENNReal.ofReal (G (normalizePi y) * radialNorm y ^ q)
            ∂(gaussianPi N) := hW_of
      _ = (∫⁻ y, ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N)) *
          ∫⁻ θ, ENNReal.ofReal (G θ) ∂(sphereLaw N) := by
            simp_rw [hprod]
            exact hlin
      _ = ENNReal.ofReal (∫ y, radialNorm y ^ q ∂(gaussianPi N)) *
          ENNReal.ofReal (∫ θ, G θ ∂(sphereLaw N)) := by
            rw [hR_of, hG_of]
      _ = ENNReal.ofReal
          ((∫ y, radialNorm y ^ q ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(sphereLaw N)) := by
            rw [ENNReal.ofReal_mul hRint_nonneg]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hWnonneg)
    (mul_nonneg hRint_nonneg hGint_nonneg)).mp hEq

/-- Signed polar factorization: for measurable `G` integrable on the sphere,
`𝔼_γ [G(y/|y|) |y|^q] = 𝔼_γ |y|^q · 𝔼_σ G`.  The angular function need only be measurable and
integrable, as needed for arbitrary `L²` `0`-homogeneous sources (the slab-limit files use the
continuous case). -/
theorem integral_normalizePi_mul_radialNorm_pow
    {N q : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → ℝ} (hG : Measurable G)
    (hGint : Integrable G (sphereLaw N)) :
    ∫ y, G (normalizePi y) * radialNorm y ^ q ∂(gaussianPi N) =
      (∫ y, radialNorm y ^ q ∂(gaussianPi N)) *
        ∫ θ, G θ ∂(sphereLaw N) := by
  let Gp : (Fin N → ℝ) → ℝ := fun θ => max (G θ) 0
  let Gm : (Fin N → ℝ) → ℝ := fun θ => max (-G θ) 0
  have hGp : Measurable Gp := by
    dsimp [Gp]
    fun_prop
  have hGm : Measurable Gm := by
    dsimp [Gm]
    fun_prop
  have hGpint : Integrable Gp (sphereLaw N) := by
    dsimp [Gp]
    exact hGint.pos_part
  have hGmint : Integrable Gm (sphereLaw N) := by
    dsimp [Gm]
    exact hGint.neg_part
  have hGpnonneg : ∀ θ, 0 ≤ Gp θ := by
    intro θ
    exact le_max_right _ _
  have hGmnonneg : ∀ θ, 0 ≤ Gm θ := by
    intro θ
    exact le_max_right _ _
  have hsplit : ∀ θ, G θ = Gp θ - Gm θ := by
    intro θ
    dsimp [Gp, Gm]
    by_cases hθ : 0 ≤ G θ
    · simp [max_eq_left hθ, max_eq_right (neg_nonpos.mpr hθ)]
    · have hθ' : G θ ≤ 0 := le_of_not_ge hθ
      simp [max_eq_right hθ', max_eq_left (neg_nonneg.mpr hθ')]
  have hgauss :
      ∫ y, G (normalizePi y) * radialNorm y ^ q ∂(gaussianPi N) =
        ∫ y, Gp (normalizePi y) * radialNorm y ^ q ∂(gaussianPi N) -
          ∫ y, Gm (normalizePi y) * radialNorm y ^ q ∂(gaussianPi N) := by
    calc
      ∫ y, G (normalizePi y) * radialNorm y ^ q ∂(gaussianPi N) =
          ∫ y, (Gp (normalizePi y) * radialNorm y ^ q -
            Gm (normalizePi y) * radialNorm y ^ q) ∂(gaussianPi N) := by
              apply integral_congr_ae
              filter_upwards [] with y
              rw [hsplit]
              ring
      _ = _ := integral_sub
        (integrable_normalizePi_mul_radialNorm_pow hN hGp hGpint)
        (integrable_normalizePi_mul_radialNorm_pow hN hGm hGmint)
  have hsphere :
      ∫ θ, G θ ∂(sphereLaw N) =
        ∫ θ, Gp θ ∂(sphereLaw N) - ∫ θ, Gm θ ∂(sphereLaw N) := by
    calc
      ∫ θ, G θ ∂(sphereLaw N) =
          ∫ θ, (Gp θ - Gm θ) ∂(sphereLaw N) := by
            apply integral_congr_ae
            filter_upwards [] with θ
            exact hsplit θ
      _ = _ := integral_sub hGpint hGmint
  rw [hgauss]
  rw [integral_normalizePi_mul_radialNorm_pow_of_nonneg
      (N := N) (q := q) hN hGp hGpint hGpnonneg,
    integral_normalizePi_mul_radialNorm_pow_of_nonneg
      (N := N) (q := q) hN hGm hGmint hGmnonneg, hsphere]
  ring

/-- Integrability of `G(x/|x|, y/|y|) |x|^a |y|^b` for two independent Gaussians, when `G` is
integrable on the product of two spheres.  It justifies the positive/negative decomposition in
`integral_prod_normalizePi_mul_radialNorm_pow`. -/
lemma integrable_prod_normalizePi_mul_radialNorm_pow
    {N a b : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N))) :
    Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2) *
          radialNorm p.1 ^ a * radialNorm p.2 ^ b)
      ((gaussianPi N).prod (gaussianPi N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let R : (Fin N → ℝ) → ℝ := fun x => radialNorm x ^ a
  let S : (Fin N → ℝ) → ℝ := fun y => radialNorm y ^ b
  let W : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    G (normalizePi p.1) (normalizePi p.2) * R p.1 * S p.2
  let F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |G (normalizePi p.1) (normalizePi p.2)| *
      ENNReal.ofReal (R p.1) * ENNReal.ofReal (S p.2)
  have hR : Measurable R := measurable_radialNorm.pow_const a
  have hS : Measurable S := measurable_radialNorm.pow_const b
  have hGsource : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2)) := by
    have h := hG.comp ((measurable_normalizePi.comp measurable_fst).prodMk
      (measurable_normalizePi.comp measurable_snd))
    change Measurable ((fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2) ∘
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (normalizePi p.1, normalizePi p.2)))
    exact h
  have hF : Measurable F := by
    exact ((ENNReal.measurable_ofReal.comp (measurable_abs.comp hGsource)).mul
      (ENNReal.measurable_ofReal.comp (hR.comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp (hS.comp measurable_snd))
  have hangle :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal |G p.1 p.2| ∂(σ.prod σ)) < (⊤ : ℝ≥0∞) := by
    simpa [σ, Real.norm_eq_abs] using hGint.norm.lintegral_lt_top
  have hangle_iter :
      (∫⁻ θ, ∫⁻ φ, ENNReal.ofReal |G θ φ| ∂σ ∂σ) < (⊤ : ℝ≥0∞) := by
    rw [← MeasureTheory.lintegral_prod
      (μ := σ) (ν := σ)
      (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal |G p.1 p.2|)
      ((ENNReal.measurable_ofReal.comp
        (measurable_abs.comp hG)).aemeasurable)]
    exact hangle
  have hRa : Integrable R γ := by
    simpa [R, γ] using
      (integrable_radialNorm_pow_gaussianPi (N := N) (q := a))
  have hSb : Integrable S γ := by
    simpa [S, γ] using
      (integrable_radialNorm_pow_gaussianPi (N := N) (q := b))
  have hFprod :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) <
        (⊤ : ℝ≥0∞) := by
    have hfactor := lintegral_prod_normalizePi_mul_radialNorm_pow_eq
      (N := N) (a := a) (b := b) hN
      (G := fun θ φ => ENNReal.ofReal |G θ φ|)
      (ENNReal.measurable_ofReal.comp
        (measurable_abs.comp hG))
    have hfactor' :
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
          (∫⁻ x, ENNReal.ofReal (R x) ∂γ) *
            (∫⁻ y, ENNReal.ofReal (S y) ∂γ) *
              ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal |G θ φ| ∂σ ∂σ := by
      calc
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
            ∫⁻ x, ∫⁻ y, F (x, y) ∂γ ∂γ :=
          MeasureTheory.lintegral_prod F hF.aemeasurable
        _ = _ := by
          simpa [F, γ, σ, R, S] using hfactor
    rw [hfactor']
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hRa.lintegral_lt_top hSb.lintegral_lt_top)
      hangle_iter
  refine ⟨?_, ?_⟩
  · exact
      (((hGsource.mul (hR.comp measurable_fst)).mul
        (hS.comp measurable_snd)).aestronglyMeasurable)
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
        ‖W p‖ₑ ∂(γ.prod γ)) =
      ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ) := by
        apply lintegral_congr
        intro p
        dsimp [W, F, R, S]
        have hpa : 0 ≤ radialNorm p.1 ^ a := by
          have hrad : 0 ≤ radialNorm p.1 := by
            exact Real.sqrt_nonneg _
          exact pow_nonneg hrad _
        have hpb : 0 ≤ radialNorm p.2 ^ b := by
          have hrad : 0 ≤ radialNorm p.2 := by
            exact Real.sqrt_nonneg _
          exact pow_nonneg hrad _
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul,
          ENNReal.ofReal_mul
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          ENNReal.ofReal_mul (abs_nonneg _),
          abs_of_nonneg hpa, abs_of_nonneg hpb]
    _ < (⊤ : ℝ≥0∞) := hFprod

/-- The two-source polar factorization of Bochner integrals for nonnegative `G`. -/
lemma integral_prod_normalizePi_mul_radialNorm_pow_of_nonneg
    {N a b : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (hG_nonneg : ∀ θ φ, 0 ≤ G θ φ) :
    ∫ x, ∫ y,
        G (normalizePi x) (normalizePi y) *
          radialNorm x ^ a * radialNorm y ^ b
        ∂(gaussianPi N) ∂(gaussianPi N) =
      (∫ x, radialNorm x ^ a ∂(gaussianPi N)) *
        (∫ y, radialNorm y ^ b ∂(gaussianPi N)) *
          ∫ θ, ∫ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let R : (Fin N → ℝ) → ℝ := fun x => radialNorm x ^ a
  let S : (Fin N → ℝ) → ℝ := fun y => radialNorm y ^ b
  let W : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    G (normalizePi p.1) (normalizePi p.2) * R p.1 * S p.2
  let F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (G (normalizePi p.1) (normalizePi p.2)) *
      ENNReal.ofReal (R p.1) * ENNReal.ofReal (S p.2)
  have hR : Measurable R := measurable_radialNorm.pow_const a
  have hS : Measurable S := measurable_radialNorm.pow_const b
  have hGsource : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2)) := by
    have h := hG.comp ((measurable_normalizePi.comp measurable_fst).prodMk
      (measurable_normalizePi.comp measurable_snd))
    change Measurable ((fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2) ∘
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (normalizePi p.1, normalizePi p.2)))
    exact h
  have hWmeas : Measurable W := by
    exact (hGsource.mul (hR.comp measurable_fst)).mul (hS.comp measurable_snd)
  have hFmeas : Measurable F := by
    exact ((ENNReal.measurable_ofReal.comp hGsource).mul
      (ENNReal.measurable_ofReal.comp (hR.comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp (hS.comp measurable_snd))
  have hangular_finite :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (G p.1 p.2) ∂(σ.prod σ)) < (⊤ : ℝ≥0∞) := by
    simpa [σ] using hGint.lintegral_lt_top
  have hangular_lin_finite :
      (∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ) < (⊤ : ℝ≥0∞) := by
    rw [← MeasureTheory.lintegral_prod
      (μ := σ) (ν := σ)
      (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal (G p.1 p.2))
      ((ENNReal.measurable_ofReal.comp hG).aemeasurable)]
    exact hangular_finite
  have hRa : Integrable R γ := by
    simpa [R, γ] using
      (integrable_radialNorm_pow_gaussianPi (N := N) (q := a))
  have hSb : Integrable S γ := by
    simpa [S, γ] using
      (integrable_radialNorm_pow_gaussianPi (N := N) (q := b))
  have hRnn : ∀ᵐ x ∂γ, 0 ≤ R x :=
    ae_of_all _ (fun x => pow_nonneg (Real.sqrt_nonneg _) _)
  have hSnn : ∀ᵐ y ∂γ, 0 ≤ S y :=
    ae_of_all _ (fun y => pow_nonneg (Real.sqrt_nonneg _) _)
  have hGnn : ∀ᵐ p ∂(σ.prod σ), 0 ≤ G p.1 p.2 :=
    ae_of_all _ (fun p => hG_nonneg p.1 p.2)
  have hWnn : ∀ p : (Fin N → ℝ) × (Fin N → ℝ), 0 ≤ W p := by
    intro p
    dsimp [W, R, S]
    exact mul_nonneg
      (mul_nonneg (hG_nonneg (normalizePi p.1) (normalizePi p.2))
        (pow_nonneg (Real.sqrt_nonneg _) _))
      (pow_nonneg (Real.sqrt_nonneg _) _)
  have hR_of :
      ENNReal.ofReal (∫ x, R x ∂γ) =
        ∫⁻ x, ENNReal.ofReal (R x) ∂γ :=
    ofReal_integral_eq_lintegral_ofReal hRa hRnn
  have hS_of :
      ENNReal.ofReal (∫ y, S y ∂γ) =
        ∫⁻ y, ENNReal.ofReal (S y) ∂γ :=
    ofReal_integral_eq_lintegral_ofReal hSb hSnn
  have hGprod_int :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ), G p.1 p.2 ∂(σ.prod σ)) =
        ∫ θ, ∫ φ, G θ φ ∂σ ∂σ :=
    MeasureTheory.integral_prod
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2) hGint
  have hG_of_prod :
      ENNReal.ofReal
          (∫ p : (Fin N → ℝ) × (Fin N → ℝ), G p.1 p.2 ∂(σ.prod σ)) =
        ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (G p.1 p.2) ∂(σ.prod σ) :=
    ofReal_integral_eq_lintegral_ofReal hGint hGnn
  have hG_of :
      ENNReal.ofReal (∫ θ, ∫ φ, G θ φ ∂σ ∂σ) =
        ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ := by
    calc
      ENNReal.ofReal (∫ θ, ∫ φ, G θ φ ∂σ ∂σ) =
          ENNReal.ofReal
            (∫ p : (Fin N → ℝ) × (Fin N → ℝ),
              G p.1 p.2 ∂(σ.prod σ)) := by rw [hGprod_int]
      _ = ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (G p.1 p.2) ∂(σ.prod σ) := hG_of_prod
      _ = ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ := by
        rw [MeasureTheory.lintegral_prod
          (μ := σ) (ν := σ)
          (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
            ENNReal.ofReal (G p.1 p.2))
          ((ENNReal.measurable_ofReal.comp hG).aemeasurable)]
  have hfactor := lintegral_prod_normalizePi_mul_radialNorm_pow_eq
    (N := N) (a := a) (b := b) hN
    (G := fun θ φ => ENNReal.ofReal (G θ φ))
    (ENNReal.measurable_ofReal.comp hG)
  have hFprod :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
        (∫⁻ x, ENNReal.ofReal (R x) ∂γ) *
          (∫⁻ y, ENNReal.ofReal (S y) ∂γ) *
            ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ := by
    calc
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
          ∫⁻ x, ∫⁻ y, F (x, y) ∂γ ∂γ :=
        MeasureTheory.lintegral_prod F hFmeas.aemeasurable
      _ = _ := by
        simpa [F, γ, σ, R, S] using hfactor
  have hW_of_eq (p : (Fin N → ℝ) × (Fin N → ℝ)) :
      ENNReal.ofReal (W p) = F p := by
    dsimp [W, F, R, S]
    calc
      ENNReal.ofReal
          (G (normalizePi p.1) (normalizePi p.2) *
            radialNorm p.1 ^ a * radialNorm p.2 ^ b) =
          ENNReal.ofReal
            (G (normalizePi p.1) (normalizePi p.2) *
              radialNorm p.1 ^ a) *
            ENNReal.ofReal (radialNorm p.2 ^ b) :=
        ENNReal.ofReal_mul
          (mul_nonneg (hG_nonneg _ _)
            (pow_nonneg (Real.sqrt_nonneg _) _))
      _ = F p := by
        rw [ENNReal.ofReal_mul (hG_nonneg _ _)]
  have hWfinite :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (W p) ∂(γ.prod γ)) < (⊤ : ℝ≥0∞) := by
    calc
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (W p) ∂(γ.prod γ)) =
          ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ) := by
            apply lintegral_congr
            intro p
            exact hW_of_eq p
      _ = (∫⁻ x, ENNReal.ofReal (R x) ∂γ) *
          (∫⁻ y, ENNReal.ofReal (S y) ∂γ) *
            ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ := hFprod
      _ < (⊤ : ℝ≥0∞) :=
        ENNReal.mul_lt_top
          (ENNReal.mul_lt_top hRa.lintegral_lt_top hSb.lintegral_lt_top)
          hangular_lin_finite
  have hW : Integrable W (γ.prod γ) :=
    ⟨hWmeas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_enorm]
      calc
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), ‖W p‖ₑ ∂(γ.prod γ)) =
            ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
              ENNReal.ofReal (W p) ∂(γ.prod γ) := by
                apply lintegral_congr
                intro p
                rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hWnn p)]
        _ < (⊤ : ℝ≥0∞) := hWfinite⟩
  have hW_of :
      ENNReal.ofReal
          (∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p ∂(γ.prod γ)) =
        ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (W p) ∂(γ.prod γ) :=
    ofReal_integral_eq_lintegral_ofReal hW
      (ae_of_all _ hWnn)
  have hRi : 0 ≤ ∫ x, R x ∂γ := integral_nonneg_of_ae hRnn
  have hSi : 0 ≤ ∫ y, S y ∂γ := integral_nonneg_of_ae hSnn
  have hGi : 0 ≤ ∫ θ, ∫ φ, G θ φ ∂σ ∂σ := by
    rw [← hGprod_int]
    exact integral_nonneg_of_ae hGnn
  have hEq :
      ENNReal.ofReal
          (∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p ∂(γ.prod γ)) =
        ENNReal.ofReal
          ((∫ x, R x ∂γ) * (∫ y, S y ∂γ) *
            ∫ θ, ∫ φ, G θ φ ∂σ ∂σ) := by
    calc
      ENNReal.ofReal
          (∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p ∂(γ.prod γ)) =
          ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
            ENNReal.ofReal (W p) ∂(γ.prod γ) := hW_of
      _ = (∫⁻ x, ENNReal.ofReal (R x) ∂γ) *
          (∫⁻ y, ENNReal.ofReal (S y) ∂γ) *
            ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal (G θ φ) ∂σ ∂σ := by
              rw [show (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
                ENNReal.ofReal (W p) ∂(γ.prod γ)) =
                ∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ) by
                  apply lintegral_congr
                  intro p
                  exact hW_of_eq p]
              exact hFprod
      _ = ENNReal.ofReal
          ((∫ x, R x ∂γ) * (∫ y, S y ∂γ) *
            ∫ θ, ∫ φ, G θ φ ∂σ ∂σ) := by
              rw [← hR_of, ← hS_of, ← hG_of]
              rw [← ENNReal.ofReal_mul hRi,
                ← ENNReal.ofReal_mul (mul_nonneg hRi hSi)]
  have hprodint :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p ∂(γ.prod γ)) =
        ∫ x, ∫ y,
          G (normalizePi x) (normalizePi y) * R x * S y ∂γ ∂γ :=
    MeasureTheory.integral_prod W hW
  have hsource :
      (∫ x, ∫ y,
          G (normalizePi x) (normalizePi y) * R x * S y ∂γ ∂γ) =
        (∫ x, R x ∂γ) * (∫ y, S y ∂γ) *
          ∫ θ, ∫ φ, G θ φ ∂σ ∂σ := by
    calc
      _ = ∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p ∂(γ.prod γ) := hprodint.symm
      _ = _ := (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg_of_ae (ae_of_all _ hWnn))
        (mul_nonneg (mul_nonneg hRi hSi) hGi)).mp hEq
  simpa [γ, σ, R, S] using hsource

/-- Signed two-source polar factorization: for `G` integrable on the product of two spheres,
`𝔼 [G(x/|x|, y/|y|) |x|^a |y|^b] = 𝔼|x|^a · 𝔼|y|^b · 𝔼_{σ⊗σ} G`. -/
theorem integral_prod_normalizePi_mul_radialNorm_pow
    {N a b : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N))) :
    ∫ x, ∫ y,
        G (normalizePi x) (normalizePi y) *
          radialNorm x ^ a * radialNorm y ^ b
        ∂(gaussianPi N) ∂(gaussianPi N) =
      (∫ x, radialNorm x ^ a ∂(gaussianPi N)) *
        (∫ y, radialNorm y ^ b ∂(gaussianPi N)) *
          ∫ θ, ∫ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
  let Gp : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun θ φ => max (G θ φ) 0
  let Gm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun θ φ => max (-G θ φ) 0
  have hGp : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gp p.1 p.2) := by
    dsimp [Gp]
    exact hG.max measurable_const
  have hGm : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gm p.1 p.2) := by
    dsimp [Gm]
    exact hG.neg.max measurable_const
  have hGpint : Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gp p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)) := by
    simpa [Gp] using hGint.pos_part
  have hGmint : Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => Gm p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)) := by
    simpa [Gm] using hGint.neg_part
  have hGpnn : ∀ θ φ, 0 ≤ Gp θ φ := by
    intro θ φ
    exact le_max_right _ _
  have hGmnn : ∀ θ φ, 0 ≤ Gm θ φ := by
    intro θ φ
    exact le_max_right _ _
  have hsplit : ∀ θ φ, G θ φ = Gp θ φ - Gm θ φ := by
    intro θ φ
    dsimp [Gp, Gm]
    by_cases hθ : 0 ≤ G θ φ
    · simp [max_eq_left hθ, max_eq_right (neg_nonpos.mpr hθ)]
    · have hθ' : G θ φ ≤ 0 := le_of_not_ge hθ
      simp [max_eq_right hθ', max_eq_left (neg_nonneg.mpr hθ')]
  let W : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    G (normalizePi p.1) (normalizePi p.2) *
      radialNorm p.1 ^ a * radialNorm p.2 ^ b
  let Wp : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    Gp (normalizePi p.1) (normalizePi p.2) *
      radialNorm p.1 ^ a * radialNorm p.2 ^ b
  let Wm : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    Gm (normalizePi p.1) (normalizePi p.2) *
      radialNorm p.1 ^ a * radialNorm p.2 ^ b
  have hW : Integrable W ((gaussianPi N).prod (gaussianPi N)) := by
    simpa [W] using
      (integrable_prod_normalizePi_mul_radialNorm_pow hN hG hGint)
  have hWp : Integrable Wp ((gaussianPi N).prod (gaussianPi N)) := by
    simpa [Wp] using
      (integrable_prod_normalizePi_mul_radialNorm_pow hN hGp hGpint)
  have hWm : Integrable Wm ((gaussianPi N).prod (gaussianPi N)) := by
    simpa [Wm] using
      (integrable_prod_normalizePi_mul_radialNorm_pow hN hGm hGmint)
  have hWsplit : ∀ p, W p = Wp p - Wm p := by
    intro p
    dsimp [W, Wp, Wm]
    rw [hsplit]
    ring
  have hGsplit :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ),
        G p.1 p.2 ∂((sphereLaw N).prod (sphereLaw N))) =
        (∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          Gp p.1 p.2 ∂((sphereLaw N).prod (sphereLaw N))) -
          ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
            Gm p.1 p.2 ∂((sphereLaw N).prod (sphereLaw N)) := by
    calc
      _ = ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          (Gp p.1 p.2 - Gm p.1 p.2) ∂((sphereLaw N).prod (sphereLaw N)) := by
            apply integral_congr_ae
            filter_upwards [] with p
            exact hsplit p.1 p.2
      _ = _ := integral_sub hGpint hGmint
  have hGsplit_iter :
      (∫ θ, ∫ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N)) =
        (∫ θ, ∫ φ, Gp θ φ ∂(sphereLaw N) ∂(sphereLaw N)) -
          ∫ θ, ∫ φ, Gm θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
    calc
      _ = ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          G p.1 p.2 ∂((sphereLaw N).prod (sphereLaw N)) := by
            symm
            exact MeasureTheory.integral_prod _ hGint
      _ = _ := hGsplit
      _ = _ := by
        rw [MeasureTheory.integral_prod _ hGpint,
          MeasureTheory.integral_prod _ hGmint]
  have hWsplit_int :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p
        ∂((gaussianPi N).prod (gaussianPi N))) =
        (∫ p : (Fin N → ℝ) × (Fin N → ℝ), Wp p
          ∂((gaussianPi N).prod (gaussianPi N))) -
          ∫ p : (Fin N → ℝ) × (Fin N → ℝ), Wm p
            ∂((gaussianPi N).prod (gaussianPi N)) := by
    calc
      _ = ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          (Wp p - Wm p) ∂((gaussianPi N).prod (gaussianPi N)) := by
            apply integral_congr_ae
            filter_upwards [] with p
            exact hWsplit p
      _ = _ := integral_sub hWp hWm
  have hWprod :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p
        ∂((gaussianPi N).prod (gaussianPi N))) =
        ∫ x, ∫ y,
          G (normalizePi x) (normalizePi y) *
            radialNorm x ^ a * radialNorm y ^ b
          ∂(gaussianPi N) ∂(gaussianPi N) :=
    MeasureTheory.integral_prod W hW
  have hWpprod :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ), Wp p
        ∂((gaussianPi N).prod (gaussianPi N))) =
        ∫ x, ∫ y,
          Gp (normalizePi x) (normalizePi y) *
            radialNorm x ^ a * radialNorm y ^ b
          ∂(gaussianPi N) ∂(gaussianPi N) :=
    MeasureTheory.integral_prod Wp hWp
  have hWmprod :
      (∫ p : (Fin N → ℝ) × (Fin N → ℝ), Wm p
        ∂((gaussianPi N).prod (gaussianPi N))) =
        ∫ x, ∫ y,
          Gm (normalizePi x) (normalizePi y) *
            radialNorm x ^ a * radialNorm y ^ b
          ∂(gaussianPi N) ∂(gaussianPi N) :=
    MeasureTheory.integral_prod Wm hWm
  have hpos := integral_prod_normalizePi_mul_radialNorm_pow_of_nonneg
    (a := a) (b := b) hN hGp hGpint hGpnn
  have hneg := integral_prod_normalizePi_mul_radialNorm_pow_of_nonneg
    (a := a) (b := b) hN hGm hGmint hGmnn
  calc
    ∫ x, ∫ y,
        G (normalizePi x) (normalizePi y) *
          radialNorm x ^ a * radialNorm y ^ b
        ∂(gaussianPi N) ∂(gaussianPi N) =
        ∫ p : (Fin N → ℝ) × (Fin N → ℝ), W p
          ∂((gaussianPi N).prod (gaussianPi N)) := hWprod.symm
    _ = (∫ p : (Fin N → ℝ) × (Fin N → ℝ), Wp p
          ∂((gaussianPi N).prod (gaussianPi N))) -
          ∫ p : (Fin N → ℝ) × (Fin N → ℝ), Wm p
            ∂((gaussianPi N).prod (gaussianPi N)) := hWsplit_int
    _ = (∫ x, ∫ y,
          Gp (normalizePi x) (normalizePi y) *
            radialNorm x ^ a * radialNorm y ^ b
          ∂(gaussianPi N) ∂(gaussianPi N)) -
          ∫ x, ∫ y,
            Gm (normalizePi x) (normalizePi y) *
              radialNorm x ^ a * radialNorm y ^ b
            ∂(gaussianPi N) ∂(gaussianPi N) := by
              rw [hWpprod, hWmprod]
    _ = (∫ x, radialNorm x ^ a ∂(gaussianPi N)) *
          (∫ y, radialNorm y ^ b ∂(gaussianPi N)) *
            (∫ θ, ∫ φ, Gp θ φ ∂(sphereLaw N) ∂(sphereLaw N)) -
          ((∫ x, radialNorm x ^ a ∂(gaussianPi N)) *
            (∫ y, radialNorm y ^ b ∂(gaussianPi N)) *
              (∫ θ, ∫ φ, Gm θ φ ∂(sphereLaw N) ∂(sphereLaw N))) := by
              rw [hpos, hneg]
    _ = (∫ x, radialNorm x ^ a ∂(gaussianPi N)) *
          (∫ y, radialNorm y ^ b ∂(gaussianPi N)) *
            ∫ θ, ∫ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
              rw [hGsplit_iter]
              ring

/-- The weighted angular pairing with arbitrary radial powers `a, b` is at most
`(1 + n^a · 4 (2a)!)(1 + n^b · 4 (2b)!) · 𝔼|f|² · (4 (8j)!)^{1/4} 2^j / n²`; it is applied
term by term in the Taylor majorant. -/
lemma gaussian_double_normalized_direction_radial_pow_le
    {n j a b : ℕ} (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f x| * |f y| *
            radialNorm x ^ a * radialNorm y ^ b *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j))
        ∂(gaussianPi n) ∂(gaussianPi n) ≤
      ENNReal.ofReal
        (1 + (n : ℝ) ^ a * (4 * ((2 * a).factorial : ℝ))) *
        ENNReal.ofReal
          (1 + (n : ℝ) ^ b * (4 * ((2 * b).factorial : ℝ))) *
        ENNReal.ofReal
          ((∫ x, |f x| ^ (2 : ℝ) ∂(gaussianPi n)) *
            ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
              (2 : ℝ) ^ j / (n : ℝ) ^ 2)) := by
  rw [gaussian_double_normalized_direction_even_moment_radial_pow_eq
    (n := n) (j := j) (a := a) (b := b) (by omega) f hfmeas hhom]
  have hra := lintegral_radialNorm_pow_le (n := n) (q := a)
  have hrb := lintegral_radialNorm_pow_le (n := n) (q := b)
  have hfSphere : MemLp f 2 (sphereLaw n) := by
    simpa using
      (memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        (n := n) (by omega) f hf hfmeas hhom)
  have hga := lintegral_sphere_double_weighted_direction_even_moment_nsq
    hn hj f hfSphere
  have hmass :
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) =
        ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(gaussianPi n) := by
    simpa using
      (integral_sq_sphereLaw_eq_integral_sq_gaussianPi
        (n := n) (by omega) hhom hfmeas.aestronglyMeasurable)
  rw [hmass] at hga
  gcongr

/-- The weighted angular pairing with even radial powers `2a, 2b` (`a, b > 0`) is at most
`(n^a · 4 (2a)!)(n^b · 4 (2b)!) · 𝔼|f|² · (4 (8j)!)^{1/4} 2^j / n²`. -/
lemma gaussian_double_normalized_direction_even_moment_radial_even_pow_le
    {n j a b : ℕ} (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (ha : 0 < a) (hb : 0 < b)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal
          (|f x| * |f y| *
            radialNorm x ^ (2 * a) * radialNorm y ^ (2 * b) *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j))
        ∂(gaussianPi n) ∂(gaussianPi n) ≤
      ENNReal.ofReal ((n : ℝ) ^ a * (4 * ((2 * a).factorial : ℝ))) *
        ENNReal.ofReal ((n : ℝ) ^ b * (4 * ((2 * b).factorial : ℝ))) *
          ENNReal.ofReal
            ((∫ x, |f x| ^ (2 : ℝ) ∂(gaussianPi n)) *
              ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
                (2 : ℝ) ^ j / (n : ℝ) ^ 2)) := by
  rw [gaussian_double_normalized_direction_even_moment_radial_pow_eq
    (n := n) (j := j) (a := 2 * a) (b := 2 * b) (by omega) f hfmeas hhom]
  have hra := lintegral_radialNorm_even_pow_le (n := n) (q := a) ha
  have hrb := lintegral_radialNorm_even_pow_le (n := n) (q := b) hb
  have hfSphere : MemLp f 2 (sphereLaw n) := by
    simpa using
      (memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        (n := n) (by omega) f hf hfmeas hhom)
  have hga := lintegral_sphere_double_weighted_direction_even_moment_nsq
    hn hj f hfSphere
  have hmass :
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) =
        ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(gaussianPi n) := by
    simpa using
      (integral_sq_sphereLaw_eq_integral_sq_gaussianPi
        (n := n) (by omega) hhom hfmeas.aestronglyMeasurable)
  rw [hmass] at hga
  gcongr

end
end UniqueGames.EldanMoshkovitz
