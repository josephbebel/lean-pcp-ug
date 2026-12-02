import UniqueGames.EldanMoshkovitz.Taylor.SphereSource
import UniqueGames.EldanMoshkovitz.Taylor.InverseSqrt

/-!
# Moments of the codimension-two singularity on the sphere

The Taylor remainder of `(1 − ρ²)^{-1/2}` in Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction
From Non-Unique Games To Boolean Unique Games*, contains the term

```text
|ρ|^(2j) / sqrt(1 - ρ²).
```

After splitting a normalized Gaussian direction into a final coordinate `t` and an
`m`-dimensional tail `y`, this is bounded by `|t|^(2j) / ‖y‖^(2j)`
(`normalized_last_singular_even_pow_split_le`).  Gaussian independence and the even
inverse-radial moment then give the bound `(2/m)^j · 4 (2j)!` for its `σ`-integral
(`sphere_lastCoordinate_singular_even_moment_le`, and `sphere_direction_singular_even_moment_le`
for an arbitrary unit direction).  Integrated against `|f(x)| |f(y)|` this gives
`sphere_double_weighted_singular_even_moment_le`, and combined with the scalar Taylor bound
`exists_invSqrtMaxOneSubSq_polynomial_remainder` it gives the order-`M` bound
`exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- For `j ≥ 1` and `y ≠ 0`, the singular factor `|θ_last|^{2j} (1 − θ_last²)^{-1/2}` at the
normalization `θ` of `(y, t)` is at most `|t|^{2j} / ‖y‖^{2j}`. -/
lemma normalized_last_singular_even_pow_split_le {m j : ℕ} (hj : 1 ≤ j)
    {y : Fin m → ℝ} (t : ℝ) (hy : y ≠ 0) :
    |normalizePi ((Gaussian.splitLast m).symm (y, t)) (Fin.last m)| ^ (2 * j) *
        (Real.sqrt (max
          (1 - (normalizePi ((Gaussian.splitLast m).symm (y, t))
            (Fin.last m)) ^ 2) 0))⁻¹ ≤
      |t| ^ (2 * j) *
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ ^
          (-((2 * j : ℕ) : ℝ)) := by
  have hdot : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have htotal : 0 < y ⬝ᵥ y + t ^ 2 := by positivity
  let a : ℝ := Real.sqrt (y ⬝ᵥ y)
  let R : ℝ := Real.sqrt (y ⬝ᵥ y + t ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 hdot
  have hR : 0 < R := Real.sqrt_pos.2 htotal
  have haR : a ≤ R := by
    dsimp [a, R]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  have hfrac :
      1 - (t / R) ^ 2 = (y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2) := by
    have hsqrt_sq : R ^ 2 = y ⬝ᵥ y + t ^ 2 := by
      dsimp [R]
      exact Real.sq_sqrt htotal.le
    field_simp
    nlinarith
  have hratio_nonneg :
      0 ≤ (y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2) := by positivity
  have hsqrt_ratio :
      Real.sqrt ((y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2)) = a / R := by
    dsimp [a, R]
    rw [Real.sqrt_div hdot.le]
  have hmain :
      (Real.sqrt ((y ⬝ᵥ y) / (y ⬝ᵥ y + t ^ 2)))⁻¹ = R / a := by
    rw [hsqrt_ratio, inv_div]
  have hlast :
      normalizePi ((Gaussian.splitLast m).symm (y, t)) (Fin.last m) =
        t / R := by
    let z : Fin (m + 1) → ℝ := (Gaussian.splitLast m).symm (y, t)
    have hzlast : z (Fin.last m) = t := by
      simp [z, Gaussian.splitLast, Slice.HarmonicDecomp.extendLast_last]
    have hzsq : z ⬝ᵥ z = y ⬝ᵥ y + t ^ 2 := by
      dsimp [z]
      simp only [Gaussian.splitLast, dotProduct, Fin.sum_univ_castSucc]
      simp [Slice.HarmonicDecomp.extendLast_castSucc,
        Slice.HarmonicDecomp.extendLast_last]
      ring
    change normalizePi z (Fin.last m) = _
    rw [normalizePi, Pi.smul_apply, hzlast, hzsq]
    simp only [smul_eq_mul]
    dsimp [R]
    ring
  have hscalar :
      (|t| / R) ^ (2 * j) * (R / a) ≤
        |t| ^ (2 * j) / a ^ (2 * j) := by
    have hpow : a ^ (2 * j - 1) ≤ R ^ (2 * j - 1) :=
      pow_le_pow_left₀ ha.le haR _
    have hden : a ^ (2 * j) ≤ R ^ (2 * j - 1) * a := by
      calc
        a ^ (2 * j) = a ^ ((2 * j - 1) + 1) := by
          congr 1
          omega
        _ = a ^ (2 * j - 1) * a := by rw [pow_succ]
        _ ≤ R ^ (2 * j - 1) * a :=
          mul_le_mul_of_nonneg_right hpow ha.le
    have hdiv :
        |t| ^ (2 * j) / (R ^ (2 * j - 1) * a) ≤
          |t| ^ (2 * j) / a ^ (2 * j) := by
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) _)
        (pow_pos ha _) hden
    have hRpow : R ^ (2 * j) = R ^ (2 * j - 1) * R := by
      calc
        R ^ (2 * j) = R ^ ((2 * j - 1) + 1) := by
          congr 1
          omega
        _ = R ^ (2 * j - 1) * R := by rw [pow_succ]
    calc
      (|t| / R) ^ (2 * j) * (R / a) =
          |t| ^ (2 * j) / (R ^ (2 * j - 1) * a) := by
        rw [div_pow, hRpow]
        field_simp
      _ ≤ _ := hdiv
  rw [hlast, abs_div, abs_of_pos hR, hfrac, max_eq_left hratio_nonneg, hmain]
  have hnorm :
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ = a := by
    dsimp [a]
    exact norm_toLp_eq_sqrt_dotProduct y
  rw [hnorm]
  calc
    (|t| / R) ^ (2 * j) * (R / a) ≤
        |t| ^ (2 * j) / a ^ (2 * j) := hscalar
    _ = |t| ^ (2 * j) * a ^ (-((2 * j : ℕ) : ℝ)) := by
      rw [Real.rpow_neg ha.le, Real.rpow_natCast]
      rfl

/-- For `j ≥ 1` and `m ≥ 4j + 1`,
`∫ |θ_last|^{2j} (1 − θ_last²)^{-1/2} dσ(θ) ≤ (2/m)^j · 4 (2j)!` on `sphereLaw (m+1)`. -/
theorem sphere_lastCoordinate_singular_even_moment_le {m j : ℕ}
    (hm : 4 * j + 1 ≤ m) (hj : 1 ≤ j) :
    ∫ θ : Fin (m + 1) → ℝ,
        |θ (Fin.last m)| ^ (2 * j) *
          (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹
        ∂(sphereLaw (m + 1)) ≤
      (2 / (m : ℝ)) ^ j * (4 * ((2 * j).factorial : ℝ)) := by
  let F : (Fin (m + 1) → ℝ) → ℝ := fun θ =>
    |θ (Fin.last m)| ^ (2 * j) *
      (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹
  let μ : Measure ((Fin m → ℝ) × ℝ) :=
    (gaussianPi m).prod (gaussianReal 0 1)
  let φ : ((Fin m → ℝ) × ℝ) → (Fin (m + 1) → ℝ) :=
    (Gaussian.splitLast m).symm
  let A : (Fin m → ℝ) → ℝ := fun y =>
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ ^
      (-((2 * j : ℕ) : ℝ))
  let T : ℝ → ℝ := fun t => |t| ^ (2 * j)
  let H : ((Fin m → ℝ) × ℝ) → ℝ := fun p => A p.1 * T p.2
  have hF : Measurable F := by
    dsimp [F]
    fun_prop
  have hA : Integrable A (gaussianPi m) := by
    simpa [A] using
      (integrable_inv_natPow_gaussianPi (n := m) (q := 2 * j) (by omega))
  have hT : Integrable T (gaussianReal 0 1) := by
    have h := Gaussian.integrable_abs_rpow_gaussianReal
      (m := (2 * j : ℝ)) (by positivity)
    convert h using 1
    funext t
    dsimp [T]
    rw [← Real.rpow_natCast]
    norm_num
  have hH : Integrable H μ := by
    simpa [H, μ] using hA.mul_prod hT
  have hφpres : MeasurePreserving φ μ (gaussianPi (m + 1)) := by
    refine ⟨(Gaussian.splitLast m).symm.measurable, ?_⟩
    simpa [φ, μ] using Gaussian.gaussianPi_map_splitLast_symm m
  have hzero : ∀ᵐ p : (Fin m → ℝ) × ℝ ∂μ, p.1 ≠ 0 := by
    have hset : MeasurableSet
        {p : (Fin m → ℝ) × ℝ | p.1 ≠ 0} := by
      measurability
    change ∀ᵐ p : (Fin m → ℝ) × ℝ
      ∂((gaussianPi m).prod (gaussianReal 0 1)), p.1 ≠ 0
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := m) (by omega)] with y hy
    exact Filter.Eventually.of_forall (fun t => hy)
  have hbound : ∀ᵐ p : (Fin m → ℝ) × ℝ ∂μ,
      F (normalizePi (φ p)) ≤ H p := by
    filter_upwards [hzero] with p hp
    have hb := normalized_last_singular_even_pow_split_le
      (m := m) (j := j) hj p.2 hp
    change
      |normalizePi ((Gaussian.splitLast m).symm (p.1, p.2)) (Fin.last m)| ^
          (2 * j) *
        (Real.sqrt (max
          (1 - (normalizePi ((Gaussian.splitLast m).symm (p.1, p.2))
            (Fin.last m)) ^ 2) 0))⁻¹ ≤
      ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin m))‖ ^
          (-((2 * j : ℕ) : ℝ)) * |p.2| ^ (2 * j)
    exact hb.trans_eq (mul_comm _ _)
  have hcompmeas : AEStronglyMeasurable
      (fun p : (Fin m → ℝ) × ℝ => F (normalizePi (φ p))) μ :=
    (hF.comp (measurable_normalizePi.comp hφpres.measurable)).aestronglyMeasurable
  have hcomp : Integrable
      (fun p : (Fin m → ℝ) × ℝ => F (normalizePi (φ p))) μ := by
    apply hH.mono' hcompmeas
    filter_upwards [hbound] with p hp
    have hnon : 0 ≤ F (normalizePi (φ p)) := by
      dsimp [F]
      positivity
    rw [Real.norm_of_nonneg hnon]
    exact hp
  have hprod_le :
      (∫ p, F (normalizePi (φ p)) ∂μ) ≤ ∫ p, H p ∂μ :=
    integral_mono_ae hcomp hH hbound
  have hsphere_eq :
      (∫ θ : Fin (m + 1) → ℝ, F θ ∂(sphereLaw (m + 1))) =
        ∫ z : Fin (m + 1) → ℝ, F (normalizePi z) ∂(gaussianPi (m + 1)) := by
    simpa [sphereLaw] using
      (MeasureTheory.integral_map
        (μ := gaussianPi (m + 1))
        (φ := (normalizePi : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ))
        (f := F) measurable_normalizePi.aemeasurable hF.aestronglyMeasurable)
  have hsplit_eq :
      (∫ z : Fin (m + 1) → ℝ, F (normalizePi z) ∂(gaussianPi (m + 1))) =
        ∫ p, F (normalizePi (φ p)) ∂μ := by
    symm
    exact hφpres.integral_comp
      (Gaussian.splitLast m).symm.measurableEmbedding
      (fun z => F (normalizePi z))
  have hfactor :
      (∫ p, H p ∂μ) = (∫ y, A y ∂(gaussianPi m)) *
        ∫ t, T t ∂(gaussianReal 0 1) := by
    simpa [H, μ] using
      (MeasureTheory.integral_prod_mul
        (μ := gaussianPi m) (ν := gaussianReal 0 1) A T)
  have hAbound :
      (∫ y, A y ∂(gaussianPi m)) ≤ (2 / (m : ℝ)) ^ j := by
    simpa [A] using integral_inv_even_gaussianPi_le
      (n := m) (j := j) hm
  have hTbound :
      (∫ t, T t ∂(gaussianReal 0 1)) ≤
        4 * ((2 * j).factorial : ℝ) := by
    simpa [T] using Gaussian.integral_abs_pow_gaussianReal_le (2 * j)
  have hTnn : 0 ≤ ∫ t, T t ∂(gaussianReal 0 1) :=
    integral_nonneg (fun t => by dsimp [T]; positivity)
  calc
    ∫ θ : Fin (m + 1) → ℝ,
        |θ (Fin.last m)| ^ (2 * j) *
          (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹
        ∂(sphereLaw (m + 1)) =
        ∫ p, F (normalizePi (φ p)) ∂μ := by
      rw [show (fun θ : Fin (m + 1) → ℝ =>
        |θ (Fin.last m)| ^ (2 * j) *
          (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹) = F by rfl,
        hsphere_eq, hsplit_eq]
    _ ≤ ∫ p, H p ∂μ := hprod_le
    _ = (∫ y, A y ∂(gaussianPi m)) *
        ∫ t, T t ∂(gaussianReal 0 1) := hfactor
    _ ≤ (2 / (m : ℝ)) ^ j * (4 * ((2 * j).factorial : ℝ)) := by
      exact mul_le_mul hAbound hTbound hTnn (by positivity)

/-- The bound of `sphere_lastCoordinate_singular_even_moment_le` with the last coordinate
replaced by `⟨θ, u⟩` for any unit vector `u`, by rotation invariance. -/
theorem sphere_direction_singular_even_moment_le {m j : ℕ}
    (hm : 4 * j + 1 ≤ m) (hj : 1 ≤ j)
    {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∫ θ : Fin (m + 1) → ℝ,
        |θ ⬝ᵥ u| ^ (2 * j) *
          (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹
        ∂(sphereLaw (m + 1)) ≤
      (2 / (m : ℝ)) ^ j * (4 * ((2 * j).factorial : ℝ)) := by
  let e : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 : ℝ)
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact dotProduct_self_single_one _
  let w : ℝ → ℝ := fun r =>
    |r| ^ (2 * j) * (Real.sqrt (max (1 - r ^ 2) 0))⁻¹
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hrot := integral_comp_dotProduct_sphereLaw hw hu he
  calc
    ∫ θ : Fin (m + 1) → ℝ,
        |θ ⬝ᵥ u| ^ (2 * j) *
          (Real.sqrt (max (1 - (θ ⬝ᵥ u) ^ 2) 0))⁻¹
        ∂(sphereLaw (m + 1)) =
        ∫ θ : Fin (m + 1) → ℝ,
          |θ ⬝ᵥ e| ^ (2 * j) *
            (Real.sqrt (max (1 - (θ ⬝ᵥ e) ^ 2) 0))⁻¹
          ∂(sphereLaw (m + 1)) := hrot
    _ = ∫ θ : Fin (m + 1) → ℝ,
          |θ (Fin.last m)| ^ (2 * j) *
            (Real.sqrt (max (1 - (θ (Fin.last m)) ^ 2) 0))⁻¹
          ∂(sphereLaw (m + 1)) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [show θ ⬝ᵥ e = θ (Fin.last m) by
        dsimp [e]
        exact dotProduct_single_one (Fin.last m) θ]
    _ ≤ _ := sphere_lastCoordinate_singular_even_moment_le hm hj

/-- For `j ≥ 1`, `m ≥ 4j + 1` and measurable `f` with `|f|²` integrable,
`∫∫ |f(x)| |f(y)| |⟨y,x⟩|^{2j} (1 − ⟨y,x⟩²)^{-1/2} dσ dσ ≤ ‖f‖²_{L²(σ)} · (2/m)^j · 4 (2j)!`
(a Schur-test estimate). -/
theorem sphere_double_weighted_singular_even_moment_le {m j : ℕ}
    (hm : 4 * j + 1 ≤ m) (hj : 1 ≤ j)
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Measurable f)
    (hfint : Integrable (fun x : Fin (m + 1) → ℝ => |f x| ^ 2)
      (sphereLaw (m + 1))) :
    ∫ x : Fin (m + 1) → ℝ, ∫ y : Fin (m + 1) → ℝ,
        |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) *
          (Real.sqrt (max (1 - (y ⬝ᵥ x) ^ 2) 0))⁻¹
        ∂(sphereLaw (m + 1)) ∂(sphereLaw (m + 1)) ≤
      (∫ x : Fin (m + 1) → ℝ, |f x| ^ 2 ∂(sphereLaw (m + 1))) *
        ((2 / (m : ℝ)) ^ j * (4 * ((2 * j).factorial : ℝ))) := by
  let μ : Measure (Fin (m + 1) → ℝ) := sphereLaw (m + 1)
  let K : ℝ := (2 / (m : ℝ)) ^ j * (4 * ((2 * j).factorial : ℝ))
  let s : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹
  let w : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |z.2 ⬝ᵥ z.1| ^ (2 * j) * s z
  have hs : Measurable s := by
    dsimp [s]
    fun_prop
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using
      (ae_dotProduct_self_sphereLaw (n := m + 1) (by omega))
  have hrow_integrable {x : Fin (m + 1) → ℝ} (hx : x ⬝ᵥ x = 1) :
      Integrable (fun y => w (x, y)) μ := by
    let q : (Fin (m + 1) → ℝ) → ℝ := fun y => |y ⬝ᵥ x| ^ (2 * j)
    have hq : Measurable q := by
      dsimp [q]
      fun_prop
    have hqbound : ∀ᵐ y ∂μ, ‖q y‖ ≤ (1 : ℝ) := by
      filter_upwards [hunit] with y hy
      have hsq := Gaussian.sq_dotProduct_le_one_of_unit hy hx
      have habs : |y ⬝ᵥ x| ≤ 1 := by
        by_cases hpos : 0 ≤ y ⬝ᵥ x
        · rw [abs_of_nonneg hpos]
          nlinarith [hsq]
        · rw [abs_of_nonpos (le_of_not_ge hpos)]
          nlinarith [hsq]
      have hpow : 0 ≤ |y ⬝ᵥ x| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
      dsimp [q]
      rw [abs_of_nonneg hpow]
      exact pow_le_one₀ (abs_nonneg _) habs
    simpa [w, s, q, μ] using
      (integrable_bounded_mul_sphere_inv_sqrt_one_sub_dotProduct_sq
        (m := m) (by omega) hx hq hqbound)
  have hrow_le {x : Fin (m + 1) → ℝ} (hx : x ⬝ᵥ x = 1) :
      ∫ y, w (x, y) ∂μ ≤ K := by
    simpa [w, s, μ, K] using
      (sphere_direction_singular_even_moment_le hm hj hx)
  let F1 : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.1| ^ 2 * w z
  have hF1meas : Measurable F1 := by
    dsimp [F1]
    exact ((hf.abs.pow_const 2).comp measurable_fst).mul hw
  have hfirst : ∀ᵐ x ∂μ, Integrable (fun y => F1 (x, y)) μ := by
    filter_upwards [hunit] with x hx
    simpa only [F1] using (hrow_integrable hx).const_mul (|f x| ^ 2)
  have hnorm : ∀ x y, ‖F1 (x, y)‖ = |f x| ^ 2 * w (x, y) := by
    intro x y
    have hwnn : 0 ≤ w (x, y) := by
      dsimp [w, s]
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hwnn)]
  have hrow_norm_le : ∀ᵐ x ∂μ,
      (∫ y, ‖F1 (x, y)‖ ∂μ) ≤ K * |f x| ^ 2 := by
    filter_upwards [hunit] with x hx
    calc
      ∫ y, ‖F1 (x, y)‖ ∂μ = |f x| ^ 2 * ∫ y, w (x, y) ∂μ := by
        simp_rw [hnorm]
        rw [integral_const_mul]
      _ ≤ |f x| ^ 2 * K :=
        mul_le_mul_of_nonneg_left (hrow_le hx) (sq_nonneg _)
      _ = K * |f x| ^ 2 := mul_comm _ _
  have hsecond : Integrable (fun x => ∫ y, ‖F1 (x, y)‖ ∂μ) μ := by
    have hmajor : Integrable (fun x => K * |f x| ^ 2) μ := by
      simpa [μ] using hfint.const_mul K
    apply hmajor.mono' hF1meas.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [hrow_norm_le] with x hx
    have hnon : 0 ≤ ∫ y, ‖F1 (x, y)‖ ∂μ := integral_nonneg (fun y => norm_nonneg _)
    rw [Real.norm_of_nonneg hnon]
    exact hx
  have hF1 : Integrable F1 (μ.prod μ) :=
    (MeasureTheory.integrable_prod_iff hF1meas.aestronglyMeasurable).2
      ⟨hfirst, hsecond⟩
  let F2 : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.2| ^ 2 * w z
  have hF2 : Integrable F2 (μ.prod μ) := by
    have hswap : Integrable (F1 ∘ Prod.swap) (μ.prod μ) := hF1.swap
    apply hswap.congr
    filter_upwards [] with z
    dsimp [F1, F2, w, s, Function.comp_def]
    rw [dotProduct_comm]
  let T : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hTmeas : Measurable T := by
    dsimp [T]
    exact ((hf.abs.comp measurable_fst).mul (hf.abs.comp measurable_snd)).mul hw
  have hmaj : Integrable (fun z => (1 / 2 : ℝ) * (F1 z + F2 z)) (μ.prod μ) :=
    (hF1.add hF2).const_mul (1 / 2)
  have hT : Integrable T (μ.prod μ) := by
    apply hmaj.mono' hTmeas.aestronglyMeasurable
    filter_upwards [] with z
    have hwnn : 0 ≤ w z := by
      dsimp [w, s]
      positivity
    have hab : 2 * (|f z.1| * |f z.2|) ≤ |f z.1| ^ 2 + |f z.2| ^ 2 := by
      nlinarith [sq_nonneg (|f z.1| - |f z.2|)]
    have hab' := mul_le_mul_of_nonneg_right hab hwnn
    dsimp only [T]
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hwnn)]
    calc
      |f z.1| * |f z.2| * w z ≤
          (1 / 2 : ℝ) * (|f z.1| ^ 2 * w z + |f z.2| ^ 2 * w z) := by
        nlinarith [hab']
      _ = (1 / 2 : ℝ) * (F1 z + F2 z) := by rfl
  have hF2_integral : ∫ z, F2 z ∂(μ.prod μ) = ∫ z, F1 z ∂(μ.prod μ) := by
    calc
      ∫ z, F2 z ∂(μ.prod μ) = ∫ z, F1 z.swap ∂(μ.prod μ) := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [F1, F2, w, s]
        rw [dotProduct_comm]
      _ = ∫ z, F1 z ∂(μ.prod μ) := MeasureTheory.integral_prod_swap F1
  have hF1_integral :
      ∫ z, F1 z ∂(μ.prod μ) ≤
        K * ∫ x, |f x| ^ 2 ∂μ := by
    rw [MeasureTheory.integral_prod _ hF1]
    have houter : Integrable (fun x => ∫ y, F1 (x, y) ∂μ) μ := hF1.integral_prod_left
    have hmajor : Integrable (fun x => K * |f x| ^ 2) μ := by
      simpa [μ] using hfint.const_mul K
    calc
      ∫ x, ∫ y, F1 (x, y) ∂μ ∂μ ≤ ∫ x, K * |f x| ^ 2 ∂μ := by
        apply integral_mono_ae houter hmajor
        filter_upwards [hunit] with x hx
        calc
          ∫ y, F1 (x, y) ∂μ = |f x| ^ 2 * ∫ y, w (x, y) ∂μ := by
            simp_rw [F1]
            rw [integral_const_mul]
          _ ≤ |f x| ^ 2 * K :=
            mul_le_mul_of_nonneg_left (hrow_le hx) (sq_nonneg _)
          _ = K * |f x| ^ 2 := mul_comm _ _
      _ = K * ∫ x, |f x| ^ 2 ∂μ := by rw [integral_const_mul]
  have hT_integral :
      ∫ z, T z ∂(μ.prod μ) ≤ ∫ z, F1 z ∂(μ.prod μ) := by
    calc
      ∫ z, T z ∂(μ.prod μ) ≤
          ∫ z, (1 / 2 : ℝ) * (F1 z + F2 z) ∂(μ.prod μ) :=
        integral_mono_ae hT hmaj (by
          filter_upwards [] with z
          have hwnn : 0 ≤ w z := by
            dsimp [w, s]
            positivity
          have hab : 2 * (|f z.1| * |f z.2|) ≤
              |f z.1| ^ 2 + |f z.2| ^ 2 := by
            nlinarith [sq_nonneg (|f z.1| - |f z.2|)]
          have hab' := mul_le_mul_of_nonneg_right hab hwnn
          dsimp only [T]
          calc
            |f z.1| * |f z.2| * w z ≤
                (1 / 2 : ℝ) * (|f z.1| ^ 2 * w z + |f z.2| ^ 2 * w z) := by
              nlinarith [hab']
            _ = (1 / 2 : ℝ) * (F1 z + F2 z) := by rfl)
      _ = ∫ z, F1 z ∂(μ.prod μ) := by
        rw [integral_const_mul, integral_add hF1 hF2, hF2_integral]
        ring
  have hiterated :
      (∫ x : Fin (m + 1) → ℝ, ∫ y : Fin (m + 1) → ℝ,
          |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) *
            (Real.sqrt (max (1 - (y ⬝ᵥ x) ^ 2) 0))⁻¹ ∂μ ∂μ) =
        ∫ x, ∫ y, T (x, y) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [T, w, s]
    ring
  rw [hiterated]
  change (∫ x, ∫ y, T (x, y) ∂μ ∂μ) ≤
    (∫ x, |f x| ^ 2 ∂μ) * K
  rw [← MeasureTheory.integral_prod _ hT]
  calc
    ∫ z, T z ∂(μ.prod μ) ≤ ∫ z, F1 z ∂(μ.prod μ) := hT_integral
    _ ≤ K * ∫ x, |f x| ^ 2 ∂μ := hF1_integral
    _ = (∫ x, |f x| ^ 2 ∂(sphereLaw (m + 1))) *
        ((2 / (m : ℝ)) ^ j * (4 * ((2 * j).factorial : ℝ))) := by
      simp only [μ, K]
      ring

/-- For `M ≥ 2` there are a polynomial `p` of degree `≤ 2M` and `C ≥ 0` such that for `m ≥ 16M`
and measurable `f ∈ L²(σ)` on the sphere of `ℝᵐ⁺¹`, the function
`|f(x)| |f(y)| |(1 − ⟨y,x⟩²)^{-1/2} − p(⟨y,x⟩)|` is `σ ⊗ σ`-integrable with integral at most
`‖f‖²_{L²(σ)} · C · ((2/m)^M · 4 (2M)! + (√(4 (8M)!) · √((2/(m+1))^{4M}))^{1/2})`.  The first
term comes from the singular moment, the second from the ordinary moment `|⟨y,x⟩|^{2M}`. -/
theorem exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le
    (M : ℕ) (hM : 2 ≤ M) :
    ∃ p : Polynomial ℝ, ∃ C : ℝ, 0 ≤ C ∧ p.natDegree ≤ 2 * M ∧
      ∀ {m : ℕ}, 16 * M ≤ m →
      ∀ {f : (Fin (m + 1) → ℝ) → ℝ}, Measurable f →
      MemLp f 2 (sphereLaw (m + 1)) →
      Integrable
        (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          |f z.1| * |f z.2| *
            |(Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹ -
              p.eval (z.2 ⬝ᵥ z.1)|)
        ((sphereLaw (m + 1)).prod (sphereLaw (m + 1))) ∧
      (∫ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
          |f z.1| * |f z.2| *
            |(Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹ -
              p.eval (z.2 ⬝ᵥ z.1)|
          ∂((sphereLaw (m + 1)).prod (sphereLaw (m + 1))) ≤
        (∫ x : Fin (m + 1) → ℝ, |f x| ^ 2 ∂(sphereLaw (m + 1))) *
          (C *
            ((2 / (m : ℝ)) ^ M * (4 * ((2 * M).factorial : ℝ)) +
              (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                Real.sqrt ((2 / ((m + 1 : ℕ) : ℝ)) ^ (4 * M))) ^
                  (1 / (2 : ℝ))))) := by
  obtain ⟨p, C, hC, hpdeg, hscalar⟩ :=
    exists_invSqrtMaxOneSubSq_polynomial_remainder M
  refine ⟨p, C, hC, hpdeg, ?_⟩
  intro m hm f hfmeas hf
  let μ : Measure (Fin (m + 1) → ℝ) := sphereLaw (m + 1)
  let s : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹
  let q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |z.2 ⬝ᵥ z.1| ^ (2 * M)
  let Ts : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * q z * s z
  let Tp : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * q z
  let E : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * |s z - p.eval (z.2 ⬝ᵥ z.1)|
  let G : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    C * (Ts z + Tp z)
  let Ks : ℝ := (2 / (m : ℝ)) ^ M * (4 * ((2 * M).factorial : ℝ))
  let Kp : ℝ :=
    (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
      Real.sqrt ((2 / ((m + 1 : ℕ) : ℝ)) ^ (4 * M))) ^ (1 / (2 : ℝ))
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using
      (ae_dotProduct_self_sphereLaw (n := m + 1) (by omega))
  have hpairunit : ∀ᵐ z ∂(μ.prod μ), z.1 ⬝ᵥ z.1 = 1 ∧ z.2 ⬝ᵥ z.2 = 1 := by
    have hset : MeasurableSet
        {z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
          z.1 ⬝ᵥ z.1 = 1 ∧ z.2 ⬝ᵥ z.2 = 1} := by
      exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    exact ⟨hx, hy⟩
  have hqle : ∀ᵐ z ∂(μ.prod μ), q z ≤ 1 := by
    filter_upwards [hpairunit] with z hz
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hz.2 hz.1
    have habs : |z.2 ⬝ᵥ z.1| ≤ 1 := by
      by_cases hpos : 0 ≤ z.2 ⬝ᵥ z.1
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    dsimp [q]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hfint : Integrable (fun x : Fin (m + 1) → ℝ => |f x| ^ 2) μ := by
    simpa [μ, sq_abs] using hf.integrable_sq
  have hf1 : Integrable |f| μ := by
    simpa [μ] using hf.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hbase : Integrable
      (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        |f z.1| * |f z.2|) (μ.prod μ) := hf1.mul_prod hf1
  have hsingBase : Integrable
      (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        |f z.1| * |f z.2| * s z) (μ.prod μ) := by
    simpa [μ, s] using
      (integrable_sphere_double_schur_singular_kernel
        (m := m) (by omega) hfmeas hfint)
  have hTsmeas : Measurable Ts := by
    dsimp [Ts, q, s]
    fun_prop
  have hTpmeas : Measurable Tp := by
    dsimp [Tp, q]
    fun_prop
  have hTs : Integrable Ts (μ.prod μ) := by
    apply hsingBase.mono' hTsmeas.aestronglyMeasurable
    filter_upwards [hqle] with z hz
    have hab : 0 ≤ |f z.1| * |f z.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsnn : 0 ≤ s z := by
      dsimp [s]
      positivity
    have hqnn : 0 ≤ q z := by
      dsimp [q]
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hab hqnn) hsnn)]
    calc
      |f z.1| * |f z.2| * q z * s z ≤
          |f z.1| * |f z.2| * 1 * s z := by gcongr
      _ = |f z.1| * |f z.2| * s z := by ring
  have hTp : Integrable Tp (μ.prod μ) := by
    apply hbase.mono' hTpmeas.aestronglyMeasurable
    filter_upwards [hqle] with z hz
    have hab : 0 ≤ |f z.1| * |f z.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hqnn : 0 ≤ q z := by
      dsimp [q]
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg hab hqnn)]
    simpa using mul_le_mul_of_nonneg_left hz hab
  have hEmeas : Measurable E := by
    dsimp [E, s]
    fun_prop
  have hG : Integrable G (μ.prod μ) := by
    exact (hTs.add hTp).const_mul C
  have hpoint : ∀ᵐ z ∂(μ.prod μ), E z ≤ G z := by
    filter_upwards [hpairunit] with z hz
    have hsq : (z.2 ⬝ᵥ z.1) ^ 2 ≤ 1 :=
      Gaussian.sq_dotProduct_le_one_of_unit hz.2 hz.1
    have hsbound := hscalar (z.2 ⬝ᵥ z.1) hsq
    have hab : 0 ≤ |f z.1| * |f z.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsbound hab
    dsimp [E, G, Ts, Tp, q, s]
    calc
      |f z.1| * |f z.2| *
          |(Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹ -
            p.eval (z.2 ⬝ᵥ z.1)| ≤
          |f z.1| * |f z.2| *
            (C * |z.2 ⬝ᵥ z.1| ^ (2 * M) *
              ((Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹ + 1)) := hmul
      _ = C *
          (|f z.1| * |f z.2| * |z.2 ⬝ᵥ z.1| ^ (2 * M) *
              (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹ +
            |f z.1| * |f z.2| * |z.2 ⬝ᵥ z.1| ^ (2 * M)) := by ring
  have hE : Integrable E (μ.prod μ) := by
    apply hG.mono' hEmeas.aestronglyMeasurable
    filter_upwards [hpoint] with z hz
    have hEnn : 0 ≤ E z := by
      dsimp [E]
      positivity
    rw [Real.norm_of_nonneg hEnn]
    exact hz
  refine ⟨by simpa [E, s, μ] using hE, ?_⟩
  have hTsbound : ∫ z, Ts z ∂(μ.prod μ) ≤
      (∫ x, |f x| ^ 2 ∂μ) * Ks := by
    rw [MeasureTheory.integral_prod _ hTs]
    simpa [Ts, q, s, μ, Ks, mul_assoc] using
      (sphere_double_weighted_singular_even_moment_le
        (m := m) (j := M) (by omega) (by omega) hfmeas (by simpa [μ] using hfint))
  have hTpbound : ∫ z, Tp z ∂(μ.prod μ) ≤
      (∫ x, |f x| ^ 2 ∂μ) * Kp := by
    rw [MeasureTheory.integral_prod _ hTp]
    simpa [Tp, q, μ, Kp, dotProduct_comm, mul_assoc] using
      (sphere_double_weighted_direction_even_moment
        (n := m + 1) (j := M) (by omega) f hf)
  have hmono : ∫ z, E z ∂(μ.prod μ) ≤ ∫ z, G z ∂(μ.prod μ) :=
    integral_mono_ae hE hG hpoint
  change ∫ z, E z ∂(μ.prod μ) ≤ _
  calc
    ∫ z, E z ∂(μ.prod μ) ≤ ∫ z, G z ∂(μ.prod μ) := hmono
    _ = C * (∫ z, Ts z ∂(μ.prod μ) + ∫ z, Tp z ∂(μ.prod μ)) := by
      rw [integral_const_mul, integral_add hTs hTp]
    _ ≤ C * ((∫ x, |f x| ^ 2 ∂μ) * Ks +
        (∫ x, |f x| ^ 2 ∂μ) * Kp) := by
      gcongr
    _ = (∫ x, |f x| ^ 2 ∂(sphereLaw (m + 1))) *
        (C *
          ((2 / (m : ℝ)) ^ M * (4 * ((2 * M).factorial : ℝ)) +
            (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
              Real.sqrt ((2 / ((m + 1 : ℕ) : ℝ)) ^ (4 * M))) ^
                (1 / (2 : ℝ)))) := by
      simp only [μ, Ks, Kp]
      ring

end

end UniqueGames.EldanMoshkovitz
